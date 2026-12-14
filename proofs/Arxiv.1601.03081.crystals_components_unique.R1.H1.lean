import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1
import Mathlib

-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H1.lean (lefttosolve main), sha256 1570ce5358cb0f99
-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.lean (lefttosolve main), sha256 ba9db7fe1e49dcac
-- Credit: @MBimrose (children).

/-!
# Step Arxiv.1601.03081.crystals_components_unique.R1.H1

Assembled from the merged sub-reduction `Arxiv.1601.03081.crystals_components_unique.R1.H1.R1` (its two hypotheses H1 and H2), by inlining
both child proofs verbatim, because proof modules cannot be imported (`tools/oma_stage.lean`
stages only `OMAReductions.R_*` / `OMAStatements.S_*`). Statement and the composition
`main` are the merged reduction; no lemma is re-proved or weakened. The two inlined regions sit
in namespaces root level (the inlined text uses absolute `OMA.R_...` names), and only their trailing `theorem OMA.solution` is
renamed, so the inlined text is otherwise byte-identical to the child files.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1

open Arxiv.«1601.03081»

def H1 : Prop :=
  ∀ a c : ℕ, a.Coprime c → a ≤ c * 3 → c ≤ a * 3 →
    IsCrystalWithComponents (a * (c * 3)) a (c * 3) →
    IsCrystalWithComponents (a * (c * 3)) c (a * 3) →
    (a + c * 3)^2 / ((a + 1) * (c * 3 + 1)) =
      (c + a * 3)^2 / ((c + 1) * (a * 3 + 1))

def H2 : Prop :=
  ∀ a c m : ℕ, 5 ≤ m → Odd m → a.Coprime c → a ≤ c * m → c ≤ a * m →
    IsCrystalWithComponents (a * (c * m)) a (c * m) →
    IsCrystalWithComponents (a * (c * m)) c (a * m) →
    (a + c * m)^2 / ((a + 1) * (c * m + 1)) =
      (c + a * m)^2 / ((c + 1) * (a * m + 1))

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.H1 := by
  intro hthree hlarge n a b c d hab hcd hs ht hcop
  have hn₁ := hab.2.2.2.1
  have hn₂ := hcd.2.2.2.1
  have ha : 0 < a := by have := hab.2.1; omega
  have hdvd : a ∣ d := hcop.dvd_of_dvd_mul_left
    ⟨b, hn₂.symm.trans hn₁⟩
  obtain ⟨m, rfl⟩ := hdvd
  have he : a * b = a * (c * m) := by
    calc
      a * b = n := hn₁.symm
      _ = c * (a * m) := hn₂
      _ = a * (c * m) := by ac_rfl
  have hb : b = c * m := Nat.eq_of_mul_eq_mul_left ha he
  subst b
  have hm : Odd m := Nat.Odd.of_mul_right (Nat.Odd.of_mul_right (hn₁ ▸ hab.1))
  rw [hn₁] at hab hcd
  obtain h | h | h : m = 1 ∨ m = 3 ∨ 5 ≤ m := by
    obtain ⟨z, hz⟩ := hm
    omega
  · subst m
    simp only [mul_one] at hs ht ⊢
    have : a = c := le_antisymm hs ht
    subst c
    rfl
  · subst m
    exact hthree a c hcop hs ht hab hcd
  · exact hlarge a c m h hm hcop hs ht hab hcd

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1

open Arxiv.«1601.03081»


/-- For odd a, the crystal divisibility 2(a+1)(b+1) | (a+b)^2 + (ab+1)^2 implies
(a+1)(b+1) | (a+b)^2. -/
theorem crystal_sq_dvd {a b : ℕ} (ha : Odd a)
    (h : 2 * (a + 1) * (b + 1) ∣ (a + b)^2 + (a * b + 1)^2) :
    (a + 1) * (b + 1) ∣ (a + b)^2 := by
  obtain ⟨k, rfl⟩ := ha
  have key : (2 * k + 1 + b)^2 + ((2 * k + 1) * b + 1)^2 +
      2 * (2 * k + 1 + 1) * (b + 1) * (2 * k + 1 + b) =
      2 * (2 * k + 1 + b)^2 + 2 * (2 * k + 1 + 1) * (b + 1) * ((k + 1) * (b + 1)) := by
    ring
  have h1 : 2 * (2 * k + 1 + 1) * (b + 1) ∣
      2 * (2 * k + 1 + b)^2 + 2 * (2 * k + 1 + 1) * (b + 1) * ((k + 1) * (b + 1)) := by
    rw [← key]
    exact dvd_add h (dvd_mul_right _ _)
  have h2 : 2 * (2 * k + 1 + 1) * (b + 1) ∣ 2 * (2 * k + 1 + b)^2 :=
    (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1
  rw [Nat.mul_assoc] at h2
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2

/-- If x <= 3y and y <= 3x then (x + 3y)^2 < 12 (x+1)(3y+1), so the exact quotient is at most 11.
The key inequality is (3y - x)(9x - 3y) >= 0, i.e. 9x^2 + 9y^2 <= 30xy. -/
theorem quot_bound {x y k : ℕ} (hxy : x ≤ y * 3) (hyx : y ≤ x * 3)
    (hk : (x + y * 3)^2 = (x + 1) * (y * 3 + 1) * k) : k ≤ 11 := by
  have hlt : (x + 1) * (y * 3 + 1) * k < (x + 1) * (y * 3 + 1) * 12 := by
    rw [← hk]
    have h2 : 0 ≤ ((y : ℤ) * 3 - x) * (x * 9 - y * 3) := mul_nonneg (by omega) (by omega)
    have h3 : ((x : ℤ) + y * 3)^2 < (x + 1) * (y * 3 + 1) * 12 := by nlinarith
    exact_mod_cast h3
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- The exact quotient is positive as soon as x > 1. -/
theorem quot_pos {x y k : ℕ} (hx : 1 < x)
    (hk : (x + y * 3)^2 = (x + 1) * (y * 3 + 1) * k) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have h0 : (x + y * 3)^2 = 0 := by rw [hk, Nat.mul_zero]
    have h1 : x + y * 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    omega
  · exact h

/-- Reduce both quotient equations modulo N. -/
theorem modcheck (N : ℕ) {a c k k' : ℕ} (hk : (a + c * 3)^2 = (a + 1) * (c * 3 + 1) * k)
    (hk' : (c + a * 3)^2 = (c + 1) * (a * 3 + 1) * k') :
    ∃ x y : ZMod N, (x + y * 3)^2 = (x + 1) * (y * 3 + 1) * (k : ZMod N) ∧
      (y + x * 3)^2 = (y + 1) * (x * 3 + 1) * (k' : ZMod N) :=
  ⟨a, c, by exact_mod_cast congrArg (fun t : ℕ => (t : ZMod N)) hk,
    by exact_mod_cast congrArg (fun t : ℕ => (t : ZMod N)) hk'⟩


theorem proofSmall : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.H1 := by
  intro a c _ hs ht hab hcd
  have hao : Odd a := Nat.Odd.of_mul_left hab.1
  have hco : Odd c := Nat.Odd.of_mul_left (Nat.Odd.of_mul_right hab.1)
  obtain ⟨k, hk⟩ := crystal_sq_dvd hao hab.2.2.2.2
  obtain ⟨k', hk'⟩ := crystal_sq_dvd hco hcd.2.2.2.2
  have p1 : 0 < (a + 1) * (c * 3 + 1) := by positivity
  have p2 : 0 < (c + 1) * (a * 3 + 1) := by positivity
  rw [hk, hk', Nat.mul_div_cancel_left _ p1, Nat.mul_div_cancel_left _ p2]
  have u1 := quot_bound hs ht hk
  have u2 := quot_bound ht hs hk'
  have l1 := quot_pos hab.2.1 hk
  have l2 := quot_pos hcd.2.1 hk'
  interval_cases k <;> interval_cases k' <;> first
    | rfl
    | exact absurd (modcheck 3 hk hk') (by decide)
    | exact absurd (modcheck 5 hk hk') (by decide)
    | exact absurd (modcheck 7 hk hk') (by decide)
    | exact absurd (modcheck 9 hk hk') (by decide)
    | exact absurd (modcheck 11 hk hk') (by decide)

private def elimNatA (c4 c3 c2 c1 c0 a : ℕ) : ℕ :=
  ((((c4 * a + c3) * a + c2) * a + c1) * a + c0)

private def elimNatB (c4 c3 c2 c1 c0 a : ℕ) : ℕ :=
  ((((c4 * a + c3) * a + c2) * a + c1) * a + c0)


/-!
# Assembly of the step `Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2`

Pure assembly: this file copies the body of the merged reduction
`Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1` (definitions H1..H2 and its composition `main`) and inlines, in
one `namespace Asm<i>` each, the 2 already merged step proofs
`Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H1`,`Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2`
(renaming their `OMA.solution` to `proofH<i>`), because proof modules cannot be
imported (`tools/oma_stage.lean` stages only `OMAReductions.R_*` / `OMAStatements.S_*`).
No statement is weakened and no lemma is re-proved. Reduction credit: the
authors recorded in reductions/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.lean; child proofs as merged on main.
-/


/-!
# Odd crystal multipliers below 21

Subtracting the two quadratic equations eliminates the square of one
component. The resulting integer polynomial in the other component must
vanish. For the bounded quotient pairs, each table entry gives a modulus
for which the polynomial has no root. Lean verifies all residue checks. At multiplier 17, two eliminants
factor as a nonzero linear factor times a cubic with no root modulo a
small prime.
The remaining branches split the least possible quotient, four, from
larger quotients.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1

open Arxiv.«1601.03081»

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_multiplier {m a c p q : ℕ}
    (hm : 5 ≤ m) (hm15 : m ≤ 15) (ho : Odd m)
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ m*a)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
    p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  have quotient_bounds {m a c p q : ℕ} (hm : 5 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
      (hac : a ≤ c) (hca : c ≤ m*a)
      (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
      (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
      4 ≤ q ∧ q < m+3 ∧ q ≤ p ∧ p < m*m+3 := by
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    have hc' : (5 : ℤ) ≤ c := by exact_mod_cast hc
    have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
    have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
    have hca' : (c : ℤ) ≤ m*a := by exact_mod_cast hca
    have hf' : ((a : ℤ) + m*c)^2 = p*((a+1)*(m*c+1)) := by exact_mod_cast hf
    have hg' : ((c : ℤ) + m*a)^2 = q*((c+1)*(m*a+1)) := by exact_mod_cast hg
    have hp0 : 0 < ((a : ℤ)+1)*(m*c+1) := by positivity
    have hq0 : 0 < ((c : ℤ)+1)*(m*a+1) := by positivity
    have ma : (15 : ℤ) ≤ m*a := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-5 by omega) (show 0 ≤ (a : ℤ)-3 by omega)]
    have qlo : (3 : ℤ)*((c+1)*(m*a+1)) < ((c : ℤ)+m*a)^2 := by
      nlinarith [sq_nonneg ((c : ℤ)-m*a),
        mul_nonneg (show 0 ≤ (c : ℤ)-5 by omega) (show 0 ≤ (m : ℤ)*a-3 by omega)]
    have qhi : ((c : ℤ)+m*a)^2 < ((m : ℤ)+3)*((c+1)*(m*a+1)) := by
      have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (c : ℤ) by omega)
      have ha2 := mul_le_mul_of_nonneg_left hac' (show 0 ≤ (m : ℤ)^2*a by positivity)
      have hsum : ((c : ℤ)+m*a)^2 ≤ ((m : ℤ)+3)*(m*a*c) := by nlinarith only [hc2,ha2]
      exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (c+1)*(m*a+1))
        (by positivity))
    have phi : ((a : ℤ)+m*c)^2 < ((m : ℤ)^2+3)*((a+1)*(m*c+1)) := by
      have hacm : (a : ℤ) ≤ m*c := by
        nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (c : ℤ) by omega)]
      have ha2 := mul_le_mul_of_nonneg_left hacm (show 0 ≤ (a : ℤ) by omega)
      have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (m : ℤ)^2*c by positivity)
      have hsum : ((a : ℤ)+m*c)^2 ≤ ((m : ℤ)^2+3)*(m*a*c) := by nlinarith only [ha2,hc2]
      exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (a+1)*(m*c+1))
        (by positivity))
    rw [hg'] at qlo qhi
    rw [hf'] at phi
    have hqp : q ≤ p := by
      let x : ℤ := a + m*c
      let y : ℤ := c + m*a
      let z : ℤ := m*a*c+1
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hz : 0 < z := by dsimp [z]; positivity
      have hxy : y ≤ x := by
        dsimp [x,y]
        nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (sub_nonneg.mpr hac')]
      have h1 : x^2 = (p : ℤ)*(z+x) := by dsimp [x,z]; linear_combination hf'
      have h2 : y^2 = (q : ℤ)*(z+y) := by dsimp [y,z]; linear_combination hg'
      have h : 0 ≤ x^2*(z+y)-y^2*(z+x) := by
        rw [show x^2*(z+y)-y^2*(z+x) = (x-y)*((x+y)*z+x*y) by ring]
        exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
      rw [h1,h2] at h
      have hh : (q : ℤ)*((z+x)*(z+y)) ≤ p*((z+x)*(z+y)) := by
        calc
          _ = q*(z+y)*(z+x) := by ring
          _ ≤ p*(z+x)*(z+y) := sub_nonneg.mp h
          _ = _ := by ring
      exact_mod_cast (le_of_mul_le_mul_right hh (by positivity) : (q : ℤ) ≤ p)
    have hqlo : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right qlo hq0.le
    have hqhi : q < m+3 := by exact_mod_cast lt_of_mul_lt_mul_right qhi hq0.le
    have hphi : p < m*m+3 := by
      have hp' := lt_of_mul_lt_mul_right phi hp0.le
      rw [pow_two] at hp'
      exact_mod_cast hp'
    exact ⟨by omega, hqhi, hqp, hphi⟩

  let checkRow (m q : ℕ) (mods : Array ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := mods.getD (p-q-1) 0
      decide (0 < r) && excludes m p q r

  have rows_5 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 8) :
      ∃ mods : Array ℕ, checkRow 5 q mods = true := by
    interval_cases q
    · exact ⟨#[17, 19, 5, 7, 5, 17, 13, 5, 23, 5, 7, 17, 5, 23, 5, 13, 7, 5, 23, 5, 17, 29, 5], by decide +kernel⟩
    · exact ⟨#[37, 5, 23, 5, 11, 11, 5, 13, 5, 19, 19, 5, 13, 5, 17, 11, 5, 19, 5, 11, 13, 5], by decide +kernel⟩
    · exact ⟨#[5, 7, 5, 11, 13, 5, 7, 5, 7, 17, 5, 23, 5, 7, 7, 5, 11, 5, 11, 13, 5], by decide +kernel⟩
    · exact ⟨#[7, 5, 17, 7, 5, 7, 5, 7, 19, 5, 7, 5, 7, 19, 5, 31, 5, 7, 13, 5], by decide +kernel⟩

  have rows_7 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 10) :
      ∃ mods : Array ℕ, checkRow 7 q mods = true := by
    interval_cases q
    · exact ⟨#[7, 13, 13, 7, 7, 17, 11, 7, 13, 11, 7, 7, 17, 23, 7, 11, 29, 7, 7, 29, 11, 7, 13, 17, 7, 7, 11, 13, 7, 17, 13, 7, 7, 13, 13, 7, 11, 11, 7, 7, 13, 13, 7, 13, 31, 7, 7], by decide +kernel⟩
    · exact ⟨#[23, 5, 5, 7, 17, 11, 5, 5, 11, 7, 7, 5, 5, 7, 17, 17, 5, 5, 11, 11, 7, 5, 5, 7, 7, 19, 5, 5, 31, 11, 7, 5, 5, 31, 7, 19, 5, 5, 7, 17, 11, 5, 5, 29, 7, 7], by decide +kernel⟩
    · exact ⟨#[11, 7, 7, 19, 11, 7, 13, 11, 7, 7, 13, 11, 7, 11, 19, 7, 7, 23, 11, 7, 13, 13, 7, 7, 11, 13, 7, 17, 13, 7, 7, 19, 13, 7, 11, 11, 7, 7, 13, 23, 7, 13, 19, 7, 7], by decide +kernel⟩
    · exact ⟨#[5, 7, 5, 19, 7, 5, 31, 5, 7, 11, 5, 7, 5, 29, 7, 5, 17, 5, 7, 11, 5, 7, 5, 19, 29, 5, 17, 5, 7, 7, 5, 11, 5, 11, 29, 5, 7, 5, 13, 7, 5, 11, 5, 7], by decide +kernel⟩
    · exact ⟨#[7, 5, 17, 5, 11, 11, 5, 7, 5, 11, 7, 5, 17, 5, 7, 11, 5, 7, 5, 11, 7, 5, 19, 5, 7, 17, 5, 7, 5, 17, 11, 5, 19, 5, 7, 7, 5, 11, 5, 11, 19, 5, 7], by decide +kernel⟩
    · exact ⟨#[13, 13, 7, 11, 17, 7, 7, 11, 17, 7, 11, 19, 7, 7, 11, 29, 7, 23, 11, 7, 7, 11, 13, 7, 17, 11, 7, 7, 23, 11, 7, 19, 11, 7, 7, 13, 11, 7, 11, 13, 7, 7], by decide +kernel⟩

  have rows_9 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 12) :
      ∃ mods : Array ℕ, checkRow 9 q mods = true := by
    interval_cases q
    · exact ⟨#[19, 19, 3, 7, 13, 3, 7, 13, 3, 7, 7, 3, 13, 7, 3, 19, 7, 3, 19, 13, 3, 13, 41, 3, 7, 13, 3, 7, 17, 3, 7, 7, 3, 13, 7, 3, 43, 7, 3, 19, 17, 3, 19, 13, 3, 7, 13, 3, 7, 23, 3, 7, 7, 3, 17, 7, 3, 17, 7, 3, 13, 19, 3, 23, 13, 3, 7, 19, 3, 7, 41, 3, 7, 7, 3, 19, 7, 3, 19], by decide +kernel⟩
    · exact ⟨#[17, 3, 31, 11, 3, 11, 17, 3, 11, 13, 3, 17, 29, 3, 11, 11, 3, 17, 13, 3, 23, 23, 3, 17, 29, 3, 11, 11, 3, 29, 11, 3, 23, 31, 3, 13, 11, 3, 11, 23, 3, 11, 17, 3, 13, 17, 3, 11, 11, 3, 23, 17, 3, 19, 37, 3, 61, 13, 3, 11, 11, 3, 17, 11, 3, 17, 19, 3, 17, 11, 3, 11, 19, 3, 11, 31, 3, 17], by decide +kernel⟩
    · exact ⟨#[3, 11, 11, 3, 43, 11, 3, 7, 19, 3, 7, 19, 3, 11, 7, 3, 11, 7, 3, 23, 37, 3, 19, 11, 3, 11, 17, 3, 7, 11, 3, 7, 17, 3, 11, 7, 3, 47, 7, 3, 11, 19, 3, 17, 17, 3, 11, 11, 3, 7, 11, 3, 7, 43, 3, 19, 7, 3, 11, 7, 3, 11, 11, 3, 19, 19, 3, 11, 11, 3, 7, 11, 3, 7, 19, 3, 59], by decide +kernel⟩
    · exact ⟨#[7, 43, 3, 7, 19, 3, 29, 7, 3, 19, 7, 3, 7, 29, 3, 19, 23, 3, 23, 7, 3, 7, 31, 3, 7, 37, 3, 23, 7, 3, 19, 7, 3, 7, 19, 3, 29, 31, 3, 23, 7, 3, 7, 43, 3, 7, 71, 3, 67, 7, 3, 23, 7, 3, 7, 29, 3, 41, 23, 3, 29, 7, 3, 7, 23, 3, 7, 41, 3, 19, 7, 3, 19, 7, 3, 7], by decide +kernel⟩
    · exact ⟨#[11, 3, 7, 11, 3, 7, 13, 3, 7, 7, 3, 11, 7, 3, 11, 7, 3, 13, 23, 3, 17, 17, 3, 7, 11, 3, 7, 23, 3, 7, 7, 3, 13, 7, 3, 11, 7, 3, 17, 13, 3, 11, 29, 3, 7, 13, 3, 7, 13, 3, 7, 7, 3, 17, 7, 3, 13, 7, 3, 23, 23, 3, 71, 11, 3, 7, 11, 3, 7, 11, 3, 7, 7, 3, 11], by decide +kernel⟩
    · exact ⟨#[3, 11, 17, 3, 11, 13, 3, 11, 19, 3, 11, 11, 3, 19, 11, 3, 17, 13, 3, 13, 11, 3, 11, 11, 3, 11, 11, 3, 17, 11, 3, 11, 11, 3, 11, 17, 3, 11, 29, 3, 11, 17, 3, 11, 11, 3, 13, 11, 3, 31, 13, 3, 17, 11, 3, 11, 11, 3, 11, 11, 3, 29, 11, 3, 11, 11, 3, 11, 37, 3, 11, 13, 3, 11], by decide +kernel⟩
    · exact ⟨#[37, 13, 3, 11, 7, 3, 7, 29, 3, 7, 19, 3, 23, 7, 3, 13, 7, 3, 7, 47, 3, 29, 19, 3, 19, 7, 3, 7, 11, 3, 7, 11, 3, 19, 7, 3, 11, 7, 3, 7, 13, 3, 11, 19, 3, 29, 7, 3, 7, 11, 3, 7, 19, 3, 13, 7, 3, 29, 7, 3, 7, 11, 3, 23, 11, 3, 13, 7, 3, 7, 19, 3, 7], by decide +kernel⟩
    · exact ⟨#[11, 3, 7, 7, 3, 13, 7, 3, 11, 7, 3, 11, 11, 3, 13, 11, 3, 7, 11, 3, 7, 37, 3, 7, 7, 3, 11, 7, 3, 11, 7, 3, 13, 11, 3, 17, 23, 3, 7, 29, 3, 7, 17, 3, 7, 7, 3, 17, 7, 3, 17, 7, 3, 13, 13, 3, 11, 13, 3, 7, 17, 3, 7, 11, 3, 7, 7, 3, 17, 7, 3, 13], by decide +kernel⟩

  have rows_11 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 14) :
      ∃ mods : Array ℕ, checkRow 11 q mods = true := by
    interval_cases q
    · exact ⟨#[23, 13, 7, 7, 11, 11, 7, 23, 13, 7, 7, 17, 17, 7, 11, 11, 7, 7, 13, 17, 7, 11, 17, 7, 7, 11, 11, 7, 17, 17, 7, 7, 11, 37, 7, 29, 11, 7, 7, 17, 13, 7, 11, 11, 7, 7, 17, 11, 7, 11, 23, 7, 7, 11, 11, 7, 13, 13, 7, 7, 11, 31, 7, 17, 11, 7, 7, 37, 23, 7, 11, 11, 7, 7, 17, 11, 7, 47, 29, 7, 7, 11, 11, 7, 29, 23, 7, 7, 13, 29, 7, 11, 11, 7, 7, 13, 13, 7, 11, 13, 7, 7, 11, 11, 7, 13, 37, 7, 7, 11, 17, 7, 13, 11, 7, 7, 31, 23, 7], by decide +kernel⟩
    · exact ⟨#[17, 17, 11, 11, 11, 23, 17, 17, 11, 11, 17, 17, 17, 11, 11, 11, 19, 17, 17, 11, 11, 17, 23, 17, 11, 11, 11, 17, 17, 17, 11, 11, 19, 29, 17, 11, 11, 11, 17, 29, 17, 11, 11, 17, 17, 17, 11, 11, 11, 19, 19, 17, 11, 11, 19, 17, 31, 11, 11, 11, 17, 17, 17, 11, 11, 29, 23, 19, 11, 11, 11, 29, 17, 19, 11, 11, 29, 17, 17, 11, 11, 11, 19, 41, 41, 11, 11, 17, 19, 17, 11, 11, 11, 37, 17, 17, 11, 11, 23, 43, 29, 11, 11, 11, 17, 19, 17, 11, 11, 17, 19, 17, 11, 11, 11, 23, 31, 29], by decide +kernel⟩
    · exact ⟨#[7, 11, 11, 7, 17, 17, 13, 7, 11, 23, 7, 19, 11, 11, 7, 17, 41, 7, 11, 11, 29, 7, 17, 11, 7, 11, 13, 37, 7, 11, 11, 7, 13, 19, 11, 7, 11, 23, 7, 13, 11, 11, 7, 19, 19, 7, 11, 11, 19, 7, 19, 11, 7, 29, 23, 17, 7, 11, 11, 7, 13, 19, 11, 7, 23, 13, 7, 11, 11, 11, 7, 13, 17, 7, 11, 13, 53, 7, 11, 11, 7, 19, 19, 17, 7, 11, 13, 7, 13, 11, 11, 7, 29, 37, 7, 11, 11, 13, 7, 13, 11, 7, 11, 17, 13, 7, 11, 11, 7, 19, 13, 11, 7, 11, 13, 7, 41], by decide +kernel⟩
    · exact ⟨#[7, 11, 11, 7, 13, 7, 11, 7, 29, 17, 7, 11, 7, 11, 7, 17, 13, 7, 11, 7, 17, 7, 11, 11, 7, 29, 7, 79, 7, 11, 13, 7, 17, 7, 11, 7, 29, 13, 7, 11, 7, 19, 7, 13, 11, 7, 11, 7, 17, 7, 11, 11, 7, 31, 7, 11, 7, 11, 19, 7, 17, 7, 11, 7, 17, 17, 7, 11, 7, 13, 7, 17, 11, 7, 37, 7, 13, 7, 11, 11, 7, 13, 7, 11, 7, 17, 23, 7, 11, 7, 11, 7, 37, 23, 7, 11, 7, 37, 7, 11, 11, 7, 13, 7, 19, 7, 11, 13, 7, 13, 7, 11, 7, 19, 41, 7], by decide +kernel⟩
    · exact ⟨#[11, 7, 7, 17, 17, 7, 11, 23, 7, 7, 11, 11, 7, 17, 17, 7, 7, 11, 17, 7, 17, 11, 7, 7, 31, 31, 7, 11, 11, 7, 7, 17, 11, 7, 11, 17, 7, 7, 11, 11, 7, 19, 19, 7, 7, 11, 17, 7, 17, 11, 7, 7, 17, 17, 7, 11, 11, 7, 7, 19, 11, 7, 29, 17, 7, 7, 11, 11, 7, 17, 17, 7, 7, 29, 23, 7, 11, 11, 7, 7, 17, 17, 7, 11, 23, 7, 7, 11, 11, 7, 29, 23, 7, 7, 11, 23, 7, 17, 11, 7, 7, 41, 17, 7, 11, 11, 7, 7, 19, 11, 7, 11, 31, 7, 7], by decide +kernel⟩
    · exact ⟨#[11, 17, 31, 17, 11, 11, 19, 13, 41, 11, 11, 11, 13, 29, 23, 11, 11, 13, 13, 19, 11, 11, 11, 19, 31, 13, 11, 11, 29, 23, 13, 11, 11, 11, 17, 17, 29, 11, 11, 29, 23, 19, 11, 11, 11, 19, 13, 37, 11, 11, 17, 13, 17, 11, 11, 11, 13, 13, 37, 11, 11, 19, 41, 19, 11, 11, 11, 17, 17, 13, 11, 11, 13, 19, 37, 11, 11, 11, 23, 19, 19, 11, 11, 13, 17, 13, 11, 11, 11, 23, 13, 37, 11, 11, 19, 13, 13, 11, 11, 11, 17, 17, 17, 11, 11, 17, 19, 19, 11, 11, 11, 13, 23, 19], by decide +kernel⟩
    · exact ⟨#[13, 19, 7, 11, 7, 13, 7, 59, 11, 7, 11, 7, 31, 7, 11, 11, 7, 19, 7, 11, 7, 11, 17, 7, 29, 7, 11, 7, 17, 13, 7, 11, 7, 19, 7, 29, 11, 7, 37, 7, 17, 7, 11, 11, 7, 13, 7, 11, 7, 17, 59, 7, 11, 7, 11, 7, 17, 13, 7, 11, 7, 17, 7, 11, 11, 7, 17, 7, 13, 7, 11, 13, 7, 17, 7, 11, 7, 19, 13, 7, 11, 7, 17, 7, 13, 11, 7, 11, 7, 29, 7, 11, 11, 7, 13, 7, 11, 7, 11, 17, 7, 43, 7, 11, 7, 31, 29, 7, 11, 7, 13, 7, 17], by decide +kernel⟩
    · exact ⟨#[19, 13, 7, 7, 19, 17, 7, 11, 11, 7, 7, 13, 13, 7, 11, 13, 7, 7, 11, 11, 7, 13, 17, 7, 7, 11, 17, 7, 13, 11, 7, 7, 19, 19, 7, 11, 11, 7, 7, 17, 11, 7, 11, 17, 7, 7, 11, 11, 7, 23, 13, 7, 7, 11, 13, 7, 17, 11, 7, 7, 13, 19, 7, 11, 11, 7, 7, 13, 11, 7, 19, 19, 7, 7, 11, 11, 7, 13, 19, 7, 7, 17, 17, 7, 11, 11, 7, 7, 31, 13, 7, 11, 13, 7, 7, 11, 11, 7, 17, 13, 7, 7, 11, 13, 7, 13, 11, 7, 7, 17, 19, 7], by decide +kernel⟩
    · exact ⟨#[13, 11, 11, 17, 29, 29, 11, 11, 11, 17, 17, 19, 11, 11, 13, 23, 17, 11, 11, 11, 13, 23, 29, 11, 11, 13, 13, 13, 11, 11, 11, 19, 13, 13, 11, 11, 17, 17, 13, 11, 11, 11, 41, 17, 17, 11, 11, 19, 31, 19, 11, 11, 11, 13, 17, 19, 11, 11, 13, 13, 17, 11, 11, 11, 13, 13, 13, 11, 11, 19, 17, 13, 11, 11, 11, 37, 23, 13, 11, 11, 17, 23, 23, 11, 11, 11, 29, 17, 17, 11, 11, 13, 13, 19, 11, 11, 11, 13, 13, 23, 11, 11, 23, 13, 13, 11, 11, 11, 19, 19, 13], by decide +kernel⟩
    · exact ⟨#[7, 11, 13, 7, 17, 11, 11, 7, 17, 29, 7, 11, 11, 19, 7, 13, 11, 7, 11, 13, 29, 7, 11, 11, 7, 17, 43, 11, 7, 11, 19, 7, 13, 11, 11, 7, 13, 13, 7, 11, 11, 13, 7, 19, 11, 7, 17, 41, 41, 7, 11, 11, 7, 31, 13, 11, 7, 13, 13, 7, 11, 11, 11, 7, 89, 19, 7, 11, 13, 31, 7, 11, 11, 7, 29, 13, 13, 7, 11, 17, 7, 13, 11, 11, 7, 67, 41, 7, 11, 11, 17, 7, 17, 11, 7, 11, 13, 13, 7, 11, 11, 7, 13, 19, 11, 7, 11, 13, 7, 13], by decide +kernel⟩

  have rows_13 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 16) :
      ∃ mods : Array ℕ, checkRow 13 q mods = true := by
    interval_cases q
    · exact ⟨#[13, 13, 19, 13, 37, 23, 37, 17, 17, 13, 23, 13, 13, 13, 13, 19, 13, 17, 17, 19, 37, 19, 13, 37, 13, 13, 13, 13, 17, 13, 59, 17, 23, 19, 17, 13, 19, 13, 13, 13, 13, 17, 13, 37, 47, 17, 31, 31, 13, 37, 13, 13, 13, 13, 41, 13, 23, 19, 17, 17, 31, 13, 17, 13, 13, 13, 13, 31, 13, 17, 43, 19, 19, 31, 13, 17, 13, 13, 13, 13, 37, 13, 17, 31, 37, 17, 17, 13, 19, 13, 13, 13, 13, 17, 13, 19, 17, 19, 31, 17, 13, 23, 13, 13, 13, 13, 43, 13, 23, 17, 17, 23, 19, 13, 19, 13, 13, 13, 13, 17, 13, 31, 31, 37, 23, 23, 13, 17, 13, 13, 13, 13, 23, 13, 23, 19, 17, 17, 31, 13, 31, 13, 13, 13, 13, 19, 13, 17, 19, 41, 17, 37, 13, 17, 13, 13, 13, 13, 37, 13, 17, 17, 47, 41, 17, 13, 19], by decide +kernel⟩
    · exact ⟨#[13, 5, 5, 11, 11, 11, 5, 5, 11, 19, 11, 5, 5, 11, 11, 11, 5, 5, 19, 11, 37, 5, 5, 13, 11, 11, 5, 5, 13, 29, 11, 5, 5, 37, 13, 11, 5, 5, 11, 13, 19, 5, 5, 11, 17, 17, 5, 5, 11, 11, 13, 5, 5, 19, 11, 17, 5, 5, 11, 11, 11, 5, 5, 11, 13, 11, 5, 5, 11, 11, 11, 5, 5, 13, 11, 13, 5, 5, 13, 11, 11, 5, 5, 17, 41, 11, 5, 5, 13, 13, 11, 5, 5, 11, 19, 17, 5, 5, 11, 13, 17, 5, 5, 11, 11, 41, 5, 5, 19, 11, 19, 5, 5, 11, 11, 11, 5, 5, 11, 13, 11, 5, 5, 11, 11, 11, 5, 5, 13, 11, 13, 5, 5, 31, 11, 11, 5, 5, 13, 29, 11, 5, 5, 13, 19, 11, 5, 5, 11, 17, 19, 5, 5, 11, 13, 13, 5, 5, 11, 11, 47, 5, 5, 17, 11, 19], by decide +kernel⟩
    · exact ⟨#[17, 11, 23, 11, 23, 19, 17, 11, 17, 13, 11, 13, 11, 19, 11, 29, 23, 17, 11, 31, 13, 11, 13, 11, 13, 11, 17, 13, 17, 11, 29, 17, 11, 13, 11, 13, 11, 13, 13, 19, 11, 17, 17, 11, 17, 11, 13, 11, 13, 13, 13, 11, 31, 13, 11, 89, 11, 17, 11, 13, 17, 13, 11, 13, 13, 11, 13, 11, 17, 11, 19, 23, 13, 11, 13, 13, 11, 13, 11, 13, 11, 19, 17, 19, 11, 13, 37, 11, 13, 11, 13, 11, 13, 17, 17, 11, 17, 23, 11, 17, 11, 13, 11, 13, 29, 13, 11, 31, 17, 11, 17, 11, 17, 11, 13, 13, 13, 11, 13, 17, 11, 19, 11, 29, 11, 17, 13, 13, 11, 13, 17, 11, 29, 11, 19, 11, 17, 13, 19, 11, 13, 13, 11, 17, 11, 17, 11, 17, 23, 53, 11, 29, 13, 11, 13, 11, 23, 11, 19, 17, 17, 11, 17, 13, 11], by decide +kernel⟩
    · exact ⟨#[5, 41, 5, 17, 17, 5, 13, 5, 13, 13, 5, 13, 5, 13, 47, 5, 31, 5, 41, 13, 5, 13, 5, 13, 13, 5, 13, 5, 17, 19, 5, 23, 5, 29, 13, 5, 13, 5, 17, 13, 5, 19, 5, 17, 29, 5, 19, 5, 13, 13, 5, 19, 5, 19, 17, 5, 29, 5, 13, 17, 5, 13, 5, 13, 29, 5, 17, 5, 29, 23, 5, 13, 5, 13, 13, 5, 13, 5, 13, 17, 5, 19, 5, 17, 13, 5, 13, 5, 13, 13, 5, 13, 5, 17, 17, 5, 17, 5, 19, 13, 5, 13, 5, 19, 13, 5, 17, 5, 17, 31, 5, 17, 5, 13, 13, 5, 29, 5, 19, 19, 5, 31, 5, 13, 19, 5, 13, 5, 13, 19, 5, 29, 5, 31, 17, 5, 13, 5, 13, 13, 5, 13, 5, 13, 17, 5, 19, 5, 19, 13, 5, 13, 5, 13, 13, 5, 13, 5, 29, 17, 5, 17, 5, 23], by decide +kernel⟩
    · exact ⟨#[11, 5, 11, 5, 37, 13, 5, 11, 5, 13, 13, 5, 13, 5, 37, 19, 5, 43, 5, 11, 13, 5, 11, 5, 11, 13, 5, 29, 5, 11, 11, 5, 19, 5, 13, 11, 5, 19, 5, 41, 11, 5, 29, 5, 11, 41, 5, 13, 5, 13, 47, 5, 11, 5, 19, 11, 5, 11, 5, 13, 13, 5, 11, 5, 13, 29, 5, 19, 5, 37, 13, 5, 13, 5, 11, 13, 5, 11, 5, 11, 37, 5, 23, 5, 11, 11, 5, 13, 5, 19, 11, 5, 19, 5, 19, 11, 5, 19, 5, 11, 13, 5, 23, 5, 31, 19, 5, 11, 5, 13, 11, 5, 11, 5, 13, 29, 5, 11, 5, 19, 23, 5, 13, 5, 13, 13, 5, 13, 5, 11, 19, 5, 11, 5, 11, 13, 5, 13, 5, 11, 11, 5, 13, 5, 23, 11, 5, 29, 5, 19, 11, 5, 13, 5, 11, 13, 5, 19, 5, 23, 41, 5, 11], by decide +kernel⟩
    · exact ⟨#[29, 11, 11, 29, 13, 43, 11, 13, 13, 11, 53, 13, 11, 11, 29, 23, 29, 11, 23, 13, 11, 13, 13, 11, 11, 23, 47, 31, 11, 29, 13, 11, 13, 13, 11, 11, 23, 13, 23, 11, 29, 23, 11, 13, 43, 11, 11, 13, 13, 43, 11, 43, 37, 11, 23, 23, 11, 11, 13, 13, 13, 11, 29, 13, 11, 23, 47, 11, 11, 13, 61, 13, 11, 13, 13, 11, 13, 23, 11, 11, 41, 23, 13, 11, 13, 13, 11, 13, 23, 11, 11, 29, 31, 31, 11, 13, 29, 11, 13, 13, 11, 11, 13, 29, 23, 11, 29, 23, 11, 41, 13, 11, 11, 13, 37, 13, 11, 23, 47, 11, 29, 13, 11, 11, 13, 13, 13, 11, 13, 37, 11, 31, 29, 11, 11, 29, 13, 13, 11, 13, 23, 11, 37, 31, 11, 11, 23, 13, 29, 11, 13, 13, 11, 23, 13, 11, 11, 23, 41, 29, 11, 29], by decide +kernel⟩
    · exact ⟨#[31, 5, 5, 13, 17, 11, 5, 5, 13, 17, 13, 5, 5, 11, 37, 53, 5, 5, 13, 13, 13, 5, 5, 11, 11, 17, 5, 5, 11, 13, 31, 5, 5, 13, 11, 11, 5, 5, 11, 11, 17, 5, 5, 17, 13, 11, 5, 5, 23, 11, 11, 5, 5, 37, 17, 13, 5, 5, 13, 13, 11, 5, 5, 29, 23, 23, 5, 5, 11, 37, 13, 5, 5, 13, 17, 13, 5, 5, 11, 11, 23, 5, 5, 11, 13, 13, 5, 5, 13, 11, 11, 5, 5, 11, 11, 23, 5, 5, 13, 13, 11, 5, 5, 23, 11, 11, 5, 5, 17, 13, 13, 5, 5, 17, 13, 11, 5, 5, 23, 23, 13, 5, 5, 11, 13, 13, 5, 5, 17, 37, 17, 5, 5, 11, 11, 13, 5, 5, 11, 17, 13, 5, 5, 29, 11, 11, 5, 5, 11, 11, 13, 5, 5, 13, 23, 11, 5, 5, 41, 11, 11], by decide +kernel⟩
    · exact ⟨#[11, 11, 13, 23, 11, 13, 13, 11, 11, 13, 17, 11, 11, 31, 19, 11, 23, 13, 11, 11, 13, 19, 11, 11, 19, 17, 11, 17, 13, 11, 11, 13, 13, 11, 11, 13, 17, 11, 41, 17, 11, 11, 17, 13, 11, 11, 13, 29, 11, 17, 19, 11, 11, 17, 13, 11, 11, 13, 13, 11, 31, 13, 11, 11, 23, 19, 11, 11, 29, 13, 11, 13, 13, 11, 11, 29, 17, 11, 11, 31, 13, 11, 13, 13, 11, 11, 17, 13, 11, 11, 17, 17, 11, 13, 23, 11, 11, 13, 13, 11, 11, 23, 41, 11, 17, 19, 11, 11, 13, 13, 11, 11, 17, 13, 11, 19, 19, 11, 11, 13, 17, 11, 11, 13, 13, 11, 13, 17, 11, 11, 29, 17, 11, 11, 13, 13, 11, 13, 17, 11, 11, 17, 17, 11, 11, 13, 17, 11, 13, 13, 11, 11, 13, 19, 11, 11, 23, 19, 11, 17], by decide +kernel⟩
    · exact ⟨#[5, 11, 5, 13, 13, 5, 13, 5, 11, 11, 5, 17, 5, 19, 13, 5, 13, 5, 11, 11, 5, 13, 5, 11, 19, 5, 19, 5, 17, 11, 5, 11, 5, 17, 11, 5, 29, 5, 17, 23, 5, 11, 5, 13, 13, 5, 19, 5, 29, 31, 5, 11, 5, 11, 59, 5, 11, 5, 13, 17, 5, 31, 5, 11, 11, 5, 13, 5, 13, 13, 5, 13, 5, 11, 11, 5, 17, 5, 11, 13, 5, 13, 5, 13, 11, 5, 11, 5, 19, 11, 5, 17, 5, 17, 13, 5, 11, 5, 19, 13, 5, 17, 5, 17, 23, 5, 11, 5, 11, 13, 5, 11, 5, 17, 23, 5, 47, 5, 11, 11, 5, 13, 5, 13, 29, 5, 19, 5, 11, 11, 5, 13, 5, 11, 13, 5, 13, 5, 13, 11, 5, 11, 5, 23, 11, 5, 13, 5, 13, 13, 5, 11, 5, 29, 17, 5, 29, 5, 29], by decide +kernel⟩
    · exact ⟨#[13, 5, 13, 5, 13, 13, 5, 11, 5, 17, 23, 5, 19, 5, 17, 13, 5, 13, 5, 11, 13, 5, 17, 5, 17, 23, 5, 31, 5, 11, 11, 5, 23, 5, 47, 17, 5, 23, 5, 13, 11, 5, 13, 5, 13, 19, 5, 37, 5, 19, 19, 5, 11, 5, 13, 13, 5, 13, 5, 13, 17, 5, 11, 5, 19, 13, 5, 13, 5, 13, 13, 5, 13, 5, 11, 17, 5, 17, 5, 23, 13, 5, 13, 5, 11, 11, 5, 19, 5, 29, 17, 5, 17, 5, 13, 11, 5, 23, 5, 17, 19, 5, 19, 5, 13, 31, 5, 11, 5, 13, 31, 5, 53, 5, 19, 29, 5, 11, 5, 13, 13, 5, 13, 5, 13, 19, 5, 41, 5, 11, 13, 5, 13, 5, 13, 13, 5, 13, 5, 11, 11, 5, 37, 5, 19, 13, 5, 13, 5, 19, 11, 5, 19, 5, 17, 37, 5, 19], by decide +kernel⟩
    · exact ⟨#[29, 11, 11, 13, 13, 19, 13, 31, 11, 17, 11, 29, 11, 11, 13, 13, 13, 13, 19, 11, 29, 11, 61, 11, 11, 13, 17, 13, 13, 13, 11, 17, 11, 29, 11, 11, 17, 19, 13, 23, 13, 11, 13, 11, 19, 11, 11, 17, 17, 23, 19, 13, 11, 13, 11, 13, 11, 11, 13, 17, 17, 29, 19, 11, 13, 11, 13, 11, 11, 13, 17, 13, 19, 23, 11, 19, 11, 13, 11, 11, 13, 13, 13, 47, 13, 11, 19, 11, 19, 11, 11, 19, 13, 13, 13, 13, 11, 13, 11, 17, 11, 11, 31, 13, 17, 13, 13, 11, 13, 11, 13, 11, 11, 19, 17, 17, 13, 23, 11, 13, 11, 13, 11, 11, 19, 29, 19, 17, 17, 11, 29, 11, 13, 11, 11, 19, 13, 29, 17, 19, 11, 23, 11, 19, 11, 11, 13, 13, 17, 13, 17, 11, 37, 11, 19, 11, 11], by decide +kernel⟩
    · exact ⟨#[13, 5, 5, 13, 41, 13, 5, 5, 19, 19, 29, 5, 5, 13, 13, 13, 5, 5, 13, 19, 17, 5, 5, 41, 13, 19, 5, 5, 13, 13, 23, 5, 5, 31, 17, 23, 5, 5, 19, 13, 13, 5, 5, 41, 13, 17, 5, 5, 17, 23, 13, 5, 5, 13, 13, 13, 5, 5, 17, 19, 23, 5, 5, 13, 23, 13, 5, 5, 13, 29, 13, 5, 5, 73, 23, 17, 5, 5, 13, 13, 13, 5, 5, 13, 19, 17, 5, 5, 17, 13, 29, 5, 5, 13, 13, 19, 5, 5, 29, 17, 23, 5, 5, 19, 13, 13, 5, 5, 29, 13, 19, 5, 5, 17, 19, 13, 5, 5, 13, 13, 13, 5, 5, 19, 23, 41, 5, 5, 13, 19, 13, 5, 5, 13, 29, 13, 5, 5, 47, 17, 37, 5, 5, 13, 13, 13, 5, 5, 13, 23, 17, 5, 5, 17, 13, 23], by decide +kernel⟩

  have rows_15 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 18) :
      ∃ mods : Array ℕ, checkRow 15 q mods = true := by
    interval_cases q
    · exact ⟨#[11, 13, 3, 17, 5, 3, 11, 5, 3, 5, 19, 3, 5, 29, 3, 11, 17, 3, 19, 5, 3, 13, 5, 3, 5, 17, 3, 5, 11, 3, 11, 19, 3, 11, 5, 3, 19, 5, 3, 5, 13, 3, 5, 13, 3, 17, 13, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 23, 3, 13, 11, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 13, 3, 19, 13, 3, 19, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 29, 17, 3, 13, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 11, 13, 3, 13, 5, 3, 13, 5, 3, 5, 13, 3, 5, 11, 3, 29, 11, 3, 17, 5, 3, 13, 5, 3, 5, 17, 3, 5, 43, 3, 17, 11, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5, 29, 3, 13, 11, 3, 17, 5, 3, 17, 5, 3, 5, 11, 3, 5, 13, 3, 11, 29, 3, 17, 5, 3, 11, 5, 3, 5, 19, 3, 5, 13, 3, 11, 17, 3, 13, 5, 3, 13, 5, 3, 5, 13, 3, 5, 11, 3, 11, 13, 3, 11, 5, 3, 19, 5, 3, 5, 31, 3, 5, 17, 3, 13, 19, 3, 11, 5, 3, 13, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[31, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 17, 3, 11, 17, 3, 29, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 17, 11, 3, 17, 5, 3, 11, 5, 3, 5, 19, 3, 5, 11, 3, 29, 17, 3, 11, 5, 3, 29, 5, 3, 5, 31, 3, 5, 11, 3, 17, 11, 3, 17, 5, 3, 31, 5, 3, 5, 11, 3, 5, 29, 3, 11, 11, 3, 19, 5, 3, 11, 5, 3, 5, 31, 3, 5, 17, 3, 19, 11, 3, 17, 5, 3, 29, 5, 3, 5, 19, 3, 5, 11, 3, 11, 53, 3, 11, 5, 3, 17, 5, 3, 5, 17, 3, 5, 17, 3, 11, 29, 3, 59, 5, 3, 19, 5, 3, 5, 11, 3, 5, 17, 3, 11, 11, 3, 11, 5, 3, 11, 5, 3, 5, 17, 3, 5, 17, 3, 17, 43, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 11, 3, 17, 17, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 17, 3, 11, 31, 3, 17, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 17, 11, 3, 19, 5, 3, 11, 5, 3, 5, 31, 3, 5, 11, 3, 31, 19, 3, 11, 5, 3, 17, 5, 3, 5, 17, 3, 5], by decide +kernel⟩
    · exact ⟨#[3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 29, 3, 23, 19, 3, 23, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 11, 17, 3, 19, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 17, 17, 3, 13, 5, 3, 13, 5, 3, 5, 23, 3, 5, 11, 3, 13, 11, 3, 11, 5, 3, 13, 5, 3, 5, 23, 3, 5, 13, 3, 13, 11, 3, 23, 5, 3, 29, 5, 3, 5, 11, 3, 5, 13, 3, 13, 11, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 13, 3, 11, 37, 3, 13, 5, 3, 17, 5, 3, 5, 13, 3, 5, 11, 3, 11, 13, 3, 19, 5, 3, 13, 5, 3, 5, 17, 3, 5, 17, 3, 11, 23, 3, 11, 5, 3, 13, 5, 3, 5, 17, 3, 5, 17, 3, 17, 11, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 37, 3, 13, 13, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 13, 3, 13, 13, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 11, 13, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 19, 23, 3, 17, 5, 3, 13, 5, 3, 5, 13, 3, 5], by decide +kernel⟩
    · exact ⟨#[11, 5, 3, 19, 5, 3, 5, 13, 3, 5, 11, 3, 11, 37, 3, 19, 5, 3, 13, 5, 3, 5, 11, 3, 5, 13, 3, 11, 19, 3, 37, 5, 3, 11, 5, 3, 5, 23, 3, 5, 13, 3, 19, 11, 3, 11, 5, 3, 13, 5, 3, 5, 19, 3, 5, 11, 3, 13, 37, 3, 11, 5, 3, 31, 5, 3, 5, 11, 3, 5, 13, 3, 13, 19, 3, 23, 5, 3, 11, 5, 3, 5, 11, 3, 5, 13, 3, 11, 11, 3, 13, 5, 3, 11, 5, 3, 5, 29, 3, 5, 11, 3, 37, 13, 3, 13, 5, 3, 29, 5, 3, 5, 31, 3, 5, 11, 3, 19, 13, 3, 11, 5, 3, 19, 5, 3, 5, 43, 3, 5, 19, 3, 11, 11, 3, 13, 5, 3, 23, 5, 3, 5, 11, 3, 5, 31, 3, 19, 11, 3, 13, 5, 3, 11, 5, 3, 5, 13, 3, 5, 23, 3, 23, 13, 3, 11, 5, 3, 13, 5, 3, 5, 23, 3, 5, 11, 3, 11, 13, 3, 19, 5, 3, 13, 5, 3, 5, 11, 3, 5, 19, 3, 11, 19, 3, 23, 5, 3, 11, 5, 3, 5, 13, 3, 5, 19, 3, 13, 11, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5], by decide +kernel⟩
    · exact ⟨#[5, 3, 17, 5, 3, 5, 17, 3, 5, 11, 3, 11, 17, 3, 17, 5, 3, 17, 5, 3, 5, 19, 3, 5, 17, 3, 17, 17, 3, 11, 5, 3, 41, 5, 3, 5, 17, 3, 5, 41, 3, 11, 11, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 17, 3, 23, 17, 3, 19, 5, 3, 11, 5, 3, 5, 11, 3, 5, 23, 3, 17, 19, 3, 11, 5, 3, 11, 5, 3, 5, 17, 3, 5, 11, 3, 11, 17, 3, 29, 5, 3, 17, 5, 3, 5, 11, 3, 5, 11, 3, 37, 17, 3, 17, 5, 3, 11, 5, 3, 5, 17, 3, 5, 17, 3, 17, 11, 3, 11, 5, 3, 17, 5, 3, 5, 17, 3, 5, 11, 3, 17, 11, 3, 41, 5, 3, 41, 5, 3, 5, 11, 3, 5, 61, 3, 17, 17, 3, 17, 5, 3, 11, 5, 3, 5, 17, 3, 5, 17, 3, 11, 11, 3, 17, 5, 3, 17, 5, 3, 5, 19, 3, 5, 11, 3, 11, 17, 3, 17, 5, 3, 17, 5, 3, 5, 19, 3, 5, 17, 3, 23, 19, 3, 11, 5, 3, 17, 5, 3, 5, 17, 3, 5, 17, 3, 11, 11, 3, 11, 5, 3, 19, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[3, 13, 5, 3, 5, 11, 3, 5, 11, 3, 13, 17, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 13, 3, 17, 13, 3, 11, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 11, 11, 3, 23, 5, 3, 13, 5, 3, 5, 11, 3, 5, 11, 3, 19, 17, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 19, 3, 17, 11, 3, 11, 5, 3, 17, 5, 3, 5, 41, 3, 5, 11, 3, 11, 11, 3, 13, 5, 3, 13, 5, 3, 5, 11, 3, 5, 13, 3, 13, 13, 3, 31, 5, 3, 11, 5, 3, 5, 17, 3, 5, 13, 3, 11, 11, 3, 11, 5, 3, 17, 5, 3, 5, 19, 3, 5, 11, 3, 11, 13, 3, 19, 5, 3, 19, 5, 3, 5, 11, 3, 5, 13, 3, 19, 17, 3, 11, 5, 3, 11, 5, 3, 5, 17, 3, 5, 17, 3, 11, 11, 3, 11, 5, 3, 13, 5, 3, 5, 11, 3, 5, 11, 3, 17, 13, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 19, 3, 19, 13, 3, 11, 5, 3, 11, 5, 3, 5, 23, 3, 5, 11, 3, 11, 11, 3, 13, 5, 3, 17, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[19, 5, 3, 5, 13, 3, 5, 29, 3, 29, 19, 3, 13, 5, 3, 41, 5, 3, 5, 19, 3, 5, 29, 3, 13, 13, 3, 19, 5, 3, 13, 5, 3, 5, 47, 3, 5, 13, 3, 19, 29, 3, 31, 5, 3, 31, 5, 3, 5, 23, 3, 5, 29, 3, 47, 19, 3, 19, 5, 3, 43, 5, 3, 5, 13, 3, 5, 19, 3, 13, 19, 3, 23, 5, 3, 19, 5, 3, 5, 23, 3, 5, 13, 3, 19, 47, 3, 23, 5, 3, 13, 5, 3, 5, 19, 3, 5, 31, 3, 29, 31, 3, 13, 5, 3, 19, 5, 3, 5, 29, 3, 5, 19, 3, 19, 13, 3, 61, 5, 3, 19, 5, 3, 5, 19, 3, 5, 19, 3, 13, 47, 3, 19, 5, 3, 29, 5, 3, 5, 19, 3, 5, 13, 3, 41, 53, 3, 13, 5, 3, 19, 5, 3, 5, 13, 3, 5, 29, 3, 23, 13, 3, 19, 5, 3, 19, 5, 3, 5, 19, 3, 5, 19, 3, 23, 41, 3, 19, 5, 3, 13, 5, 3, 5, 19, 3, 5, 23, 3, 19, 19, 3, 29, 5, 3, 29, 5, 3, 5, 13, 3, 5, 23, 3, 43, 23, 3, 13, 5, 3, 19, 5, 3, 5, 29, 3, 5], by decide +kernel⟩
    · exact ⟨#[5, 3, 5, 11, 3, 5, 17, 3, 17, 17, 3, 31, 5, 3, 11, 5, 3, 5, 29, 3, 5, 19, 3, 11, 11, 3, 11, 5, 3, 19, 5, 3, 5, 19, 3, 5, 11, 3, 11, 13, 3, 17, 5, 3, 23, 5, 3, 5, 11, 3, 5, 23, 3, 13, 29, 3, 11, 5, 3, 11, 5, 3, 5, 29, 3, 5, 13, 3, 11, 11, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 11, 3, 19, 41, 3, 19, 5, 3, 11, 5, 3, 5, 11, 3, 5, 29, 3, 17, 29, 3, 11, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 11, 11, 3, 19, 5, 3, 37, 5, 3, 5, 11, 3, 5, 11, 3, 17, 19, 3, 13, 5, 3, 11, 5, 3, 5, 17, 3, 5, 23, 3, 13, 11, 3, 11, 5, 3, 17, 5, 3, 5, 13, 3, 5, 11, 3, 11, 11, 3, 17, 5, 3, 19, 5, 3, 5, 11, 3, 5, 19, 3, 13, 29, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 13, 3, 11, 11, 3, 11, 5, 3, 17, 5, 3, 5, 29, 3, 5, 11, 3, 11, 19, 3, 17, 5, 3, 13, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[3, 5, 17, 3, 5, 29, 3, 29, 19, 3, 19, 5, 3, 13, 5, 3, 5, 13, 3, 5, 47, 3, 19, 19, 3, 19, 5, 3, 31, 5, 3, 5, 19, 3, 5, 17, 3, 13, 17, 3, 13, 5, 3, 13, 5, 3, 5, 17, 3, 5, 13, 3, 13, 13, 3, 17, 5, 3, 23, 5, 3, 5, 29, 3, 5, 13, 3, 19, 41, 3, 17, 5, 3, 19, 5, 3, 5, 29, 3, 5, 17, 3, 13, 29, 3, 29, 5, 3, 19, 5, 3, 5, 13, 3, 5, 13, 3, 17, 17, 3, 29, 5, 3, 17, 5, 3, 5, 19, 3, 5, 23, 3, 19, 23, 3, 13, 5, 3, 13, 5, 3, 5, 19, 3, 5, 23, 3, 19, 13, 3, 13, 5, 3, 19, 5, 3, 5, 17, 3, 5, 17, 3, 43, 13, 3, 19, 5, 3, 17, 5, 3, 5, 19, 3, 5, 17, 3, 13, 19, 3, 13, 5, 3, 23, 5, 3, 5, 13, 3, 5, 13, 3, 17, 13, 3, 19, 5, 3, 29, 5, 3, 5, 13, 3, 5, 23, 3, 19, 17, 3, 19, 5, 3, 13, 5, 3, 5, 23, 3, 5, 17, 3, 19, 19, 3, 17, 5, 3, 13, 5, 3, 5, 13, 3, 5], by decide +kernel⟩
    · exact ⟨#[5, 11, 3, 5, 11, 3, 13, 17, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 23, 11, 3, 13, 5, 3, 31, 5, 3, 5, 13, 3, 5, 11, 3, 11, 11, 3, 19, 5, 3, 13, 5, 3, 5, 23, 3, 5, 13, 3, 17, 11, 3, 13, 5, 3, 13, 5, 3, 5, 31, 3, 5, 19, 3, 11, 11, 3, 11, 5, 3, 43, 5, 3, 5, 13, 3, 5, 31, 3, 11, 31, 3, 13, 5, 3, 19, 5, 3, 5, 11, 3, 5, 13, 3, 11, 13, 3, 11, 5, 3, 11, 5, 3, 5, 13, 3, 5, 13, 3, 11, 23, 3, 11, 5, 3, 23, 5, 3, 5, 11, 3, 5, 11, 3, 17, 13, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 23, 3, 13, 19, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 31, 11, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 13, 13, 3, 13, 5, 3, 11, 5, 3, 5, 19, 3, 5, 11, 3, 23, 11, 3, 23, 5, 3, 13, 5, 3, 5, 17, 3, 5, 11, 3, 11, 11, 3, 17, 5, 3, 23, 5, 3, 5, 13, 3, 5], by decide +kernel⟩
    · exact ⟨#[13, 3, 5, 17, 3, 23, 17, 3, 17, 5, 3, 29, 5, 3, 5, 13, 3, 5, 11, 3, 11, 23, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5, 53, 3, 29, 13, 3, 13, 5, 3, 13, 5, 3, 5, 11, 3, 5, 17, 3, 29, 11, 3, 11, 5, 3, 11, 5, 3, 5, 23, 3, 5, 37, 3, 13, 17, 3, 37, 5, 3, 17, 5, 3, 5, 11, 3, 5, 11, 3, 13, 17, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 13, 3, 11, 19, 3, 17, 5, 3, 13, 5, 3, 5, 17, 3, 5, 11, 3, 17, 11, 3, 19, 5, 3, 13, 5, 3, 5, 23, 3, 5, 29, 3, 17, 17, 3, 11, 5, 3, 59, 5, 3, 5, 23, 3, 5, 29, 3, 13, 11, 3, 13, 5, 3, 41, 5, 3, 5, 11, 3, 5, 13, 3, 11, 13, 3, 13, 5, 3, 11, 5, 3, 5, 37, 3, 5, 13, 3, 19, 13, 3, 13, 5, 3, 17, 5, 3, 5, 29, 3, 5, 11, 3, 11, 13, 3, 11, 5, 3, 19, 5, 3, 5, 13, 3, 5, 19, 3, 17, 17, 3, 37, 5, 3, 29, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[3, 5, 17, 3, 11, 29, 3, 13, 5, 3, 17, 5, 3, 5, 17, 3, 5, 11, 3, 11, 13, 3, 11, 5, 3, 31, 5, 3, 5, 13, 3, 5, 23, 3, 19, 17, 3, 11, 5, 3, 29, 5, 3, 5, 11, 3, 5, 17, 3, 29, 11, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 23, 3, 17, 13, 3, 17, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 31, 37, 3, 13, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 11, 13, 3, 29, 5, 3, 29, 5, 3, 5, 13, 3, 5, 11, 3, 59, 11, 3, 17, 5, 3, 13, 5, 3, 5, 29, 3, 5, 23, 3, 13, 11, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5, 13, 3, 23, 11, 3, 19, 5, 3, 17, 5, 3, 5, 11, 3, 5, 17, 3, 11, 17, 3, 23, 5, 3, 11, 5, 3, 5, 29, 3, 5, 13, 3, 11, 23, 3, 13, 5, 3, 31, 5, 3, 5, 17, 3, 5, 11, 3, 11, 13, 3, 11, 5, 3, 23, 5, 3, 5, 29, 3, 5, 17, 3, 13, 17, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5], by decide +kernel⟩
    · exact ⟨#[5, 37, 3, 11, 17, 3, 17, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 19, 11, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 13, 17, 3, 11, 5, 3, 13, 5, 3, 5, 19, 3, 5, 11, 3, 13, 11, 3, 17, 5, 3, 13, 5, 3, 5, 11, 3, 5, 13, 3, 11, 11, 3, 31, 5, 3, 11, 5, 3, 5, 19, 3, 5, 13, 3, 13, 11, 3, 19, 5, 3, 17, 5, 3, 5, 17, 3, 5, 11, 3, 11, 19, 3, 11, 5, 3, 31, 5, 3, 5, 41, 3, 5, 13, 3, 11, 19, 3, 13, 5, 3, 19, 5, 3, 5, 11, 3, 5, 41, 3, 11, 11, 3, 11, 5, 3, 11, 5, 3, 5, 19, 3, 5, 17, 3, 19, 13, 3, 11, 5, 3, 17, 5, 3, 5, 11, 3, 5, 11, 3, 17, 13, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 19, 3, 11, 13, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 23, 11, 3, 17, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 23, 23, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5], by decide +kernel⟩
    · exact ⟨#[17, 3, 13, 23, 3, 17, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 11, 37, 3, 13, 5, 3, 11, 5, 3, 5, 13, 3, 5, 11, 3, 17, 13, 3, 13, 5, 3, 17, 5, 3, 5, 17, 3, 5, 11, 3, 13, 11, 3, 11, 5, 3, 13, 5, 3, 5, 29, 3, 5, 13, 3, 17, 11, 3, 17, 5, 3, 17, 5, 3, 5, 11, 3, 5, 41, 3, 19, 11, 3, 13, 5, 3, 11, 5, 3, 5, 13, 3, 5, 17, 3, 11, 13, 3, 13, 5, 3, 13, 5, 3, 5, 13, 3, 5, 11, 3, 11, 13, 3, 17, 5, 3, 13, 5, 3, 5, 17, 3, 5, 19, 3, 11, 17, 3, 11, 5, 3, 13, 5, 3, 5, 13, 3, 5, 23, 3, 13, 11, 3, 11, 5, 3, 19, 5, 3, 5, 11, 3, 5, 13, 3, 13, 17, 3, 11, 5, 3, 11, 5, 3, 5, 11, 3, 5, 13, 3, 13, 17, 3, 13, 5, 3, 11, 5, 3, 5, 11, 3, 5, 11, 3, 11, 13, 3, 17, 5, 3, 11, 5, 3, 5, 17, 3, 5, 11, 3, 13, 17, 3, 19, 5, 3, 13, 5, 3, 5, 19, 3, 5], by decide +kernel⟩
  obtain ⟨hq, hqhi, hqp, hphi⟩ := quotient_bounds hm ha hc hac hca hf hg
  by_contra hn
  have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
  have ht : m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by
    obtain ⟨k,hk⟩ := ho
    omega
  have hr : ∃ mods : Array ℕ, checkRow m q mods = true := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rows_5 q hq hqhi
    · exact rows_7 q hq hqhi
    · exact rows_9 q hq hqhi
    · exact rows_11 q hq hqhi
    · exact rows_13 q hq hqhi
    · exact rows_15 q hq hqhi
  obtain ⟨mods,hmods⟩ := hr
  have hpMem : p ∈ List.range' (q+1) (m*m+2-q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcheck := List.all_eq_true.mp hmods p hpMem
  simp only [Bool.and_eq_true] at hcheck
  exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
    (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))

private theorem quotient_bounds {m a c p q : ℕ} (hm : 5 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hac : a ≤ c) (hca : c ≤ m*a)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
    4 ≤ q ∧ q < m+3 ∧ q ≤ p ∧ p < m*m+3 := by
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (5 : ℤ) ≤ c := by exact_mod_cast hc
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hca' : (c : ℤ) ≤ m*a := by exact_mod_cast hca
  have hf' : ((a : ℤ) + m*c)^2 = p*((a+1)*(m*c+1)) := by exact_mod_cast hf
  have hg' : ((c : ℤ) + m*a)^2 = q*((c+1)*(m*a+1)) := by exact_mod_cast hg
  have hp0 : 0 < ((a : ℤ)+1)*(m*c+1) := by positivity
  have hq0 : 0 < ((c : ℤ)+1)*(m*a+1) := by positivity
  have ma : (15 : ℤ) ≤ m*a := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-5 by omega) (show 0 ≤ (a : ℤ)-3 by omega)]
  have qlo : (3 : ℤ)*((c+1)*(m*a+1)) < ((c : ℤ)+m*a)^2 := by
    nlinarith [sq_nonneg ((c : ℤ)-m*a),
      mul_nonneg (show 0 ≤ (c : ℤ)-5 by omega) (show 0 ≤ (m : ℤ)*a-3 by omega)]
  have qhi : ((c : ℤ)+m*a)^2 < ((m : ℤ)+3)*((c+1)*(m*a+1)) := by
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (c : ℤ) by omega)
    have ha2 := mul_le_mul_of_nonneg_left hac' (show 0 ≤ (m : ℤ)^2*a by positivity)
    have hsum : ((c : ℤ)+m*a)^2 ≤ ((m : ℤ)+3)*(m*a*c) := by nlinarith only [hc2,ha2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (c+1)*(m*a+1))
      (by positivity))
  have phi : ((a : ℤ)+m*c)^2 < ((m : ℤ)^2+3)*((a+1)*(m*c+1)) := by
    have hacm : (a : ℤ) ≤ m*c := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (c : ℤ) by omega)]
    have ha2 := mul_le_mul_of_nonneg_left hacm (show 0 ≤ (a : ℤ) by omega)
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (m : ℤ)^2*c by positivity)
    have hsum : ((a : ℤ)+m*c)^2 ≤ ((m : ℤ)^2+3)*(m*a*c) := by nlinarith only [ha2,hc2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (a+1)*(m*c+1))
      (by positivity))
  rw [hg'] at qlo qhi
  rw [hf'] at phi
  have hqp : q ≤ p := by
    let x : ℤ := a + m*c
    let y : ℤ := c + m*a
    let z : ℤ := m*a*c+1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hz : 0 < z := by dsimp [z]; positivity
    have hxy : y ≤ x := by
      dsimp [x,y]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (sub_nonneg.mpr hac')]
    have h1 : x^2 = (p : ℤ)*(z+x) := by dsimp [x,z]; linear_combination hf'
    have h2 : y^2 = (q : ℤ)*(z+y) := by dsimp [y,z]; linear_combination hg'
    have h : 0 ≤ x^2*(z+y)-y^2*(z+x) := by
      rw [show x^2*(z+y)-y^2*(z+x) = (x-y)*((x+y)*z+x*y) by ring]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    rw [h1,h2] at h
    have hh : (q : ℤ)*((z+x)*(z+y)) ≤ p*((z+x)*(z+y)) := by
      calc
        _ = q*(z+y)*(z+x) := by ring
        _ ≤ p*(z+x)*(z+y) := sub_nonneg.mp h
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hh (by positivity) : (q : ℤ) ≤ p)
  have hqlo : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right qlo hq0.le
  have hqhi : q < m+3 := by exact_mod_cast lt_of_mul_lt_mul_right qhi hq0.le
  have hphi : p < m*m+3 := by
    have hp' := lt_of_mul_lt_mul_right phi hp0.le
    rw [pow_two] at hp'
    exact_mod_cast hp'
  exact ⟨by omega, hqhi, hqp, hphi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem multiplier_seventeen {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 17*a)
    (hf : (a+17*c)^2 = p*((a+1)*(17*c+1)))
    (hg : (c+17*a)^2 = q*((c+1)*(17*a+1))) : p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  let checkRow (m q : ℕ) (mods : Array ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := mods.getD (p-q-1) 0
      decide (0 < r) && excludes m p q r

  let checkQ4 (mods : Array ℕ) : Bool :=
    (List.range' 5 287).all fun p =>
      if p = 60 ∨ p = 264 then true
      else
        let r := mods.getD (p-5) 0
        decide (0 < r) && excludes 17 p 4 r

  have row17 : ∃ mods : Array ℕ, checkQ4 mods = true := by
    exact ⟨#[13, 19, 7, 7, 19, 13, 17, 17, 13, 7, 7, 17, 23, 13, 17, 19, 7, 7, 13, 19, 17, 13, 13, 7, 7, 67, 13, 19, 17, 19, 7, 7, 29, 19, 13, 13, 23, 7, 7, 13, 17, 17, 19, 17, 7, 7, 19, 13, 13, 29, 31, 7, 7, 19, 17, 0, 19, 13, 7, 7, 13, 13, 17, 29, 17, 7, 7, 19, 17, 23, 13, 17, 7, 7, 13, 17, 19, 17, 13, 7, 7, 17, 17, 13, 19, 17, 7, 7, 17, 29, 19, 13, 17, 7, 7, 19, 13, 19, 17, 13, 7, 7, 17, 19, 13, 17, 43, 7, 7, 13, 19, 17, 13, 13, 7, 7, 17, 13, 19, 17, 23, 7, 7, 31, 19, 13, 13, 23, 7, 7, 13, 29, 17, 17, 19, 7, 7, 19, 13, 13, 31, 19, 7, 7, 37, 17, 31, 17, 13, 7, 7, 13, 13, 17, 19, 41, 7, 7, 29, 17, 17, 13, 17, 7, 7, 13, 17, 17, 29, 13, 7, 7, 19, 17, 13, 19, 17, 7, 7, 17, 23, 17, 13, 17, 7, 7, 19, 13, 29, 19, 13, 7, 7, 17, 17, 13, 17, 23, 7, 7, 13, 17, 31, 13, 13, 7, 7, 17, 13, 19, 17, 17, 7, 7, 31, 17, 13, 13, 17, 7, 7, 13, 23, 19, 17, 31, 7, 7, 17, 13, 13, 41, 17, 7, 7, 17, 19, 29, 17, 13, 7, 7, 13, 13, 17, 17, 19, 7, 7, 17, 43, 17, 13, 23, 7, 7, 13, 19, 17, 0, 13, 7, 7, 29, 17, 13, 17, 19, 7, 7, 19, 47, 17, 13, 19, 7, 7, 59, 13, 17, 19, 13, 7, 7, 19, 17, 13], by decide +kernel⟩

  have no_cubic_root {A B C D a r : ℤ}
      (hr : 0 < r)
      (hc : ∀ z : ℤ, 0 ≤ z → z < r →
        ¬ (((A*z+B)*z+C)*z+D ≡ 0 [ZMOD r])) :
      ((A*a+B)*a+C)*a+D ≠ 0 := by
    intro h
    let z := a % r
    have hz : a ≡ z [ZMOD r] := (Int.mod_modEq _ _).symm
    have h₁ := (hz.mul_left A).add_right B
    have h₂ := (h₁.mul hz).add_right C
    have h₃ := (h₂.mul hz).add_right D
    rw [h] at h₃
    exact hc z (Int.emod_nonneg _ hr.ne') (Int.emod_lt_of_pos _ hr) h₃.symm

  have exceptional60 {a : ℤ} (ha : 3 ≤ a) : eliminant 17 60 4 a ≠ 0 := by
    have hn : ((69639025*a-13838255)*a-1379281)*a-26929 ≠ 0 := by
      apply no_cubic_root (r := 13) (by decide)
      intro z h₀ h₁
      interval_cases z <;> decide
    rw [show eliminant 17 60 4 a =
        64*(a-1)*(((69639025*a-13838255)*a-1379281)*a-26929) by
      dsimp [eliminant, l, v, b, d]
      ring]
    exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) hn

  have exceptional264 {a : ℤ} (ha : 3 ≤ a) : eliminant 17 264 4 a ≠ 0 := by
    have hn : ((3806401*a-267352319)*a+60809855)*a+3468863 ≠ 0 := by
      apply no_cubic_root (r := 19) (by decide)
      intro z h₀ h₁
      interval_cases z <;> decide
    rw [show eliminant 17 264 4 a =
        16*(a-1)*(((3806401*a-267352319)*a+60809855)*a+3468863) by
      dsimp [eliminant, l, v, b, d]
      ring]
    exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) hn

  have equal_q4_m17 {a c p : ℕ}
      (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 17*a)
      (hf : (a+17*c)^2 = p*((a+1)*(17*c+1)))
      (hg : (c+17*a)^2 = 4*((c+1)*(17*a+1))) : p = 4 := by
    obtain ⟨_, _, hle, hhi⟩ := quotient_bounds (by decide : 5 ≤ 17) ha hc hac hca hf hg
    by_contra hne
    have hroot : eliminant 17 p 4 a = 0 :=
      eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg)
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    by_cases h60 : p = 60
    · subst p
      exact exceptional60 ha' hroot
    by_cases h264 : p = 264
    · subst p
      exact exceptional264 ha' hroot
    obtain ⟨mods, hmods⟩ := row17
    have hpMem : p ∈ List.range' 5 287 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hcheck := List.all_eq_true.mp hmods p hpMem
    simp only [h60, h264, or_self, if_false, Bool.and_eq_true] at hcheck
    exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ) hroot

  have rows_17 (q : ℕ) (hq : 5 ≤ q) (hhi : q < 20) :
      ∃ mods : Array ℕ, checkRow 17 q mods = true := by
    interval_cases q
    · exact ⟨#[19, 5, 5, 11, 11, 11, 5, 5, 11, 13, 11, 5, 5, 11, 11, 11, 5, 5, 31, 11, 47, 5, 5, 13, 11, 11, 5, 5, 19, 17, 11, 5, 5, 17, 13, 11, 5, 5, 11, 17, 17, 5, 5, 11, 17, 13, 5, 5, 11, 11, 13, 5, 5, 17, 11, 19, 5, 5, 11, 11, 11, 5, 5, 11, 17, 11, 5, 5, 11, 11, 11, 5, 5, 13, 11, 13, 5, 5, 17, 11, 11, 5, 5, 37, 13, 11, 5, 5, 13, 13, 11, 5, 5, 11, 23, 17, 5, 5, 11, 13, 13, 5, 5, 11, 11, 31, 5, 5, 17, 11, 13, 5, 5, 11, 11, 11, 5, 5, 11, 37, 11, 5, 5, 11, 11, 11, 5, 5, 13, 11, 43, 5, 5, 19, 11, 11, 5, 5, 13, 13, 11, 5, 5, 43, 17, 11, 5, 5, 11, 13, 19, 5, 5, 11, 13, 17, 5, 5, 11, 11, 31, 5, 5, 17, 11, 13, 5, 5, 11, 11, 11, 5, 5, 11, 19, 11, 5, 5, 11, 11, 11, 5, 5, 17, 11, 23, 5, 5, 13, 11, 11, 5, 5, 13, 19, 11, 5, 5, 31, 17, 11, 5, 5, 11, 13, 13, 5, 5, 11, 17, 17, 5, 5, 11, 11, 23, 5, 5, 13, 11, 17, 5, 5, 11, 11, 11, 5, 5, 11, 13, 11, 5, 5, 11, 11, 11, 5, 5, 23, 11, 13, 5, 5, 13, 11, 11, 5, 5, 17, 31, 11, 5, 5, 13, 17, 11, 5, 5, 11, 31, 17, 5, 5, 11, 19, 17, 5, 5, 11, 11, 13, 5, 5, 31, 11, 19, 5, 5, 11, 11, 11, 5, 5, 11, 13, 11], by decide +kernel⟩
    · exact ⟨#[7, 7, 19, 11, 17, 17, 7, 7, 7, 17, 11, 17, 11, 7, 7, 7, 19, 19, 11, 37, 7, 7, 7, 11, 17, 11, 17, 7, 7, 7, 19, 19, 11, 37, 7, 7, 7, 29, 17, 17, 11, 7, 7, 7, 23, 11, 17, 11, 7, 7, 7, 11, 17, 41, 11, 7, 7, 7, 11, 19, 17, 23, 7, 7, 7, 11, 17, 11, 19, 7, 7, 7, 17, 11, 19, 17, 7, 7, 7, 17, 11, 23, 23, 7, 7, 7, 17, 11, 19, 11, 7, 7, 7, 19, 17, 11, 17, 7, 7, 7, 11, 23, 11, 17, 7, 7, 7, 17, 19, 11, 61, 7, 7, 7, 17, 23, 19, 11, 7, 7, 7, 19, 11, 17, 11, 7, 7, 7, 11, 29, 17, 11, 7, 7, 7, 11, 19, 17, 23, 7, 7, 7, 11, 17, 11, 17, 7, 7, 7, 19, 11, 17, 37, 7, 7, 7, 43, 11, 17, 19, 7, 7, 7, 19, 11, 17, 11, 7, 7, 7, 23, 17, 11, 19, 7, 7, 7, 11, 19, 11, 29, 7, 7, 7, 19, 17, 11, 19, 7, 7, 7, 17, 17, 19, 11, 7, 7, 7, 17, 11, 43, 11, 7, 7, 7, 11, 19, 19, 11, 7, 7, 7, 11, 17, 41, 17, 7, 7, 7, 11, 19, 11, 17, 7, 7, 7, 17, 11, 17, 37, 7, 7, 7, 17, 11, 19, 17, 7, 7, 7, 19, 11, 17, 11, 7, 7, 7, 17, 29, 11, 17, 7, 7, 7, 11, 19, 11, 83, 7, 7, 7, 23, 17, 11, 17, 7, 7, 7, 19, 19, 17, 11, 7, 7, 7, 43, 11, 17, 11, 7, 7, 7, 11, 17, 17], by decide +kernel⟩
    · exact ⟨#[5, 23, 5, 7, 17, 5, 17, 5, 17, 19, 5, 17, 5, 29, 7, 5, 23, 5, 31, 7, 5, 7, 5, 17, 7, 5, 7, 5, 7, 29, 5, 7, 5, 7, 17, 5, 29, 5, 7, 23, 5, 29, 5, 23, 17, 5, 31, 5, 17, 7, 5, 17, 5, 19, 7, 5, 7, 5, 23, 7, 5, 7, 5, 7, 31, 5, 7, 5, 7, 19, 5, 17, 5, 7, 17, 5, 17, 5, 17, 17, 5, 23, 5, 29, 7, 5, 43, 5, 17, 7, 5, 7, 5, 17, 7, 5, 7, 5, 7, 17, 5, 7, 5, 7, 19, 5, 17, 5, 7, 19, 5, 29, 5, 17, 29, 5, 17, 5, 53, 7, 5, 31, 5, 17, 7, 5, 7, 5, 19, 7, 5, 7, 5, 7, 31, 5, 7, 5, 7, 17, 5, 29, 5, 7, 17, 5, 17, 5, 19, 41, 5, 47, 5, 17, 7, 5, 17, 5, 23, 7, 5, 7, 5, 17, 7, 5, 7, 5, 7, 23, 5, 7, 5, 7, 17, 5, 17, 5, 7, 41, 5, 17, 5, 19, 17, 5, 19, 5, 31, 7, 5, 17, 5, 17, 7, 5, 7, 5, 17, 7, 5, 7, 5, 7, 17, 5, 7, 5, 7, 23, 5, 19, 5, 7, 17, 5, 23, 5, 17, 23, 5, 17, 5, 19, 7, 5, 31, 5, 23, 7, 5, 7, 5, 43, 7, 5, 7, 5, 7, 19, 5, 7, 5, 7, 17, 5, 17, 5, 7, 17, 5, 23, 5, 41, 23, 5, 19, 5, 17, 7, 5, 17, 5, 17, 7, 5, 7, 5, 19, 7, 5, 7, 5, 7, 23, 5, 7, 5, 7, 31, 5, 19, 5, 7], by decide +kernel⟩
    · exact ⟨#[11, 5, 7, 5, 7, 7, 5, 11, 5, 7, 17, 5, 7, 5, 23, 7, 5, 13, 5, 7, 7, 5, 7, 5, 11, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 11, 5, 7, 5, 7, 7, 5, 13, 5, 7, 13, 5, 7, 5, 29, 7, 5, 11, 5, 7, 7, 5, 7, 5, 23, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 13, 5, 7, 5, 7, 7, 5, 11, 5, 7, 13, 5, 7, 5, 11, 7, 5, 17, 5, 7, 7, 5, 7, 5, 13, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 17, 5, 7, 5, 7, 7, 5, 11, 5, 7, 17, 5, 7, 5, 13, 7, 5, 13, 5, 7, 7, 5, 7, 5, 11, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 11, 5, 7, 5, 7, 7, 5, 13, 5, 7, 11, 5, 7, 5, 11, 7, 5, 23, 5, 7, 7, 5, 7, 5, 37, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 13, 5, 7, 5, 7, 7, 5, 31, 5, 7, 13, 5, 7, 5, 11, 7, 5, 17, 5, 7, 7, 5, 7, 5, 13, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 13, 5, 7, 5, 7, 7, 5, 11, 5, 7, 11, 5, 7, 5, 13, 7, 5, 11, 5, 7, 7, 5, 7, 5, 17, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 17, 5, 7, 5, 7, 7, 5, 13, 5, 7, 11, 5, 7, 5, 29, 7, 5, 13, 5, 7, 7, 5, 7, 5, 37, 7, 5, 7, 5, 7, 7, 5, 7, 5, 7, 23, 5, 7], by decide +kernel⟩
    · exact ⟨#[13, 11, 11, 19, 17, 23, 11, 19, 17, 11, 19, 29, 11, 11, 13, 13, 43, 11, 17, 13, 11, 17, 19, 11, 11, 17, 13, 13, 11, 17, 43, 11, 13, 19, 11, 11, 17, 23, 17, 11, 13, 13, 11, 17, 37, 11, 11, 19, 19, 17, 11, 19, 13, 11, 13, 17, 11, 11, 13, 17, 17, 11, 61, 17, 11, 13, 13, 11, 11, 17, 17, 13, 11, 23, 17, 11, 17, 17, 11, 11, 13, 29, 23, 11, 13, 19, 11, 17, 23, 11, 11, 13, 13, 13, 11, 31, 23, 11, 19, 31, 11, 11, 19, 17, 13, 11, 13, 31, 11, 19, 13, 11, 11, 37, 17, 23, 11, 13, 13, 11, 17, 17, 11, 11, 19, 17, 29, 11, 17, 19, 11, 13, 13, 11, 11, 19, 13, 17, 11, 29, 17, 11, 17, 13, 11, 11, 19, 19, 17, 11, 37, 17, 11, 47, 17, 11, 11, 13, 13, 17, 11, 17, 13, 11, 31, 17, 11, 11, 17, 13, 13, 11, 17, 19, 11, 13, 17, 11, 11, 17, 19, 19, 11, 13, 13, 11, 19, 29, 11, 11, 31, 17, 19, 11, 37, 13, 11, 13, 19, 11, 11, 13, 17, 19, 11, 17, 17, 11, 13, 13, 11, 11, 17, 17, 13, 11, 17, 19, 11, 17, 23, 11, 11, 13, 19, 17, 11, 13, 43, 11, 17, 19, 11, 11, 13, 13, 13, 11, 19, 17, 11, 19, 17, 11, 11, 29, 17, 13, 11, 13, 17, 11, 31, 13, 11, 11, 17, 17, 23, 11, 13, 13, 11, 17, 17, 11, 11, 17, 19, 19, 11, 29, 23, 11, 13, 13, 11, 11, 17, 13, 17, 11], by decide +kernel⟩
    · exact ⟨#[17, 5, 5, 13, 7, 11, 5, 5, 17, 31, 19, 5, 5, 11, 13, 13, 5, 5, 7, 13, 17, 5, 5, 11, 11, 7, 5, 5, 11, 13, 31, 5, 5, 19, 11, 11, 5, 5, 11, 7, 13, 5, 5, 23, 23, 11, 5, 5, 17, 11, 11, 5, 5, 7, 13, 13, 5, 5, 13, 17, 7, 5, 5, 13, 23, 17, 5, 5, 11, 17, 19, 5, 5, 17, 7, 17, 5, 5, 11, 11, 13, 5, 5, 11, 13, 17, 5, 5, 7, 11, 11, 5, 5, 11, 11, 7, 5, 5, 19, 17, 11, 5, 5, 17, 11, 11, 5, 5, 19, 7, 13, 5, 5, 17, 29, 11, 5, 5, 13, 13, 13, 5, 5, 7, 17, 37, 5, 5, 13, 19, 7, 5, 5, 11, 11, 23, 5, 5, 11, 17, 37, 5, 5, 17, 7, 11, 5, 5, 11, 11, 17, 5, 5, 17, 13, 11, 5, 5, 7, 11, 11, 5, 5, 29, 17, 7, 5, 5, 31, 37, 11, 5, 5, 17, 19, 13, 5, 5, 11, 7, 13, 5, 5, 13, 13, 13, 5, 5, 11, 11, 17, 5, 5, 7, 17, 17, 5, 5, 13, 11, 7, 5, 5, 11, 11, 17, 5, 5, 37, 13, 11, 5, 5, 31, 7, 11, 5, 5, 17, 13, 29, 5, 5, 13, 13, 11, 5, 5, 7, 17, 29, 5, 5, 11, 37, 7, 5, 5, 17, 17, 13, 5, 5, 11, 11, 13, 5, 5, 11, 7, 13, 5, 5, 13, 11, 11, 5, 5, 11, 11, 17, 5, 5, 7, 23, 11, 5, 5, 31, 11, 7, 5, 5, 17, 13, 13, 5, 5, 29, 13, 11], by decide +kernel⟩
    · exact ⟨#[11, 11, 7, 7, 11, 31, 17, 11, 11, 7, 7, 11, 11, 17, 13, 11, 7, 7, 11, 11, 31, 17, 11, 7, 7, 13, 11, 13, 29, 11, 7, 7, 29, 11, 11, 13, 13, 7, 7, 31, 11, 11, 41, 13, 7, 7, 23, 17, 11, 13, 17, 7, 7, 13, 23, 11, 11, 17, 7, 7, 29, 13, 11, 11, 13, 7, 7, 11, 17, 13, 11, 37, 7, 7, 11, 13, 31, 11, 11, 7, 7, 11, 13, 37, 11, 11, 7, 7, 11, 11, 13, 17, 11, 7, 7, 11, 11, 43, 17, 11, 7, 7, 17, 11, 17, 13, 11, 7, 7, 17, 11, 11, 17, 13, 7, 7, 13, 11, 11, 17, 29, 7, 7, 17, 37, 11, 13, 13, 7, 7, 29, 13, 11, 11, 13, 7, 7, 29, 17, 11, 11, 23, 7, 7, 11, 29, 17, 11, 23, 7, 7, 11, 13, 13, 11, 11, 7, 7, 11, 17, 13, 11, 11, 7, 7, 11, 11, 53, 13, 11, 7, 7, 11, 11, 17, 31, 11, 7, 7, 13, 11, 13, 31, 11, 7, 7, 13, 11, 11, 17, 43, 7, 7, 17, 11, 11, 13, 17, 7, 7, 17, 59, 11, 17, 13, 7, 7, 13, 17, 11, 11, 17, 7, 7, 17, 23, 11, 11, 13, 7, 7, 11, 13, 17, 11, 13, 7, 7, 11, 53, 13, 11, 11, 7, 7, 11, 29, 17, 11, 11, 7, 7, 11, 11, 13, 17, 11, 7, 7, 11, 11, 13, 37, 11, 7, 7, 13, 11, 37, 13, 11, 7, 7, 23, 11, 11, 31, 29, 7, 7, 13, 11, 11, 37, 13, 7, 7, 13, 17, 11], by decide +kernel⟩
    · exact ⟨#[5, 11, 5, 17, 19, 5, 17, 5, 11, 11, 5, 43, 5, 19, 47, 5, 17, 5, 11, 11, 5, 13, 5, 11, 37, 5, 17, 5, 43, 11, 5, 11, 5, 17, 11, 5, 13, 5, 53, 17, 5, 11, 5, 17, 13, 5, 17, 5, 13, 13, 5, 11, 5, 11, 17, 5, 11, 5, 29, 23, 5, 13, 5, 11, 11, 5, 17, 5, 23, 17, 5, 17, 5, 11, 11, 5, 23, 5, 11, 23, 5, 31, 5, 13, 11, 5, 11, 5, 13, 11, 5, 17, 5, 29, 17, 5, 11, 5, 23, 13, 5, 13, 5, 17, 37, 5, 11, 5, 11, 13, 5, 11, 5, 13, 13, 5, 29, 5, 11, 11, 5, 19, 5, 31, 17, 5, 13, 5, 11, 11, 5, 17, 5, 11, 17, 5, 23, 5, 13, 11, 5, 11, 5, 29, 11, 5, 19, 5, 13, 43, 5, 11, 5, 13, 17, 5, 17, 5, 17, 17, 5, 11, 5, 11, 13, 5, 11, 5, 17, 17, 5, 17, 5, 11, 11, 5, 17, 5, 13, 13, 5, 31, 5, 11, 11, 5, 17, 5, 11, 31, 5, 13, 5, 17, 11, 5, 11, 5, 19, 11, 5, 29, 5, 13, 13, 5, 11, 5, 43, 17, 5, 47, 5, 13, 23, 5, 11, 5, 11, 17, 5, 11, 5, 31, 17, 5, 13, 5, 11, 11, 5, 13, 5, 17, 29, 5, 17, 5, 11, 11, 5, 17, 5, 11, 13, 5, 37, 5, 29, 11, 5, 11, 5, 17, 11, 5, 13, 5, 17, 23, 5, 11, 5, 23, 17, 5, 23, 5, 13, 13, 5, 11, 5, 11, 19, 5, 11, 5, 13], by decide +kernel⟩
    · exact ⟨#[7, 5, 17, 5, 17, 17, 5, 7, 5, 13, 13, 5, 29, 5, 7, 7, 5, 17, 5, 11, 7, 5, 7, 5, 23, 17, 5, 7, 5, 7, 11, 5, 17, 5, 7, 7, 5, 19, 5, 13, 11, 5, 7, 5, 19, 17, 5, 19, 5, 7, 7, 5, 11, 5, 23, 7, 5, 7, 5, 13, 37, 5, 7, 5, 7, 13, 5, 23, 5, 7, 7, 5, 13, 5, 11, 13, 5, 7, 5, 13, 19, 5, 17, 5, 7, 7, 5, 13, 5, 17, 7, 5, 7, 5, 13, 11, 5, 7, 5, 7, 13, 5, 17, 5, 7, 7, 5, 11, 5, 19, 17, 5, 7, 5, 13, 19, 5, 11, 5, 7, 7, 5, 29, 5, 13, 7, 5, 7, 5, 11, 13, 5, 7, 5, 7, 19, 5, 13, 5, 7, 7, 5, 19, 5, 13, 31, 5, 7, 5, 29, 11, 5, 13, 5, 7, 7, 5, 13, 5, 13, 7, 5, 7, 5, 17, 13, 5, 7, 5, 7, 13, 5, 11, 5, 7, 7, 5, 19, 5, 13, 19, 5, 7, 5, 11, 13, 5, 17, 5, 7, 7, 5, 13, 5, 11, 7, 5, 7, 5, 19, 31, 5, 7, 5, 7, 11, 5, 23, 5, 7, 7, 5, 17, 5, 53, 13, 5, 7, 5, 17, 29, 5, 13, 5, 7, 7, 5, 11, 5, 17, 7, 5, 7, 5, 13, 13, 5, 7, 5, 7, 17, 5, 17, 5, 7, 7, 5, 13, 5, 11, 11, 5, 7, 5, 13, 17, 5, 13, 5, 7, 7, 5, 23, 5, 37, 7, 5, 7, 5, 13, 13, 5, 7, 5, 7, 19, 5, 17], by decide +kernel⟩
    · exact ⟨#[7, 11, 11, 7, 17, 7, 13, 7, 11, 31, 7, 13, 7, 11, 7, 13, 13, 7, 17, 7, 17, 7, 19, 11, 7, 13, 7, 17, 7, 13, 11, 7, 11, 7, 11, 7, 19, 13, 7, 19, 7, 11, 7, 11, 17, 7, 11, 7, 17, 7, 13, 13, 7, 23, 7, 13, 7, 11, 13, 7, 13, 7, 29, 7, 13, 11, 7, 11, 7, 17, 7, 13, 17, 7, 11, 7, 11, 7, 11, 11, 7, 13, 7, 19, 7, 11, 13, 7, 17, 7, 11, 7, 17, 13, 7, 17, 7, 13, 7, 13, 11, 7, 13, 7, 41, 7, 13, 11, 7, 11, 7, 11, 7, 19, 23, 7, 13, 7, 11, 7, 11, 19, 7, 11, 7, 13, 7, 29, 13, 7, 29, 7, 13, 7, 11, 17, 7, 17, 7, 17, 7, 13, 11, 7, 11, 7, 13, 7, 31, 13, 7, 11, 7, 11, 7, 11, 11, 7, 13, 7, 17, 7, 11, 17, 7, 23, 7, 11, 7, 17, 19, 7, 13, 7, 17, 7, 37, 11, 7, 23, 7, 13, 7, 17, 11, 7, 11, 7, 11, 7, 13, 17, 7, 13, 7, 11, 7, 11, 13, 7, 11, 7, 23, 7, 19, 17, 7, 13, 7, 23, 7, 11, 19, 7, 13, 7, 13, 7, 17, 11, 7, 11, 7, 13, 7, 17, 19, 7, 11, 7, 11, 7, 11, 11, 7, 17, 7, 13, 7, 11, 13, 7, 13, 7, 11, 7, 13, 23, 7, 13, 7, 17, 7, 13, 11, 7, 17, 7, 13, 7, 23, 11, 7, 11, 7, 11, 7, 19, 13, 7, 19, 7, 11, 7, 11, 13, 7], by decide +kernel⟩
    · exact ⟨#[13, 5, 5, 17, 7, 7, 5, 5, 7, 7, 13, 5, 5, 7, 31, 7, 5, 5, 7, 7, 7, 5, 5, 7, 29, 7, 5, 5, 13, 7, 7, 5, 5, 7, 7, 19, 5, 5, 13, 7, 7, 5, 5, 7, 7, 19, 5, 5, 7, 13, 7, 5, 5, 7, 7, 7, 5, 5, 7, 19, 7, 5, 5, 17, 7, 7, 5, 5, 7, 7, 13, 5, 5, 19, 7, 7, 5, 5, 7, 7, 13, 5, 5, 7, 19, 7, 5, 5, 7, 7, 7, 5, 5, 7, 17, 7, 5, 5, 17, 7, 7, 5, 5, 7, 7, 17, 5, 5, 17, 7, 7, 5, 5, 7, 7, 17, 5, 5, 7, 13, 7, 5, 5, 7, 7, 7, 5, 5, 7, 13, 7, 5, 5, 19, 7, 7, 5, 5, 7, 7, 13, 5, 5, 13, 7, 7, 5, 5, 7, 7, 23, 5, 5, 7, 19, 7, 5, 5, 7, 7, 7, 5, 5, 7, 23, 7, 5, 5, 13, 7, 7, 5, 5, 7, 7, 43, 5, 5, 19, 7, 7, 5, 5, 7, 7, 17, 5, 5, 7, 17, 7, 5, 5, 7, 7, 7, 5, 5, 7, 17, 7, 5, 5, 23, 7, 7, 5, 5, 7, 7, 13, 5, 5, 13, 7, 7, 5, 5, 7, 7, 13, 5, 5, 7, 17, 7, 5, 5, 7, 7, 7, 5, 5, 7, 13, 7, 5, 5, 17, 7, 7, 5, 5, 7, 7, 29, 5, 5, 23, 7, 7, 5, 5, 7, 7, 17, 5, 5, 7, 13, 7, 5, 5, 7, 7, 7, 5, 5, 7, 23, 7, 5, 5, 13, 7, 7], by decide +kernel⟩
    · exact ⟨#[19, 13, 11, 11, 11, 11, 43, 13, 11, 23, 11, 13, 17, 11, 11, 11, 11, 19, 13, 11, 13, 11, 17, 23, 11, 11, 11, 11, 17, 17, 11, 13, 11, 13, 19, 11, 11, 11, 11, 17, 13, 11, 17, 11, 13, 17, 11, 11, 11, 11, 13, 37, 11, 13, 11, 19, 17, 11, 11, 11, 11, 29, 17, 11, 31, 11, 13, 17, 11, 11, 11, 11, 13, 17, 11, 31, 11, 37, 19, 11, 11, 11, 11, 13, 17, 11, 17, 11, 19, 13, 11, 11, 11, 11, 31, 19, 11, 17, 11, 17, 19, 11, 11, 11, 11, 13, 31, 11, 23, 11, 17, 13, 11, 11, 11, 11, 17, 43, 11, 19, 11, 17, 13, 11, 11, 11, 11, 17, 13, 11, 17, 11, 23, 17, 11, 11, 11, 11, 17, 23, 11, 13, 11, 43, 13, 11, 11, 11, 11, 19, 13, 11, 17, 11, 13, 17, 11, 11, 11, 11, 31, 13, 11, 13, 11, 17, 29, 11, 11, 11, 11, 17, 17, 11, 13, 11, 13, 23, 11, 11, 11, 11, 17, 13, 11, 23, 11, 13, 17, 11, 11, 11, 11, 13, 23, 11, 13, 11, 17, 17, 11, 11, 11, 11, 37, 17, 11, 19, 11, 13, 37, 11, 11, 11, 11, 13, 17, 11, 17, 11, 17, 19, 11, 11, 11, 11, 13, 29, 11, 17, 11, 23, 13, 11, 11, 11, 11, 17, 41, 11, 17, 11, 23, 17, 11, 11, 11, 11, 13, 17, 11, 31, 11, 23, 13, 11, 11, 11, 11, 19, 17, 11, 19, 11, 19, 13, 11, 11, 11, 11, 23, 13, 11, 17, 11], by decide +kernel⟩
    · exact ⟨#[5, 11, 5, 11, 7, 5, 19, 5, 13, 13, 5, 7, 5, 13, 11, 5, 61, 5, 7, 23, 5, 11, 5, 11, 17, 5, 13, 5, 17, 11, 5, 13, 5, 23, 11, 5, 11, 5, 17, 7, 5, 17, 5, 11, 13, 5, 7, 5, 13, 17, 5, 11, 5, 7, 11, 5, 11, 5, 11, 23, 5, 13, 5, 19, 17, 5, 17, 5, 17, 11, 5, 29, 5, 11, 7, 5, 11, 5, 11, 17, 5, 7, 5, 13, 11, 5, 13, 5, 7, 11, 5, 11, 5, 19, 37, 5, 13, 5, 11, 13, 5, 19, 5, 17, 13, 5, 11, 5, 19, 7, 5, 11, 5, 11, 29, 5, 7, 5, 19, 17, 5, 31, 5, 7, 11, 5, 13, 5, 11, 17, 5, 11, 5, 11, 17, 5, 17, 5, 13, 11, 5, 19, 5, 13, 7, 5, 11, 5, 13, 17, 5, 7, 5, 11, 17, 5, 13, 5, 7, 23, 5, 11, 5, 17, 11, 5, 11, 5, 11, 13, 5, 17, 5, 23, 13, 5, 29, 5, 13, 7, 5, 17, 5, 11, 19, 5, 7, 5, 11, 37, 5, 13, 5, 7, 11, 5, 19, 5, 17, 11, 5, 11, 5, 13, 13, 5, 31, 5, 11, 37, 5, 17, 5, 13, 7, 5, 11, 5, 37, 11, 5, 7, 5, 11, 41, 5, 13, 5, 7, 13, 5, 17, 5, 59, 11, 5, 17, 5, 11, 13, 5, 11, 5, 11, 29, 5, 37, 5, 17, 7, 5, 17, 5, 17, 11, 5, 7, 5, 31, 17, 5, 29, 5, 7, 19, 5, 17, 5, 13, 13, 5, 11, 5, 13], by decide +kernel⟩
    · exact ⟨#[17, 5, 7, 5, 23, 23, 5, 23, 5, 7, 7, 5, 17, 5, 17, 19, 5, 7, 5, 13, 17, 5, 13, 5, 7, 19, 5, 17, 5, 17, 7, 5, 13, 5, 13, 13, 5, 7, 5, 29, 17, 5, 29, 5, 7, 7, 5, 13, 5, 13, 13, 5, 7, 5, 17, 23, 5, 17, 5, 7, 13, 5, 13, 5, 47, 7, 5, 17, 5, 29, 19, 5, 7, 5, 13, 13, 5, 17, 5, 7, 7, 5, 17, 5, 13, 17, 5, 7, 5, 13, 19, 5, 37, 5, 7, 17, 5, 13, 5, 13, 7, 5, 13, 5, 19, 17, 5, 7, 5, 19, 13, 5, 13, 5, 7, 7, 5, 29, 5, 17, 19, 5, 7, 5, 23, 13, 5, 13, 5, 7, 29, 5, 31, 5, 29, 7, 5, 29, 5, 13, 13, 5, 7, 5, 61, 17, 5, 19, 5, 7, 7, 5, 13, 5, 13, 29, 5, 7, 5, 17, 31, 5, 13, 5, 7, 13, 5, 13, 5, 17, 7, 5, 29, 5, 23, 13, 5, 7, 5, 13, 13, 5, 17, 5, 7, 7, 5, 17, 5, 23, 13, 5, 7, 5, 31, 29, 5, 17, 5, 7, 41, 5, 37, 5, 13, 7, 5, 17, 5, 19, 17, 5, 7, 5, 13, 19, 5, 13, 5, 7, 7, 5, 19, 5, 17, 31, 5, 7, 5, 13, 13, 5, 13, 5, 7, 17, 5, 17, 5, 23, 7, 5, 13, 5, 13, 13, 5, 7, 5, 19, 17, 5, 17, 5, 7, 7, 5, 13, 5, 29, 19, 5, 7, 5, 17, 17, 5, 17, 5, 7, 13, 5, 17], by decide +kernel⟩
    · exact ⟨#[11, 31, 11, 19, 53, 17, 19, 11, 11, 17, 71, 11, 23, 11, 43, 17, 17, 19, 11, 11, 29, 19, 11, 29, 11, 17, 17, 19, 17, 11, 11, 67, 17, 11, 19, 11, 17, 37, 23, 17, 11, 11, 17, 17, 11, 17, 11, 17, 29, 17, 17, 11, 11, 17, 31, 11, 17, 11, 23, 17, 17, 23, 11, 11, 17, 19, 11, 17, 11, 29, 17, 29, 19, 11, 11, 23, 17, 11, 19, 11, 23, 17, 19, 17, 11, 11, 23, 17, 11, 19, 11, 19, 59, 17, 17, 11, 11, 19, 17, 11, 17, 11, 43, 19, 17, 41, 11, 11, 19, 23, 11, 17, 11, 17, 29, 17, 19, 11, 11, 19, 19, 11, 19, 11, 17, 29, 23, 17, 11, 11, 17, 19, 11, 23, 11, 17, 19, 29, 17, 11, 11, 17, 19, 11, 17, 11, 19, 17, 19, 17, 11, 11, 17, 23, 11, 17, 11, 19, 17, 37, 19, 11, 11, 31, 17, 11, 17, 11, 17, 17, 23, 37, 11, 11, 19, 17, 11, 19, 11, 17, 19, 17, 31, 11, 11, 17, 17, 11, 19, 11, 23, 41, 17, 19, 11, 11, 17, 29, 11, 19, 11, 23, 17, 17, 31, 11, 11, 19, 37, 11, 31, 11, 17, 17, 19, 17, 11, 11, 19, 17, 11, 53, 11, 17, 19, 23, 17, 11, 11, 17, 17, 11, 17, 11, 17, 29, 17, 17, 11, 11, 17, 19, 11, 17, 11, 19, 17, 17, 23, 11, 11, 17, 19, 11, 17, 11, 19, 17, 53, 23, 11, 11, 19, 17, 11, 23, 11, 29, 17, 19, 17, 11], by decide +kernel⟩

  have equal_qge5_m17 {a c p q : ℕ}
      (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 17*a) (hq : 5 ≤ q)
      (hf : (a + 17*c)^2 = p*((a+1)*(17*c+1)))
      (hg : (c + 17*a)^2 = q*((c+1)*(17*a+1))) : p = q := by
    obtain ⟨_, hqhi, hqp, hphi⟩ := quotient_bounds (by decide : 5 ≤ 17) ha hc hac hca hf hg
    by_contra hn
    have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
    obtain ⟨mods,hmods⟩ := rows_17 q hq hqhi
    have hpMem : p ∈ List.range' (q+1) (17*17+2-q) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hcheck := List.all_eq_true.mp hmods p hpMem
    simp only [Bool.and_eq_true] at hcheck
    exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
      (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))
  have hq := (quotient_bounds (by decide : 5 ≤ 17) ha hc hac hca hf hg).1
  by_cases he : q = 4
  · subst q
    exact equal_q4_m17 ha hc hac hca hf hg
  · exact equal_qge5_m17 ha hc hac hca (by omega) hf hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem multiplier_nineteen {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 19*a)
    (hf : (a + 19*c)^2 = p*((a+1)*(19*c+1)))
    (hg : (c + 19*a)^2 = q*((c+1)*(19*a+1))) : p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  let checkRow (m q : ℕ) (mods : Array ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := mods.getD (p-q-1) 0
      decide (0 < r) && excludes m p q r

  have rows_19 (q : ℕ) (hq : 4 ≤ q) (hhi : q < 22) :
      ∃ mods : Array ℕ, checkRow 19 q mods = true := by
    interval_cases q
    · exact ⟨#[23, 13, 7, 7, 11, 13, 11, 19, 13, 7, 7, 17, 19, 17, 11, 11, 7, 7, 13, 23, 11, 13, 31, 7, 7, 11, 11, 13, 11, 29, 7, 7, 29, 31, 13, 19, 11, 7, 7, 11, 13, 31, 11, 13, 7, 7, 19, 11, 11, 29, 11, 7, 7, 11, 17, 17, 13, 13, 7, 7, 13, 11, 17, 19, 11, 7, 7, 23, 43, 11, 11, 17, 7, 7, 17, 11, 37, 17, 29, 7, 7, 11, 13, 11, 19, 29, 7, 7, 17, 17, 23, 11, 11, 7, 7, 13, 13, 11, 17, 13, 7, 7, 11, 11, 23, 11, 17, 7, 7, 13, 29, 17, 13, 11, 7, 7, 11, 29, 13, 11, 19, 7, 7, 17, 11, 11, 19, 11, 7, 7, 11, 13, 17, 37, 13, 7, 7, 19, 11, 17, 17, 11, 7, 7, 13, 17, 11, 11, 13, 7, 7, 13, 11, 19, 29, 41, 7, 7, 11, 17, 11, 13, 17, 7, 7, 29, 17, 47, 11, 11, 7, 7, 19, 13, 11, 19, 17, 7, 7, 11, 11, 17, 11, 13, 7, 7, 13, 13, 19, 19, 11, 7, 7, 11, 19, 23, 11, 19, 7, 7, 13, 11, 11, 13, 11, 7, 7, 11, 17, 13, 17, 37, 7, 7, 31, 11, 13, 17, 11, 7, 7, 19, 13, 11, 11, 13, 7, 7, 23, 11, 17, 41, 17, 7, 7, 11, 19, 11, 13, 13, 7, 7, 13, 23, 17, 11, 11, 7, 7, 17, 31, 11, 13, 19, 7, 7, 11, 11, 17, 11, 43, 7, 7, 19, 13, 13, 17, 11, 7, 7, 11, 53, 19, 11, 13, 7, 7, 13, 11, 11, 29, 11, 7, 7, 11, 17, 19, 13, 23, 7, 7, 13, 11, 17, 13, 11, 7, 7, 17, 23, 11, 11, 17, 7, 7, 19, 11, 13, 19, 17, 7, 7, 11, 13, 11, 17, 13, 7, 7, 17, 13, 19, 11, 11, 7, 7, 13, 17, 11, 13, 13, 7, 7, 11, 11, 19, 11, 23, 7, 7, 19, 19, 13, 13, 11, 7, 7, 11, 19, 17, 11, 17, 7, 7, 19, 11, 11, 23, 11], by decide +kernel⟩
    · exact ⟨#[17, 11, 23, 19, 41, 11, 17, 11, 11, 17, 31, 17, 11, 17, 17, 19, 11, 17, 11, 11, 83, 23, 19, 11, 19, 17, 17, 11, 17, 11, 11, 17, 23, 31, 11, 19, 19, 29, 11, 31, 11, 11, 17, 17, 19, 11, 23, 17, 17, 11, 29, 11, 11, 19, 19, 19, 11, 17, 23, 17, 11, 97, 11, 11, 17, 17, 29, 11, 17, 23, 23, 11, 19, 11, 11, 37, 17, 17, 11, 17, 23, 17, 11, 19, 11, 11, 41, 19, 41, 11, 23, 17, 19, 11, 17, 11, 11, 37, 17, 17, 11, 19, 17, 23, 11, 41, 11, 11, 17, 31, 17, 11, 19, 17, 19, 11, 17, 11, 11, 17, 19, 19, 11, 23, 23, 17, 11, 17, 11, 11, 17, 19, 17, 11, 31, 31, 17, 11, 19, 11, 11, 29, 17, 29, 11, 17, 23, 17, 11, 17, 11, 11, 19, 17, 71, 11, 29, 19, 19, 11, 31, 11, 11, 19, 17, 31, 11, 17, 19, 19, 11, 19, 11, 11, 19, 47, 17, 11, 17, 17, 31, 11, 19, 11, 11, 23, 19, 17, 11, 31, 19, 31, 11, 17, 11, 11, 17, 19, 17, 11, 17, 17, 31, 11, 17, 11, 11, 19, 23, 19, 11, 29, 17, 17, 11, 17, 11, 11, 17, 23, 19, 11, 31, 31, 19, 11, 19, 11, 11, 17, 17, 19, 11, 19, 17, 17, 11, 37, 11, 11, 29, 23, 23, 11, 17, 19, 17, 11, 41, 11, 11, 17, 17, 19, 11, 17, 31, 29, 11, 29, 11, 11, 19, 17, 17, 11, 17, 37, 17, 11, 31, 11, 11, 19, 23, 29, 11, 19, 17, 67, 11, 17, 11, 11, 23, 17, 17, 11, 19, 17, 19, 11, 19, 11, 11, 17, 19, 17, 11, 23, 17, 19, 11, 17, 11, 11, 17, 19, 23, 11, 19, 19, 17, 11, 17, 11, 11, 17, 31, 17, 11, 19, 23, 17, 11, 31, 11, 11, 19, 17, 19, 11, 17, 23, 17, 11, 17, 11, 11, 19, 17, 37, 11, 23, 29, 19, 11, 19, 11, 11, 29, 17, 31, 11, 17, 29, 23, 11], by decide +kernel⟩
    · exact ⟨#[7, 7, 11, 23, 11, 13, 7, 7, 7, 17, 13, 11, 11, 7, 7, 7, 17, 23, 11, 13, 7, 7, 7, 11, 11, 19, 11, 7, 7, 7, 29, 13, 13, 11, 7, 7, 7, 11, 23, 13, 11, 7, 7, 7, 11, 11, 11, 13, 7, 7, 7, 11, 13, 19, 19, 7, 7, 7, 13, 11, 13, 17, 7, 7, 7, 13, 11, 11, 11, 7, 7, 7, 19, 11, 29, 13, 7, 7, 7, 11, 17, 11, 19, 7, 7, 7, 13, 43, 11, 11, 7, 7, 7, 29, 17, 11, 13, 7, 7, 7, 11, 11, 43, 11, 7, 7, 7, 23, 29, 13, 11, 7, 7, 7, 11, 23, 19, 11, 7, 7, 7, 11, 11, 11, 19, 7, 7, 7, 11, 17, 13, 17, 7, 7, 7, 13, 11, 17, 13, 7, 7, 7, 29, 11, 11, 11, 7, 7, 7, 13, 11, 13, 17, 7, 7, 7, 11, 19, 11, 23, 7, 7, 7, 17, 13, 11, 11, 7, 7, 7, 19, 17, 11, 19, 7, 7, 7, 11, 11, 13, 11, 7, 7, 7, 23, 17, 17, 11, 7, 7, 7, 11, 13, 23, 11, 7, 7, 7, 11, 11, 11, 13, 7, 7, 7, 11, 19, 23, 13, 7, 7, 7, 29, 11, 13, 19, 7, 7, 7, 17, 11, 11, 11, 7, 7, 7, 13, 11, 23, 13, 7, 7, 7, 11, 13, 11, 17, 7, 7, 7, 13, 29, 11, 11, 7, 7, 7, 13, 17, 11, 17, 7, 7, 7, 11, 11, 17, 11, 7, 7, 7, 19, 19, 19, 11, 7, 7, 7, 11, 29, 13, 11, 7, 7, 7, 11, 11, 11, 13, 7, 7, 7, 11, 13, 17, 23, 7, 7, 7, 19, 11, 13, 13, 7, 7, 7, 13, 11, 11, 11, 7, 7, 7, 19, 11, 13, 19, 7, 7, 7, 11, 23, 11, 47, 7, 7, 7, 13, 13, 11, 11, 7, 7, 7, 17, 13, 11, 19, 7, 7, 7, 11, 11, 13, 11, 7, 7, 7, 13, 17, 29, 11, 7, 7, 7, 11, 13, 19, 11, 7, 7, 7, 11, 11, 11, 17, 7], by decide +kernel⟩
    · exact ⟨#[7, 19, 23, 7, 13, 7, 37, 7, 11, 11, 7, 11, 7, 19, 7, 19, 13, 7, 13, 7, 11, 7, 11, 19, 7, 23, 7, 31, 7, 13, 11, 7, 19, 7, 19, 7, 19, 13, 7, 19, 7, 11, 7, 13, 11, 7, 31, 7, 23, 7, 13, 19, 7, 11, 7, 11, 7, 13, 19, 7, 19, 7, 19, 7, 11, 31, 7, 23, 7, 13, 7, 19, 19, 7, 11, 7, 13, 7, 23, 19, 7, 13, 7, 13, 7, 11, 11, 7, 11, 7, 19, 7, 41, 19, 7, 13, 7, 11, 7, 11, 19, 7, 13, 7, 19, 7, 31, 11, 7, 13, 7, 43, 7, 23, 37, 7, 23, 7, 11, 7, 13, 11, 7, 19, 7, 43, 7, 19, 13, 7, 11, 7, 11, 7, 13, 13, 7, 19, 7, 23, 7, 11, 19, 7, 31, 7, 13, 7, 13, 67, 7, 11, 7, 19, 7, 19, 19, 7, 23, 7, 13, 7, 11, 11, 7, 11, 7, 13, 7, 19, 23, 7, 13, 7, 11, 7, 11, 23, 7, 37, 7, 23, 7, 37, 11, 7, 13, 7, 19, 7, 31, 19, 7, 13, 7, 11, 7, 43, 11, 7, 13, 7, 31, 7, 19, 19, 7, 11, 7, 11, 7, 13, 13, 7, 19, 7, 23, 7, 11, 13, 7, 31, 7, 19, 7, 13, 13, 7, 11, 7, 31, 7, 13, 19, 7, 59, 7, 13, 7, 11, 11, 7, 11, 7, 31, 7, 23, 41, 7, 43, 7, 11, 7, 11, 23, 7, 19, 7, 13, 7, 19, 11, 7, 13, 7, 13, 7, 19, 23, 7, 19, 7, 11, 7, 23, 11, 7, 13, 7, 19, 7, 19, 31, 7, 11, 7, 11, 7, 19, 13, 7, 13, 7, 37, 7, 11, 23, 7, 19, 7, 19, 7, 13, 13, 7, 11, 7, 19, 7, 19, 13, 7, 43, 7, 23, 7, 11, 11, 7, 11, 7, 19, 7, 13, 19, 7, 19, 7, 11, 7, 11, 23, 7, 47, 7, 43, 7, 19, 11, 7, 19, 7, 13, 7, 31, 19, 7, 19, 7, 11, 7, 19, 11, 7, 13, 7], by decide +kernel⟩
    · exact ⟨#[19, 7, 7, 17, 7, 7, 7, 29, 7, 7, 23, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 17, 7, 7, 23, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 19, 7, 7, 11, 7, 7, 7, 11, 7, 7, 31, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 11, 7, 7, 41, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 23, 7, 7, 17, 7, 7, 7, 17, 7, 7, 17, 7, 7, 7, 29, 7, 7, 11, 7, 7, 7, 19, 7, 7, 17, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 29, 7, 7, 11, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 11, 7, 7, 37, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 19, 7, 7, 17, 7, 7, 7, 37, 7, 7, 19, 7, 7, 7, 19, 7, 7, 11, 7, 7, 7, 17, 7, 7, 29, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 29, 7, 7, 11, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 11, 7, 7, 29, 7, 7, 7, 19, 7, 7, 23, 7, 7, 7, 23, 7, 7, 17, 7, 7, 7, 31, 7, 7, 11, 7, 7, 7, 17, 7, 7, 19, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 19, 7, 7, 11, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 19, 7, 7, 11, 7, 7, 7, 11, 7, 7, 19, 7, 7, 7, 11, 7, 7, 19, 7, 7, 7, 17, 7, 7, 17, 7, 7, 7, 29, 7, 7, 17, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 29, 7, 7, 23, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 11, 7, 7, 23, 7], by decide +kernel⟩
    · exact ⟨#[23, 17, 17, 17, 13, 11, 29, 11, 23, 23, 11, 17, 13, 19, 23, 19, 11, 13, 11, 17, 13, 11, 17, 23, 17, 13, 19, 11, 17, 11, 13, 13, 11, 13, 19, 17, 17, 17, 11, 17, 11, 17, 23, 11, 13, 17, 13, 29, 31, 11, 17, 11, 17, 17, 11, 23, 13, 13, 17, 13, 11, 29, 11, 41, 13, 11, 23, 17, 19, 13, 13, 11, 13, 11, 23, 17, 11, 13, 19, 17, 41, 67, 11, 13, 11, 13, 17, 11, 17, 19, 13, 19, 17, 11, 19, 11, 13, 19, 11, 31, 23, 17, 19, 13, 11, 17, 11, 17, 13, 11, 19, 13, 23, 17, 43, 11, 13, 11, 17, 23, 11, 13, 13, 23, 13, 19, 11, 19, 11, 13, 17, 11, 19, 29, 13, 13, 19, 11, 17, 11, 19, 17, 11, 17, 19, 19, 19, 13, 11, 43, 11, 19, 17, 11, 17, 13, 17, 23, 17, 11, 13, 11, 29, 13, 11, 19, 23, 19, 13, 17, 11, 17, 11, 13, 13, 11, 13, 17, 19, 31, 23, 11, 19, 11, 19, 43, 11, 13, 17, 13, 17, 19, 11, 19, 11, 31, 31, 11, 17, 13, 13, 19, 13, 11, 23, 11, 17, 13, 11, 17, 19, 17, 13, 13, 11, 13, 11, 29, 29, 11, 13, 19, 17, 17, 17, 11, 13, 11, 13, 19, 11, 19, 17, 13, 23, 19, 11, 17, 11, 13, 17, 11, 53, 17, 23, 17, 13, 11, 19, 11, 19, 13, 11, 23, 13, 31, 17, 17, 11, 13, 11, 23, 17, 11, 13, 13, 17, 13, 19, 11, 29, 11, 13, 17, 11, 17, 23, 13, 13, 17, 11, 19, 11, 17, 19, 11, 19, 19, 17, 23, 13, 11, 17, 11, 17, 23, 11, 19, 13, 23, 17, 43, 11, 13, 11, 17, 13, 11, 17, 17, 29, 13, 23, 11, 37, 11, 13, 13, 11, 13, 31, 29, 17, 37, 11, 17, 11, 23, 17, 11, 13, 23, 13, 29, 17, 11, 19, 11, 19, 17, 11, 17, 13, 13, 19, 13, 11, 17, 11, 19, 13, 11, 31, 19], by decide +kernel⟩
    · exact ⟨#[13, 19, 19, 13, 7, 13, 13, 31, 37, 29, 19, 7, 19, 13, 19, 31, 13, 19, 7, 13, 19, 19, 31, 47, 29, 7, 13, 29, 23, 13, 19, 13, 7, 19, 23, 23, 19, 37, 19, 7, 19, 23, 13, 23, 13, 13, 7, 29, 19, 19, 19, 23, 13, 7, 37, 13, 29, 13, 13, 19, 7, 29, 23, 19, 23, 13, 23, 7, 13, 19, 13, 13, 23, 41, 7, 29, 19, 19, 13, 41, 23, 7, 19, 13, 13, 23, 19, 19, 7, 23, 19, 13, 29, 19, 13, 7, 13, 13, 37, 29, 31, 19, 7, 23, 13, 19, 19, 13, 23, 7, 13, 23, 19, 23, 19, 19, 7, 13, 23, 29, 13, 29, 13, 7, 19, 19, 19, 23, 19, 47, 7, 19, 29, 13, 19, 13, 13, 7, 31, 19, 29, 23, 41, 13, 7, 19, 13, 19, 13, 13, 19, 7, 19, 19, 19, 29, 13, 23, 7, 13, 43, 13, 13, 19, 19, 7, 19, 31, 41, 13, 31, 19, 7, 19, 13, 13, 37, 19, 37, 7, 23, 19, 13, 19, 29, 13, 7, 13, 13, 23, 19, 19, 19, 7, 41, 13, 19, 41, 13, 41, 7, 13, 19, 23, 19, 23, 29, 7, 13, 19, 19, 13, 23, 13, 7, 19, 47, 29, 23, 19, 19, 7, 37, 19, 13, 23, 13, 13, 7, 19, 19, 31, 31, 23, 13, 7, 73, 13, 19, 13, 13, 23, 7, 41, 29, 19, 23, 13, 19, 7, 13, 23, 13, 13, 43, 31, 7, 19, 19, 19, 13, 19, 31, 7, 19, 13, 13, 19, 19, 23, 7, 23, 19, 13, 23, 29, 13, 7, 13, 13, 19, 23, 31, 19, 7, 19, 13, 19, 23, 13, 43, 7, 13, 29, 23, 19, 19, 19, 7, 13, 29, 31, 13, 47, 13, 7, 19, 29, 29, 37, 19, 23, 7, 31, 19, 13, 19, 13, 13, 7, 23, 19, 29, 19, 19, 13, 7, 23, 13, 19, 13, 13, 31, 7, 19, 19, 29, 19, 13, 31, 7, 13, 19, 13, 13, 31, 29, 7, 19, 37, 23, 13, 19], by decide +kernel⟩
    · exact ⟨#[17, 11, 7, 7, 11, 11, 41, 29, 13, 7, 7, 13, 11, 11, 11, 11, 7, 7, 17, 19, 19, 13, 31, 7, 7, 11, 11, 11, 13, 19, 7, 7, 19, 17, 11, 11, 11, 7, 7, 19, 13, 13, 17, 17, 7, 7, 11, 11, 11, 11, 13, 7, 7, 13, 13, 31, 11, 11, 7, 7, 11, 31, 19, 13, 13, 7, 7, 11, 11, 11, 11, 11, 7, 7, 37, 19, 13, 13, 11, 7, 7, 11, 11, 37, 17, 17, 7, 7, 29, 11, 11, 11, 11, 7, 7, 19, 19, 37, 17, 13, 7, 7, 11, 11, 11, 13, 13, 7, 7, 37, 17, 11, 11, 11, 7, 7, 13, 29, 13, 13, 17, 7, 7, 11, 11, 11, 11, 17, 7, 7, 19, 13, 13, 11, 11, 7, 7, 11, 13, 23, 67, 13, 7, 7, 11, 11, 11, 11, 11, 7, 7, 13, 17, 17, 13, 11, 7, 7, 11, 11, 41, 17, 17, 7, 7, 19, 11, 11, 11, 11, 7, 7, 19, 23, 29, 29, 19, 7, 7, 11, 11, 11, 19, 13, 7, 7, 17, 17, 11, 11, 11, 7, 7, 13, 13, 17, 13, 13, 7, 7, 11, 11, 11, 11, 17, 7, 7, 13, 19, 13, 11, 11, 7, 7, 11, 23, 13, 17, 17, 7, 7, 11, 11, 11, 11, 11, 7, 7, 19, 13, 17, 23, 11, 7, 7, 11, 11, 17, 17, 17, 7, 7, 13, 11, 11, 11, 11, 7, 7, 13, 41, 17, 17, 23, 7, 7, 11, 11, 11, 13, 19, 7, 7, 17, 17, 11, 11, 11, 7, 7, 31, 13, 13, 17, 13, 7, 7, 11, 11, 11, 11, 13, 7, 7, 13, 13, 17, 11, 11, 7, 7, 11, 47, 31, 13, 19, 7, 7, 11, 11, 11, 11, 11, 7, 7, 17, 17, 13, 41, 11, 7, 7, 11, 11, 13, 17, 41, 7, 7, 17, 11, 11, 11, 11, 7, 7, 13, 13, 19, 31, 23, 7, 7, 11, 11, 11, 13, 13, 7, 7, 13, 17, 11, 11, 11, 7, 7, 19, 17, 13, 13, 19], by decide +kernel⟩
    · exact ⟨#[13, 13, 23, 29, 17, 29, 17, 13, 19, 17, 19, 37, 13, 13, 13, 17, 29, 19, 17, 19, 13, 17, 23, 17, 31, 13, 13, 13, 19, 17, 17, 19, 17, 13, 19, 17, 19, 19, 13, 13, 13, 47, 19, 17, 23, 23, 13, 17, 19, 17, 19, 13, 13, 13, 29, 17, 19, 17, 29, 13, 17, 19, 31, 17, 13, 13, 13, 19, 23, 17, 31, 23, 13, 29, 17, 19, 19, 13, 13, 13, 17, 17, 23, 17, 19, 13, 17, 29, 19, 17, 13, 13, 13, 19, 17, 19, 43, 17, 13, 19, 17, 31, 23, 13, 13, 13, 17, 19, 17, 37, 19, 13, 19, 19, 17, 17, 13, 13, 13, 29, 17, 23, 19, 17, 13, 17, 19, 41, 17, 13, 13, 13, 17, 19, 17, 47, 23, 13, 23, 43, 17, 19, 13, 13, 13, 17, 37, 29, 17, 17, 13, 17, 19, 29, 17, 13, 13, 13, 47, 17, 19, 19, 17, 13, 19, 17, 17, 19, 13, 13, 13, 17, 29, 29, 17, 19, 13, 29, 31, 17, 19, 13, 13, 13, 23, 17, 19, 31, 17, 13, 19, 17, 41, 17, 13, 13, 13, 23, 19, 17, 17, 29, 13, 29, 31, 17, 23, 13, 13, 13, 17, 29, 47, 17, 23, 13, 17, 17, 19, 17, 13, 13, 13, 37, 19, 17, 19, 17, 13, 23, 17, 29, 19, 13, 13, 13, 17, 19, 19, 17, 19, 13, 17, 19, 17, 19, 13, 13, 13, 31, 17, 17, 23, 17, 13, 19, 17, 19, 43, 13, 13, 13, 19, 23, 17, 19, 19, 13, 17, 29, 17, 29, 13, 13, 13, 19, 17, 29, 17, 31, 13, 17, 23, 19, 17, 13, 13, 13, 29, 19, 17, 41, 29, 13, 19, 17, 47, 19, 13, 13, 13, 17, 17, 19, 17, 23, 13, 17, 19, 23, 17, 13, 13, 13, 19, 17, 19, 29, 17, 13, 23, 17, 19, 19, 13, 13, 13, 17, 23, 17, 31, 19, 13, 19, 29, 17, 17, 13, 13, 13, 19, 17, 19, 23, 17, 13, 17, 23, 29, 17, 13], by decide +kernel⟩
    · exact ⟨#[7, 7, 11, 13, 17, 11, 7, 7, 7, 19, 13, 13, 17, 7, 7, 7, 11, 11, 13, 11, 7, 7, 7, 13, 11, 23, 19, 7, 7, 7, 11, 13, 13, 19, 7, 7, 7, 13, 11, 11, 17, 7, 7, 7, 13, 13, 11, 19, 7, 7, 7, 23, 11, 29, 13, 7, 7, 7, 13, 37, 11, 11, 7, 7, 7, 17, 19, 13, 11, 7, 7, 7, 11, 17, 11, 13, 7, 7, 7, 11, 13, 13, 11, 7, 7, 7, 17, 19, 13, 13, 7, 7, 7, 11, 11, 23, 11, 7, 7, 7, 23, 11, 13, 17, 7, 7, 7, 11, 17, 13, 13, 7, 7, 7, 13, 11, 11, 19, 7, 7, 7, 19, 13, 11, 17, 7, 7, 7, 13, 11, 17, 17, 7, 7, 7, 13, 13, 11, 11, 7, 7, 7, 17, 23, 19, 11, 7, 7, 7, 11, 17, 11, 41, 7, 7, 7, 11, 17, 13, 11, 7, 7, 7, 19, 17, 17, 13, 7, 7, 7, 11, 11, 13, 11, 7, 7, 7, 29, 11, 13, 13, 7, 7, 7, 11, 13, 23, 13, 7, 7, 7, 17, 11, 11, 29, 7, 7, 7, 13, 17, 11, 13, 7, 7, 7, 13, 11, 19, 17, 7, 7, 7, 19, 13, 11, 11, 7, 7, 7, 13, 19, 31, 11, 7, 7, 7, 11, 13, 11, 29, 7, 7, 7, 11, 31, 17, 11, 7, 7, 7, 13, 31, 17, 17, 7, 7, 7, 11, 11, 13, 11, 7, 7, 7, 19, 11, 17, 13, 7, 7, 7, 11, 13, 13, 19, 7, 7, 7, 23, 11, 11, 13, 7, 7, 7, 13, 13, 11, 13, 7, 7, 7, 19, 11, 13, 23, 7, 7, 7, 13, 17, 11, 11, 7, 7, 7, 13, 13, 31, 11, 7, 7, 7, 11, 13, 11, 43, 7, 7, 7, 11, 17, 17, 11, 7, 7, 7, 13, 13, 23, 17, 7, 7, 7, 11, 11, 19, 11, 7, 7, 7, 13, 11, 37, 17, 7, 7, 7, 11, 19, 13, 13, 7, 7, 7, 17, 11, 11, 13, 7], by decide +kernel⟩
    · exact ⟨#[7, 11, 11, 7, 11, 7, 17, 7, 13, 13, 7, 11, 7, 11, 7, 11, 17, 7, 11, 7, 13, 7, 11, 11, 7, 19, 7, 13, 7, 11, 23, 7, 19, 7, 11, 7, 13, 11, 7, 13, 7, 17, 7, 31, 11, 7, 11, 7, 11, 7, 17, 11, 7, 13, 7, 11, 7, 11, 17, 7, 13, 7, 11, 7, 19, 13, 7, 11, 7, 23, 7, 23, 13, 7, 13, 7, 23, 7, 11, 11, 7, 11, 7, 19, 7, 13, 13, 7, 11, 7, 11, 7, 11, 19, 7, 11, 7, 19, 7, 11, 11, 7, 19, 7, 13, 7, 11, 41, 7, 17, 7, 11, 7, 13, 11, 7, 17, 7, 13, 7, 19, 11, 7, 11, 7, 11, 7, 13, 11, 7, 13, 7, 11, 7, 11, 17, 7, 13, 7, 11, 7, 19, 17, 7, 11, 7, 17, 7, 19, 19, 7, 13, 7, 13, 7, 11, 11, 7, 11, 7, 17, 7, 19, 13, 7, 11, 7, 11, 7, 11, 13, 7, 11, 7, 17, 7, 11, 11, 7, 13, 7, 19, 7, 11, 17, 7, 17, 7, 11, 7, 13, 11, 7, 17, 7, 13, 7, 17, 11, 7, 11, 7, 11, 7, 13, 11, 7, 19, 7, 11, 7, 11, 23, 7, 17, 7, 11, 7, 13, 19, 7, 11, 7, 53, 7, 17, 19, 7, 13, 7, 13, 7, 11, 11, 7, 11, 7, 17, 7, 31, 29, 7, 11, 7, 11, 7, 11, 13, 7, 11, 7, 23, 7, 11, 11, 7, 13, 7, 23, 7, 11, 13, 7, 19, 7, 11, 7, 13, 11, 7, 13, 7, 19, 7, 13, 11, 7, 11, 7, 11, 7, 13, 11, 7, 23, 7, 11, 7, 11, 23, 7, 19, 7, 11, 7, 13, 13, 7, 11, 7, 13, 7, 19, 17, 7, 17, 7, 13, 7, 11, 11, 7, 11, 7, 19, 7, 17, 19, 7, 11, 7, 11, 7, 11, 23, 7, 11, 7, 29, 7, 11, 11, 7, 13, 7, 13, 7, 11, 13, 7, 19, 7, 11, 7, 17, 11, 7, 13, 7], by decide +kernel⟩
    · exact ⟨#[13, 7, 7, 11, 7, 7, 7, 19, 7, 7, 17, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 13, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 13, 7, 7, 7, 11, 7, 7, 13, 7, 7, 7, 23, 7, 7, 13, 7, 7, 7, 23, 7, 7, 11, 7, 7, 7, 13, 7, 7, 13, 7, 7, 7, 11, 7, 7, 19, 7, 7, 7, 13, 7, 7, 11, 7, 7, 7, 13, 7, 7, 23, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 37, 7, 7, 19, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 13, 7, 7, 7, 11, 7, 7, 37, 7, 7, 7, 19, 7, 7, 13, 7, 7, 7, 13, 7, 7, 11, 7, 7, 7, 17, 7, 7, 13, 7, 7, 7, 11, 7, 7, 17, 7, 7, 7, 13, 7, 7, 11, 7, 7, 7, 19, 7, 7, 19, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 13, 7, 7, 19, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 31, 7, 7, 31, 7, 7, 7, 11, 7, 7, 19, 7, 7, 7, 23, 7, 7, 13, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 23, 7, 7, 13, 7, 7, 7, 11, 7, 7, 13, 7, 7, 7, 17, 7, 7, 11, 7, 7, 7, 31, 7, 7, 61, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 31, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 13, 7, 7, 17, 7, 7, 7, 11, 7, 7, 13, 7, 7, 7, 19, 7, 7, 31, 7, 7, 7, 13, 7, 7, 11, 7, 7, 7, 19, 7, 7, 13, 7, 7, 7, 11, 7, 7, 31, 7, 7, 7, 41, 7, 7, 11, 7, 7, 7, 13, 7, 7, 13, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 17, 7, 7, 19, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 19, 7, 7, 17, 7], by decide +kernel⟩
    · exact ⟨#[17, 11, 17, 17, 17, 11, 13, 11, 11, 13, 13, 13, 11, 19, 19, 19, 11, 17, 11, 11, 17, 17, 13, 11, 13, 13, 41, 11, 37, 11, 11, 43, 13, 19, 11, 13, 13, 13, 11, 23, 11, 11, 19, 19, 19, 11, 19, 23, 13, 11, 13, 11, 11, 17, 17, 17, 11, 17, 13, 23, 11, 13, 11, 11, 13, 19, 31, 11, 17, 17, 17, 11, 17, 11, 11, 13, 13, 13, 11, 23, 19, 19, 11, 37, 11, 11, 17, 13, 13, 11, 13, 17, 23, 11, 37, 11, 11, 13, 31, 19, 11, 13, 13, 13, 11, 17, 11, 11, 17, 19, 13, 11, 31, 13, 13, 11, 13, 11, 11, 17, 17, 17, 11, 13, 23, 17, 11, 13, 11, 11, 37, 23, 23, 11, 23, 31, 13, 11, 17, 11, 11, 13, 13, 29, 11, 23, 19, 19, 11, 13, 11, 11, 13, 13, 13, 11, 17, 17, 19, 11, 19, 11, 11, 19, 37, 13, 11, 13, 13, 29, 11, 17, 11, 11, 17, 13, 17, 11, 13, 13, 13, 11, 19, 11, 11, 19, 19, 17, 11, 17, 17, 13, 11, 13, 11, 11, 19, 23, 19, 11, 23, 13, 31, 11, 13, 11, 11, 13, 17, 19, 11, 43, 29, 19, 11, 19, 11, 11, 13, 13, 13, 11, 17, 17, 17, 11, 23, 11, 11, 43, 13, 13, 11, 13, 19, 61, 11, 23, 11, 11, 13, 17, 17, 11, 13, 13, 13, 11, 53, 11, 11, 19, 19, 13, 11, 17, 13, 13, 11, 13, 11, 11, 19, 23, 31, 11, 13, 31, 37, 11, 13, 11, 11, 17, 17, 17, 11, 19, 17, 13, 11, 19, 11, 11, 13, 13, 23, 11, 23, 17, 17, 11, 13, 11, 11, 13, 13, 13, 11, 19, 19, 37, 11, 43, 11, 11, 17, 17, 13, 11, 13, 13, 17, 11, 29, 11, 11, 19, 13, 19, 11, 13, 13, 13, 11, 17, 11, 11, 19, 17, 47, 11, 23, 31, 13, 11, 13, 11, 11, 23, 17, 17, 11, 17, 13, 23, 11], by decide +kernel⟩
    · exact ⟨#[11, 11, 11, 19, 7, 13, 29, 11, 13, 23, 19, 7, 11, 11, 13, 11, 29, 13, 7, 17, 41, 13, 11, 11, 11, 7, 11, 13, 17, 11, 13, 13, 7, 11, 11, 11, 17, 11, 17, 7, 11, 19, 17, 13, 11, 11, 7, 13, 11, 17, 19, 11, 19, 7, 29, 11, 11, 11, 23, 11, 7, 19, 11, 41, 19, 17, 11, 7, 11, 13, 11, 19, 17, 11, 7, 19, 17, 11, 11, 11, 19, 7, 13, 13, 11, 17, 13, 17, 7, 11, 11, 53, 11, 17, 19, 7, 13, 29, 19, 11, 11, 11, 7, 11, 17, 13, 11, 17, 13, 7, 11, 11, 11, 17, 11, 23, 7, 11, 13, 17, 43, 11, 11, 7, 17, 11, 19, 17, 11, 29, 7, 13, 11, 11, 11, 13, 11, 7, 13, 11, 17, 17, 31, 11, 7, 11, 19, 11, 13, 41, 11, 7, 31, 17, 11, 11, 11, 13, 7, 19, 13, 11, 19, 43, 13, 7, 11, 11, 17, 11, 13, 23, 7, 13, 13, 17, 11, 11, 11, 7, 11, 17, 23, 11, 17, 17, 7, 11, 11, 11, 13, 11, 17, 7, 11, 17, 13, 19, 11, 11, 7, 17, 11, 13, 17, 11, 17, 7, 17, 11, 11, 11, 13, 11, 7, 17, 11, 23, 17, 17, 11, 7, 11, 17, 11, 13, 13, 11, 7, 13, 23, 11, 11, 11, 47, 7, 17, 41, 11, 13, 17, 19, 7, 11, 11, 29, 11, 31, 13, 7, 19, 13, 13, 11, 11, 11, 7, 11, 53, 17, 11, 13, 23, 7, 11, 11, 11, 29, 11, 17, 7, 11, 17, 19, 13, 11, 11, 7, 13, 11, 17, 13, 11, 17, 7, 23, 11, 11, 11, 17, 11, 7, 19, 11, 13, 19, 29, 11, 7, 11, 13, 11, 29, 13, 11, 7, 17, 13, 11, 11, 11, 17, 7, 13, 17, 11, 13, 13, 19, 7, 11, 11, 19, 11, 43, 17, 7, 17, 17, 13, 11, 11, 11, 7, 11, 19, 19, 11, 17, 13, 7, 11, 11, 11, 17, 11], by decide +kernel⟩
    · exact ⟨#[11, 53, 7, 7, 19, 23, 19, 23, 11, 7, 7, 11, 19, 19, 17, 17, 7, 7, 29, 11, 11, 19, 11, 7, 7, 19, 29, 23, 17, 29, 7, 7, 17, 11, 37, 23, 17, 7, 7, 31, 19, 11, 11, 23, 7, 7, 43, 19, 17, 17, 17, 7, 7, 11, 23, 11, 31, 43, 7, 7, 19, 19, 17, 11, 11, 7, 7, 17, 19, 19, 17, 37, 7, 7, 11, 11, 23, 11, 19, 7, 7, 23, 17, 17, 17, 11, 7, 7, 11, 19, 23, 31, 31, 7, 7, 53, 11, 11, 19, 11, 7, 7, 29, 31, 17, 23, 19, 7, 7, 29, 11, 29, 19, 17, 7, 7, 17, 17, 11, 11, 19, 7, 7, 19, 23, 19, 19, 19, 7, 7, 11, 19, 11, 17, 17, 7, 7, 19, 17, 19, 11, 11, 7, 7, 19, 19, 19, 17, 41, 7, 7, 11, 11, 31, 11, 17, 7, 7, 19, 23, 29, 19, 11, 7, 7, 11, 23, 17, 17, 17, 7, 7, 17, 11, 11, 19, 11, 7, 7, 47, 19, 17, 19, 19, 7, 7, 17, 11, 19, 17, 41, 7, 7, 19, 19, 11, 11, 23, 7, 7, 29, 17, 17, 17, 23, 7, 7, 11, 31, 11, 29, 19, 7, 7, 23, 17, 23, 11, 11, 7, 7, 19, 19, 17, 37, 29, 7, 7, 11, 11, 19, 11, 17, 7, 7, 17, 17, 17, 23, 11, 7, 7, 11, 23, 31, 19, 29, 7, 7, 17, 11, 11, 17, 11, 7, 7, 19, 17, 19, 19, 19, 7, 7, 29, 11, 23, 17, 29, 7, 7, 17, 17, 11, 11, 17, 7, 7, 19, 19, 19, 23, 23, 7, 7, 11, 23, 11, 17, 17, 7, 7, 17, 29, 37, 11, 11, 7, 7, 19, 37, 17, 29, 19, 7, 7, 11, 11, 19, 11, 31, 7, 7, 23, 19, 29, 19, 11, 7, 7, 11, 17, 17, 17, 37, 7, 7, 19, 11, 11, 19, 11, 7, 7, 29, 17, 19, 19, 17, 7, 7, 19, 11, 17, 23, 19], by decide +kernel⟩
    · exact ⟨#[13, 19, 17, 17, 11, 11, 11, 37, 11, 11, 13, 17, 19, 13, 29, 11, 11, 11, 13, 11, 11, 13, 19, 13, 19, 31, 11, 11, 11, 19, 11, 11, 13, 41, 13, 19, 13, 11, 11, 11, 19, 11, 11, 17, 13, 13, 19, 13, 11, 11, 11, 29, 11, 11, 17, 23, 29, 13, 13, 11, 11, 11, 13, 11, 11, 13, 31, 19, 19, 19, 11, 11, 11, 13, 11, 11, 29, 17, 13, 17, 29, 11, 11, 11, 13, 11, 11, 17, 13, 37, 29, 13, 11, 11, 11, 17, 11, 11, 17, 13, 19, 13, 29, 11, 11, 11, 19, 11, 11, 13, 13, 17, 13, 17, 11, 11, 11, 13, 11, 11, 41, 17, 13, 13, 19, 11, 11, 11, 17, 11, 11, 23, 17, 23, 19, 13, 11, 11, 11, 17, 11, 11, 41, 13, 19, 17, 17, 11, 11, 11, 23, 11, 11, 13, 19, 17, 13, 19, 11, 11, 11, 13, 11, 11, 13, 29, 13, 23, 19, 11, 11, 11, 17, 11, 11, 13, 19, 13, 23, 13, 11, 11, 11, 17, 11, 11, 37, 13, 13, 17, 13, 11, 11, 11, 29, 11, 11, 17, 17, 23, 13, 13, 11, 11, 11, 13, 11, 11, 13, 37, 19, 19, 19, 11, 11, 11, 13, 11, 11, 19, 19, 13, 23, 17, 11, 11, 11, 13, 11, 11, 17, 13, 17, 19, 13, 11, 11, 11, 19, 11, 11, 17, 13, 29, 13, 23, 11, 11, 11, 17, 11, 11, 13, 13, 29, 13, 29, 11, 11, 11, 13, 11, 11, 19, 17, 13, 13, 19, 11, 11, 11, 19, 11, 11, 17, 17, 19, 19, 13, 11, 11, 11, 17, 11, 11, 17, 13, 19, 19, 37, 11, 11, 11, 19, 11, 11, 13, 19, 17, 13, 17, 11, 11, 11, 13, 11, 11, 13, 17, 13, 29, 23, 11, 11, 11, 17, 11, 11, 13, 17, 13, 31, 13, 11, 11, 11, 17, 11, 11, 29, 13, 13, 17, 13, 11, 11, 11, 23, 11, 11, 23, 29, 17, 13], by decide +kernel⟩
    · exact ⟨#[7, 7, 19, 13, 13, 11, 7, 7, 7, 17, 11, 13, 17, 7, 7, 7, 11, 13, 11, 19, 7, 7, 7, 19, 13, 31, 17, 7, 7, 7, 13, 13, 11, 29, 7, 7, 7, 13, 11, 19, 11, 7, 7, 7, 13, 17, 17, 17, 7, 7, 7, 11, 17, 19, 11, 7, 7, 7, 17, 19, 11, 19, 7, 7, 7, 11, 19, 19, 13, 7, 7, 7, 19, 11, 23, 17, 7, 7, 7, 17, 17, 13, 11, 7, 7, 7, 17, 11, 43, 13, 7, 7, 7, 11, 13, 11, 13, 7, 7, 7, 23, 23, 13, 17, 7, 7, 7, 13, 13, 11, 19, 7, 7, 7, 17, 11, 19, 11, 7, 7, 7, 13, 13, 19, 19, 7, 7, 7, 11, 19, 17, 11, 7, 7, 7, 13, 29, 11, 31, 7, 7, 7, 11, 17, 19, 17, 7, 7, 7, 17, 11, 23, 19, 7, 7, 7, 19, 67, 29, 11, 7, 7, 7, 19, 11, 17, 17, 7, 7, 7, 11, 17, 11, 13, 7, 7, 7, 17, 19, 17, 13, 7, 7, 7, 29, 13, 11, 13, 7, 7, 7, 19, 11, 13, 11, 7, 7, 7, 13, 13, 13, 19, 7, 7, 7, 11, 13, 29, 11, 7, 7, 7, 13, 13, 11, 17, 7, 7, 7, 11, 19, 23, 17, 7, 7, 7, 13, 11, 17, 19, 7, 7, 7, 17, 17, 19, 11, 7, 7, 7, 41, 11, 29, 19, 7, 7, 7, 11, 19, 11, 13, 7, 7, 7, 19, 31, 17, 19, 7, 7, 7, 23, 17, 11, 13, 7, 7, 7, 17, 11, 19, 11, 7, 7, 7, 19, 13, 13, 13, 7, 7, 7, 11, 17, 13, 11, 7, 7, 7, 13, 13, 11, 19, 7, 7, 7, 11, 13, 17, 31, 7, 7, 7, 13, 11, 19, 19, 7, 7, 7, 13, 19, 23, 11, 7, 7, 7, 13, 11, 17, 31, 7, 7, 7, 11, 19, 11, 19, 7, 7, 7, 23, 17, 19, 17, 7, 7, 7, 19, 23, 11, 13, 7], by decide +kernel⟩
    · exact ⟨#[7, 19, 29, 7, 17, 7, 17, 7, 19, 17, 7, 17, 7, 17, 7, 37, 31, 7, 19, 7, 17, 7, 19, 17, 7, 19, 7, 19, 7, 19, 17, 7, 29, 7, 29, 7, 29, 17, 7, 19, 7, 19, 7, 17, 19, 7, 19, 7, 19, 7, 29, 53, 7, 31, 7, 17, 7, 17, 19, 7, 17, 7, 17, 7, 17, 19, 7, 19, 7, 59, 7, 17, 17, 7, 17, 7, 19, 7, 31, 17, 7, 17, 7, 29, 7, 19, 19, 7, 17, 7, 19, 7, 29, 29, 7, 19, 7, 31, 7, 29, 29, 7, 31, 7, 19, 7, 17, 31, 7, 19, 7, 17, 7, 17, 19, 7, 53, 7, 29, 7, 19, 29, 7, 17, 7, 17, 7, 41, 17, 7, 17, 7, 17, 7, 19, 29, 7, 29, 7, 17, 7, 19, 17, 7, 37, 7, 31, 7, 29, 17, 7, 19, 7, 19, 7, 19, 17, 7, 19, 7, 19, 7, 17, 37, 7, 37, 7, 43, 7, 31, 19, 7, 19, 7, 17, 7, 17, 19, 7, 17, 7, 17, 7, 17, 37, 7, 29, 7, 37, 7, 17, 17, 7, 17, 7, 29, 7, 31, 17, 7, 17, 7, 31, 7, 19, 29, 7, 17, 7, 19, 7, 29, 19, 7, 43, 7, 29, 7, 19, 19, 7, 31, 7, 19, 7, 17, 31, 7, 19, 7, 17, 7, 17, 31, 7, 29, 7, 19, 7, 29, 29, 7, 17, 7, 17, 7, 19, 17, 7, 17, 7, 17, 7, 19, 31, 7, 19, 7, 17, 7, 37, 17, 7, 29, 7, 19, 7, 19, 17, 7, 29, 7, 19, 7, 19, 17, 7, 43, 7, 37, 7, 17, 29, 7, 19, 7, 19, 7, 19, 37, 7, 19, 7, 17, 7, 17, 29, 7, 17, 7, 17, 7, 17, 19, 7, 19, 7, 19, 7, 17, 17, 7, 17, 7, 19, 7, 31, 17, 7, 17, 7, 29, 7, 19, 19, 7, 17, 7, 29, 7, 37, 19, 7, 19, 7, 31, 7, 19, 29, 7, 29, 7], by decide +kernel⟩
  obtain ⟨hq, hqhi, hqp, hphi⟩ := quotient_bounds (by decide : 5 ≤ 19) ha hc hac hca hf hg
  by_contra hn
  have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
  obtain ⟨mods,hmods⟩ := rows_19 q hq hqhi
  have hpMem : p ∈ List.range' (q+1) (19*19+2-q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcheck := List.all_eq_true.mp hmods p hpMem
  simp only [Bool.and_eq_true] at hcheck
  exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
    (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))

def H1 : Prop :=
  ∀ a c m p q : ℕ, 21 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → q = 4 → p = q

def H2 : Prop :=
  ∀ a c m p q : ℕ, 21 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q → p = q

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.H2 := by
  intro hfour hlarge a c m hm ho hcop hac hca hab hcd
  have ordered : ∀ a c : ℕ, a ≤ c → c ≤ a*m → a.Coprime c →
      IsCrystalWithComponents (a*(c*m)) a (c*m) →
      IsCrystalWithComponents (a*(c*m)) c (a*m) →
      (a+c*m)^2/((a+1)*(c*m+1)) = (c+a*m)^2/((c+1)*(a*m+1)) := by
    intro a c hac hca hcop hab hcd
    by_cases he : a = c
    · subst c
      rfl
    have ha : 3 ≤ a := by
      obtain ⟨k,hk⟩ := Nat.Odd.of_mul_left hab.1
      have := hab.2.1
      omega
    have hc : 5 ≤ c := by
      obtain ⟨k,hk⟩ := Nat.Odd.of_mul_left (hcd.2.2.2.1 ▸ hcd.1)
      omega
    have hf := (Nat.div_mul_cancel
      ((isCrystalWithComponents_iff_sum_sq_dvd _ _ _).mp hab).2.2.2.2).symm
    have hg := (Nat.div_mul_cancel
      ((isCrystalWithComponents_iff_sum_sq_dvd _ _ _).mp hcd).2.2.2.2).symm
    let p := (a+c*m)^2/((a+1)*(c*m+1))
    let q := (c+a*m)^2/((c+1)*(a*m+1))
    change p = q
    have hf' : (a+m*c)^2 = p*((a+1)*(m*c+1)) := by
      rw [mul_comm m c]
      exact hf
    have hg' : (c+m*a)^2 = q*((c+1)*(m*a+1)) := by
      rw [mul_comm m a]
      exact hg
    have hca' : c ≤ m*a := by simpa only [mul_comm a m] using hca
    by_cases hsmall : m ≤ 15
    · exact small_multiplier hm hsmall ho ha hc hac hca' hf' hg'
    by_cases h17 : m = 17
    · rw [h17] at hca' hf' hg'
      exact multiplier_seventeen ha hc hac hca' hf' hg'
    by_cases h19 : m = 19
    · rw [h19] at hca' hf' hg'
      exact multiplier_nineteen ha hc hac hca' hf' hg'
    have hm21 : 21 ≤ m := by obtain ⟨k,hk⟩ := ho; omega
    have hq := (quotient_bounds hm ha hc hac hca' hf' hg').1
    by_cases hqfour : q = 4
    · exact hfour a c m p q hm21 ho hcop hac hca' ha hc hf' hg' hqfour
    · exact hlarge a c m p q hm21 ho hcop hac hca' ha hc hf' hg' (by omega)
  rcases le_total a c with h | h
  · exact ordered a c h hca hcop hab hcd
  · have eq : a*(c*m) = c*(a*m) := by ac_rfl
    exact (ordered c a h hac hcop.symm (eq ▸ hcd) (eq ▸ hab)).symm

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1


namespace AsmChild1







namespace CrystalQuotientFour

theorem consecutive_squares {c b : ℕ} (hc : Odd c) (hb : Odd b)
    (hcb : c ≤ b) (h : (c+b)^2 = 4*((c+1)*(b+1))) :
    ∃ t : ℕ, c+1 = 2*t^2 ∧ b+1 = 2*(t+1)^2 := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hb
  have huv : u ≤ v := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  have hdif : b = c + 2*d := by omega
  have h' : ((c : ℤ)+(b : ℤ))^2 = 4*(((c : ℤ)+1)*(b+1)) := by exact_mod_cast h
  have hdif' : (b : ℤ) = (c : ℤ) + 2*d := by exact_mod_cast hdif
  have hd2' : (d : ℤ)^2 = (c : ℤ)+b+1 := by
    rw [hdif'] at h' ⊢
    nlinarith only [h']
  have hd2 : d^2 = c+b+1 := by exact_mod_cast hd2'
  have hodd : Odd (d^2) := by
    rw [hd2]
    exact ⟨u+v+1, by omega⟩
  have hoddd : Odd d := Nat.Odd.of_mul_left (by simpa only [pow_two] using hodd)
  obtain ⟨t, ht⟩ := hoddd
  have ht' : (d : ℤ) = 2*(t : ℤ)+1 := by exact_mod_cast ht
  refine ⟨t, ?_, ?_⟩
  · exact_mod_cast (show (c : ℤ)+1 = 2*(t : ℤ)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2'])
  · exact_mod_cast (show (b : ℤ)+1 = 2*((t : ℤ)+1)^2 by
      rw [ht', hdif', ht'] at hd2'
      nlinarith only [hd2', hdif', ht'])


theorem gcd_dvd_quotient {c b q : ℕ} (h : (c+b)^2 = q*((c+1)*(b+1))) :
    c.gcd b ∣ q := by
  have hc := Nat.gcd_dvd_left c b
  have hb := Nat.gcd_dvd_right c b
  have hs : c.gcd b ∣ (c+b)^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (dvd_add hc hb) _
  have ht : c.gcd b ∣ q*c*b+q*c+q*b :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)
      (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hb _)
  refine (Nat.dvd_add_iff_right ht).mpr ?_
  convert hs using 1
  rw [h]
  ring

theorem coprime_of_quotient_four {c b : ℕ} (hc : Odd c)
    (h : (c+b)^2 = 4*((c+1)*(b+1))) : c.Coprime b := by
  change c.gcd b = 1
  have hdvd := gcd_dvd_quotient h
  have hle : c.gcd b ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hodd : Odd (c.gcd b) := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left c b
    exact Nat.Odd.of_mul_left (hk ▸ hc)
  interval_cases hval : c.gcd b <;> simp_all <;> obtain ⟨k, hk⟩ := hodd <;> omega


theorem prime_mod_eight_of_twice_square {p n t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (ht : n+1 = 2*t^2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (n : ZMod p) = 0 := by
    obtain ⟨k,rfl⟩ := hpd
    simp
  have htz : (n : ZMod p)+1 = 2*(t : ZMod p)^2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k : ZMod p)) ht
  rw [hn,zero_add] at htz
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  refine ⟨2*(t : ZMod p), ?_⟩
  linear_combination 2*htz

theorem prime_mod_eight_of_quotient_four {a b p : ℕ}
    (ha : Odd a) (hb : Odd b) (hab : a ≤ b)
    (hq : (a+b)^2 = 4*((a+1)*(b+1)))
    (hp : p.Prime) (hpd : p ∣ a ∨ p ∣ b) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨t,hta,htb⟩ := consecutive_squares ha hb hab hq
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rcases hpd with hd | hd
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := ha
      omega
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨k,hk⟩ := hb
      omega
  rcases hpd with hpd | hpd
  · exact prime_mod_eight_of_twice_square hp hp2 hpd hta
  · exact prime_mod_eight_of_twice_square hp hp2 hpd htb


theorem largeComponent_dvd (a b : ℕ)
    (h : (a+1)*(b+1) ∣ (a+b)^2) : (b : ℤ)+1 ∣ ((a : ℤ)-1)^2 := by
  have hs : b+1 ∣ (a+b)^2 := (dvd_mul_left (b+1) (a+1)).trans h
  have hs' : (b : ℤ)+1 ∣ ((a : ℤ)+b)^2 := by exact_mod_cast hs
  have hrewrite : ((a : ℤ)-1)^2 =
      ((a : ℤ)+b)^2 - ((b : ℤ)+1)*(2*(a : ℤ)+b-1) := by ring
  rw [hrewrite]
  exact dvd_sub hs' (dvd_mul_right _ _)

private theorem odd_sum_square_conflict {u v : ℕ}
    (huv : Odd (u+v)) (h4 : (u+v)^2 = 4*((u+1)*(v+1))) : False := by
  have ho : Odd ((u+v)^2) := huv.pow
  have he : Even ((u+v)^2) := by
    refine ⟨2*((u+1)*(v+1)), ?_⟩
    rw [h4]
    ring
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := he
  omega

private theorem odd_second_pair {a c m : ℕ} (hm : Odd m)
    (hac : Nat.Coprime a c)
    (h4 : (c+m*a)^2 = 4*((c+1)*(m*a+1))) : Odd c ∧ Odd (m*a) := by
  rcases Nat.even_or_odd c with hcE | hcO
  · have haO : Odd a := by
      rcases Nat.even_or_odd a with haE | haO
      · change Nat.gcd a c = 1 at hac
        obtain ⟨u,hu⟩ := haE
        obtain ⟨v,hv⟩ := hcE
        have h2a : 2 ∣ a := ⟨u, by omega⟩
        have h2c : 2 ∣ c := ⟨v, by omega⟩
        have hdiv : 2 ∣ Nat.gcd a c := Nat.dvd_gcd h2a h2c
        rw [hac] at hdiv
        norm_num at hdiv
      · exact haO
    have hmaO : Odd (m*a) := hm.mul haO
    have hsum : Odd (c+m*a) := by
      obtain ⟨u,hu⟩ := hcE
      obtain ⟨v,hv⟩ := hmaO
      exact ⟨u+v, by omega⟩
    exact (odd_sum_square_conflict hsum h4).elim
  · have hmaO : Odd (m*a) := by
      rcases Nat.even_or_odd (m*a) with hmaE | hmaO
      · have hsum : Odd (c+m*a) := by
          obtain ⟨u,hu⟩ := hcO
          obtain ⟨v,hv⟩ := hmaE
          exact ⟨u+v, by omega⟩
        exact (odd_sum_square_conflict hsum h4).elim
      · exact hmaO
    exact ⟨hcO,hmaO⟩

private theorem odd_square_mod_eight {t : ℕ} (ht : Odd t) : t^2 % 8 = 1 := by
  obtain ⟨k,hk⟩ := ht
  have hk' : t = 2*k+1 := by omega
  rcases Nat.even_or_odd k with hke | hko
  · obtain ⟨j,hj⟩ := hke
    have hj' : k = 2*j := by omega
    rw [hk',hj']
    have heq : (2*(2*j)+1)^2 = 8*(2*j^2+j)+1 := by ring
    rw [heq]
    omega
  · obtain ⟨j,hj⟩ := hko
    have hj' : k = 2*j+1 := by omega
    rw [hk',hj']
    have heq : (2*(2*j+1)+1)^2 = 8*(2*j^2+3*j+1)+1 := by ring
    rw [heq]
    omega

private theorem twice_square_mod_eight_of_even {t : ℕ} (ht : Even t) :
    2*t^2 % 8 = 0 := by
  obtain ⟨k,hk⟩ := ht
  have hk' : t = 2*k := by omega
  rw [hk']
  have heq : 2*(2*k)^2 = 8*k^2 := by ring
  rw [heq]
  omega

private theorem odd_parameter_residues {a c m t : ℕ}
    (htc : c+1 = 2*t^2) (htma : m*a+1 = 2*(t+1)^2) (ht : Odd t) :
    c % 8 = 1 ∧ (m*a) % 8 = 7 := by
  have hcmodEq := congrArg (fun n : ℕ => n % 8) htc
  have hcplus : (c+1) % 8 = 2 := by
    simpa [Nat.add_mod, Nat.mul_mod, odd_square_mod_eight ht] using hcmodEq
  have hsucc : Even (t+1) := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨k+1, by omega⟩
  have hmaModEq := congrArg (fun n : ℕ => n % 8) htma
  have hmaplus : (m*a+1) % 8 = 0 := by
    simpa [Nat.add_mod, twice_square_mod_eight_of_even hsucc] using hmaModEq
  constructor <;> omega

private theorem even_parameter_residues {a c m t : ℕ}
    (htc : c+1 = 2*t^2) (htma : m*a+1 = 2*(t+1)^2) (ht : Even t) :
    c % 8 = 7 ∧ (m*a) % 8 = 1 := by
  have hcmodEq := congrArg (fun n : ℕ => n % 8) htc
  have hcplus : (c+1) % 8 = 0 := by
    simpa [Nat.add_mod, twice_square_mod_eight_of_even ht] using hcmodEq
  have hsucc : Odd (t+1) := by
    obtain ⟨k,hk⟩ := ht
    exact ⟨k, by omega⟩
  have hmaModEq := congrArg (fun n : ℕ => n % 8) htma
  have hmaplus : (m*a+1) % 8 = 2 := by
    simpa [Nat.add_mod, Nat.mul_mod, odd_square_mod_eight hsucc] using hmaModEq
  constructor <;> omega

private theorem first_quotient_ge_sixteen {a c m p t : ℕ}
    (ha : 3 ≤ a) (hm : 21 ≤ m) (htc : c+1 = 2*t^2)
    (htma : m*a+1 = 2*(t+1)^2)
    (hfirst : (a+m*c)^2 = p*((a+1)*(m*c+1))) : 16 ≤ p := by
  have hmaNat : 63 ≤ m*a := by
    calc
      63 = 21*3 := by norm_num
      _ ≤ m*3 := Nat.mul_le_mul_right 3 hm
      _ ≤ m*a := Nat.mul_le_mul_left m ha
  have ht5 : 5 ≤ t := by
    by_contra h
    have ht4 : t ≤ 4 := by omega
    nlinarith [hmaNat, htma]
  have hmZ : (21 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have htZ : (5 : ℤ) ≤ t := by exact_mod_cast ht5
  have htcZ : (c : ℤ)+1 = 2*(t : ℤ)^2 := by exact_mod_cast htc
  have htmaZ : (m : ℤ)*(a : ℤ)+1 = 2*((t : ℤ)+1)^2 := by
    exact_mod_cast htma
  have hca2 : (m : ℤ)*(a : ℤ) ≤ 2*c := by
    nlinarith [sq_nonneg ((t : ℤ)-5)]
  have hmSq : 441 ≤ (m : ℤ)^2 := by nlinarith
  have hprod : 441*a ≤ 2*(m : ℤ)*c := by
    calc
      441*a ≤ (m : ℤ)^2*a := mul_le_mul_of_nonneg_right hmSq (by positivity)
      _ = (m : ℤ)*((m : ℤ)*a) := by ring
      _ ≤ (m : ℤ)*(2*c) := mul_le_mul_of_nonneg_left hca2 (by positivity)
      _ = 2*(m : ℤ)*c := by ring
  have hbound : 32*((a : ℤ)+1) ≤ (m : ℤ)*c := by nlinarith [hprod, haZ]
  have hden : 16*((a : ℤ)+1)*((m : ℤ)*c+1) ≤ ((m : ℤ)*c)^2 := by
    have hplus : (m : ℤ)*c+1 ≤ 2*((m : ℤ)*c) := by omega
    have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℤ) ≤ (m : ℤ)*c)
    calc
      _ ≤ 16*((a : ℤ)+1)*(2*((m : ℤ)*c)) :=
        mul_le_mul_of_nonneg_left hplus (by positivity)
      _ = 32*((a : ℤ)+1)*((m : ℤ)*c) := by ring
      _ ≤ ((m : ℤ)*c)^2 := by nlinarith [hmul]
  have hnum : 16*((a : ℤ)+1)*((m : ℤ)*c+1) ≤
      ((a : ℤ)+(m : ℤ)*c)^2 := by nlinarith [hden]
  have hfirstZ : ((a : ℤ)+(m : ℤ)*c)^2 =
      (p : ℤ)*(((a : ℤ)+1)*((m : ℤ)*c+1)) := by exact_mod_cast hfirst
  have hmul : 16*(((a : ℤ)+1)*((m : ℤ)*c+1)) ≤
      (p : ℤ)*(((a : ℤ)+1)*((m : ℤ)*c+1)) := by
    rw [← hfirstZ]
    nlinarith [hnum]
  have hpZ : (16 : ℤ) ≤ p :=
    le_of_mul_le_mul_right hmul (by positivity : (0 : ℤ) <
      (((a : ℤ)+1)*((m : ℤ)*c+1)))
  exact_mod_cast hpZ

end CrystalQuotientFour

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1

open Arxiv.«1601.03081»
open CrystalQuotientFour


def H1 : Prop :=
  ∀ a c m p t : ℕ, a < c → 21 ≤ m → Odd m → a.Coprime c →
    c ≤ m*a → 3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = 4*((c+1)*(m*a+1)) →
    c+1 = 2*t^2 → m*a+1 = 2*(t+1)^2 → Nat.Coprime c (m*a) →
    (∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
      ell % 8 = 1 ∨ ell % 8 = 7) →
    ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2 → 16 ≤ p →
    c % 8 = 1 ∧ (m*a) % 8 = 7 → Odd t → False


def H2 : Prop :=
  ∀ a c m p t : ℕ, a < c → 21 ≤ m → Odd m → a.Coprime c →
    c ≤ m*a → 3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = 4*((c+1)*(m*a+1)) →
    c+1 = 2*t^2 → m*a+1 = 2*(t+1)^2 → Nat.Coprime c (m*a) →
    (∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
      ell % 8 = 1 ∨ ell % 8 = 7) →
    ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2 → 16 ≤ p →
    c % 8 = 7 ∧ (m*a) % 8 = 1 → Even t → False

theorem main : H1 → H2 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H1 := by
  intro hodd heven a c m p q hm hmo hcop hac hca ha hc hfirst hsecond hq4
  by_cases heq : a = c
  · subst c
    have hden : 0 < (a+1)*(m*a+1) := by positivity
    have hmul : p*((a+1)*(m*a+1)) = q*((a+1)*(m*a+1)) := by
      calc
        _ = (a+m*a)^2 := hfirst.symm
        _ = q*((a+1)*(m*a+1)) := hsecond
    exact Nat.eq_of_mul_eq_mul_right hden hmul
  · have hac' : a < c := lt_of_le_of_ne hac heq
    have hq : (c+m*a)^2 = 4*((c+1)*(m*a+1)) := by
      simpa [hq4] using hsecond
    have hoddPair := odd_second_pair hmo hcop hq
    obtain ⟨t,htc,htma⟩ := consecutive_squares hoddPair.1 hoddPair.2
      hca hq
    have hcopma := coprime_of_quotient_four hoddPair.1 hq
    have hdivFirst : (a+1)*(m*c+1) ∣ (a+m*c)^2 :=
      ⟨p, by rw [hfirst]; ring⟩
    have hnormalized := largeComponent_dvd a (m*c) hdivFirst
    have hp16 := first_quotient_ge_sixteen ha hm htc htma hfirst
    have hprime : ∀ ell : ℕ, ell.Prime → ell ∣ m ∨ ell ∣ c ∨ ell ∣ (m*a) →
        ell % 8 = 1 ∨ ell % 8 = 7 := by
      intro ell hp hdiv
      apply prime_mod_eight_of_quotient_four hoddPair.1 hoddPair.2
        hca hq hp
      rcases hdiv with hmdiv | hcdiv | hmadiv
      · exact Or.inr (dvd_mul_of_dvd_left hmdiv a)
      · exact Or.inl hcdiv
      · exact Or.inr hmadiv
    rcases Nat.even_or_odd t with htE | htO
    · have hres := even_parameter_residues htc htma htE
      exact (heven a c m p t hac' hm hmo hcop hca ha hc hfirst hq htc htma
        hcopma hprime hnormalized hp16 hres htE).elim
    · have hres := odd_parameter_residues htc htma htO
      exact (hodd a c m p t hac' hm hmo hcop hca ha hc hfirst hq htc htma
        hcopma hprime hnormalized hp16 hres htO).elim

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1



namespace OMA.CrystalQ4Odd

def chk (m t : ℕ) : Bool :=
  !(decide (21 ≤ m) && decide ((2*t^2+4*t+1) % m = 0) && decide (3*m ≤ 2*t^2+4*t+1) &&
    decide (((2*t^2+4*t+1)/m - 1)^2 % (2*m*t^2 - m + 1) = 0))

lemma fin_all : (List.range 38).all (fun m => (List.range 148).all (fun t => chk m t)) = true := by
  decide +kernel

lemma fin_check (m t : ℕ) (hm38 : m < 38) (ht : t < 148) (hm : 21 ≤ m)
    (hd : m ∣ 2*t^2+4*t+1) (h3 : 3*m ≤ 2*t^2+4*t+1)
    (hX : (2*m*t^2 - m + 1) ∣ ((2*t^2+4*t+1)/m - 1)^2) : False := by
  have h := fin_all
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range.mpr hm38)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_range.mpr ht)
  simp only [chk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact h2 hm
  · exact h2 (Nat.mod_eq_zero_of_dvd hd)
  · exact h2 h3
  · exact h2 (Nat.mod_eq_zero_of_dvd hX)

set_option maxHeartbeats 1600000 in

theorem core_int (M T A C : ℤ) (hM21 : 21 ≤ M) (hT2 : 2 ≤ T) (hA3 : 3 ≤ A) (hAC : A + 1 ≤ C)
    (hC : C = 2*T^2 - 1) (hMA : M*A = 2*T^2 + 4*T + 1)
    (hdiv : (M*C + 1) ∣ (A-1)^2) : T < 4*(M-1) ∧ M ≤ 37 := by
  have hM0 : (0:ℤ) ≤ M := by linarith
  have hT0 : (0:ℤ) ≤ T := by linarith
  have hXeq : M*C + 1 = 2*M*T^2 - M + 1 := by rw [hC]; ring
  rw [hXeq] at hdiv
  have hXpos : 0 < 2*M*T^2 - M + 1 := by nlinarith [mul_nonneg hM0 (sq_nonneg T)]
  have hY : M^2*(A-1) = (2*M*T^2 - M + 1) + (4*M*T - (M-1)^2) := by
    linear_combination M * hMA
  have hdY : (2*M*T^2 - M + 1) ∣ (4*M*T - (M-1)^2)^2 := by
    have h1 : (4*M*T - (M-1)^2)^2 = M^4*(A-1)^2
        - (2*M*T^2 - M + 1)*(2*M^2*(A-1) - (2*M*T^2 - M + 1)) := by
      have : 4*M*T - (M-1)^2 = M^2*(A-1) - (2*M*T^2 - M + 1) := by linarith
      rw [this]; ring
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
  have hYZ : (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3)
      = 8*M*(2*M*T^2 - M + 1) - (4*M*T - (M-1)^2)^2 := by ring
  have hdZ : (2*M*T^2 - M + 1) ∣ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
    rw [hYZ]; exact dvd_sub (dvd_mul_left _ _) hdY
  obtain ⟨w, hw⟩ := hdZ
  have hw1 : w + 1 = M * ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) := by
    linear_combination (-1 : ℤ) * hw
  have hTlt : T < 4*(M-1) := by
    by_contra hcon
    have hcon' : 4*(M-1) ≤ T := not_lt.mp hcon
    have hM1pos : (0:ℤ) < M - 1 := by linarith
    rcases le_or_gt 1 ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) with h1 | h0
    · have hwge : M - 1 ≤ w := by
        have := mul_le_mul_of_nonneg_left h1 hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*(M-1) ≤ (2*M*T^2 - M + 1)*w :=
        mul_le_mul_of_nonneg_left hwge hXpos.le
      have h3 : (M-1)*(2*M*T^2 - M + 1) ≤ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
        rw [hw]; linarith
      have hZX := le_of_mul_le_mul_left h3 hM1pos
      have h4 := mul_nonneg (mul_nonneg hM0 hT0) (sub_nonneg.2 hcon')
      have h5 : (0:ℤ) < (M-1)^3 := by positivity
      nlinarith [h4, h5]
    · have hwle : w ≤ -1 := by
        have h0' : (M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w ≤ 0 := by linarith
        have := mul_le_mul_of_nonneg_left h0' hM0
        linarith
      have h2 : (2*M*T^2 - M + 1)*w ≤ (2*M*T^2 - M + 1)*(-1) :=
        mul_le_mul_of_nonneg_left hwle hXpos.le
      have hZneg : 8*M*(M-1)*T - 8*M - (M-1)^3 < 0 := by
        by_contra hz
        have hz' : 0 ≤ 8*M*(M-1)*T - 8*M - (M-1)^3 := not_lt.mp hz
        have := mul_nonneg hM1pos.le hz'
        linarith
      have h4 := mul_nonneg (mul_nonneg hM0 hM1pos.le) (sub_nonneg.2 hcon')
      have h400 : (400:ℤ) ≤ (M-1)^2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h400 (by linarith : (0:ℤ) ≤ 31*M+1)
      nlinarith [h4, h5]
  refine ⟨hTlt, ?_⟩
  by_contra hcon
  have hM38 : 38 ≤ M := by omega
  have hA1 : 0 < A - 1 := by linarith
  have hXle : 2*M*T^2 - M + 1 ≤ (A-1)^2 := Int.le_of_dvd (by positivity) hdiv
  have hN : M*(A-1) = 2*T^2+4*T+1-M := by linear_combination hMA
  have hNpos : 0 < 2*T^2+4*T+1-M := by rw [← hN]; exact mul_pos (by linarith) hA1
  have h1 : M^2 * (2*M*T^2 - M + 1) ≤ (2*T^2+4*T+1-M)^2 := by
    rw [← hN, mul_pow]
    exact mul_le_mul_of_nonneg_left hXle (sq_nonneg M)
  have h2 : (2*T^2+4*T+1-M)^2 ≤ (2*T*(T+2))^2 := by
    apply pow_le_pow_left₀ hNpos.le; nlinarith
  have h3 : (T+2)^2 ≤ (4*M-3)^2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hT2pos : 0 < T^2 := by positivity
  have h3' : (2*T*(T+2))^2 ≤ 4*T^2*(4*M-3)^2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℤ) ≤ 4*T^2)
    nlinarith [this]
  have h4 : M^3*(2*T^2-1) ≤ M^2 * (2*M*T^2 - M + 1) := by
    have h4e : M^2 * (2*M*T^2 - M + 1) - M^3*(2*T^2-1) = M^2 := by ring
    linarith [sq_nonneg M]
  have h5 : 7*T^2 ≤ 4*(2*T^2 - 1) := by nlinarith
  have hM3 : (0:ℤ) < M^3 := by positivity
  have h7 : 7*M^3*T^2 ≤ 4*(M^3*(2*T^2-1)) := by
    have := mul_le_mul_of_nonneg_left h5 hM3.le
    nlinarith [this]
  have key : 7*M^3*T^2 ≤ 16*T^2*(4*M-3)^2 := by linarith
  have h6 : 16*(4*M-3)^2 < 7*M^3 := by nlinarith [mul_le_mul_of_nonneg_right hM38 (sq_nonneg M)]
  have := mul_pos (sub_pos.2 h6) hT2pos
  nlinarith [this]


theorem core (a c m t : ℕ) (hac : a < c) (hm : 21 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hct : c+1 = 2*t^2) (hmat : m*a+1 = 2*(t+1)^2)
    (hdiv : ((m*c : ℤ)+1) ∣ ((a : ℤ)-1)^2) : False := by
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    interval_cases t <;> omega
  have hC : (c : ℤ) = 2*(t:ℤ)^2 - 1 := by
    have : ((c+1 : ℕ) : ℤ) = ((2*t^2 : ℕ) : ℤ) := by rw [hct]
    push_cast at this; linarith
  have hMA : (m : ℤ)*(a : ℤ) = 2*(t:ℤ)^2 + 4*(t:ℤ) + 1 := by
    have : ((m*a+1 : ℕ) : ℤ) = ((2*(t+1)^2 : ℕ) : ℤ) := by rw [hmat]
    push_cast at this; linarith
  obtain ⟨hT, hM⟩ := core_int (m:ℤ) (t:ℤ) (a:ℤ) (c:ℤ) (by exact_mod_cast hm)
    (by exact_mod_cast ht2) (by exact_mod_cast ha) (by exact_mod_cast hac) hC hMA hdiv
  have hm38 : m < 38 := by omega
  have ht148 : t < 148 := by omega
  have hnat : m * a = 2*t^2+4*t+1 := by nlinarith
  have hdvd : m ∣ 2*t^2+4*t+1 := ⟨a, hnat.symm⟩
  have hadiv : (2*t^2+4*t+1)/m = a := by rw [← hnat]; exact Nat.mul_div_cancel_left a (by omega)
  have h3m : 3*m ≤ 2*t^2+4*t+1 := by rw [← hnat]; nlinarith
  apply fin_check m t hm38 ht148 hm hdvd h3m
  rw [hadiv]
  have hle : m ≤ 2*m*t^2 := by nlinarith [Nat.pos_of_ne_zero (by omega : t ≠ 0)]
  have hcast : ((2*m*t^2 - m + 1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ) + 1 := by
    rw [hC]; push_cast [Nat.cast_sub hle]; ring
  have hcast2 : (((a-1)^2 : ℕ) : ℤ) = ((a:ℤ)-1)^2 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
  exact Int.natCast_dvd_natCast.mp (by rw [hcast, hcast2]; exact hdiv)

end OMA.CrystalQ4Odd


theorem h1_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a c m p t hac hm _ _ _ ha hc _ _ hct hmat _ _ hdiv _ _ _
  exact OMA.CrystalQ4Odd.core a c m t hac hm ha hc hct hmat hdiv






namespace CrystalFinite

lemma step1 (m s a w : ℤ) (h1 : m*a = 2*s^2 - 1)
    (hw : (a-1)^2 = (2*m*s^2 - 4*m*s + m + 1) * w) :
    ∃ j : ℤ, 8*m*s*(m-1)^2 - (m+1)^4 + 8*m*(m+1) = (2*m*s^2 - 4*m*s + m + 1) * j :=
  ⟨8*m - m^4*w + (2*m*s^2 - 4*m*s + m + 1) + 2*(4*m*s - (m+1)^2), by
    linear_combination (-m^4) * hw
      + m*(m^2*(a-1) + (2*m*s^2 - 4*m*s + m + 1) + (4*m*s - (m+1)^2)) * h1⟩

lemma key (m s a : ℤ) (hm : 21 ≤ m) (h1 : m*a = 2*s^2 - 1)
    (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : s ≤ 4*m := by
  by_contra hlt0
  have hlt : 4*m < s := not_le.mp hlt0
  obtain ⟨w, hw⟩ := hdiv
  obtain ⟨j, hR⟩ := step1 m s a w h1 hw
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hm1 : (0:ℤ) ≤ m - 1 := by linarith
  have hs0 : (0:ℤ) ≤ s := by linarith
  have hms : (0:ℤ) ≤ m*s := mul_nonneg hm0 hs0
  have p2 : (0:ℤ) ≤ m*s*(s-2) := mul_nonneg hms (by linarith)
  have hD : (0:ℤ) < 2*m*s^2 - 4*m*s + m + 1 := by linarith [p2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, j + 1 = m * k :=
    ⟨(8*s*(m-1)^2 + 8*(m+1) - (m^3+4*m^2+6*m+4)) - j*(2*s^2 - 4*s + 1), by
      linear_combination (-1 : ℤ) * hR⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · have hmk : m * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 hk0
    have hj : j ≤ -1 := by linarith
    have hB : (2*m*s^2 - 4*m*s + m + 1) * j ≤ (2*m*s^2 - 4*m*s + m + 1) * (-1) :=
      mul_le_mul_of_nonneg_left hj hD.le
    have p1 : (0:ℤ) ≤ m*(m-1)^2*(s-m) :=
      mul_nonneg (mul_nonneg hm0 (sq_nonneg (m-1))) (by linarith)
    have h3 : (m+1)^2 ≤ 2*(m*(m-1)) := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) hm0]
    have h4 : (m+1)^2*(m+1)^2 ≤ (2*(m*(m-1)))*(2*(m*(m-1))) :=
      mul_le_mul h3 h3 (sq_nonneg (m+1))
        (mul_nonneg (by norm_num) (mul_nonneg hm0 hm1))
    linarith [hR, hB, p1, p2, h4, sq_nonneg (m*(m-1)), sq_nonneg m, hm]
  · have hk1 : (1:ℤ) ≤ k := by omega
    have hmk : m * 1 ≤ m * k := mul_le_mul_of_nonneg_left hk1 hm0
    have hj : m - 1 ≤ j := by linarith
    have hA : (2*m*s^2 - 4*m*s + m + 1) * (m-1) ≤ (2*m*s^2 - 4*m*s + m + 1) * j :=
      mul_le_mul_of_nonneg_left hj hD.le
    have q1 : (0:ℤ) ≤ m*s*(m-1)*(s-(4*m-2)) :=
      mul_nonneg (mul_nonneg hms hm1) (by linarith)
    have ha : (484:ℤ) ≤ (m+1)^2 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) (show (0:ℤ) ≤ m + 23 by linarith)]
    have hb : 484 * (m+1)^2 ≤ (m+1)^2 * (m+1)^2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg (m+1))
    linarith [hR, hA, q1, hb, sq_nonneg m, hm]

lemma big (m s a : ℤ) (hm : 129 ≤ m) (hs0 : 0 ≤ s) (hs : s ≤ 4*m) (ha : 3 ≤ a)
    (h1 : m*a = 2*s^2 - 1) (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : False := by
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hma3 : m*3 ≤ m*a := mul_le_mul_of_nonneg_left ha hm0
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have hlt' : s ≤ 2 := by omega
    have h4 : s^2 ≤ 4 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ 2 - s by linarith) (show (0:ℤ) ≤ 2 + s by linarith)]
    linarith
  have hapos : (0:ℤ) < (a-1)^2 := pow_pos (by linarith) 2
  have hDle : 2*m*s^2 - 4*m*s + m + 1 ≤ (a-1)^2 := Int.le_of_dvd hapos hdiv
  have pa : (0:ℤ) ≤ (m-32)*s*(s-3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have pb : (0:ℤ) ≤ (m-96)*s := mul_nonneg (by linarith) (by linarith)
  have hDbig : 64*s^2 ≤ 2*m*s^2 - 4*m*s + m + 1 := by linarith [pa, pb]
  have h64 : m^2*(64*s^2) ≤ m^2*(2*m*s^2 - 4*m*s + m + 1) :=
    mul_le_mul_of_nonneg_left hDbig (sq_nonneg m)
  have hD2 : m^2*(2*m*s^2 - 4*m*s + m + 1) ≤ m^2*(a-1)^2 :=
    mul_le_mul_of_nonneg_left hDle (sq_nonneg m)
  have e : m^2*(a-1)^2 = (2*s^2-1-m)^2 := by
    linear_combination (m*a - m + (2*s^2 - 1 - m)) * h1
  have hpos : (0:ℤ) < (1+m)*(4*s^2-1-m) := mul_pos (by linarith) (by linarith)
  have hs2 : s^2 ≤ 16*m^2 := by
    linarith [mul_nonneg (show (0:ℤ) ≤ 4*m - s by linarith) (show (0:ℤ) ≤ 4*m + s by linarith)]
  have hs4 : s^2*s^2 ≤ s^2*(16*m^2) := mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)
  linarith [h64, hD2, e, hpos, hs4]

def chk (m t : ℕ) : Bool :=
  decide (¬ ((2*((t+1)*(t+1)) - 1) % m = 0 ∧ 3 ≤ (2*((t+1)*(t+1)) - 1)/m ∧
    (((2*((t+1)*(t+1)) - 1)/m - 1)*((2*((t+1)*(t+1)) - 1)/m - 1)) % (m*(2*(t*t) - 1) + 1) = 0))

def allT (m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => chk m n && allT m n

def allM : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n < 21) || allT n (4*n)) && allM n

lemma allT_sound (m : ℕ) : ∀ n, allT m n = true → ∀ t, t < n → chk m t = true := by
  intro n
  induction n with
  | zero => intro _ t ht; omega
  | succ n ih =>
    intro h t ht
    have h2 : (chk m n && allT m n) = true := h
    rw [Bool.and_eq_true] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | h'
    · exact ih h2.2 t h'
    · rw [h']; exact h2.1

lemma allM_sound : ∀ n, allM n = true → ∀ m, m < n → 21 ≤ m → allT m (4*m) = true := by
  intro n
  induction n with
  | zero => intro _ m hm _; omega
  | succ n ih =>
    intro h m hm h21
    have h2 : ((decide (n < 21) || allT n (4*n)) && allM n) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | h'
    · exact ih h2.2 m h' h21
    · subst h'
      rcases h2.1 with h3 | h3
      · omega
      · exact h3

lemma allM_ok : allM 129 = true := by decide +kernel

lemma core (a c m t : ℕ) (hm : 21 ≤ m) (ha : 3 ≤ a) (hc : c+1 = 2*t^2)
    (hma : m*a+1 = 2*(t+1)^2) (hdivZ : (m:ℤ)*(c:ℤ) + 1 ∣ ((a:ℤ)-1)^2) : False := by
  have hcz : (c:ℤ) + 1 = 2*(t:ℤ)^2 := by exact_mod_cast hc
  have hmaz : (m:ℤ)*a + 1 = 2*((t:ℤ)+1)^2 := by exact_mod_cast hma
  have hma' : (m:ℤ)*(a:ℤ) = 2*((t:ℤ)+1)^2 - 1 := by linarith
  have hdiv' : (2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1) ∣ ((a:ℤ)-1)^2 := by
    have e : 2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1 = (m:ℤ)*(c:ℤ) + 1 := by
      have hc2 : (c:ℤ) = 2*(t:ℤ)^2 - 1 := by linarith
      rw [hc2]; ring
    rw [e]; exact hdivZ
  have hs := key (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by exact_mod_cast hm) hma' hdiv'
  by_cases hm' : m ≤ 128
  · have ht : t < 4*m := by omega
    have h1 := allT_sound m (4*m) (allM_sound 129 allM_ok m (by omega) hm) t ht
    unfold chk at h1
    have h2 := of_decide_eq_true h1
    have hsq1 : (t+1)^2 = (t+1)*(t+1) := pow_two _
    have hsq0 : t^2 = t*t := pow_two _
    have e1 : 2*((t+1)*(t+1)) - 1 = m*a := by omega
    have e2 : 2*(t*t) - 1 = c := by omega
    have hmpos : 0 < m := by omega
    have hdn : m*c+1 ∣ (a-1)*(a-1) := by
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a:ℤ) - 1 := by omega
      have e3 : (((a-1)*(a-1) : ℕ) : ℤ) = ((a:ℤ)-1)^2 := by
        rw [Nat.cast_mul, ha1, pow_two]
      have e4 : ((m*c+1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ)+1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      apply Int.natCast_dvd_natCast.mp
      rw [e3, e4]; exact hdivZ
    refine h2 ⟨?_, ?_, ?_⟩
    · rw [e1]; exact Nat.mul_mod_right m a
    · rw [e1, Nat.mul_div_cancel_left a hmpos]; exact ha
    · rw [e1, e2, Nat.mul_div_cancel_left a hmpos]; exact Nat.mod_eq_zero_of_dvd hdn
  · exact big (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by omega) (by omega) hs (by omega) hma' hdiv'

end CrystalFinite


theorem h2_proved : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a c m p t hac hm hmo hcop hca ha hc hfirst hsecond hct hmat hcop2 hprime hdiv hp hres hte
  exact CrystalFinite.core a c m t hm ha hct hmat (by exact_mod_cast hdiv)

theorem proofH1 :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.main h1_proved h2_proved


end AsmChild1

namespace AsmChild2

-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H4.lean (lefttosolve main).
-- Credit: @MBimrose

/-! Self-contained proof of the step `Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2`
assembled from the merged sub-reduction `Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1` (H1..H4 all PROVED) by inlining
its body and the four merged step proofs, because proof modules cannot be imported
(`tools/oma_stage.lean` stages only `OMAReductions.R_*` / `OMAStatements.S_*`).
Statement and the composition `main h1 .. h4` are the merged reduction; no lemma is
re-proved or weakened. Assembled mechanically by a deterministic assembly script.
-/

-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H1.lean (lefttosolve main).
-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H2.lean (lefttosolve main).
-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H3.lean (lefttosolve main).
-- Builds on proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H4.lean (lefttosolve main).

-- Reduction Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1 of step Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2

/-!
# Odd crystal multipliers from 21 to 31, quotient at least five

The step keeps its statement and is split by the odd multiplier m: the
finite ranges 21 <= m <= 25, 27 <= m <= 29, m = 31, and m at least 33.
Each finite hypothesis is proved, at fixed m, by the same eliminant residue
tables that the parent reduction uses below 21 (Lean checks every residue).
The last hypothesis is the open remainder.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a c m p q : ℕ, 21 ≤ m → m ≤ 25 → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q → p = q

def H2 : Prop :=
  ∀ a c m p q : ℕ, 27 ≤ m → m ≤ 29 → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q → p = q

def H3 : Prop :=
  ∀ a c p q : ℕ, a.Coprime c → a ≤ c → c ≤ 31*a →
    3 ≤ a → 5 ≤ c →
    (a+31*c)^2 = p*((a+1)*(31*c+1)) →
    (c+31*a)^2 = q*((c+1)*(31*a+1)) → 5 ≤ q → p = q

def H4 : Prop :=
  ∀ a c m p q : ℕ, 33 ≤ m → Odd m → a.Coprime c → a ≤ c → c ≤ m*a →
    3 ≤ a → 5 ≤ c →
    (a+m*c)^2 = p*((a+1)*(m*c+1)) →
    (c+m*a)^2 = q*((c+1)*(m*a+1)) → 5 ≤ q → p = q

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 a c m p q hm ho hcop hac hca ha hc hf hg hq
  by_cases s25 : m ≤ 25
  · exact h1 a c m p q hm s25 ho hcop hac hca ha hc hf hg hq
  by_cases s29 : m ≤ 29
  · have hm27 : 27 ≤ m := by obtain ⟨k,hk⟩ := ho; omega
    exact h2 a c m p q hm27 s29 ho hcop hac hca ha hc hf hg hq
  by_cases s31 : m ≤ 31
  · have he : m = 31 := by obtain ⟨k,hk⟩ := ho; omega
    rw [he] at hca hf hg
    exact h3 a c p q hcop hac hca ha hc hf hg hq
  have hm33 : 33 ≤ m := by obtain ⟨k,hk⟩ := ho; omega
  exact h4 a c m p q hm33 ho hcop hac hca ha hc hf hg hq

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1

namespace Asm1

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1

/-!
# Odd crystal multipliers 21, 23, 25, quotient at least five

At fixed m the two quadratic equations eliminate c, leaving an integer polynomial in a
(the eliminant of the parent reduction). For every quotient pair with p different from q,
a table entry gives a modulus at which the eliminant has no root; Lean checks every residue.
Each row of moduli is stored in chunks of 32, so that looking one up stays cheap in the kernel.
-/

namespace OMA.CrystalOddMultipliers

private theorem quotient_bounds {m a c p q : ℕ} (hm : 5 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hac : a ≤ c) (hca : c ≤ m*a)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
    4 ≤ q ∧ q < m+3 ∧ q ≤ p ∧ p < m*m+3 := by
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (5 : ℤ) ≤ c := by exact_mod_cast hc
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hca' : (c : ℤ) ≤ m*a := by exact_mod_cast hca
  have hf' : ((a : ℤ) + m*c)^2 = p*((a+1)*(m*c+1)) := by exact_mod_cast hf
  have hg' : ((c : ℤ) + m*a)^2 = q*((c+1)*(m*a+1)) := by exact_mod_cast hg
  have hp0 : 0 < ((a : ℤ)+1)*(m*c+1) := by positivity
  have hq0 : 0 < ((c : ℤ)+1)*(m*a+1) := by positivity
  have ma : (15 : ℤ) ≤ m*a := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-5 by omega) (show 0 ≤ (a : ℤ)-3 by omega)]
  have qlo : (3 : ℤ)*((c+1)*(m*a+1)) < ((c : ℤ)+m*a)^2 := by
    nlinarith [sq_nonneg ((c : ℤ)-m*a),
      mul_nonneg (show 0 ≤ (c : ℤ)-5 by omega) (show 0 ≤ (m : ℤ)*a-3 by omega)]
  have qhi : ((c : ℤ)+m*a)^2 < ((m : ℤ)+3)*((c+1)*(m*a+1)) := by
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (c : ℤ) by omega)
    have ha2 := mul_le_mul_of_nonneg_left hac' (show 0 ≤ (m : ℤ)^2*a by positivity)
    have hsum : ((c : ℤ)+m*a)^2 ≤ ((m : ℤ)+3)*(m*a*c) := by nlinarith only [hc2,ha2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (c+1)*(m*a+1))
      (by positivity))
  have phi : ((a : ℤ)+m*c)^2 < ((m : ℤ)^2+3)*((a+1)*(m*c+1)) := by
    have hacm : (a : ℤ) ≤ m*c := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (c : ℤ) by omega)]
    have ha2 := mul_le_mul_of_nonneg_left hacm (show 0 ≤ (a : ℤ) by omega)
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (m : ℤ)^2*c by positivity)
    have hsum : ((a : ℤ)+m*c)^2 ≤ ((m : ℤ)^2+3)*(m*a*c) := by nlinarith only [ha2,hc2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (a+1)*(m*c+1))
      (by positivity))
  rw [hg'] at qlo qhi
  rw [hf'] at phi
  have hqp : q ≤ p := by
    let x : ℤ := a + m*c
    let y : ℤ := c + m*a
    let z : ℤ := m*a*c+1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hz : 0 < z := by dsimp [z]; positivity
    have hxy : y ≤ x := by
      dsimp [x,y]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (sub_nonneg.mpr hac')]
    have h1 : x^2 = (p : ℤ)*(z+x) := by dsimp [x,z]; linear_combination hf'
    have h2 : y^2 = (q : ℤ)*(z+y) := by dsimp [y,z]; linear_combination hg'
    have h : 0 ≤ x^2*(z+y)-y^2*(z+x) := by
      rw [show x^2*(z+y)-y^2*(z+x) = (x-y)*((x+y)*z+x*y) by ring]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    rw [h1,h2] at h
    have hh : (q : ℤ)*((z+x)*(z+y)) ≤ p*((z+x)*(z+y)) := by
      calc
        _ = q*(z+y)*(z+x) := by ring
        _ ≤ p*(z+x)*(z+y) := sub_nonneg.mp h
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hh (by positivity) : (q : ℤ) ≤ p)
  have hqlo : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right qlo hq0.le
  have hqhi : q < m+3 := by exact_mod_cast lt_of_mul_lt_mul_right qhi hq0.le
  have hphi : p < m*m+3 := by
    have hp' := lt_of_mul_lt_mul_right phi hp0.le
    rw [pow_two] at hp'
    exact_mod_cast hp'
  exact ⟨by omega, hqhi, hqp, hphi⟩

private def el_l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

private def el_v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

private def el_b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

private def el_d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

private def eliminant (m p q a : ℤ) : ℤ :=
  el_v m p q a ^ 2 - el_b m q a * el_v m p q a * el_l m p q a + el_d m q a * el_l m p q a ^ 2

private theorem eliminant_zero {m p q a c : ℤ}
    (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
    (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
  have hb : c^2 + el_b m q a*c + el_d m q a = 0 := by
    dsimp [el_b, el_d]
    linear_combination hg
  have hl : el_l m p q a*c + el_v m p q a = 0 := by
    dsimp [el_l, el_v]
    linear_combination hf - m^2 * hg
  have hv : el_v m p q a = -(el_l m p q a*c) := by linarith
  dsimp [eliminant]
  rw [hv]
  linear_combination (el_l m p q a)^2 * hb

private theorem eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
    eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
  have hl : el_l m p q a ≡ el_l m p q a' [ZMOD r] := by
    dsimp [el_l]
    exact (((h.mul_left _).add_right _).sub_right _)
  have hv : el_v m p q a ≡ el_v m p q a' [ZMOD r] := by
    dsimp [el_v]
    exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
  have hb : el_b m q a ≡ el_b m q a' [ZMOD r] := by
    dsimp [el_b]
    exact (h.mul_left _).sub_right _
  have hd : el_d m q a ≡ el_d m q a' [ZMOD r] := by
    dsimp [el_d]
    exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
  dsimp [eliminant]
  exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem excludes_sound {m p q r : ℕ} (hr : 0 < r)
    (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
  let residue := (a % (r : ℤ)).toNat
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  have hcast : (residue : ℤ) = a % (r : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
  have hlt : residue < r := by
    exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
  have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
  have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
      elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
    of_decide_eq_true hn
  -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
  have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
    intro hz
    apply hEl
    have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
        eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
      simp only [elimNatA, elimNatB, eliminant, el_v, el_b, el_d, el_l]
      push_cast
      ring
    have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
      rw [hsplit]
      exact hz
    have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
        (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
    rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
    exact_mod_cast hEm
  have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
    rw [hcast]
    exact (Int.mod_modEq a r).symm
  intro hz
  have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
  rw [hz, Int.zero_emod] at he
  exact hne he.symm




private def checkRow (m q : ℕ) (W : ℕ) : Bool :=
  (List.range' (q+1) (m*m+2-q)).all fun p =>
    let r := (W >>> (7 * (p - q - 1))) &&& 127
    decide (0 < r) && excludes m p q r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem multiplier_gen {m a c p q : ℕ} (hm : 5 ≤ m)
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ m*a) (hq : 5 ≤ q)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1)))
    (hrows : ∃ W : ℕ, checkRow m q W = true) : p = q := by
  obtain ⟨_, hqhi, hqp, hphi⟩ := quotient_bounds hm ha hc hac hca hf hg
  by_contra hn
  have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
  obtain ⟨mods, hmods⟩ := hrows
  have hpMem : p ∈ List.range' (q+1) (m*m+2-q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcheck := List.all_eq_true.mp hmods p hpMem
  simp only [Bool.and_eq_true] at hcheck
  exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
    (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_21 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 21*a) (hq : 5 ≤ q)
    (hf : (a + 21*c)^2 = p*((a+1)*(21*c+1)))
    (hg : (c + 21*a)^2 = q*((c+1)*(21*a+1))) : p = q := by
  have hqhi : q < 24 := (quotient_bounds (by decide : 5 ≤ 21) ha hc hac hca hf hg).2.1
  have rows : ∃ W : ℕ, checkRow 21 q W = true := by
    interval_cases q
    · exact ⟨0x3831a34193360c38d061c9830e1c1970e0ce87066c8832e34187260c391061c3833a1c18d0e0cd9f064c6830e6c1871a0c3870644383261c1911a0c691061c9830e441870e0c6870674383223419b3a0c38d061cd830e1c1910e0c8870634f83226c187360c393061c383361c1930e0de9306346830e44187220c38706443831a1c197220c69d061cb830e341870e0c98706443831a3419d260c391061c9830e1c18d0e0c8870634d8322441871a0c391061c383221c18d0e0c89b066d7830e4c1871a0c38706943831a1c1934a0c68d061c8830e341870e0c687066c383225c191260c38d061cb830e1c18d0e0d487063468326441871a0c39b061c383221c1970e0c89106746830e441874a0c387066c3831a1c197360c88d061c8830e341870e0c987064c383263418d220c393061c8830e1c18d0e0c88706446832e5c1871a0c397061c383361c19b0e0c691064cd830e74187220c387064c383221c19b260c68d061c9830e4c1870e0c8870634383224c18d220c393061c6830e1c19b, by decide +kernel⟩
    · exact ⟨0x706346831a4c1872e0c38d061c383221c18d0e0c993064c6830e4c1871a0c38706343831a1c18d220cb91061c6830e341870e0c6870644383223418d220c38d061c9830e1c18d0e0c687064488322341871a0c38d061c383261c1910e0c69b067c6830eec187360c3870634383261c1971a0c68d061c6830e441870e0c98706343832634197220c391061c6830e1c1910e0c88706346832234187260c39b061c3831a1c1910e0c89106349830e34187220c38706443831a1c19b1a0c693061c9830e341870e0c987064c3831a4c18d1a0c391061c8830e1c18d0e0c987063488322441871a0c39b061c383221c18d0e0c68d0634d830e4c1871a0c38706443831a1c193260ce8d061c8830e341870e0c68706343831a6c1916a0c38d061c6830e1c18d0e0c987066c6831a441871a0c393061c3831a1c18d0e0c89106446830e341871a0c3870644383221c18d2e0cd8d061c9830e4c1870e0c687064c383263418d1a0c38d061c8830e1c19f0e0c68706446832244187220c38d061c383, by decide +kernel⟩
    · exact ⟨0xe0c897066c8830e5c187220c387066c3831a1c18d220cb8d061cd830e341870e0c8870644383266c18d260c393061cd830e1c18d0e0c687064c68336441871a0c38d061c383221c19d0e0c6910644d830e6c1872e0c3870634383221c19b220d28d061c6830e5c1870e0c98706343833a6c18d360c391061c6830e1c1910e0c987065c6832234187360c391061c3831a1c1970e0c69106748830e34187360c387066c383221c1911a0c897061c9830e6c1870e0c8870634383365c18d1a0c393061c6830e1c1910e0cd8706449832644187220c39b061c3831a1c19b0e0c68d0634d830e341872e0c387066c383261c19b220c891061cb830e4c1870e0c88706343831a6c1a51a0c397061c6830e1c19b0e0c987064c8831a6c187220c391061c3831a1c18d0e0cd8d06448830e341871a0c38706ac383221c18d360d491061cd830e441870e0c687065c383224419b1a0c38d061c8830e1c1910e0c687065cb831a4c187360c38d061c3832e1c19b0e0cd8d065c6830e44187220c387, by decide +kernel⟩
    · exact ⟨0x1c1971a0cb9b061da830e341870e0cb87065c3831a6c19b1a0c39b061cb830e1c18d0e0cd87065cf834a5c1871a0c397061c3832e1c18d0e0ce8d0634d830e7c1871a0c387066c3833e1c197360cb8d061cd830e6c1870e0c687066c3831a7419d360c38d061cb830e1c19b0e0cb87065c6831a5c1872e0c39b061c3832e1c18d0e0cd9b066c6830e6c1871a0c3870674383361c18d2e0d297061cd830e741870e0c687066c383523418d360c38d061cb830e1c19b0e0c687065cd832ebc187360c38d061c3832e1c19b0e0c69f06746830e5c1872e0c38706343832e1c1a52e0c697061c6830e6c1870e0cd87063438336341974a0c39b061c6830e1c19f0e0cb870634b835634187360c3a5061c3831a1c1970e0cf9b065cd830e341872e0c387065c3831a1c19b1a0c697061cd830e341870e0cb87066c383365c1971a0c397061ce830e1c18d0e0cd870634b832e6c1871a0c39b061c383361c19d0e0cb8d06355830e5c1872e0c387065c3831a1c197520ce8d061cb830e34187, by decide +kernel⟩
    · exact ⟨0x3832e3418d260c393061cd830e1c19b0e0dd8706349831a4c187360c397061c383261c1930e0c6930634b830e5c1872e0c387065c3831a1c18d260c69f061c9830e341870e0cd8706343831abc19b2e0c39b061c6830e1c18d0e0c6870634d83266c1871a0c38d061c3831a1c18d0e0cb93066ce830e341871a0c38706343831a1c19b3e0c98d061c6830e341870e0c687064c383364c19d1a0c38d061c9830e1c18d0e0cd8706746832e341871a0c39b061c3832e1c1930e0c98d064c6830e6c1872e0c387067c383361c1931a0c98d061cb830e4c1870e0cd87065c383263418d2e0c397061cd830e1c1930e0c987064c6831a6c187360c393061c383261c1930e0c69706349830e7c187360c387064c3832e1c18d360c697061cb830e5c1870e0c98706343831aac18d260c393061c6830e1c1970e0c6870634b83566c187260c38d061c3831a1c18d0e0c697064ce830e341871a0c38706343831a1c197260c993061c6830e341870e0c68706343832e4c1931a0c38d061c683, by decide +kernel⟩
    · exact ⟨0x7064c883364c187360c39b061c383361c1910e0c991066cd830e44187220c3870644383221c193360c89b061cd830e441870e0c987066c3833e4419b220c391061c8830e1c1930e0c8870644d83226c187360c393061c383221c19b0e0cd9b06a49830e6c187220c3870644383361c19d360cd91061c8830e6c1870e0c8870674383226c191260c391061cd830e1c1bd0e0cd87066c8832244187220c39b061c383221c1910e0c8930644d830e6c187360c387064c3833a1c193260c99b061c8830e441870e0cf87064c3833644191220c39b061cd830e1c1930e0c8870644d833644187360c39b061c383261c1930e0c891066c8830e4c187220c3870644383221c191360cf9b061cd830e4c1870e0cd87066c3836a6c193220c391061c8830e1c19b0e0ce870644883226c187260c393061c383221c1910e0cd91064c9830e6c187360c387066c383221c19d220c993061c8830e441870e0c8870644383264c191260c39b061c8830e1c19d0e0c987064c8835644187220c391, by decide +kernel⟩
    · exact ⟨0xe0d29706346830e341871a0c3870644383521c18d2e0cb8d061c8830e6c1870e0c687066c3831a3418d1a0c38d061ce830e1c19b0e0c68706746832244187220c38d061c3832e1c18d0e0c68d06446830e5c1871a0c38706343832e1c1913e0c69b061c6830e441870e0c68706343833e3418d220c38d061c6830e1c1970e0d2870634b831a34187360c39b061c3831a1c1970e0c691065c6830e341873e0c38706443831a1c18d1a0c697061c8830e341870e0cd8706343832e341911a0c391061c6830e1c18d0e0c6870634883226c1871a0c38d061c3831a1c1910e0cb8d0634b830e341872e0c38706343831a1c19b220c68d061c6830e341870e0c88706443831a741ab1a0c397061c8830e1c18d0e0cb8706346831a341871a0c391061c383361c18d0e0c88d06455830e441871a0c38706443831a1c18d1a0c88d061cd830e341870e0c687066c3832e6c18d360c38d061cd830e1c18d0e0c687066c6831a5c1871a0c38d061c3833a1c1910e0c69106346830e44187, by decide +kernel⟩
    · exact ⟨0x1c18d260cb91061c9830e4c1870e0cd8706ac383225c1932e0c393061c8830e1c1910e0c687065c8831a441872e0c38d061c383261c1910e0c893064c8830e44187260c3870634383261c18d260c897061c6830e441870e0c887064c3832644197360c39d061c9830e1c19b0e0c687067cd833634187220c38d061c383261c1970e0cd910644d830e4c187220c3870634383221c1931a0c991061c6830e4c1870e0cb870644383224c193520c391061c8830e1c19b0e0cb87064c9832234187260c391061c383221c1930e0cb9706348830e4c187360c387065c383261c1911a0c993061c8830e6c1870e0c88706943831a441912e0c397061cb830e1c1910e0c887064c9835644187220c393061c383261c18d0e0c89b0634e830e441871a0c387064c383261c19b220c89b061c9830e5c1870e0c68706443831a4c19d220c38d061cb830e1c1970e0cb870644d83264c187260c391061c383221c18d0e0c991066c6830e4c1871a0c387065c383221c1912e0c991061c883, by decide +kernel⟩
    · exact ⟨0x3833a3419b1a0c38d061c6830e1c19b0e0c687064c883366c187260c38d061c3831a1c1910e0cd8d06346830e34187220c3870634383361c191360c69b061c6830e441870e0c88706ec3831a341931a0c39b061c9830e1c1910e0cd8706349831a34187220c393061c383221c18d0e0d48d0644d830e441871a0c38706443831a1c18d1a0c693061c8830e341870e0c6870644383364c191260c38d061cd830e1c18d0e0c6870634d831a6c1871a0c38d061c383361c1930e0c99306346830e4c187260c38706343831a1c18d360ce8d061c6830e341870e0c987064c3831a34193220c39b061cd830e1c18d0e0c687064468336341871a0c38d061c383521c18d0e0c89b0674d830e441871a0c3870634383261c1931a0c68d061c6830e4c1870e0c6870644383364418d260c38d061cd830e1c1930e0c88706346832634187360c391061c383261c1910e0c69106346830e6c187220c387066c3831a1c19b1a0cd91061cd830e341870e0d58706343831a3418d360c393, by decide +kernel⟩
    · exact ⟨0x7064cd831a441873e0c38d061c383361c1930e0c691066c9830e6c1872e0c3870634383221c18d220cf9b061c6830e941870e0c8870634383265c19b220c39f061c6830e1c1910e0c6870644b832634187220c38d061c3831a1c19b0e0c9910644d830e34187560c3870634383221c19d1a0c89b061c6830e6c1870e0c887064c383366c1931a0c397061c8830e1c1910e0cb87066c8832634187220c39d061c383361c1910e0c98d06348830e44187360c387066c383261c1911a0c891061cd830e441870e0c887064c3831a4c193360c393061cf830e1c1930e0cb8706ac9831a5c187220c39b061c383361c18d0e0cd9b06348830e5c1871a0c3870644383261c18d220d291061cd830e4c1870e0c68706443831a44197360c38d061cb830e1c1970e0c687066cd83224c187360c38d061c3835e1c18d0e0cb9d064c6830e5c1871a0c3870634383361c191220cd9b061c6830e6c1870e0c6870644383263419b260c38d061c9830e1c1910e0c887066ce833a34187, by decide +kernel⟩
    · exact ⟨0xe0c88d06446830e4c187220c387066c383261c18d3a0c68d061cb830e441870e0c987064c383363418d360c393061cd830e1c1910e0c68706346831a4c187360c38d061c383221c1970e0c691064c8830e44187260c38706343831a1c18d260c69b061c6830e341870e0c9870634383925c18d260c391061c6830e1c18d0e0c6870634b8322341871a0c38d061c3831a1c19b0e0c693065c9830e34187260c38706343831a1c1931a0cb8d061c6830e341870e0c8870634383227419b1a0c397061c6830e1c18d0e0cb87064468326341871a0c391061c3831a1c19b0e0c88d0634e830e34187360c387064c3835e1c1931a0c98d061cd830e4c1870e0cb87064c3831a4418d1a0c393061cb830e1c1910e0c887064c6831a74187260c39b061c383261c18d0e0c68d06348830e441871a0c38706a4383221c18d260c897061d7830e441870e0c68706343831a4c18d3a0c38d061c6830e1c1970e0c687065c9831a5c187260c38d061c3831a1c18d0e0c6970674683, by decide +kernel⟩
    · exact ⟨0x1c193220cd93061cd830e441870e0c88706443832e6c193260c391061cb830e1c1a50e0c987064c8832244187220c391061c383261c1910e0c8910644b830e5c1872e0c3870644383221c193360c997061cd830e441870e0c987065c383364c19d260c391061c8830e1c1910e0cb87065cd832244187260c397061c383261c1930e0c891066c8830e44187260c3870644383221c1912e0c893061c9830e6c1870e0c887066c383264c1972e0c391061c8830e1c1930e0cf87064cb832244187220c393061c3832e1c1930e0c8910644d830e5c1872e0c387064c383221c193220c991061cb830e5c1870e0c8870644383224c19b260c393061c8830e1c19d0e0c987065cb832e44187220c391061c383261c1930e0c89106448830e4c187360c387065c383221c191260cd97061c9830e4c1870e0c887065c3833644193260c397061c8830e1c1910e0c887065c983266c187220c393061c383361c1a50e0c99106448830e44187220c3870674383221c191220c893, by decide +kernel⟩
    · exact ⟨0x383563418d1a0c393061c6830e1c19b0e0c68706448831a5c187220c38d061c3831a1c1910e0c68d06449830e34187260c3870634383221c18d220c69b061c6830e441870e0c8870634383264c1911a0c391061c6830e1c19d0e0c68706348831a34187220c38d061c3831a1c1910e0cb8d06448830e34187360c38706343831a1c18d1a0c997061c6830e341870e0c887065c383264c19f1a0c391061c9830e1c18d0e0c6870644b831a341871a0c38d061c383261c1930e0c88d06348830e441872e0c3870634383361c18d1a0c88d061c6830e5c1870e0cb8706443831a6c193260c391061cd830e1c19b0e0c687064c6831a34187260c38d061c3832e1c18d0e0c89106348830e4c1871a0c3870634383221c18d1a0c991061c6830e441870e0c68706443831a4c18d260c38d061c8830e1c1910e0c687065c9833a34187360c38d061c3832e1c18d0e0c69106346830e441871a0c3870634383221c19b1a0c897061c6830e6c1870e0c68706343831a341af, by decide +kernel⟩
    · exact ⟨0x70634683364c1871a0c391061c383221c1af0e0cd91064c6830e6c1872e0c387064c3831a1c193260c98d061c8830e341870e0cb87066c383523418d520c39b061c8830e1c18d0e0c987066c683266c1871a0c3bb061c383261c1910e0c693065c9830e441872e0c387066c3832e1c197360c68d061cd830e441870e0c887063438326bc18d220c397061c6830e1c19d0e0cd8706346836a5c187220c393061c3831a1c19b0e0c69b0644b830e34187360c38706443831a1c19b3a0c991061cd830e341870e0d2870634383224c18d1a0c391061c6830e1c18d0e0cd87064c88322741871a0c397061c3831a1c1910e0c68d065c8830e34187260c3870674383361c191360d48d061da830e441870e0c987063438326441931a0c397061c6830e1c1930e0c887066c6831a44187360c393061c3831a1c1970e0c88d0674b830e34187220c3870644383261c18d220cda5061c9830e5c1870e0cd8706443832e5c18d1a0c391061de830e1c1970e0c687066cb83, by decide +kernel⟩
    · exact ⟨0xe0c68d06348830e4c1871a0c387066c3831a1c191360c98d061c8830e341870e0c68706343831a44191220c38d061c6830e1c18d0e0c88706446831a5c1871a0c393061c3831a1c18d0e0cd93065c6830e341871a0c387065c383261c18d220c88d061c9830e4c1870e0c68706443832e3418d1a0c38d061cb830e1c19b0e0c6870644683265c187220c38d061c383221c1910e0c68d06446830e6c187260c3870634383361c197220c691061c6830e441870e0c9870634383223418d260c39b061c6830e1c1910e0c98706348831a34187360c391061c3831a1c1910e0c69b066c8830e341872e0c38706443831a1c18d1a0c69b061c9830e341870e0cb87063438326441971a0c391061c6830e1c18d0e0c6870634d83225c1871a0c38d061c3831a1c1970e0c98d06349830e34187220c38706343831a1c197220c88d061c6830e341870e0cd8706443831a5c1931a0c391061cb830e1c18d0e0c987064c6831a341871a0c391061c383221c18d0e0c88d, by decide +kernel⟩
    · exact ⟨0x1c191260c99b061ce830e6c1870e0cb8706343831a441971a0c39b061c6830e1c1930e0c887066cb831a6c1872e0c393061c3831a1c18d0e0cf8d065c8830e341871a0c387065c3832e1c18d220cd9d061c8830e5c1870e0c687064438336bc1911a0c38d061c9830e1c19b0e0c687067cb831a4c1873a0c38d061c383221c1a90e0c98d064c6830e6c187360c3870634383361c18d220d293061c6830e7c1870e0cd8706443833a34191220c397061cb830e1c1910e0c6870644d831a34187360c38d061c383261c1970e0c9970694d830e441874a0c3870634383361c18d1a0c697061c6830e5c1870e0c987067c3832e5c19b220c393061c9830e1c1910e0c68706348832e34187260c38d061c383361c1910e0d29b0634b830e441872e0c38706343831a1c19b1a0c891061c6830e341870e0cf87065c3831a4c197360c393061d2830e1c18d0e0c987064c88326341871a0c397061c3832e1c18d0e0cb930634b830e5c1871a0c38706443832e1c19b, by decide +kernel⟩
    · exact ⟨0x3832234191220c39b061c6830e1c1970e0cb870634f833634187220c391061c3831a1c1930e0cb9b0644b830e34187360c387064c3831a1c19d1a0c693061c9830e341870e0c88706a43832e441931a0c39b061cf830e1c18d0e0c8870634883266c1871a0c393061c383361c1910e0cb8d06348830e44187220c387065c3831a1c1912e0c88d061cd830e341870e0c987064c3831a4c193260c3a5061cd830e1c18d0e0cd8706d46831a941871a0c397061c383221c18d0e0c997066c8830e5c1871a0c3870644383261c18d220cb8d061c8830e441870e0c6870644383225c18d2e0c38d061cd830e1c1930e0c687066c683224c1872e0c38d061c3833e1c1970e0c693065c6830e74187260c3870634383361c193220cb9f061c6830e5c1870e0cd870634383263418d220c391061c6830e1c1910e0c8870644d8322341872e0c391061c3831a1c19b0e0c697064ce830e34187220c387064c3833e1c1931a0c69b061cb830e4c1870e0cb870634383, by decide +kernel⟩
    · exact ⟨0x706446831a4c187260c393061c383361c1930e0c6910634d830e6c187220c387065c383221c18d360c691061c9830e4c1870e0c88706343831a4c18d220c393061c6830e1c1930e0c6870634883266c187220c38d061c3831a1c18d0e0c69306449830e341871a0c38706343831a1c19d260cd9b061c6830e341870e0c687063438326441911a0c38d061c6830e1c18d0e0c887066c88326341871a0c393061c3831a1c1910e0c98d06446830e34187220c38706443833e1c1911a0c98d061c9830e441870e0cf87064c38326341ab1a0c391061c9830e1c1930e0c98706446831a6c187360c39b061c383221c1930e0c98d06348830e4c187360c3870644383361c18d220c693061c8830e4c1870e0cd8706443831a6c18d360c391061c9830e1c1930e0c68706348831a44187260c38d061c383921c18d0e0c697064c9830e4c1871a0c38706343831a1c18d220c993061c6830e341870e0c6870634383264c193220c38d061c6830e1c18d0e0c687, by decide +kernel⟩
    · exact ⟨0xe0c89106449830e4c1872e0c3870644383221c193360cb97061c9830e6c1870e0c887064c3832644193220c391061c8830e1c1970e0c88706449832244187220c39b061c383261c19d0e0c89106448830e6c187220c387064c383221c191260c99b061c9830e4c1870e0c887064c3832e4c19b2e0c39d061c8830e1c1970e0c987066c8832644187220c39b061c383221c1910e0c89106448830e4c187260c387066c383221c191220c99b061c8830e441870e0c8870644383264c1913a0c397061c8830e1c19d0e0cd87065c9833e4c187220c391061c3832e1c1930e0cf9106448830e5c187360c3870644383221c191220cb93061cd830e4c1870e0c887064438326d419d220c391061c8830e1c1910e0cb870644d83225c187220c391061c383261c1970e0c99706448830e44187260c387064c383361c191220c897061cd830ea41870e0c8870644383265c193260c39d061cb830e1c1910e0d287066c8832e44187220c391061c3832e1c191, by decide +kernel⟩
  exact multiplier_gen (by decide : 5 ≤ 21) ha hc hac hca hq hf hg rows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_23 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 23*a) (hq : 5 ≤ q)
    (hf : (a + 23*c)^2 = p*((a+1)*(23*c+1)))
    (hg : (c + 23*a)^2 = q*((c+1)*(23*a+1))) : p = q := by
  have hqhi : q < 26 := (quotient_bounds (by decide : 5 ≤ 23) ha hc hac hca hf hg).2.1
  have rows : ∃ W : ℕ, checkRow 23 q W = true := by
    interval_cases q
    · exact ⟨0x893261429726342851a5c6850a448910a1468d1a1428d22442852eac8850a346930a1499322142971a3428522349850a449970a1468d1a1429322442852e4c6850a3488d0a14b97261428d1a342851a4c9850a449930a1468d22142b5227c28522346850a4c6910a1499d261428d1a3428526749850a4488d0a146931a14291224c2851a346850a34f910a14991221428d1a4c28522749850a7c68d0a1488d521429122442851a346850a448910a14e9f1a1428d2634285264c8850a3468d0a146913a142912e4c2851a34e850a5c8910a1528d1a1429f1a442852674b850a3468d0a14b9326142913a342851a446850a4c8970a1468d1a1428d26442853a4cf850a346910a149932e142911a3428522349850a448af0a1468d1a1429326442853e446850a3528d0a148932e1428d1a342851a4cb850a448910a1468d2614291224428526346850a4c6930a14b93221428d1a342852244b850a4498d0a146911a1429322442851a346850a348910a149933a1428d1a4c2854a7c9850a4468d0a1488d221429322742851a346850a4cb910a154971a1428d3e34285264c9850a3468d0a146932e14291225c2851a348850a4c9910a1498d1a142971a5c285225c9850a3468d0a148932614291, by decide +kernel⟩
    · exact ⟨0x1d2644397221cb91221c8910e4ce910e4c8876a454872244391224c397221cb91221c89f0e4489d0e449872644b8722443912e4c3913e1c8a9261c8930e448970e5c987225c8872e74391267c3912e1cb9d221cb910e4cbaf0e74987224c88726443972244397261cb97221c9910e5c8910e448873e4c8872e4439d224c391221c8912e1c9910e7c8910e457872244987224c397224c391221c89d6a1c8930e44bc70e44b87224498726a4391524439f261c8933a1c8930e4cb910e5c887264cb8752743913a443a9221c991221cb930ea49910e4c8876a4488722443973e44393221ce91261c8910e4489d0ed48872e44887227c39122ec3912e1cb915e1c8910e44b930e44987225c987225c391225c393261c89f221cb9d0e44b930e44b872e7c8872e4439f267439f261c897221cf910e4c8910e5ce872ea48873e443932244391221cb93221c9910e748970e448872244b8726443972244391521c8913a1c89d0e748930e4488722ecb87225c39126743912e1c891261d5930e44e910e4cf87225cf87224c3932e4439f221c997261c99f0e44b910e748872e44887524c3935244397221c991221c8910e5ce910e5c8872646387224439122f4393221cb91221c8930e4489d0e44e87, by decide +kernel⟩
    · exact ⟨0xe14385221c2870a1c8850e143a50a4428726148852e942910a4c3852e148870a1c2910e143850e5c2870a1c9853a143910a5c2932215285221c2930a4c3850e14b870a1c2872e143850e442910a1c88526148910a4c2970e14885221c2870a7c3850e143910a1c2872e14b850e742970a4498522149870a5c2970e14385561c2870a1cb850e143910a442872e14885265c2ab0a7438522148870a1c2910e143850e5c2870a1dd8522143970a442932214985221c2ab0a443850e148870a1c28756143850e442970a1c8853a148970a4c2970e14885261c2870a4c3850e143910a1c2872214b850e442930a4ce8522148870a442970e143853a1c2870a1ce850e143930a4c2872e148852e4c2930a7c3854a149870a1c2910e143850e442870a1d78522143930aa42932214885221c29f0a443850e149870a1c2873e143850e5c2910a1c8852e148970a4c2910e14985221c2870a4c3850e143910a1c28722149850eec2a50a4c8852214f870a442930e143854a1c2870a1c8850e143910a742872614885227c2910a4c38522163870a1c2910e143850e4c2870a1ce8522143a90a4c2972214b85261c2930a443850e14b870a1c2873a143850e5c2970a1c88522148910a5c2910e14985, by decide +kernel⟩
    · exact ⟨0x342870e148852e442870a343853e143930a1c28d0e146850e5c2870a5da851a143870a4c29126143852e1c28d0a1cb850e14b870abc2871a1438576442970a1c3851a1468d0a1c2910e148850e342870a4c38522143a50a1c28d1a148850e1c2910a446850e146870a4c2874a143851a1c28d0a1c8850e149930a342870e14b852e442870a343851a143910a1c2970e146850e342870a4c88522143870a3428d2e14385221c2910a1c6850e148870a942872e143851a342930a1c385261468d0a1c2a50e149850ea42870a3438522143910a1c2971a146850e1c2910a449850e146870a342872214385221c28d0a1c6850e1489d0a442870e14685265c2870a443851a1438d0a1c2970e149850e342870a34f8526143870a4428d1a14385261c2a50a1c8850e146870a4428722143851a3428d0a1c3854a148930a1c28d0e148850ea42870a4c3851a1439f0a1c2915e149850e1c28d0a5cf850e14f870a342871a143854a1c2930a1c6850e149910a442870e146851a342870b24385221438d0a1c28d0e148850e4c2870a346851a143870a4c2912e143851a1c2a50a1c8850e146870a342874a143852e4428d0a1c3852614f910a1c2970e146850e7c2870a4c385221438d0a1c291, by decide +kernel⟩
    · exact ⟨0x68d2644b915e5c6914a4c68d1aa529d3e5c88d22bcb8d1a3499f224c99d1a5cf911a346932245d973a35d93263468d225c897264469d3a7468d1a7c9932644b8d2e7488d1a34b91567ce931a4c8931a34691225c9932234f974a3468d264499d224469d2e4468d1a5cb9d224c88d264488d1a3489d264c9971a455911a34691265ce912e34f93263468d2274b91224c693227468d1a749912644e8d224498d1a34997925cb971a4c8931a346a53e4c8932634b9d2e3468d264c8912e7c691265c68d1aa489d225de8d224d28d1a34e933e4c9911a44f9f1a346932644b9d2e34997223468d2e448973a4c6933e9468d1a44f91264c88d3a5cf8d1a349a5567489d1a5c9911a3469d225cb932634b912e3468d22449932e446973a5c68d1a5c8973a4488d264c88d1a34e972e449911a948911a34691264cb974a348a5223468d225cf97225c693265c68d1a44b932244f8d4a44b8d1a34993225c89f1a448931a346b56a7499d26349915e3468d2e4c9913e5c6972e4c68d1a4ce912294b8d224c98d1a34b9126449931a44e9f1a34693264d29722348933a3468d3e5c8b54a74693264468d1a7c891264c98d2e94b8d1a3489322acf911a4ce931a346972e5d5912634997223468d, by decide +kernel⟩
    · exact ⟨0x72e342850e4c3850a1c6870a1469f0e1428d0e5c2851a1cb850a5c3910a1438d1a142871a1c2850e343850a346870a148872e142910e342852e1c6850a1c88d0a1438d0e142872e1c2851a7c3850a3439d0a14b8726142910e342850e349850a1c6870a1438d0e142933a1c2853a1c6850a4438d0a149871a142871a342850e4c3850a1c8870a146910e142970e44285261c6850a4c3970a1438d26142871a1c2850e743850a448870a14b871a1429d0e342851a1c6850a1c9970a143970e14287261c285225c3850a4438d0a14b872e142930e442850e348850a1ce870a143970e142935e1c285261c6850a3438d0a146872e1428722942850e743850a1c9870a14b8d0e142910e5c2853e1d7850a343a50a143932214287221c2850e443850a94b870a146871a1428d0e5c2851a1d2850a1c8970a143970e142871a1c2852e343850a943910a1468722142970e4c2850e4c6850a1cf870a143970e1428d1a1c2851a1d2850a343910a1468722142872e7c2850e343850a1c6870a1578d0e1428d0e5c285221ce850a4c38d0a143971a142872e1c2850e343850a34b870a14687261428d0e5c285221c8850a1c68d0a1438d0e142871a1c2851a343850a5c3930a149871a1429f, by decide +kernel⟩
    · exact ⟨0x1a5c38d221c3971a1d48d0e1c88d0e949870e348871a443871a343912e1c393221c88d0e1c6930e5cf870e5c6871a4438722443911a1c38d221cb8d0e1c8930e348870e7c6871a3438722743912e1c38d261c6970e1c88d0e446870e74687224c3871a4c38d221c38d1a1cb910e1cb910ea46870e34b874a4c387223438d221c3933a1c88d0e1c6910e446870e44b871a5c387263438d1a1c391221c89d0e1c6910e348870e4468722343872e343ab221c38d261c6a50e1c68d0e4c9870e4488722343871a44391521c3971a1c6910e1d4970e5c6870e348875634387227438d2e1c3911a1c68d0e1ce9f0e449870e348871a4438722343971a1c3971a1c9910e1c6910e34b870e346872e44387224c3911a1c38d5e1c9910e1c88d0e34b870e44e874a343871a443911a1c39d221c6930e1cb8d0e346870e5c98726443871a4438d3e1c3911a1d28d0e1c88d0eac8870e34e871aa43871a34391221c3912e1cb8d0e1c6910e748870e446871a4c3874a443931a1c38d3a1c88d0e1c9a90e348870e446871a34387225c3935e1c38d221c6970e1ce8d0e446870e5c68722443871b2438d221c38d1a1cb970e1c8930e4c6870e348873e443873a3438d261c397221c88d0e1c69f, by decide +kernel⟩
    · exact ⟨0x4428d0a5c9852e14b930a4428d1a148851a5c2970a4ce851a146970a342912e149854a3428d0abc6852e148910a9428d1a14b8526742910af48851a152910a4c29726164851a342910a3488522149c90a3428d2e1468522442910a446851a14f8d0a5c2913a148851a342930a4ce8526149910a342912214b852e742970a3468522146910a4429322146851a4c28d0a44885221488d0a3429d1a15285265c2910a34685221489d0a4c2a52614685224c2910a449853a1468d0a5c28d2214985224428d0a355851a14b930a442971a146852e342970aace85521468d0a4429122148853e4c28d0a5c98522148910a4428d1a14b851a5c29f0a44b851a146930a3429d26155853a3428d0a446853a149970a4c28d1a1488526442910a7c8851a14bab0a7429122148851a342910a34f852614b930a3428d2214685224c29d0a5c6851a1488d0a442912e14b851a342930a7c8852e148910a342972614f854a5c2910a3468522146910a4c2932e146851a4428d0a448852215d8d0a342971a1488522442910a346852614b930a4c291261468522742ab0a4cb852e1468d0a5c28d22149852e4c28d0a349851a14e910a442971a1468526342930a44885221468d0a442a52614b85, by decide +kernel⟩
    · exact ⟨0x685261c2970a348850e148870a442873e143851a342910a1cb85221488d0a342910e146851a5c2870a44385221438d0a1c29126157850e4428d0a446852e146870a342931a14385261c28d0a1c6850e146910a442871a14685225c28d0a34385221488d0a1c28d0e146850e942870a34e851a1438d0a4428d3e14685221c2970a5c8850e146870aac2872614385263428d0a1c8851a146910a4c2930e148851a342870a4438522143910a1c2911a148850e4428d0a4468522148870a3428d1a143851a1c2930a1c6850e149910a342872215e852e3429d0a343851a14b910a1c28d0e146850e342870a348851a1438d0a4429722146851a1c2910a348850e148870a342872e143851a5c2910a1c685261468d0a3429f0e149851a442870a4c38526143910a1c29f1a148850e4428d0a3468522146870a442911a14385261c28d0a1c9850e1488d0a5c2871a14685227c2a90a343851a14b8d0a1c28d0e146850e342870a448851a1438d0a4c28d2214885261c28d0a948850e146870a442871a143851a3428d0a1c88522146930a342910e149851a4c2870a443853e1439d0a1c28d1a14b850e742930a5c6851a148870a3428d26143852e1c2910a1c6850e14e910a4c287, by decide +kernel⟩
    · exact ⟨0x71a1c6930e343a90e346874a1c9873a4c38d0e5c38d561c6871a1ce8d0e4c38d0e749873a1c9871a343930e343931a1c6872e1c69d0e343930e34987521c6872e5c38d0e5c3931a1c9871a1d28d0e4c38d0e34b871a1c9871a343970e7439d261c687261c6970e3438d0e5c6873a1c687267c3930e4c38d1a1cb871a1c98d0e343930e349871a1d5871a5c3970e343972e1c6873e1ce8d0e7c38d0e4c687261c6871a4c38d0e7438d1a1c987261d7930e343930e352871a1c68726343930e3439d3e1c987861c68d0e7438d0e5c6871a1cb871a4c38d0e4c38d2e1c9871a1d7970e343970e4c687261c6874a343970e3438d2e1c687261c68d0e4c3970e4cf871a1c9871a5c38d0e343971a1ce871a1c9a50e4c39d0e346872e1c6872e3438d0e4c38d261c687261c69d0e5c38d0e4c9871a1ce873e343930e343931a1ce871a1c6930e343970e346872e1c98726a438d0e7438d3a1c6871a1c98d0e4c38d0e5c987b21cf871a3439d0e343a51a1c6872e1c6ab0e343930e35587261c6873a4c38d0e4c3931a1c9871a1c98d0e7438d0e34b871a1c9871a3439f0e4c3973a1c6873e1c6930e3438d0e5c687261c687265c39d0e4c38d1a1cb871a1cb8d0e343930e34b87, by decide +kernel⟩
    · exact ⟨0x4a4c3850a5c3970a1438d26142930e1c2850e346850a44b870a143871a1428d221c285221c6850a1ce8d0a146870e142873a442851a343850a1c3a50a1488d0e1429d0e4c2850e34f850a4c3870a143913e14291261c2850e1c6850a448870a146871a1428726d42851a1c3850a1c6910a14fab0e142870e5c28522343850a4c3970a1438d1a142910e1c2850e446850a34b870a143871a1428d221c2851a1c9850a1c9970a146870e142872e442853e343850a1c3910a1488d0e1429d0e342850e4c9850a443870a143911a142973a1c2850e1c6850a348870a146872e142871a44285261c3850a1c6930a1528d0e142870e4c28522343850a5c3930a143911a1428d0e1c2850e746850a349870a14387221428d221c2851a1d2850a1c8910a14e870e142871a742853a343850a1c38d0a148930e142930e342850e446850a443870a143971a1428d221c2850e1c8850a346870a14b8726142871a44285261c3850a1c6a50a1488d0e142870e5c285265c3850a3438d0a143911a1428d0e1c2850e5cb850a348870a14387221429d2e1c2854a1c8850a1c6910a14e870e142871a3428522743850a1c38d0a1469d0e142910e342850e446850a343870a14397221428d, by decide +kernel⟩
    · exact ⟨0x34b8d264498d2e4c69126446911aa4e931a5c88d3e4c98d22348912234f931a749911a7c69726446912234897263498d224cb8d3a4c69322446911a4d4931a44b8d265cf8d263489122349931a5c89d1a74693225c691223499d263498d3a4d28d2e4469122446971a4ce931a4c98d267488d22348912e34b931a449931a4c6912e446912234f9d263488d3a4c98d225c69122446931a5cb911a4c98d264498d22348932e3499f1aa499d1a4c693224469126349973e34f8d2e4d58d2644691224c6931a4c8971aa4b8d227488d223499326349911a74f931a44691224469726349932234e8d3e5c88d2244691264c6931a4499d1a5c98d2e4488d2234f9326348931a4ce931a4c691224469726349912e3498d264498d22446932e746931a4c9a91a4c88d224488d3a349973e349971a4cb911a44691225c69f523489d3a34b8d227488d22446932e4c6911a5cf9d1a4498d224488d26349972234e931a5c8931a44691264c6932e34b932e3498d2e4488d224c693264c6a51a7c9971a4c88d2244b8d26349912634b931a454911a4469f267c6932234993263488d224488d3e746932e446971a4c9911a4488d225c98d2e3489d2634f931a4c8911a446972e4c691, by decide +kernel⟩
    · exact ⟨0x38522149870a1c2930e143850e4c2870a1cb8522143b50a342932614685221c28d0a443850e148870a1c2871a143850e5c2910a1c9851a149910a442930e14985221c2870a343850e143910a1c28722146850e4428d0a449851a148870a442a90e143851a1c2870a1cb850e143910a3428722149852e442930a5c38522146870a1c28d0e143850e442870a1cb851a143930a342911a14885261c29f0a343850e148870a1c2873a143850e4c2910a1c985261488d0aa428d0e149851a1c2870a343850e143930a1c2873a146850e342910a4c6852e146870abc2910e14385221c2870a1c8850e143910a942871a148851a4c2910a3438522146870a1c2910e143850e442870a1c6852e1438d0a4c28d1a14885261c2910a4c3850e152870a1c28726143850e342910a1c88522146910a4c28d0e14685221c2870a443850e1438d0a1c2871a149850e342930a448853e148870a342930e143852e1c2870a1c6850e143910a4428722149851a4c28d0a443851a148870a1c2930e143850e342870a1c685221439f0a4429326146854a1c2970a443850e148870a1c28722143850e442cf0a1c9851a149930a342a50e146852e1c2870a443850e1438d0a1c2872214885, by decide +kernel⟩
    · exact ⟨0x2b0a1cb850e1468d0a342870e148853a742870a343851a143910a1c2910e146850e342870a44b8522143870a5c29d2e14385221c28d0a1c8850e14e870a5c2871a143851a5c2910a1c3851a1468d0a1c29f0e14b850e342870a743853a143910a1c28d1a148850e1c2970a5cf850e146870a442873a143851a1c28d0a1cb850e148910a342870e146852e5c2870a5c3851a1438d0a1c2970e157850e342870a4488522143870a3428d22143853a1c2910a1c6850e146870a442873e143851a3428d0a1c3853a1488d0a1c2910e14b850e7c2870a343853a143af0a1c29722146850e1c2970a5c8850e146870a342872e143852e1c28d0a1c6850e148970a7c2870e1468522342870a443853a1438d0a1c2910e14e850e442870a34b852e143870aac28d1a143851a1c29f0a1ce850e146870a3428722143852e3428d0a1c3852214b910a1c28d0e14b850e942870a443851a143970a1c2973e14b850e1c28d0a348850e14f870a342871a143852e1c2910a1c6850e1528d0a742870e152851a342870a5c3853e143910a1c28d0e148850e742870a346851a143870a442913a143851a1c28d0a1ce850e148870a342871a14385529429f0a1c3852214b910a1c29d, by decide +kernel⟩
    · exact ⟨0x224c997225c8932644897264c8914a44e972644b912e4c8912e4cb9122748973ebc8932274991224c99722449913a5ce913e449932244e932644893224c9ab225c89d2e448a5265c891264499f2644e913e5c891264cf91224c8932e4c8932294e9122a4b932244991264c991264499322454a54a44893224d493224c8933a448973a5c8913e449bb26449912694891264cb9122748a5264c893224c991224cf932244e912e5d2912644997224499d26448932294b9d22748932e44893264c8913a4499d5244b913a4c891265c991225c897264c8a5227cf91224cb9322449912e4cb912644bab2245493264489f224c997225c8932e448973a5c8912e44f932644e912e4c8912e94b91224c89d26748932274991224cb972244e91264cb9186449932244b93264489d225cb93229489d264489d26948912e452a53a449912e4c891264cf91224c8973a5c897224c99123249932244991264cb912e44b9f2244b935244893224cb93225c8976a44893265c891264499f26449913e5c8912ed4991224c893264c893224c9912274e9d2244991265c99126449972244e972e4489f224d593224c8932e4489326748912e44b932644991264c891265c991225c897, by decide +kernel⟩
    · exact ⟨0xbcba50a14b872e142872e5c2853a743850a1d2970a152970e142970e5c2852e76c850a7c3970a143af2e142972e1c2850e74b850a94f870a14b873a142973e5c285761ce850a1cbab0a14e9d0e142872e7c2852e5c3850a7c39d0a1559d3a1429d0e5c2850e5ce850a5d2870a143972e142bb3a1c2852e1cb850aacb970a14b872e142873e7428556ac3850a1ce970a14b970e142970e5c2853a94f850a5c39f0a143a92e1429d2e1c2850e5ce850a7ce870a14f8752142972e5c2855e1d7850a1cf9d0a152970e142872e942852e7c3850aa43970a152bb3a142970e5c2850e5cb850a5d2870a1439f3e1429d521c2852e1cb850a5cba50a14b872e142873a942852e5c3850a1cf970a14e970e142970ea428556ace850a743a50a143972e142a92e1c2850e94f850a7cb870a14f873a142973e5c2853a1cb850a1d2b50a14ba50e142872e5c2852e743850a5c39f0a15d9d2e142970e5c2850e5ce850a5d5870a143ab3a142972e1c2852e1cb850aacb9d0a14b873e142875e942854a5c3850a1cb970a154970e1429d0e7c2853a5cb850aac39d0a143a92e142a52e1c2850ea52850a5d4870a152872e142973a5c2852e1d5850a1d7970a14b9f0e14287, by decide +kernel⟩
    · exact ⟨0x3930e5c8873a1c8871a3438d0e7c3915e1c9871a1c68d0e5c3930e44987221c6871a343b50e443933e1c6871a1c6910e443970e448871a1c6872e443ab0e7c3971a1c6871a1cb910e4c3910e346871a1ce87225c3970e4438d1a1c687221c99d0e4438d0e34687221cb872e443930e3438d1a1c887261c8970e3438d0e34887261d787227438d0e343912e1cb87221cb8d0e3438d0e74887221c9871a3438d0e44397221cb873e1c68d0e343930ebc887521c6871a3439d0e5c391261c9871a1c68d0e443910e5dd871a1c6871a443910e4c393221c6871a1c9970e4439d0e446871a1c6872e443970e4c38d1a1c687221c8930e4c3910e346871a1c88726443910e3438d1a1cb87221cb910e7c38d0e34687221ce872e4438d0e3438d2e1c987261c8930e3438d0e44887221c8872e3438d0e34391221c887521c68d0e343910e5c987221c9871a3438d0e5c393221d5871a1c68d0e443910e44b872e1c6871a343910e44393221c6871a1c6910e4c3910e4c8871a1c6873a4c3910e7439f1a1c6871a1c8a50e4c3970e346871a1c88722443910e4438d1a1c6873a1c8910e4438d0e34687261c887265c3910e3438d1a1da873a1cf910e3438d0e35487, by decide +kernel⟩
    · exact ⟨0xd0a1c2912e14b850e1c28d0a348850e14b870a4c2871a143853e1c2910a1cb850e1468d0a442870e1468522442870ad43852e1438d0a1c28d0e148850e4c2870a5cf851a143870a4c2912214385221c28d0a1c8850e146870a442871a14385264428d0a1c3851a148930a1c2970e148850e342870a4438526143910a1c28d22149850e1c2910a4c6850e14f870a4428726143851a1c2930a1c9850e148910a342870e148852e342870a34385221439d0a1c2910e146850e4c2870a449854a143870a3429d22143851a1c2930a1c6850e14b870a342873e14385264c2970a1c3852e1468d0a1c2910e149850e442870a343852e143910a1c29f1a146850e1c29f0a34b850e146870a5c28722143853e1c28d0a1c8850e14b8d0a442870e1488526742870a5c3851a143910a1c2910e152850e342870a5c88522143870a4c28d1a143852e1c28d0a1c9850e14b870a442871a143851a342970a1c38586148910a1c28d0e148850e5c2870ad43851a143930a1c28d2214e850e1c2930a448850e149870a342874a143852e1c2910a1c6850e148930a4c2870e146851a4c2870a44385261438d0a1c2910e14b850e5c2870a3468522143870a3429d2e14385, by decide +kernel⟩
    · exact ⟨0x4a146910a4428d22146851a4c28d0a7ce851a1488d0a342971a14b8526342970a3468526148910a442973e146853e442970a5cb85221468d0a5c28d2e148851a4428d0a349851a14e930a342911a1468552342970a446853a1468d0a4429126148852e4428d0b248852e148ab0a7428d1a148851a942910a348851a146970a342912214685223428d0a5c6852e1488d0a4428d1a14b8522442910a748851a148930a5c2972e148851a342910a348854a146910a3428d2e14685224428d0aac6851a1498d0a742971a148851a342930a44f852214b910a342913a148852ebc29f0a3468522146910a5c28d26146851a4c28d0a449851a14f8d0a342931a14f8522342970a346852214b970a442a522146853a7c2910a448854a1468d0a4428d22149851a5c28d0a349851a148910a3429f1a1468522342930a4c685221468d0a442972214e852e4428d0a44f852e148910a4428d1a148851a442930a34b851a146910a342914a14685263428d0a44685221498d0a4c28d1a1488556442ab0a44b851a14ba90a442912e148851a3429d0a3488526146930a3428d22146852e7428d0a4c6851a1498d0a442911a149851a342910a748853e148970a34293, by decide +kernel⟩
    · exact ⟨0x1c98d0e443930e348871a1c6871a343930e4c3913e1c987221c6910e5c38d0e446871a1c68722443930e7c38d221c8871a1cb930e343a90e446871a1d88726443970e3438d261c6874a1c88d0e5c3910e4c687221c9871abc38d0e3438d1a1c987221c9970e4c3970e34887221c6872e3438d0e34393261cb87261c6930e7c38d0e4c8871a1c887223438d0e4c391221cb871a1c6910e343910ea4687221cb8722343930e5c38d221c6871a1c68d0e4439f0e449874a1c8871a4c3910e343931a1c6871a1c8910e943910e34b872e1c6872e4438d0e4c3931a1c687221c9970e4c38d0e349871a1c887263439d0e443911a1c8872e1c6910e3438d0e34687221c8872e5c3910e4c38d261c9871a1d78d0e3438d0e45487221cb871a4c3930e3439f261c6875e1c98d0e343910e44887521c6871a5c38d0e4c3931a1c887261cb8d0e743910e34b871a1c6871a343930e44393221c987221c6930e4438d0e446871a1c68726443910e4438d261c8871a1c89f0e343930e746871a1c987224c3910e3438d261c687221cb8d0e4439f0e5c687221c8871a4438d0e3438d1a1ce874a1c9910e443970e348872e1c687263438d0e343913a1d487221c691, by decide +kernel⟩
    · exact ⟨0x88d0e142870e5c285224c3850a343910a143ab22142910e1c2850e446850a5d4870a143871a1428d221c2852e1c9850a1c8970a149870e142871a342852e343850a1c3930a1468d0e142910e4c2850e5c6850a443870a14397221428d1a1c2850e1c8850a4c8870a1468722142872e44285761c3850a1c6970a14f910e142870e4c285224c3850a4c38d0a143911a142910e1c2850e346850a34e870a14387221428d3a1c285221c8850a1c68d0a14e870e142872e442851a343850a1c3930a149910e142a50e342850e44f850a343870a1439126142a5221c2850e1c8850a449870a148871a142871a44285521c3850a1c6910a148970e142870e342854a943850a5c3910a1438d1a1428d0e1c2850e449850a348870a1438726142971a1c2856a1c9850a1d2910a146870e142872e74285224c3850a1c38d0a148a50e1428d0e342850e449850a4c3870a14393221429f221c2850e1c6850a5c6870a1498726142871a4c285261c3850a1c88d0a148930e142870e4c2851a343850a343910a14397221428d0e1c2850e4c8850a4c6870a1438722142933a1c2851a1cb850a1c8ab0a14b870e14287223428522943850a1c38d0a146910e14291, by decide +kernel⟩
  exact multiplier_gen (by decide : 5 ≤ 23) ha hc hac hca hq hf hg rows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_25 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 25*a) (hq : 5 ≤ q)
    (hf : (a + 25*c)^2 = p*((a+1)*(25*c+1)))
    (hg : (c + 25*a)^2 = q*((c+1)*(25*a+1))) : p = q := by
  have hqhi : q < 28 := (quotient_bounds (by decide : 5 ≤ 25) ha hc hac hca hf hg).2.1
  have rows : ∃ W : ℕ, checkRow 25 q W = true := by
    interval_cases q
    · exact ⟨0x2911614d85262c29d0a2c9851614d930a2c2931614585267428b0a4488526145930a4c28b7a14585162c2910a2c585521498b0a4c2971614885166c28b0a7c985161498b0a2c291221458522442970a2c88526145930a2c28b1614885162c2910a74585261488b0a7428b2e14585227c28b0a4c58516154910a2c29f3614e8516442910a2c985161458b0a4c28b1614885222c2930a445852e145910a2c2914a14585262c28b0a4c98516149930a5c28b2214b85164c28b0a2c5852e1458b0a442931614985262c2930a2c88516148970a2c2971614585264c28b0a4488526145910a4c28b2214585162c2910a2c5852214b8b0a442931614985164428b0a44985161488b0a2c29b221458526442a90a2cb852e145910a2c28b1614885162c2930a6c585221488b0a5c28b2214585364428b0a445851614b930a2c2932614885164c29f0a2c885161458b0a4c28b1615285262c2910a5c58536145930a2c2932214585222c28b0a4cd8516149930a4428b2214985164428b0a2c5852e1458b0a4429d1614885522c2910a2c98516148910a2c2911614585225c28b0a4c88522145910a9428b2614585162c2910a2c585221498b0a6c2931614885164428b0a44885161528b0a2c2913e145852e742910a2c98522145b50a2c28b1614985162c2930a445853a14d8b0a4428b2214585265c28b0a4c58516148930a2c29d2614f85164c2910a2c885161458b0a9428b1614985222c2910a5c585221459f0a2c297, by decide +kernel⟩
    · exact ⟨0x50e2c2870a9488516143930a2c2912e148854a1c28b0a5ce850e145870a4c2872614385222c28b0a1c5852214b910a5c2930e14e85264c2870a2c38516143930a1c29f16145850e742910a2c8855e145870a4c2931614385161c2910a1c9850e14e8b0a742872214585167c28b0a443852614f8b0a1c29d0e14b850e742870a2cb85221438b0a2c28b1614e853a1c2930a445850e148870a2c28722143857a4c29f0a1c58516149970a4428b0e15e8516442870a44385161438b0a1c29722148850e2c2930a9498516145870a2c29122143853e1c28b0a1cb850e145930a4428722149852e2c28b0a2c3854a1489d0a1c2a90e148850e942870a2c88516143b50a5c29116145852e1c2910a2c8850e145870a742871614385162c2910a1c9853e14b8b0a4c2910e1458516442870a4c3853a1438b0a1c29126148850e4c2910a2d2852e14b870a2c28b1614385221c2930a1c5850e149910a2c2873a145852e942910a4438516149af0a1c28b0e149850e4c2870a44585161438b0a742934a14b85221c2910a5cb850e145870a2c2872214385222c28b0a1c9852e145910a4428b0e149854a2c2870a2c38522143910a1c29d16149850e9428b0a2cb8516148870a4c29716143853a1c2930a1ce850e145970a442871614585162c2930a443853a1488b0a1c2930e145850e442870a4ce85261438b0a2c2912214885161c2970a2cb850e148870a2c287161438526442930a1c58526148930a2c28b0e14585, by decide +kernel⟩
    · exact ⟨0xac45851614b870a2c2970e143853a1c2870a1d2850e143930a5c2872614b85162c2eb0a6c3853a145870a1c2930e143850e2c2870a1c985161439d0a2c2934a149853e1c28b0a2c3850e145870a1c28716143850e2c29d0a1c5852e14e930a4c29d0e14585261c2870a4c3850e143930a1c2873a145850e6c29f0a2ce852e145870a5c29d0e14385161c2870a1cf850e1438b0a2c2872e14585269428b0a7c3852614b870a1c28b0e143850e4c2870a1c585261438b0a5c28b1614985261c2970a4c3850e149870a1c2872e143850e742970a1c985161459d0a4c28b0e14985161c2870a4c3850e1438b0a1c28736149850e2c28b0a5cb851614b870a2c2a90e143853a1c2870a1c9850e143a90a4c2871614e85262c2a90a2c3852e14d870a1c2930e143850e4c2870a1da8516143930a4c2974a14585161c2930a2c3850e145870a1c28716143850e2c2970a1c9855214e8b0a2c2a50e145852e1c2870a4c3850e143930a1c28726152850e7c2970a2c5852e149870a7c28b0e143854a1c2870a1c5850e143970a2c287361458556d429d0a4c38516145870a1c28b0e143850e2c2870a1c5854a1438b0a4c29b2614b85261c28b0a4c3850e149870a1c2872e143850e5c28b0a1cf8536145930aec28b0e14985361c2870a2c3850e143a50a1c28716145850e5c28b0a5cb851614e870a6c29f0e14385161c2870a1c9850e1438b0a742871614985162c29b0a4c3852e149870a1c29d0e143850e6c287, by decide +kernel⟩
    · exact ⟨0x1438b0a1c28b0e148850e442870a2c58526143870a2c28b1614385221c2910a1c5850e14b870a44287221438522942910a1c38516145910a1c2a50e14f850e2c2870a4c385161438b0a1c2972e148850e1c28b0a448850e145870a2c2872e14385221c28b0a1cf850e149910aac2870e1488522442870a2c38522143910a1c2910e145850e442870a2c88516143870a442911614385161c2910a1d2850e145870a442872214385162c2970a1c385221488b0a1c29f0e149850e742870a443854a1438b0a1c28b22149850e1c2910a2c5850e148870a2c2871614385221c2910a1c5850e148930a442870e1458522442870a4438516143910a1c2910e148850e2c2870a74b8516143870a4c2912e14385261c28b0a1c8850e145870a2c2872214385262c28b0a1c3852214e930a1c28b0e148850e442870a2c38526143930a1c29116145850e1c2910a2c8850e149870a442871614385161c2910a1c8850e1458b0a442870e14585162c2870a4c385221438b0a1c2930e148850e5c2870a4488522143870a2c28b2e14385221c2910a1c5850e14e870a2c2871614385224429f0a1c3851614b910a1c28b0e145850e442870a4438516143910a1c29122148850e1c2910a44d850e145870a442872214385221c28b0a1c8850e1459d0a2c2870e14985262c2870a2c38526143970a1c28b0e14b850e442870a2c58552143870a4429b1614385221c2910a1c9850e148870a44287161438516442a50a1c385, by decide +kernel⟩
    · exact ⟨0x2974a14585162c29f0a44885161578b0a7429d3a14885167428b0a44885221458b0a2c2913a15285222c2910a2ce852214e970a2c28b1615585227c28b0a445854a14e9d0a4428b22145853f0c2970a2c58516148910a4429d1615a85167c2910a94b85161458b0a442a52214585222c2970a45285221459d0a2c2973a15785162c28b0a44b854a1488b0a7428b2e148853a4428b0a2c5852e14f910a2c29116148854a442c90a2ce851614e970a4428b16145854a442a50a445853a1459d0a442913a14585162c29d0a5c885161488b0a942913a14b8516a428b0a748852e1458b0a2c2a52214b85222c2910a2c8853a152970a2c28b1614885224428b0a745853e148a50aa428b2e1458522d42910a2c5851614e910a5c2911614f85169429d0a7ce85161458b0a9429d2e145852e2c29d0a4488522145910a2c29d3a14885162c28b0a44885221528b0a5c28b2e15585227428b0a2c5852214ea90a2c2a51614b85227429f0a2cf851614e970a4428b16145855e5c29d0a945852e145910a442ab2214585162c2910a5d485161488b0a442972215485169428b0a45285221458b0a2c2a53a14b852e2c29f0a2da852e148970a2c28b16148853a4428b0a745853a14e910a5c28b22145852e442ab0a2c5851614e9f0a44291161488516442970a44e85161458b0a442913a145852e2c29d0aec8853a1459d0a2c2913e15785162c28b0a748853a15a8b0a5c28b2214f85224428b0a2c5855e152a9, by decide +kernel⟩
    · exact ⟨0x50e6c29d0a74f853e14d870a742a50e143854a1c2870a1d4850e1439d0a7c2876a14f857ad429b0a7c3853a155870a1c29b0e143850e6c2870a1d4853e1439d0a6c29d3e154853a1c29d0a7c3850e14e870a1c2873e143850e742a90a1cd854a155ab0aac29b0e14d85761c2870a7c3850e1439f0a1c2873614e850e742a50a6ce853a14e870a7c2ab0e14385361c2870a1cf850e143a90aac2873a14d854a6c2b50aa43853a14d870a1c2ab0e143850e942870a1ce8536143af0ac429f3a14f853a1c29b0a743850e154870a1c2874a143850e6c2a50a1ce855214d9d0a6c29f0e15485561c2870aac3850e1439b0a1c2876214e850e7c29d0a7cd855e14f870a7429b0e143857a1c2870a1da850e1439f0a6c2873614f853a742a50a6c3854a152870a1c2a90e143850e742870a1d5853e1439d0a7429f5614d854a1c29f0a743850e14d870a1c28736143850e9429f0a1cf853614e9d0aa429f0e15a854a1c2870a7c3850e1439d0a1c28762152850e6c29d0a74f853a14d870a6c29f0e143853a1c2870a1d7850e1439b0aa42873e14f8536d429f0a743853e15d870a1c29b0e143850e742870a1ce853e143af0a6c29d3614e85561c29f0a6c3850e14e870a1c28752143850ec429b0a1d5853e14fa90a7c29d0e14d85521c2870a943850e1439f0a1c28736154850e7c2b10a6cf853614e870a742a50e143853e1c2870a1cd850e1439f0a742873e154853e6c29f0a743854a14d870a1c2b5, by decide +kernel⟩
    · exact ⟨0xa452850e145870a2c2872214385161c28b0a1c9850e1528b0a2c2870e14d852e4c2870a2c38526143910a1c28b0e152850eec2870a2c58516143870a4428b16143852e1c2910a1c5850e145870aec2872214385162c2910a1c385161458b0a1c2c70e148850e2c2870a5c385361438b0a1c29122155850e1c28b0a2cd850e152870a2c2871614385261c28b0a1c5850e148910a6c2870e145852e442870a2c385161439b0a1c2970e145850e5c2870a4498516143870aac2912614385161c2b50a1c8850e145870a2c2872214385162c28b0a1c385361498b0a1c28b0e15a850e942870a2c3855e143910a1c28b16149850e1c2910a2c5850e148870a4c2871614385221c2970a1c5850e145910aa42870e14585162c2870a5c385161438b0a1c2930e148850e2c2870a455852e143870a2c2912214385521c28b0a1d2850e157870a2c2871614385369428b0a1c38526148910a1c28b0e145850e5c2870a2c38516143930a1c29316145850e1c2910a448850e145870a4c2872214385161c2910a1cd850e1458b0a2c2870e14885162c2870a94385261438b0a1c28b0e149850e442870a2c58536143870a2c28b16143852e1c2af0a1c5850e148870aac287161438526442930a1c38516145ab0a1c2930e145850e2c2870a44385161438b0a1c2912e149850e1c28b0aa48850e145870a2c2872214385261c28b0a1c9850e14da90a2c2870e15285224c2870a2c3852e143910a1c28b0e14585, by decide +kernel⟩
    · exact ⟨0x148930a4c2912214f85264c2930aac8853a149930a442975214b8526442910a5cb8526148930a4c2972e1488522442970aa488526149930a7c2912e14885265c2910a9498526149930a942912614e8522442b50a4c98526149910a5c29326148853aa42a50a4c8852214ba90a742912e14b85567c2910a448852614b910a4c2972614b85225c2910a4c9852214b970a4c2932e14b85224c2930a448853a161930a5c29f2215585264c2910a4cb858e149910a4429d2e15485224c2930a74f8522148910a9429d2214985264c2930a44e852214b930a442b53e14985264c2970a44f8526148910a5c297261498526442970a5c9852214f970a5c2932214885267429d0a449852614e970a4429122149852e4429d0a4d4853e148970a4429326148854a742930a5c985521489d0a4c2912214e852e742930a4c8852e14e930a442932614b852e442910a5da852e148930a4c2933a1488522442930a748852e149930a4c2913a14885265c2910a74b8526149930a4c2912e14985224429f0a74b8526149910a7c29d4a1488526d429d0aa488522149930a7c2912614e852e5c2910a4488526149910a5c293261498522ec2910a4c9852214eaf0a5c2932e14b85225c2930a4488526152a90a4c29d2214b85525c2910a4c9855614b910a442933e15785224c2930a4c98522148910a5c2972214f85264c2930a4578522149930a442972e14b85264c2930a44f852e148910a5c29756149852644293, by decide +kernel⟩
    · exact ⟨0x28726143853a2c2910a1ce8526145910a2c2930e14e85162c2870af4385221438b0a1c28b26145850e7428b0a2c5853e149870a2c2911614385161c2910a1cf850e1498b0a44287161458522d429b0a9438522145930a1c29f0e145850e2c2870a44885161438b0a4428b2615785161c28b0a6c5850e145870a2c2875614385222c29b0a1c985161499d0a2c28b0e14885266c2870a443855e1439f0a1c28b52145850e2c2930a2c58516148870a942b51614385161c28b0a1cd850e1458b0a7428722145853a2c2930a2c3854a1459f0a1c2cf0e14e850e2c2870a4ce85261438b0a9428b3a14585221c28b0a2c5850e14f870a2c2871614385164c2910a1c9851614d8b0a4428b0e1458522442870a4c38536143910a1c2a526145850e2c29b0a4c8851614e870a7428b2614385161c28b0a1c5850e1458b0a2c2872614e85222c2930a2c3851614e9b0a1c28b0e148850e4c2870a44585261439d0a4c28b2214585261c2910a2c5850e154870a44287161438516a428b0a1c985161458b0a4c2930e14585362c2870a2c3853a143930a1c2a516149850e2c28b0a94f8526148870a4c28b2614385221c28b0a1c5850e149b50a2c287161488516a429b0a2c3851614e8b0a1c28b0e145850e442870a4c58526143910a2c29d3a14585161c29f0a4c9850e152870a4c2872214385167428b0a1c585261458b0a2c29b0e149853a2c2870a2c38516143930a1c28b16148850e4c28b0a6c585, by decide +kernel⟩
    · exact ⟨0x526442910a2c38516145870a1c2930e143850e2c2870a1c8852e143930a6c2912214585261c28b0a7c3850e149870a1c2873e143850e4428b0a1cb85261488b0a7429b0e148852e1c2870a2c3850e143930a1c28716145850e4c2910a449853e148870a7428b0e14385161c2870a1c5850e1438b0a4c2872614885166c2970a443851614d870a1c2910e143850e442870a1c88536143910a2c28b3e14885221c2910a5c3850e148870a1c28722143850e4c28b0a1c58516149930a442930e14b85261c2870a2c3850e143910a1c2871614b850e2c2930a7488522145870a4c29b0e143856a1c2870a1c9850e1439f0a442872e14985164428b0a2c38526148870a1c29d0e143850e7c2870a1c98522143a90a2c29116145853a1c2930a443850e14b870a1c28722143850e442910a1c585221488b0a4429d0e14885161c2870a443850e1438b0a1c2872214e850e4c2910a5c9852e145870a2c28b0e14385221c2870a1c5850e143910a742872214885264428b0a5c38516149870a1c2910e143850e942870a1d28516143910a6c2911614985221c29f0a5c3850e145870a1c28726143850e2c28b0a1c8852e149970a7c2910e14d85161c2870a2c3850e1438b0a1c28716148850e7c2910a2cb8522148870a2c2910e14385221c2870a1c8850e143930a442873a14585166c2910a743853a148870a1c2970e143850e442870a1c885161438b0a2c2932214885261c2910a443850e14587, by decide +kernel⟩
    · exact ⟨0xa1c5850e145870a2c2872e14385162c2910a1c385161498b0a1c28b0e148850e442870a4438516143ab0a1c2913e148850e1c2930a2d4850e145870aa42871614385521c28b0a1c5850e145910a4c2870e145852e2c2870a2c38516143a90a1c29d0e14f850e442870a2c8853a143870a742bd1614385221c2910a1c8850e149870a2c2871614385167428b0a1c3855214b8b0a1c28b0e145850e442870a2c385221438b0a1c29d16148850e1c29d0a448850e148870a2c2872e14385261c2910a1c5850e145910a2c2870e14985162c2870a44385161438b0a1c28b0e149850e442870a4458516143870a2c2a922143853e1c2910a1ce850e145870a442871614385222c28b0a1c385221459d0a1c2930e145850e2c2870a2c38516143930a1c2931614b850e1c28b0a2c8850e145870a4c28716143852e1c2910a1cb850e14f930a2c2870e1458516442870a44385261438b0a1c28b0e145850e442870a2c5852e143870a2c2911614385161c2970a1c8850e149870a2c287221438552a42910a1c38522145970a1c28b0e14b850e2c2870a44385161438b0a1c28b2e148850e1c28b0a4c5850e145870a2c2873a14385221c2910a1c9850e145910a7c2870e14e85222c2870a4c38522143910a1c2a90e145850e2c2870a2c88516143870a5c2911614385161c28b0a1cb850e145870a5c2871614385222c2970a1c3852214b970a1c2930e145850e442870a443853a1438b0a1c28b, by decide +kernel⟩
    · exact ⟨0x14b8b0a742971614885164428b0a44b851614e8b0a2c29126145852e442930a2cb853a1459f0a2c28b1614885162c2970a5c585361528b0a4c28b22145853e4c28b0a4c585161499d0a2c2972e14b8516442910a2c885161458b0a5c28b1614885222c2910a5c58526145930a2c2912e14585222c28b0aacd85161499d0a5c28b2214d85164428b0a2c585261458b0a4429d1614885262c2ab0a2c88516148910a2c2911614585365c28b0a4498522145910a5c28b3a14585162c2930a2c5852214b8b0a4c29d1614e85164428b0a448851614f8b0a2c2a522145853e4c2910a2cd852e145910a2c28b1614e85162c2930aa4585221488b0a4428b2214585524c28b0a4458516148970a2c29d2e14985164c29d0a2c885161458b0a7c28b1614d85262c2910a5c58522145930a2c2972214585222c28b0a4498516149970a4428b5214885164428b0a2c5854a1458b0a942911614885562c2970a2cb851614b910a2c29116145852e7428b0a6c88522145970a4428b3a14585162c2910a2c5853a1488b0a4c29b1614885164c28b0a4c885161498b0a2c2915214585225c2910a2cb8536145930a2c28b1614b85162c2930a94585261498b0a4428b2e145853a5c28b0a5c58516148910a2c2913615485164c2910a2c985161458b0a7c28b1614b85222c29b0a4458522145970a2c2933a145853e2c28b0a448851614b9f0a7428b2214885165c28b0a2c5852e1458b0a442911614f85, by decide +kernel⟩
    · exact ⟨0x2871614985224c28b0a2c38516148870a1c29d0e143850e442870a1d48522143910a7c29d1614585161c29b0a443850e152870a1c28726143850e4428b0a1da85221498b0a2c2930e14885161c2870a2c3850e1438b0a1c2871614e850e4c2930a4458522148870a2c28b0e14385261c2870a1c5850e143930a442872214b85164c2a50a5c38516145870a1c2970e143850e2c2870a1cd8516143930a2c29b2214885221c28b0a5c3850e145870a1c28726143850e2c28b0a1c585221489b0aac2910e14885361c2870a2c3850e143910a1c28716145850e4429d0a2c88522145870a4c2910e14385161c2870a1c8850e1438b0a742872214585167c28b0a4c3853e14e870a1c2910e143850e5c2870a1c8852e1438b0a2c28b1614e85221c2910a743850e14b870a1c28726143850e4c2910a1c58516148910a5c28b0e14d85161c2870a443850e1438b0a1c2872e148850e2c29d0a4498516145870a2c2910e14385261c2870a1ce850e143910a7c28722148853e2c28b0a2c3852214b870a1c2910e143850e742870a1c885161439d0a4429316145852e1c2910a2c3850e145870a1c28716143850e2c2930a1c885261488b0a442930e14585161c2870a743850e1438b0a1c28722148850e442970a2c9853a148870a2c28b0e14385261c2870a1c5850e143930a2c28736145852e442970a4438516149870a1c28b0e143850e442870a1c585161438b0a742913a148852e1c291, by decide +kernel⟩
    · exact ⟨0x5222c2870a44385161439f0a1c29f0e149850e4c2870a2c88552143870a4428b1614385221c2910a1c5850e148870a5c2871614385224c28b0a1c38516149910a1c2930e145850e4c2870a2c385221438b0a1c2a51614b850e1c29f0a44f850e154870a2c2872214385261c28b0a1d7850e149970a2c2870e1498516442870a2c3853e1438b0a1c28b0e148850e5c2870a4c58516143870a2c29122143852e1c2a90a1c8850e145870a442872214385162c2910a1c385261458b0a1c2930e148850e2c2870a4c385161439f0a1c2912e148850e1c28b0a2c9850e145870a4c2871614385221c2930a1c5850e149910a7c2870e1458526442870a5c38516143930a1c2910e145850e4c2870a2c88526143870aa42911614385161c2910a1c8850e14f870a2c2872614385224c28b0a1c3852614f970a1c28b0e149850e5c2870a2c3852e1438b0a1c28b1614f850e1c2910a4c5850e148870a2c2872214385221c2930a1d4850e145910a442870e14f85162c2870a44385221438b0a1c2970e14f850e2c2870a44b8516143870a2c2932214385261c28b0a1c9850e145870a442871614385262c2970a1c38526148930a1c2ab0e145850e7c2870a7c385161439f0a1c29122145850e1c2930a2c8850e145870a442871614385161c2910a1c9850e1488b0a2c2870e1458522442870a4c3852e143970a1c28b0e148850e442870a2c58526143870a4c28b1614385221c2930a1c585, by decide +kernel⟩
    · exact ⟨0xa4c58516145910a442933a14985162c2a50a44985161458b0a6c2972e149852e2c28b0a44e8522145910a2c2972614985262c28b0a2cd8522152970a5c28b1614b853e4428b0a2c5853a154930a442931614585264c29d0a2cb85161489b0a442911614585164c29b0a752852e1458b0a4429d2214585162c2930a74e85261488b0a2c2932e14985164428b0a5c885361488b0a2c28b26148853e442910a2c5852e149930a2c28b1614885224429d0a4c58516149970a6c28b26145852e4429d0a5c58516145930a4c2913e14885162c2930a5c885161458b0a4c2912e14d856a2c28b0a4c88522145930a2c29f2614b85222c28b0a2c88526149930a5c28b1614f85225c28b0a2c5852e149930a5c29f1614585226c2910a2c98516149910a4c2971614585164c2930a4cf85221458b0a4429d3e14585162c2970a44985221488b0a2c29b2614e85164c28b0a44985221498b0a2c28b3a1498526a42970a2c5852214f9b0a2c28b161498536442930a445851614f970a4428b2214585265c2930abc58516145970a442912214f85162c2930a6c985161458b0a442932214985262c28b0a4cb855e145a90a2c2932e14b85262c28b0a2c8852e1489f0a4c28b1614885264428b0a2c5852614f930a4c291161458522442970a2cb8516149930a742911614585164429f0a5c9853a1458b0a4c2912614585162c29f0a4c885261498b0a2c2912614f85165c28b0aac8852214b8b, by decide +kernel⟩
    · exact ⟨0x143970a1c28b1614e850e7428b0a4458526148870a4428b26143852e1c29b0a1c5850e1489d0a4c2871614885164c2930a4c385161458b0a1c2910e145850e2c2870a4cb8522143930a2c29d5e14885161c28b0a44b850e148870aa42872e14385267428b0a1c5854a154930a2c2910e14e853a442870a2c38516143910a1c28b16145850e4429b0a7458522145870a442914a14385161c2910a1c8850e1488b0a4c2872614985165c28b0a4c3852e1458b0a1c2930e149850e2c2870a2c88522143930a2c28b1614b853a1c28b0a445850e149870a442872614385225c2910a1c58516148910abc2910e15585164c2870a44385161438b0a1c29722145850e2c29d0a4528526145870a2c2af2e14385161c28b0a1c8850e1488b0a5c2872214885265c28b0a2c38522149930a1c2910e14d850e6c2870a2ce8516143a90a4428b16145854a1c2930a5c5850e145870a942872214385162c2930a1c8851614b8b0a442910e1528516442870a5c385221438b0a1c2935e148850e2c2930a2c9852e148870a2c28b1614385261c28b0a1c5850e15a930a4c287521458552442910a2c38516149910a1c2ab0e148850e442870a6c885161438b0a4429126145852e1c2910a448850e145870a2c2872614385162c28b0a1cb852e14d8b0a5c28b0e15485225c2870a2c38522143970a1c29d16149850e442910a2c88516152870a4428b1614385221c2910a1c5850e145910a6c287, by decide +kernel⟩
    · exact ⟨0x2912214885221c2970a443850e148870a1c2873a143850e442910a1cb85261489d0a4c2910e14885221c2870a743850e143910a1c2872214f850e442910a4c8852214b870a442970e14385221c2870a1c8850e143910a5c2872e14885224c2910a4c3852214f870a1c2910e143850e5c2870a1cb8526143910aac2a52214985221c2930a5c3850e14e870a1c2873e143850e4c2910a1c88522148910a7c2910e14b85221c2870a443850e143910a1c28726149850e5c29f0a44e8522148870a5c2930e14385761c2870a1c8850e143910a4428722148853a5c2910a5c38522148870a1c2910e143850e442870a1ce8522143930a442932214885261c2970a443850e148870a1c2873a143850e442970a1c88552148910a4c29d0e148854a1c2870a5c3850e143930a1c28722148850e442ab0a4488526148870a442910e143852e1c2870a1c9850e143930a5c2877a1488522742970a4c38526149870a1c2910e143850e442870a1c885221439d0a442974a14885221c2910a443850e148870a1c2875e143850e5c2910a1c8852214f930a942910e15585221c2870a443850e143910a1c28722154850e442930a4c8852214b870a4429d0e14385261c2870a1c8850e143910a5c2872214985224c2910a443852214b870a1c2970e143850e4c2870a1c98522143a90a5c2972214b85261c2970a443850e15a870a1c28722143850e5c2910a1cb8522148910a442910e14985, by decide +kernel⟩
    · exact ⟨0x50e442870a2c38516143970a1c28b16145850e1c2910a5c5850e145870a4c2872614385161c2970a1c8850e1458b0a4c2870e14d85162c2870a44385221438b0a1c2930e148850e2c2870a2c88536143870a2c28b16143853e1c28b0a1c5850e149870a4c2871614385226c2bd0a1c38516149910a1c2970e145850e5c2870a5c385161438b0a1c29726145850e1c2910a448850e145870a2c2872214385161c28b0a1c9850e14e8b0a2c2870e1618522442870a2c385261439b0a1c28b0e148850e442870a2c58516143870a4428b16143852e1c2930a1c5850e145870a5c2872214385162c2930a1c385161458b0a1c2a90e148850e2c2870a443853a1438b0a1c2912e14f850e1c28b0a2c8850e14b870a2c2871614385221c28b0a1c5850e14f9b0a442870e1458522442870a2c385161439f0a1c2970e145850e7c2870a4e78516143870a6c2912614385161c2a90a1c8850e145870a2c2872614385162c28b0a1c3852214f8b0a1c28b0e148850e442870a2c3853a143910a1c28b16148850e1c2910a2c5850e154870a4c2871614385221c2970a1c5850e145910a442870e14585162c2870a5c385161438b0a1c29d0e149850e2c2870a4488526143870a2c29d2214385221c28b0a1cb850e149870a2c2871614385224428b0a1c385261489f0a1c28b0e145850e442870a2c38516143910a1c29116145850e1c29b0a4c9850e145870a4c2872214385161c293, by decide +kernel⟩
    · exact ⟨0xa448852e14e910a942932e14985224c2910a7c9852214b970a7c2972214d85227c2930a44e853a14e910a442932214985524c2970a5cf8522148910a442932e14985264c2930a44b8522148910a4c2972214b85265c29d0a44e8522149970a4429326149853e442970a44e8536148930a742932214885264429b0a5cb8526149930a4429122148852e6c2b50a74e852e148a90a4429122149852e442970aac98526148930a442932e148852e5c2970a4c88526148930a4c2912614d853a442910abc8852e1499d0a4c2932e1488522442910a4c9852614f930a742912e14885224429b0a4c88526149930a4c2913a148853a4c2910a5c9852e149910a5c2913614b8522bc2930a4c8852214e910a7c2972e14b852e4c2910a4488522149970a7c29b3a14985224c2910a448852e14d910a5c29d5214e85225c2910a4c9852215a970a7c2972214985224c29d0a44d855214b910a442932214985264c2930a7498522148910a4429d2615485265c2930a44b8522148910a4c29322149852e4c2970a44b852214e9d0a442932e1498526442930a44b852e148930a4c29f2214885264429d0a6cb8536149970a4429122148852e4c29b0a5cd853a148930a44291221498526442970a5e38526148930a442972614885525c29d0a5c8852e148970a4c29126149852e442910a948852614e930a5c2933e1488522442910a4ce8526149930a4c291261488522442af0a5c885, by decide +kernel⟩
    · exact ⟨0x143930a2c2931614b85161c2970a2c3850e149870a1c28716143850e5c2930a1c58526145a50a2c2970e14585161c2870a4c3850e1438b0a1c2873a149850e4c28b0a4c5852e145870a2c2a90e14385261c2870a1c9850e143930a2c2871614e85564c28b0a4c3852e145870a1c28b0e143850e2c2870a1c58516143970a5c29f1614e85161c28b0a7c3850e145870a1c28726143850e2c29f0a1c9853a1459d0a2c2930e14985161c2870a4c3850e1438b0a1c28726145850e7428b0a2c5854a149870a2c2930e14385161c2870a1ce850e1438b0a5c28716145853a5c2930a9438526145870a1c2930e143850e2c2870a1cb85161438b0a4c28b2615a85161c28b0a743850e145870a1c2873a143850e2c29f0a1d28516149930a2c28b0e149852e1c2870a5c3850e143930a1c2872e145850e2c2930a2c58516149870aac2a50e14385161c2870a1cb850e1438b0aec28726145852e2c29d0a2c38526145870a1c2930e143850e2c2870a1c985261438b0a4c28b6a145853a1c28b0a2c3850e14b870a1c28716143850e4c2930a1c9851614b8b0a5c28b0e14585261c2870a4c3850e143930a1c28726145850e2c2930a4cb8516149870abc28b0e14385161c2870a1c5850e1438b0a2c2873a14b85262c2930a2c3851614e870a1c28b0e143850e4c2870a1c5853a143970a9428b5214585261c2970a2c3850e14b870a1c28716143850eac28b0a1cb85161458b, by decide +kernel⟩
    · exact ⟨0x2932e14385161c28b0a1c8850e148870a94287161438522442910a1c38522152910a1c29b0e145850e442870a4438522143910a1c28b22145850e1c2930a445850e14b870a442872214385161c2910a1cd850e1488b0a2c2870e14d85224c2870a4438522143970a1c28b0e14f850e2c2870a4458526143870a4428b2214385221c28b0a1c5850e148870a44287221438522442910a1c385161459d0a1c2910e148850e2c2870a4438526143910a1c29126145850e1c28b0a5cb850e148870aac2875614385161c28b0a1c8850e14b8b0a4c2870e1488526442870a2c38522143970a1c2910e145850e442870a4488552143870a7c28b2214385161c2910a1c5850e149870a44287221438516a42910a1c385161488b0a1c2a90e149850e442870a7c38522143910a1c28b3a148850e1c2910a445850e148870a5c2872614385221c28b0a1c5850e149910a4c2870e1488522442870a2c38516143910a1c2910e148850e2c2870a4488522143870a4429122143853e1c28b0a1ce850e148870a442872214385172428b0a1c385221488b0a1c2930e14b850e4c2870a2c385261439f0a1c2a916145850e1c2910a6c8850e148870a442872214385161c2910a1c5850e1488b0a442870e1488516442870a44385161438b0a1c2910e148850e442870a6c98522143870a2c28b2614385261c2930a1c5850e14e870a5c28722143853a4428b0a1c3851614dab0a1c291, by decide +kernel⟩
    · exact ⟨0x5362c29b0a2c88516145910a4428b1614d85262c28b0a4c58522145910a442932214585222c28b0a2ce8516148930a442a51614985164428b0a2cb85261458b0a4c2971614585262c2930a2da852614d910a2c2911614585164428b0a7c985221528b0a4428b221458516442bd0a2c585561488b0a2c291161488516942970a4c885161488b0a2c28b26145852e742910a4c585261459b0a2c28b2214985162c2910a5c5851614b8b0a4428b2614885224428b0a74585161459d0a2c2912614885222c2910a2cb8516145910a7428b1615285222c28b0aa458522145910a4c29b3a14585262c28b0a2c88516149910a4c2971614885165c28b0a2c885221458b0aa42911614585222c2910a2cd8522149930a2c2931614585165c28b0a44f852e1498b0a4428b2214585165c2930a2c585261488b0a2c2931614985165c2910a4d485161488b0a2c28b2214585224c29f0a4458522145930a2c28b2614e85162c2930a44585161488b0a5c28b4a148852e4428b0a4c58516145910a2c29122148853e2c2930a2cf85161459d0a4428b1614885262c28b0a44585261459b0a4429126145852e2c28b0a2c88516148930a742911614985164c28b0a2c8853a1458b0a6c29f1614585222c2910a2c8852e14b9b0a2c2971614585164428b0a4c885261488b0a5c28b6a14585166c2910a2c5852e14d8b0a2c2911614e85164c2930a6c985161498b0a2c28b2614585, by decide +kernel⟩
    · exact ⟨0xa1c5850e14b8b0a5c2873a145853a4c28b0a7c38516149930a1c2a50e149850e742870a2d785161438b0a5c28b1614e853a1c2a50a5c5850e145870a2c2872614385262c28b0a1cf8516152970a4c28b0e15585165c2870a2c3853a1438b0a1c2a916149850e2c2970a2c9851614e870a2c29316143853e1c28b0a1cb850e145970abc2872614585162c2930a2c3852e14b8b0a1c2930e14f850e7c2870a7ce85161438b0a2c2933e14585561c2970a2cb850e145870a2c2871614385162c29d0a1c585261498b0a4c28b0e14585265c2870a4c38516143930a1c29d2e149850e5c2970a2c98516145870a7428b16143852e1c2930a1c5850e145a90a2c2872614585562c28b0a7c3851614b9d0a1c28b0e14b850e4c2870a2c585261438b0a5c2931614e85261c2ab0a2c9850e14e870a2c28716143853a4c28b0a1c9853a145970a4c28b0e14585162c2870a2c3853e1438b0a1c2971614b850e4c28b0a94e8516149870a2c29d2614385261c2930a1ce850e145a90a2c2871615a85162c2a90a5c3852614b8b0a1c28b0e145850e4c2870ad458516143970a2c2933a14e85161c29d0a2c9850e145870a5c28716143854a2c29f0a1c5855e145930a2c2930e145853e2c2870a4c385161439d0a1c28b2614b850e7428b0a2c5852e145870a4c29316143852e1c2930a1d2850e149970a2c28716145853a4c28b0a5c3852e145930a1c28b0e145850e2c287, by decide +kernel⟩
  exact multiplier_gen (by decide : 5 ≤ 25) ha hc hac hca hq hf hg rows


end OMA.CrystalOddMultipliers

theorem proofH1 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a c m p q hlo hhi ho hcop hac hca ha hc hf hg hq
  have ht : m = 21 ∨ m = 23 ∨ m = 25 := by
    obtain ⟨k,hk⟩ := ho
    omega
  rcases ht with rfl | rfl | rfl
  · exact OMA.CrystalOddMultipliers.multiplier_21 ha hc hac hca hq hf hg
  · exact OMA.CrystalOddMultipliers.multiplier_23 ha hc hac hca hq hf hg
  · exact OMA.CrystalOddMultipliers.multiplier_25 ha hc hac hca hq hf hg

end Asm1

namespace Asm2

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1

/-!
# Odd crystal multipliers 27, 29, quotient at least five

At fixed m the two quadratic equations eliminate c, leaving an integer polynomial in a
(the eliminant of the parent reduction). For every quotient pair with p different from q,
a table entry gives a modulus at which the eliminant has no root; Lean checks every residue.
Each row of moduli is stored in chunks of 32, so that looking one up stays cheap in the kernel.
-/

namespace OMA.CrystalOddMultipliers

private theorem quotient_bounds {m a c p q : ℕ} (hm : 5 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hac : a ≤ c) (hca : c ≤ m*a)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
    4 ≤ q ∧ q < m+3 ∧ q ≤ p ∧ p < m*m+3 := by
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (5 : ℤ) ≤ c := by exact_mod_cast hc
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hca' : (c : ℤ) ≤ m*a := by exact_mod_cast hca
  have hf' : ((a : ℤ) + m*c)^2 = p*((a+1)*(m*c+1)) := by exact_mod_cast hf
  have hg' : ((c : ℤ) + m*a)^2 = q*((c+1)*(m*a+1)) := by exact_mod_cast hg
  have hp0 : 0 < ((a : ℤ)+1)*(m*c+1) := by positivity
  have hq0 : 0 < ((c : ℤ)+1)*(m*a+1) := by positivity
  have ma : (15 : ℤ) ≤ m*a := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-5 by omega) (show 0 ≤ (a : ℤ)-3 by omega)]
  have qlo : (3 : ℤ)*((c+1)*(m*a+1)) < ((c : ℤ)+m*a)^2 := by
    nlinarith [sq_nonneg ((c : ℤ)-m*a),
      mul_nonneg (show 0 ≤ (c : ℤ)-5 by omega) (show 0 ≤ (m : ℤ)*a-3 by omega)]
  have qhi : ((c : ℤ)+m*a)^2 < ((m : ℤ)+3)*((c+1)*(m*a+1)) := by
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (c : ℤ) by omega)
    have ha2 := mul_le_mul_of_nonneg_left hac' (show 0 ≤ (m : ℤ)^2*a by positivity)
    have hsum : ((c : ℤ)+m*a)^2 ≤ ((m : ℤ)+3)*(m*a*c) := by nlinarith only [hc2,ha2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (c+1)*(m*a+1))
      (by positivity))
  have phi : ((a : ℤ)+m*c)^2 < ((m : ℤ)^2+3)*((a+1)*(m*c+1)) := by
    have hacm : (a : ℤ) ≤ m*c := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (c : ℤ) by omega)]
    have ha2 := mul_le_mul_of_nonneg_left hacm (show 0 ≤ (a : ℤ) by omega)
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (m : ℤ)^2*c by positivity)
    have hsum : ((a : ℤ)+m*c)^2 ≤ ((m : ℤ)^2+3)*(m*a*c) := by nlinarith only [ha2,hc2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (a+1)*(m*c+1))
      (by positivity))
  rw [hg'] at qlo qhi
  rw [hf'] at phi
  have hqp : q ≤ p := by
    let x : ℤ := a + m*c
    let y : ℤ := c + m*a
    let z : ℤ := m*a*c+1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hz : 0 < z := by dsimp [z]; positivity
    have hxy : y ≤ x := by
      dsimp [x,y]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (sub_nonneg.mpr hac')]
    have h1 : x^2 = (p : ℤ)*(z+x) := by dsimp [x,z]; linear_combination hf'
    have h2 : y^2 = (q : ℤ)*(z+y) := by dsimp [y,z]; linear_combination hg'
    have h : 0 ≤ x^2*(z+y)-y^2*(z+x) := by
      rw [show x^2*(z+y)-y^2*(z+x) = (x-y)*((x+y)*z+x*y) by ring]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    rw [h1,h2] at h
    have hh : (q : ℤ)*((z+x)*(z+y)) ≤ p*((z+x)*(z+y)) := by
      calc
        _ = q*(z+y)*(z+x) := by ring
        _ ≤ p*(z+x)*(z+y) := sub_nonneg.mp h
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hh (by positivity) : (q : ℤ) ≤ p)
  have hqlo : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right qlo hq0.le
  have hqhi : q < m+3 := by exact_mod_cast lt_of_mul_lt_mul_right qhi hq0.le
  have hphi : p < m*m+3 := by
    have hp' := lt_of_mul_lt_mul_right phi hp0.le
    rw [pow_two] at hp'
    exact_mod_cast hp'
  exact ⟨by omega, hqhi, hqp, hphi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_27 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 27*a) (hq : 5 ≤ q)
    (hf : (a + 27*c)^2 = p*((a+1)*(27*c+1)))
    (hg : (c + 27*a)^2 = q*((c+1)*(27*a+1))) : p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  let checkRow (m q : ℕ) (W : ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := (W >>> (7 * (p - q - 1))) &&& 127
      decide (0 < r) && excludes m p q r

  have rows_27 (q : ℕ) (hq : 5 ≤ q) (hhi : q < 30) :
      ∃ W : ℕ, checkRow 27 q W = true := by
    interval_cases q
    · exact ⟨0x983161418b160c2850644b830a7c18b0a0c8910614283222c185220cb85062cd830a14191260c291064428316ac1850a0c88b06145832214191260c285062c5830a441910a0c99106142832e4c185160c885064c8830a1418b2e0c28b064428352441850a0c5930614d832214193160c285066c8830a4418b0a0c89106142835644185220c885064c5830a14193220c29b062c283162c1850a0cd910614983161419b220c28506445830a7419b0a0c591061428336441852e0c985062cb830a14197160c28b06a4283224c1850a0c58b0614b832214191360c28506448830a2c19b0a0c89b0614283165c185160ce8506448830a1418b2e0c291066c2832e2c1850a0c89b06148831614191360c28506449830a441910a0c88b06142832244185220c585062c5830a1419b260c291062c28326441850a0c88b0614883221418b220c28506449830a7c1910a0c5910614283362c185160cd8506448830a1418b160c291064428326441850a0cf91061458322141ab260c285062c8830a2c1930a0c99106142831644185360ce8506445830a1419f220c293062c283226c1850a0cd9706148833614191160c285066c8830a5c18b0a0c58b061428322441853a0c58506449830a14191160c29b066c28316441850a0c8bb06148833a1418b2e0c28506445830a2c1910a0c8970614283162c185220c8850644d830a14191220c28b064428336441850a0c593061458322141ab220c285062c9830a441910a0cd8b0614283224c185260c585064c8830a1419d220c291065c283222c1850a0cb910614883161418b160c285066c8830a6c18b0a0cd9706142833e2c1856a0c985062c8830a14191220c29b064c28316441850a0cb8b06145832614191, by decide +kernel⟩
    · exact ⟨0x11062c583362c18b220c891062c583162c193260c98b062c883162c1973a0c58b067c583164c191220c58b062c5832e4c1b5160c591062c5833e4c18b160cd8b062c883224418b160c58b0645283362c18b2e0c58b066c983162c193160c59b0674883162c18b160c891065c583164418b160c89d062c583222c18b5e0c89b062c583162c19b220d78b062c983162c191220c58b0644583165c19b220c58b062c5832ebc191160c593062c583224418b160cd8b062cd833a4c18b160c58b064cd83222c18b260c58b0644883162c19d160c59f066cb83162c18b160c99b064c58316ac18b160c991062c583362c18b220c99d062c583162c1912e0c98b062cd83162c1912e0c58b066c5831644193360c58b062c5832244193160c591062c5832e4418b160c88b062c983226c18b160c58b06448832e2c18b220c58b064c983162c191160c59b0644883162c18b160c8910644583166c18b160cd93062c583222c18b360de91062c583162c19f220c88b062cb83162c19b3a0c58b0644583164c19b260c58b062c583225c191160c59d062c5832e6c18b160cb8b062c8832e7c18b160c58b064c883222c18b360c58b0644983162c191160c59106acb83162c18b160c99b066c583164418b160c891062c583262c18b220c897062c583162c193360c88b062c883162c193220c58b066c5831644191220c58b062c583365c197160c591062c583266c18b160cb8b062cd83224418b160c58b06ec983262c18b220c58b066ce83162c197160c5910644883162c18b160c893064c583167418b160ce9b062c5832e2c18b260cd91062c583162c191220cd8b062c883162c191260c58b0644583166c191260c58b062c5834a4419b160c597062c583, by decide +kernel⟩
    · exact ⟨0x220cf85065c2830a4c1852e0c99706442832214185220c297064cb832e141930a0c29b06148832e441930a0c88506148830a44191260c88506742830a74185220c891066c2832e14185220c297064498322141930a0c297061488326441970a0c88506149830a4c1912e0c88506442830a5c1852e0cd91065c2832214185220c291064cb8322141930a0c2910614983225c19b0a0c88506148830a44197260cb85064c2830a5c185360c891066c2832614185220c291064c88322141910a0c2930614b8322441910a0cd850614b830a441973a0c88506442830a441852e0c891064c2832e141852e0c297064cb8322141910a0c2910614983364c1970a0cb8506149830a44193220cd8506442830a44185220c89b06442832614185360c2910644883261419f0a0c2910614983224c1910a0cb850614b830a44197220cb8506442830a5c1852e0c893064428322141853a0c29b064c8832e141910a0c2910614883365c1910a0cd8506148830a6c191560cd8506442830a44185220c997064c28326141852e0c29306448832e141970a0c29106148832e441910a0c8850614b830a5c191220c885064c2830a4c185220c99706442832214185220c297064488336141970a0c29f06149832e6c1910a0c88506148830aac19b2e0c985066c2830a6c185220c991065c2832214185220c2910644983221419b0a0c293061488322441970a0cb8506148830a5c1913a0c885064c2830a5c185220cf91064c2832214185260c293064498322141910a0c2970614b83364419b0a0c88506148830a44197260c885064c2830a441852e0c89306a42832214185220c291065d28336141970a0c2970614b8322441970a0cd8506148830a44193220c885, by decide +kernel⟩
    · exact ⟨0x4419d260c585064c2830a44185160c88b067c2832214185160c291062ce83261418b0a0c29d0614883222c1970a0c98506148830a2c18b220c58506442830a4c1852e0cda506442833a14185160c297062c583161418b0a0c2910614b832e441930a0c88506145830a2c1933e0c585062c2830a44185360c59b066c2833614185160c28b066c583261418b0a0c29b0614883264c18b0a0d28506154830a2c191160cd85064c2830a2c1853e0c59106442831614185260c291064c58322141a50a0c2970614583165c18b0a0c8850614d830a7419b260c985065c2830a2c185220c58b062c2831614185220c29b0644d832e141910a0c28b0614583364c18b0a0c5850614b830a4418b2e0cb8506742830a2c185160c88b064c2831614185360c29f066cd8316141930a0c29b0614583362c1930a0c88506145830a5c18b220cd85062c2830a5c1854a0c98b06442832614185220c28b062ce83161419f0a0c2910614d83264419b0a0cb8506145830a4418b160c585062c2830a5c185260c891064c2832e14185160c28b064c883161418b0a0c29b0614883166c1910a0c98506145830a2c191160cd85062c2830a4c185360c997062c2833614185360c28b065c5834a1419b0a0c28b0614d83164c1930a0c58506155830a44197160cd85064c2830a6c185160c597062c2833614185220c297064488336141910a0c28b0614983162c18b0a0c58506149830a94197360c98506442830a2c185160cd91062c28316141852e0c293062cd83221419b0a0c28b06145832e2c1970a0c58506148830a6c193220c585064c2830a7c185160ce8b06442833614185160c29d062c883561418b0a0c29b0614b83362c1910a0ce850614b830a2c18b, by decide +kernel⟩
    · exact ⟨0x583162c18b160c59b062c983164c18b160ce8b06445832e2c18b160c58b062c583162c18b220c59b062c983162c193160c88b0644583162c18b160c58b062c583164418b220c591062c583262c191160c88b062c583162c18b160c58b062c883165c18b3e0c58b06445832e2c191160c58b062c583162c18b160c591062c883166c18b160c88b064c583222c18b160c58b062c583162c18b220c591062c883162c19b160cb8b0644583162c18b160c58b062c583166c18b220c593062c5832e2c191160c98b062c583162c18b160c58b062c983164418b220c58b0644583222c193160c58b062c583162c18b160c59b062c883164418b160cd8b064c5833e2c18b160c58b062c583162c18b220c59b062c883162c197160cd8b0644583162c18b160c58b062c583164418b360c591062c583222c191160c88b062c583162c18b160c58b062c983165c18b220c58b064c5832e2c19d160c58b062c583162c18b160c59b062c883164c18b160c88b066c583262c18b160c58b062c583162c18b220c591062cb83162c191160c88b0644583162c18b160c58b062c583164c18b760c593062c583222c193160de8b062c583162c18b160c58b062c983166c18b220c58b0644583222c19b160c58b062c583162c18b160c591062c883164418b160c88b0644583222c18b160c58b062c583162c18b2e0c593062cd83162c193160c88b065c583162c18b160c58b062c583164418b360c597062c5833a2c191160c88b062c583162c18b160c58b062c883164418b220c58b065c583222c191160c58b062c583162c18b160c591062ce83164c18b160c88b066c583222c18b160c58b062c583162c18b220c591062cb83162c191160cb8b0644583, by decide +kernel⟩
    · exact ⟨0xb062c28322441850a0c591061498336141af160c285064c8830a4c18b0a0c59b06142832e44185220c98506445830a14191160c29d062c283162c1850a0cd91061498316141912e0c285066c5830a2c19f0a0c5910614283164c1857a0c885062cb830a1419b160c28b065c283226c1850a0c58b06148832e14191220c28506448830a2c1910a0ce8b0614283166c185160c585064cd830a1418b3a0c2910644283362c1850a0c8910614883161418b260c285065cd830a441910a0c88b0614283362c185220c585062c5830a14197220c2a5062c2833a441850a0cb8b06145832e1418b220c285062c8830a6c1970a0c5910614283262c185160cd8506ecd830a1418b160c291065c283225c1850a0c89106145832214197160c285062c8830a2c18b0a0c89b0614283166c185220cd8506445830a14191260c293062c283165c1850a0cb930614b833614191160c28506445830a4418b0a0c58b06142832244185360c585064dd830a14191160c28b066c283165c1850a0c5970614883221418b220c28506445830a2c1910a0c9970614283162c185220c88506448830a1419b360c28b0644283362c1850a0c5910614583161419b220c285062cd830a5c1930a0c88b061428322441852e0c585062c8830a14197220c29b0694283362c1850a0cb8b0614883161418b160c28506448830a5c18b0a0cd9b0614283262c185160cb85062cf830a1418b2e0c291065c28316441850a0c88b06145832214191360c285062c5830a6c1bd0a0c8930614283224c185160cb8506445830a1418b220c28b062c2832e5c1850a0c59306148833a14193160c2850644d830a4418b0a0c59106142832244185220c885064c5830a14197160c291, by decide +kernel⟩
    · exact ⟨0x160cb8b065c883164418b260c58b06445832644191220c591062c5832e2c193160c893062c883166c18b160c98b066c9834a4418b220c58b06ac583222c197220c591062c883162c197160c9930644b83164418b160c88b065c583264c18b220c591062c583362c1912e0cd91062c883162c19b160c98b067cd83165c18b220c58b06445832e4419d2e0c591062c583262c197160c89b062c883164418b160c98b066cb83365c18b2e0c58b0644583222c19b220c59b062c883162c197160c9930645a83164418b160c88b065c5832e4c18b260c59b062c583222c191360cf91062c983162c191160cd8b066cd83166c18b220c58b06445832e441972e0c59b062c583222c191160c89d062c883166c18b160c88b065cd83267418b260c58b0644583222c193220c593062cd83162c191160c8930644983164418b160c98b0644583366c18b260c5a5062c583222c191220cb91062c983162c191160c88b0644b83165c18b220c58b066c58322441932e0c597062c583262c191160c891062c883166c18b160c88b0644883224c18b5e0c58b06d4583362c191220c597062cb83162c1af160c8910644883164418b160cb8b0644583224418b260c59b062c5832e2c197220c891062c983162c191160cd8b0644883164418b220c58b066c583226c191220c597062c583262c193160cb91062c883165c18b160c88b064c883224418b220c58b065c5832e2c191260c591062cb83162c19b160ce9b064c883164418b160cb8b06445832e4418b220c591062c583362c193360c89b062c883162c191160c98b065c983164418b220c58b064c583224c19b220c591062c5832e2c193160cb97062cb83164418b160c88b064c8832e9418b, by decide +kernel⟩
    · exact ⟨0x5c18b0a0c5850614b830a44193160c98506442830a2c185160c88b062c2831614185260c291064cd8356141930a0c28b0614583162c19b0a0c58506148830a4c18b220c98506442830a4c185160cd8b062c28336141852e0c297062c88316141910a0c28b06149832e2c1910a0c58506145830a7c18b260c585062c2830a44185160cd93066c2832614185160c28b062c883161418b0a0c2930614883262c1910a0c98506145830a2c191160c585062c2830a4c185220cf9306442832614185160c28b062c583a61418b0a0c2930614b83164c1930a0c88506149830a2c1a9160c585065c2830a4c185220c59b062c2832214185160c29b0644583261418b0a0c28b0614883164c18b0a0c58506148830a2c191260cb85065c2830a2c185160c591062c28316141853a0c29b064c58322141930a0c28b0614583262c18b0a0c58506148830a4c19b220c885067c2830a2c185160c58b06442831614185220c293062c98326141930a0c2930614583262c18b0a0d28506149830a4418b260c585064c2830a2c185260c88b064c2831614185160c291062cb83161418b0a0c29d0614583226c19b0a0c98506145830a2c18b260c585062c2830a4c185360c98b066c2832614185160c28b064c583161418b0a0c2910614b83224c1930a0c88506145830a2c18b160c985062c2830a44185360c597064c2832e14185220c28b064c58316141910a0c29b0614983164c18b0a0cb8506145830a6c193160cd85062c2830a2c1853e0c591062c2831614185260c28b064ce83221419f0a0c28b0614583164c18b0a0c5850614d830a5c197160c985064c2830a2c185160cd8b062c2831614185260c29b0644883361419b0a0c28b0614583, by decide +kernel⟩
    · exact ⟨0x983164418b0a0c88506148830a7c197160c88506442830a2c1852e0c593062c2831614185220c293064cb8336141970a0c28b0614583164418b0a0c5850614d830a44193220c885064c2830a2c185160c88b062c2831614185260c291066c88322141930a0c28b0614583222c1910a0c58506149830a6c18b2e0c98506442830a4c185160c98b065c28326141852e0c291062c98316141910a0c2910614883222c1930a0c88506145830a4418b2e0c585062c2830a44185220c897064c2832614185160c28b062c883161418b0a0c2930614f83266c1910a0c88506145830a2c19b160c585062c2830a441852e0c99106442832214185160c28b065c583221418b0a0c2910614b83164c1930a0cf8506148830a2c197160c985064c2830a6c185220c591062c2833614185260c297064458322141a50a0c28b0614883164418b0a0c5850614d830a44191360c885066c2830a2c185160c597062c28316141852e0c293067c98336141930a0c28b0614583362c18b0a0c58506148830a44191260cd8506442830a2c185160c88b064c2831614185220c291062cd83261419b0a0c2910614583222c1970a0c88506154830a4c18b360c58506442830a5c185260c98b067c2832214185160c29b062c883161418b0a0c2910614b833e5c1910a0c98506145830a2c18b260c585062c2830a44185260cd91065c2834a14185160c28b067c583161418b0a0c2970614b8322441910a0c98506145830a2c193160c885062c2830a4c185220c59306442832e14185360c28b06445832e141910a0c29b061498316a418b0a0cb8506149830a4419f160cd8506442830a2c185220c593062c2831614185260c2910644b8326141970a0c28b, by decide +kernel⟩
    · exact ⟨0xb064c583222c19b2e0c591062c583162c19f160cd97062c883164c18b160c98b06445832e9418b360c58b062c583262c1912e0c597062c883162c191160cd8b0674b83164418b160c58b065c583224418b2e0c5a9062c583222c19b160c89b062c983162c18b160c88b066c883165c18b220c58b066c5833e2c191220c593062c583162c191160cb97062d283165c18b160c88b0644583264418b260c58b062c5832e2c19b360c591062cb83162c19d160c88b064cd83166c18b160c58b0644583227c18b220c59b062c583222c197160c997062c883162c18b160cd8b0644883164c18b360c58b066c583222c191360c591062c583162c191160c991062c983164418b160c88b066c583224418b2e0c58b062c5832e2c1913a0c59b062c883162c197160c88b064c883166c18b160c58b0644583264418b220c59b062c583362c19b160c893062d283162c18b160cd8b0644d83164418b3a0c58b067c583222c19b220c591062c583162c19d160cd91062cb83166c18b160cb8b064c583225c18b220c58b062c583362c191260c591062c883162c191160c98b065c883165c18b160c58b066c583364418b2e0c591062c583222c193160c89b062c883162c18b160c88b066c983164418b360c58b065c5834a2c19b220c597062c583162c191160ce9b062cf83164418b160cb8b06445832e5c18b220c58b062c583262c197260c591062c983162c19d160c88b066cd83166c18b160c58b064c583229418b360c591062c583222c197160cba9062c883162c18b160cd8b0644883165c18b260c58b0644583362c191360c5a9062c583162c191160cd91062cd83164418b160c98b066c583224418b260c58b062c583222c19b, by decide +kernel⟩
    · exact ⟨0x2e0cb85066ce830a1419d360c297066c2833e5c1850a0cd9b0614b832e1419b2e0c285066ce830a6c1a90a0cd9f06142832e6c1852e0cd850674d830a14197360c29b065c283366c1850a0cd9f0614b832e1419b3e0c285065cb830a5c1970a0ce9b0614283365c185360cb85065cd830a1419b760c29b067c2832ea41850a0cb970614e832e141a9360c285065cd830a6c19b0a0cb9706142832e74185360cb85066cb830a141972e0c2ab065c2833a6c1850a0cd970614d8336141972e0c285065cb830a6c1af0a0cb9d06142834a5c1852e0cd85065cd830a14197360c297066c2832e5c1850a0cb970614d833a1419b2e0c2850694d830a5c19b0a0cb970614283365c185360cd85066cb830a1419b2e0c29b06ec2832eac1850a0ce9b0614b832e141972e0c285066cd830a5c1970a0cd9b061428336941852e0de85066cb830a1419d360c297065c2833a5c1850a0cd9b0614d83361419b360c285065de830a5c19d0a0cd9d06142832e6c1854a0cb8506a4d830a1419b360c297065c283366c1850a0cb970614b832e1419b920c2850674b830a741970a0cb9b0614283366c185360cd85065cd830a141972e0c29b065c28336ac1850a0cb9b0614e8336141972e0c285065cd830a6c1970a0cd9706142832e5c185360cb85066d2830a141a92e0c29f066c2832e5c1850a0cb970614d833614197360c285066cb830a5c19d0a0cb9d06142832e6c1852e0cd85065cb830a141972e0c29b066c283365c1850a0cda50614b833a141972e0c2850674b830a7419b0a0d4970614283365c185360cd85065cd830a1419b3a0c297065c2832e5c1850a0dd9b0614b832e1419d360c285066cd830a5c19b0a0cd970614283, by decide +kernel⟩
    · exact ⟨0x4c18b2e0c58b066cb83226c1912e0c59106a4883362c197160c991065c883164c18b160cd9f064c883224418b2e0cb930644583362c191260c89b062c883162c193360cd97066c8831644191260c88b064c5832644191220c59b062c583226c19f260c893062cd835244197160c98b067cd83264418b220c58b0644883264c1b5220c5910644b833e2c191160cd930644d83164c18b160cf91065c983366c18b220cb910644583222c19b3e0cd91062c883162c193260c897065dd83165c191260cd8b066c5837a4c19b2e0c591062c583227c191220c99b062c8832244191160c98b0644d83264c18b3e0c58b064c883364419b2e0c593066c883362c191160c891064cb83164418b160c897065cd8322a418b260c89b0644583262c19f220c9ab062c983162c19b220c8930644883164c197220c88b0644583265c191360c597062c583224c19b220c991062cd832e7c193160cb8b0645783224418b260c58b0644883226c1933e0c59b064cb83222c191160d591064c883166c18b160c991065c883225c18b220cd9b065c583222c191360cb93062cb83162c191360c89f066c883164419b3e0c98b065c5832644191360c591062c5833644191220c893062c983226c19b160c88b0644d832e4418b220c58b065d7833644193220c59f0644883262c19b160c8910644983167c18b160cf930644b83224c18b220c991065c583262c197220cd91062cd83162c19b2e0c9910644883166c193360c88b066c583224c191260c591062c583365c193360d491062c883226c191160cb8b064c883224418b260c58b0644d83265c191260c59b066c883362c19f160cd93066c883164418b160c89106a4b83364418b220c893, by decide +kernel⟩
    · exact ⟨0x98316141970a0c2910614983162c18b0a0c88506145830a4418b160cd85062c2830a2c185220c891062c2831614185220c28b062c88316141930a0c28b0614583164c1910a0c58506145830a7419b160c585062c2830a4c185160cb8b062c2832214185160c28b065c983221418b0a0c28b0614883162c1930a0c58506148830a2c18b160c88506742830a44185160c897062c2832614185360c293062c58316141930a0c28b0614d83162c1910a0c58506145830a44193220c585062c2830a5c185160c593062c2832214185160c28b062c983261418b0a0c28b0614b83222c18b0a0c58506148830a2c19b160c58506442830a2c185160c991065c2831614185160c291062c583221418b0a0c2910614583162c1910a0c9850614b830a2c191520c585064c2830a44185260c58b062c2832214185160c297062c5833a1418b0a0c28b0614b83364c18b0a0c58506148830a2c18b220c585065c2830a2c185160c59306442831614185160c2910644583161418b0a0c2bb0614583222c18b0a0cd8506145830a2c193220c885062c2830a2c185220c58b06442831614185260c28b062c58322141910a0c2910614583265c18b0a0c98506148830a6c18b160c58506bc2830a2c185360c58b064c2831614185160c291066c883161418b0a0c2930614583164418b0a0c88506145830a2c18b220c885062c2830a2c185260c88b062c2831614185220c28b066c58316141910a0c28b061458326441970a0c58506145830a4c18b160c885062c2830a44185160c58b066c2832614185220c28b064498316141930a0c2910614883162c18b0a0cd8506145830a6c18b160c985062c2830a2c185260d291062c2831614185, by decide +kernel⟩
    · exact ⟨0x11064c8832e141910a0c2910614b8322441910a0cd8506148830a4419b3a0c885064c2830a44185260c891064c2833614185260c2a5066c88322141910a0c297061488336441910a0c9850614b830a5c191220c88506442830a44185220c99b06442832e14185360c2910644983361419f0a0c2910614983226c1930a0c8850614d830a44193220ce85066c2830a5c185220c89306442832214185220c29106448832e141910a0c2930614883224c1910a0cd8506148830a5c1912e0cd8506442830a44185260ce91064c2832214185260c293066cd8322141910a0c2910614883364419b0a0c88506148830a6c191220c885064c2830a44185220c99b06442832614185220c29706448832e141ab0a0c2930614d832e441910a0c8850614b830a44193220c885066c2830a4c185360c89106442832214185220c291067498322141930a0c29b0614883224c1930a0cb8506148830a6c1913e0cd8506442830aa4185220c991066c28336141852e0c2910644d8322141910a0c291061488322441970a0c8850614f830a44191260c885064c2830a44185260c89306742832214185220c29b064c88336141910a0c2930614d833a5c1910a0c88506148830a44197220c98506442830a44185260c89106442834a14185220c2910674d8322141930a0c2910614b8322441930a0c98506149830a4c193220c88506442830a4c185220c99106442832e14185260c29d064488322141910a0c291061488326941910a0ce8506149830a44191360c985066c2830a441852e0c893065c2832214185360c291064c88326141970a0c2930614883226c1910a0c88506148830a44191220cb8506442830a6c185220c8970644283, by decide +kernel⟩
    · exact ⟨0x360c993062cf83266c197360cd8b064c5834a2c1932e0c58b062cd83165c19b260c59b064c9832e4c197160cd8b064c583265c18b160c59b062cd832e7418b260c993065c983262c193160c98b066cb83162c18b3a0c593067c983164c197360c99b064c583262c1a9160c997062c583164c18b260cd93062cd83264c193360cb8b065c583362c193260c58b062c983166c1933e0c597064c9832e94193160cb8b065c583264c18b160c597062c983266c18b3a0cb93070cd83262c197160cb8b066cb83162c18b2e0c593066cd83166c19b2e0cd93064c583362c193160c993062c583165c18b260cd9f062c9833a4c197260cd8b064c583262c193260c58b062d783165c19d260c593066c983265c193160c98b06745832e4c18b160c593062c9832e4c18b360c9a9064cd83262c19b160c98b065cd83162c18b260c593064cb83164c193360cd9d066c5833e2c193160cd93062c583167418b2e0c997062c983366c193360cd8b065c583262c197260c58b062c983165c19b360c593066cb83264c1c7160cd8b066c583266c18b160c593062cd83265c18b2e0cb93064c983362c193160c98b064cd83162c18b260c59b064c983164c19b260cf97064c583262c193160cd9d062c583166c18b260c993062c983265c193260c98b066c583362c197360c58b062c983164c1973e0c597064cd83264c19b160c98b066c583364c18b160c593062cd83264c18b3e0cd9706a49832e2c193160cf8b066c983162c18b360c59d064c983166c1932e0cd9b06a4583262c19b160c99b062c583166c18b360cd93062cb83264c19b260cd8b065c583262c193360c58b062cf83166c197360c593064c9838e4c193160c98b, by decide +kernel⟩
    · exact ⟨0x2c18b0a0c58b061428316441852e0c58506445830a14197160c28b062c283162c1850a0c5930614b83161418b160c285065c5830a2c18b0a0c58b0614283162c1852e0c585062c8830a14191160c28b064c283162c1850a0c58b0614583161418b260c285062c5830a2c1910a0c98b0614283162c185160c585062c9830a1418b360c28b06442832e2c1850a0c58b0614583161418b160c285062c9830a4c18b0a0cd8b0614283262c185160c585062c5830a1418b220c293062c283162c1850a0cb8b0614583161418b160c285062c5830a5c18b0a0c59b0614283222c185160c985062c5830a1418b160c28b062c283164c1850a0c58b06145832e14191160c285062c5830a2c18b0a0c5970614283164c185160cf8506445830a1418b160c28b062c283162c1850a0c59b0614b831614193160c28506445830a2c18b0a0c58b0614283164c185220c585062c5830a14191160c28b062c283162c1850a0c58b0614883161418b220c285065c5830a2c1910a0c58b0614283162c185160c585062c8830a1418b160c28b065c283222c1850a0c58b0614583161418b220c285062c8830a2c1970a0c98b0614283162c185160c585062c5830a1418b220c293062c2834a2c1850a0c98b0614583161418b160c285062cb830a4418b0a0c58b06142832e2c185160c585062c5830a1418b160c29b062c283164c1850a0c88b06145832e1418b160c285062c5830a2c18b0a0c5970614283162c185160c985065c5830a1418b160c28b062c283164c1850a0c59106145832214193160c285062c5830a2c18b0a0c58b0614283167c185220c585066c5830a14197160c28b062c283162c1850a0c5970614b83161418b, by decide +kernel⟩
    · exact ⟨0x583164c19b220c891062c883264c191160cf8b0644583226c18b360c58b062cd833a6c193220c59b064c983222c193160c98b0644883164418b160c591064c983224c18b520c89b0674583222c19b160ce91062ce83162c18b220c993066c8831644193220cd8b0644583362c191360c593062c5831644191360cd9d062c8833a4c19b160c88b064c583264418b220c58b062cf83224419f260c5930644983222c193160c88b0674d83164418b160c59b0644883366c18b220c891064c583262c191160c99b062cd83162c18b260de910644f83164c1b5220cd8b066c583222c1933a0c591062c5831644193360c891062c983226c191160c88b066c583224c18b260c58b062c983364c191220c59b066c883222c1a9160cd8b0644883166c18b160c5930644d83264418b360ce93066c583362c19d160c891062c983162c18b220cd91064cd83164419b360c88b0644583222c193220c5a9062c583164419b260cd93062c8833674193160c88b066c583366c18b220c58b062c983226c1913a0c5910644d83262c19b160c98b064d783164418b160c5910644883264418b260c89106ac583222c191160c893062c883162c18b360c991064c983166c191220c98b06d4583222c19b220c59b062c583164c191360c8af062cd832644191160cd8b06ac58326a418b360c58b062cf832644191220c591066c983222c19b160c88b0644983167418b160c59b064cf83364418b360cd9f0644583262c193160c891062c883162c18b220cf930644983166c191260cd8b06445833a2c19b220c59b062c583164419b360c991062c88326441a9160c88b064c583224c18b260c58b062c883224c19b260c591066ce83, by decide +kernel⟩
    · exact ⟨0xb06d42832214185220c293062c5832e141910a0c2910614983162c1970a0c98506148830a7c18b220c58506442830a44185360c591062c2832214185160c291062c883161418b0a0c28b0614983224418b0a0c58506145830a2c19b220c585062c2830a2c185160ce9b06442831614185160c28b066c5832e1418b0a0c2930614583222c1910a0cb8506149830a2c191160c885065c2830a44185220c58b064c2832614185360c291062c58326141910a0c2930614883166c18b0a0c8850614d830aa418b220c58506442830a2c185220c593062c2831614185160c2910644983161418b0a0c28b0614583225c18b0a0c58506145830a2c197220cd85062c2830a2c185160c98b06442831614185220c28b066c58322141910a0c29b0614583362c1910a0c98506148830a6c18b160c885064c2830a441854a0c58b06442833614185260c293062c983161419d0a0c29f0614883164418b0a0c88506145830a4418b220c585062c2830a2c185220c8a9062c2831614185160c28b0644b83161418b0a0c28b0614583226c19d0a0c58506145830a2c191160c985062c2830a5c185160c88b064c2832214185220c28b066c58322141910a0c2910614883162c19b0a0c88506148830a6c18b160c98506442830a441852e0c591062c2833614185220c29b062c88316141910a0c28b0614983164418b0a0c58506145830a44193220c585062c2830a2c185160c891062c2831614185160c28b0694883221418b0a0c28b06145832e2c1910a0c58506149830a2c19b160cd8506442830a4c185160c88b06442832e14185360c291062c583221419b0a0c2910614883162c1930a0c9850614b830a4418b360c585, by decide +kernel⟩
    · exact ⟨0x220c59b062c2831614185220c28b06448833e141970a0c28b0614583165c18b0a0c5850614b830a4419f160cb85065c2830a2c185160c88b062c2831614185360c2910644883221419f0a0c28b0614583162c1910a0c58506148830abc18b360cf8506442830a6c185160cb8b062c2832214185520c29b062cb8316141910a0c28b0615283362c19f0a0c58506145830a4418b2e0c585062c2830a44185160c89b066c2832214185160c28b062c883161418b0a0c2970614d832e2c1910a0cb8506145830a2c19f160c585062c2830a5c1852e0cd9b06442832214185160c28b062c5832e1418b0a0c2910614d83164419b0a0cd8506148830a2c197160c585066c2830a6c185220c597062c2832e14185160c2910644583361418b0a0c28b0614883164418b0a0c5850614d830a2c191520c885065c2830a2c185160c59b062c28316141852e0c291065c5834a141910a0c28b0614583222c18b0a0c58506148830a6c19d220cb85066c2830a2c185160c58b06442831614185220c291062cf8336141910a0c2970614583222c18b0a0cd850614d830a5c18b220c585066c2830a2c185360cd8b06442831614185160c29b062cb83161418b0a0c29b06145832e5c1970a0cd8506145830a2c18b220c585062c2830a441852e0d48b06442832e14185160c28b065c583161418b0a0c297061488322441970a0c88506145830a2c18b160c885062c2830a6c1854a0c59706442832e14185220c28b065c58316141910a0c2970614883166c18b0a0c88506145830a74191160cb85062c2830a2c185360c591062c2831614185220c28b065cb83221419b0a0c28b0614583166c18b0a0c5850614d830a5c191, by decide +kernel⟩
    · exact ⟨0x4418b220c5910644983226c19b3e0c88b0644583222c19b160c593062c883165c18b360c891066c883266c191160cd8b06d4583222c18b2e0c593062ce831644191220cd9d064cd834a2c197160c88b0644583164418b260c591062c88336441912e0c893066c583222c191160c88b062cd83165c18b220c59b0644983224419d220cb8b0644583262c19b160c59b062cb83167418b260c8910644883264c193160cd8b065c583222c18b220c591062c983164419b220c9910644983222c193160c88b0644583164418b260c597062c883267c1912e0c891066c583262c191160cb8b062c883165c18b3a0c5930644d832244191220cb8b066c5832e2c19d160c593062c883164418b2e0c891064c8833644191160c88b066c583222c18b220c591062cb83166c19b220cb930644983222c193160c98b0644583164418b220c5af062c9833a4c1913e0c8910644583262c19b160c98b062ce83165c18b220c591065cd832244193220cd8b0644583222c193160c593062c883164418b360c9a9064c883526c191160c88b0694583362c18b220c591062c883166c1912e0cb9d0644b83222c191160cd8b065c583164418b360c593062c88326441bb360c891066c5839e2c191160c88b062cb83167418b220c591064dd83364c197220cd8b0644583222c193160c59b062c883164418b220c8930644983366c191160c88b06445838e2c18b3a0c591062c983164c191220cf91064cb83222c1a9160c98b0644583166c18b260c593062c8832244193360da9b066c583362c191160c88b062c883166c18b220c591064c883225c191360ce8b0644583222c191160c59d062c983164418b5e0c89b0644883, by decide +kernel⟩
    · exact ⟨0x583261419b160c285062c8830a2c18b0a0c98b0614283166c185220c585064c5830a1419b260c291062c283162c1850a0ce910614f83161418b160c285066c5830a6c18b0a0c58b0614283362c185360c585062c8830a1419f160c28b066c283164c1850a0c58b0614583361418b360c285062c5830a2c1930a0c99d0614283162c185160cd8506a49830a1418b360c28b066c283222c1850a0c5a90614583161419b160c285062c9830a7418b0a0c88b0614283266c185220c585062c5830a14191920c293062c283162c1850a0d58b0614e83161418b160c28506445830a4418b0a0c5910614283222c185160c885062ce830a1418b160c28b064c283166c1850a0c58b06145832214193220c285062c5830a2c1910a0c9a50614283164c185160c98506445830a1418b360c28b062c283362c1850a0c5910614d831614193160c2850674d830a7418b0a0c58b06142832244185360c585062c5830a14193160c29b062c283162c1850a0d28b0614883161418b360c28506445830a2c1910a0c5930614283162c185160ce85062ce830a1418b160c28b066c28322441850a0c58b0614583221419b360c285062cf830a2c19f0a0cd8b0614283166c185160c585064c5830a1418b220c29b062c283362c1850a0c99d0614883161418b160c28506949830a4418b0a0c58b0614283362c185360c585062c5830a1419b160c29b062c28316441850a0c98b0614583361418b220c285062c5830a2c1930a0c59b0614283162c185160ce8506449830a1418b160c28b064c283266c1850a0c5910614583261419b160c285062c9830a2c18b0a0c88b0614283166c1853a0c58506a45830a1419b360c293, by decide +kernel⟩
    · exact ⟨0x11065c9832244191260cb9b064ce83225c19f220c891065c883264419b220c99b064488322441912e0c8930644883364c191220c893066cd834a4c1912e0c99106448833644197220ce91064cb832244191220c89d0644d832244193260c89106449832e4c19b260c89b066c8832244193220cd91066c8832e5c191220c89106449832274191220c9970644883224c197360cd9306449837a44191220cb91065c883264419b360c8910644883226c191360c891064cb8322441913a0cd9b064c983227c19b220c891065c8832e4419d220cd9706448832244191520c89706448832694191220c897064d483266c191360c99106448833e4419b220cb91067cd832244191220c89b0645583224419d2e0c8910644d832e4c1932e0c897064c8832244193220ce91066c883364c191220c8910644983226c191220cd9b0644883225c197360c99b06449832644191220c991065c883264419b2e0c8910644883224c191360c891066ce8322441912e0cd9d066cd83226c193220c891064c8832644193220d29b06448832244191260c89306448834a5c191220c89b064cb833674191360ce910644883264419d220c991064cd832244191220c8930644d83224419b260c8910645d83364c197360c897066c883224419b220cb91064c883364c191220c8910644b83226c191220cb9f0644883224c19b260cb9b06449833644191220cf91066c8832e441972e0c8910644883226c1912e0c8910674d8322441912e0cb93066c983224c197220c891066c8832644197220cb9b06448832244191360c8930644883265c191220c89d064c9832e5c191260cd9106448832e44197220d291064ce832244191, by decide +kernel⟩
    · exact ⟨0x360c585062c2830a6c185220cb93062c2835614185160c28b0644b83361418b0a0c28b061488322441a50a0c58506149830a2c191160c885064c2830a94185160c89b066c2832214185220c2bb064458326141910a0c2970614d83162c1910a0c88506148830a4c1972e0c98506442830a44185760c591062c2832214185220c291062c98322141930a0c28b0614d83224418b0a0c58506148830aa4193220c585066c2830a2c185160cd9106442831614185160c2930644883221418b0a0c29b0614583262c1910a0cd850614b830a2c19b520c885064c2830a44185360c88b065c2832214185260c291062c5832e1419b0a0c297061488322a41970a0cb8506148830a4418b220c58506442830a6c185220c59b06442832614185160c2910645a83161418b0a0c2910614d83224418b0a0c88506145830a2c193360c885062c2830a2c1852e0cd97064c2831614185220c28b065c58336141910a0c29106145832e5c1910a0cb8506148830a5c191160cd85065c2830a44185360c58b064428326141852e0c291066c883221419b0a0c2930614d83164418b0a0c8850614b830a6c18b220c885066c2830a2c185220cb9b062c2831614185220c29b064498316141910a0c28b06145834a5c1970a0c58506145830a44191260cb85062c2830a44185160c88b065c28322141853a0c28b0644d83221419b0a0c2970614883222c1930a0c88506148830a4c18b160cb8506442830a5c1852e0ce9b06442832214185220c2ab062c98316141910a0c291061498316441970a0c88506145830a4419d360c585062c2830a441852e0c891062c2832614185160c28b066c883221418b0a0c28b0614883, by decide +kernel⟩
    · exact ⟨0x4418b160cd85062c2830a4c185160c58b06742832214185220c28b065cb8316141910a0c2910614d83162c18b0a0c98506145830a4418b160d485062c2830a2c185220c891062c2831614185260c28b062c88316141910a0c28b061458316441910a0c58506145830a6c19b160c585062c2830a44185160c98b062c2832214185160c28b065c883261418b0a0c28b0614d83162c1910a0c58506148830a2c18b160cd85066c2830a4c185160c897062c2833614185360c291062c583161419d0a0c28b0614883162c1910a0c58506145830a4c191260c585062c2830a6c185160c593062c2832214185160c28b062cd83361418b0a0c28b0614883262c18b0a0c58506148830a2c191160c585064c2830a2c185160d29b066c2831614185160c291062c583261418b0a0c29b0614583162c1910a0c88506148830a2c197220c585066c2830a4c185760c58b062c2832214185160c293062c583221418b0a0c28b0614b83524418b0a0c58506148830a2c18b2e0c585064c2830a2c185160c591064c2831614185160c2910644583161418b0a0c29b0614583222c18b0a0cd8506145830a2c191220c885062c2830a2c1852e0c58b06442831614185360c28b062c58326141910a0c29b0614583224c18b0a0c88506148830a4418b160c58506442830a2c185260c58b06bc2831614185160c291064c983161418b0a0c2910614583164418b0a0c98506145830a2c18b220c885062c2830a2c1852e0cd8b062c28316141852e0c28b067458316141910a0c28b06145832e4c1910a0c58506145830a6c18b160cd85062c2830a44185160c58b06442833614185220c28b066c883161419b0a0c297, by decide +kernel⟩
    · exact ⟨0xd834a4419b4a0c893064c883364c19b220c897066c883266c191260cb9d0644b834a6c191220cb93064cd8336ac193220c9970645783364419d260c99106449833e441972e0c89b064cd83224c19b2e0c891066cf83365c197260c991066cd83226c193220cb9b0674883224c193220cb930644983366c191360c99d06448832e5c1973a0cd9b06a4883364c1912e0d291064cb8326441912e0cd91066c983226c197260c893065cb832244193360d293066d283364419f360c8b5065c883266c19b220c89b064c883365c191360ce930644f83364c191220cd9d065cd83266c19b220cb970644b832e4419b360ce910644e833644193360c897065cd83226c19b260c8910694983364c19b2e0cb91064cb83224c19d220cb9f065c883226c197220c9970644d832674191360ce9b0644883364c1932e0cb93066c8833e6c1912e0c99106949833644191360ce91066ce83224c193360c89f064cd83224419b2e0cb9b067c983264419b260c893066c8832e5c193220c893066c8833a5c1912e0cd9b06449832674191220c99b064ce832e6c197220cd930644b835644197260cd910644d83264419b260c89b065cb83226c19d360c891064cb833e5c1933a0c991065cd83225c19b220c99b065c883224c19d220cb970644b832e4c1913e0cd9b0644883367419b260c997065c883266c191360cd91066cb833a441912e0cb910674983227419b360c89b065c98322441972e0cd97065cd833a44193520c89b064c88326d4197220c89b066c883266c191260cd930644d833a5c191220cd930674d833674197220cb9b0644983264419f2e0c9910644d833e4419b4a0c893064cd83224c197, by decide +kernel⟩

  obtain ⟨_, hqhi, hqp, hphi⟩ := quotient_bounds (by decide : 5 ≤ 27) ha hc hac hca hf hg
  by_contra hn
  have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
  obtain ⟨mods,hmods⟩ := rows_27 q hq hqhi
  have hpMem : p ∈ List.range' (q+1) (27*27+2-q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcheck := List.all_eq_true.mp hmods p hpMem
  simp only [Bool.and_eq_true] at hcheck
  exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
    (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_29 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 29*a) (hq : 5 ≤ q)
    (hf : (a + 29*c)^2 = p*((a+1)*(29*c+1)))
    (hg : (c + 29*a)^2 = q*((c+1)*(29*a+1))) : p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  let checkRow (m q : ℕ) (W : ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := (W >>> (7 * (p - q - 1))) &&& 127
      decide (0 < r) && excludes m p q r

  have rows_29 (q : ℕ) (hq : 5 ≤ q) (hhi : q < 32) :
      ∃ W : ℕ, checkRow 29 q W = true := by
    interval_cases q
    · exact ⟨0x5a9223458b222ce8d262c98d222c5911645491164489d162ce8b224488b223488b16345911a445a52e4458b262c691262ce91222c58d167488d164c693162c88b1a44b8b1ad498b164459126345913a3458b1a2ce9d222c697222c59316348911644e8d162c88b264468b2e4498b164c5971a7c58d227458b222c897222c9911a2c59116446911644691162c88b224c98b224488b167c59d224c5911a4458b1a2c88d3a2d2912e2c591163489f1674891162c68b225c68b2234e8b167458d224458d264458b3e2c8a51a2c9971a2c58d164c8931634891162cf8b1a4488b3e4468b164459122345ab3a5c58b222c88d222c693222c591165d5911644e8d162cf8b523488b2234e8b1644597227c59d22ac58b262c9933a2c88d2e2c58d1644691165c893162c88b1a4c88b227488b16345913e345911a4458b262c6913e2c693222c59f164488d165c88d162c68b2e4498b1a4488b164458d2e44591223458b2e2c8911a2c893222c5ab16446911634b91162ce8b4a4498b264468b16745971a445931a5c58b222c891262d2933a2c59116449911644691162c68b5e3488b22bc88b164c58d2244591264c58b1a2cb911a2ce8d262c59d16349931634897162c88b225c68b3a4468b1634591264458d3a4458b222c6a52e2c8911a2c593167488d1644b91162ce8b2234e8b1a4498b164459d227c5a9223458b222c88d222c88d262c59716448911644f91162c98b229488b4a3488b16345a51a7c59d224458b3a2c691222cb912e2c58d164488d164c69d162c88b1a5c88b1a5c88b16445932634591263458b1a2d291222c6972e2c591163489316ec88d162c98b2e7468b224498b16445911a4458d224c58b222c893222c89f1a2c591164469d1644691162c98b2644b8b225c88b165c591225c59d1a4c58b1a2d28d522cf91222c5911634b911644893162c68b224468b223488b16d458d264458d524458b4a2d5911a2cf911a2c58d164c891163489d162c88b1a44e8b4a4c68b16445912e34591, by decide +kernel⟩
    · exact ⟨0xb3e4488b224c593162c593267c5a9222c88b162d593262c891164c58b1645591164488b262c58b224c98b264c597162c5912674593222c98b162cb91262c891164c58b16448a9164c98b222c58b224548b267c591162c5932644591222c88b162ce91222ce9d167c58b1644891164c98b222c58b2674e8b5244591162c59326445973e2e78b162c891222c993167c58b165cba9164498b222c58b264c98b224c593162c5932244591262c98b162c99f262c991164458b16bcb93164488b262c58b224c88b2244593162c591264c593262c98b162c89d262c991164c58b164c893164488b2e2c58b2245e8b2674591162c591224c5972e2c88b162d793222c891164458b164c891164cb8b2e2c58b224488b2674591162c597267459d222c88b162c993222c993167458b1644891167498b262c58b264c98b2274591162c593524c591262cf8b162ce91222c893167458b164c993167488b222c58b267c98b2244593162c5912e44591222ce8b162c897262c993164c58b1644997167488b262c58b2e4498b2244593162c591224c593762c88b162c891262c993164458b1674991164488b222c58b524488b2e7c593162c5912244593262c88b162c99f562c991164458b164c991164d78b262c58b224488b2e5c5a9162c59326a4591262c88b162c99f3e2c893164c58b164c891164548b3a2c58b26d498b2644591162c59f2ebc591222cf8b162c893222c891164c58b1644e9316bc98b262c58b227498b26445a9162c59d224c591222c98b162c8913a2ce93164458b1644893164c98b222c58b3e5c88b2244591162c5932244593262ce8b162c891222c997164458b165c993165c88b222c58b3a4c88b264c593162c59122445932e2cb8b162c993262c8ab164458b16749971644e8b3e2c58b264488b224c59f162c5936a74597222c88b162c993262c891167458b1644e91164488b3e2c58b22ace8b3e4c597162c591264c59d222c98b162c991262c891164c58b1644893164ce8b222c58b, by decide +kernel⟩
    · exact ⟨0x222c59d22749932e44593162c8972244897262cf8b164c891265c891164458b4a5c8933e5cb8b222c591224c8912274591162c99f2244f93222c98b1644b93225d797164458b2e44893224488b2e2c59f3a5c8912674591162c89126748973e2cb8b165ce91225c891164c58b2e4cb972244b8b222c5912245a93227459d162c8933a448a5222c88b16449936a4c891165c58b5e44891265c88b2e2c5912294991224c591162cb912e5cf97222cb8b1644b912244e9f165c58b3a44893264488b222c5935244b9d2e4c591162c8912e448913a2c88b165cf91225ce91164c58b225c9913a4cb8b222c5932244e912244593162cb9d26448a52e2c88b16448932644997165c58b2e5c891524488b2e2c5934a4cb91225c591162c891227cb912e2c98b16449a92244e91164458b22a4b97264488b3e2c5ab22448972e44597162c891265c891262c88b165c8972e4cb91167458b224c891225c98b3a2c5972244b972244591162c99d224ce972e2c88b16448972244893164458b265c8914a7c88b3a2c591265c89d265c591162ce91224c891222c98b164cb932244997164458b2244b97224c98b262c5973a448972244593162cb9f264c8912e2c88b16448912e7c897165c58b225c991225c88b222c5913a4ce972244593162cf912244997222cb8b164489f2e4489d164458b2e44b973e7488b4a2c59126448913a4c597162cb91225c991222c88b167c99126d4b93164458b2244b91224498b222c5933e448974a44597162c89f2e44997262c88b164c8915e44891167c58b264cf91224cb8b222c591225c9912e5c593162c9972244b91222cb8b164cba92e44893164458b22448974a44b8b262c5912e4c8912644591162c8973a5cb91222dd8b164c891224cb91165c58b224499d224548b222c5972274b934a4459d162c89722448932e2cb8b165c8913e5c891164458b2e4c8a926d498b222c591225c891225c591162cb932244e97222cb8b16449972274e93164458b2644893224488b, by decide +kernel⟩
    · exact ⟨0x2c58d162c5913e74691162ce8b162e7972ebc88b163458b1634e9f4a7458b1a2c58b22446973e2c597162c58d7a94e8d162c88b162c6a51a5cb8b167458b164488d3e3458b2e2c58b3a44e9d1a2c591162c59f2274ea5162c88b162ce8d2244f8b164458b165cf911aa458b222c58b2e348973e2c597162c5971a44691162c68b162cf974a34b8b165c58b16acb97225c58b1a2c58b1a74b91222c58d162c59d3a34b91162d48b162c6974a5c68b169458b163548d2e4458b3a2c58b3a7469f1a2c597162c5912274f8d162cb8b162c8a58e5ce8b164458b164469d3a9458b3e2c58b224488d2e2c59d162c59d1a5ce9d162c88b162cf8d4a34e8b163458b167c8911a9458b222c58b3a7c8a53e2c58d162c58d3a44b97162c68b162cb9f1a4488b165c58b1634b9d223458b3a2c58b1a5c6913a2c59f162c59d563488d162cf8b162cba52e7468b167458b1645a9d2e4458b2e2c58b2e35e97222c59f162c59d2e74697162cb8b162c88d2e74b8b169458b16446971a7c58b1a2c58b227cb8d4a2c5a9162c5912244b9f162c68b162c6913a5cb8b163458b169488d4a5c58b222c58b1a448911a2c591162c58d3a34ba5162c88b162cb971aac68b167c58b1675291223458b522c58b4a5cb913a2c597162c59d1a948bd162cb8b162d29d2e3488b165c58b16746a53a4458b3a2c58b2234e8d222c58d162c5973a74691162cb8b162ce973e74b8b163458b163489f527458b1a2c58b227469d3e2c591162c58d4a5d28d162d28b162c6911a5ce8b165c58b165c88d2e3458b222c58b5644e9f1a2c591162c59d2244897162c88b162cb8d2274f8b164458b16a4f911a7458b3a2c58b3a34891222c59d162c59f1a7c697162c68b162cea92e34b8b165c58b165ce9d224458b1a2c58b1a74f97222c58d162c5912e34e91162d28b162c69d3a7c68b167458b1634b8d3a9458b2e2c58b22446a51a2c597162c5913e5cb8d162c88b162c89d3a74f8b16ec58b16446912e5c58b4a2c58b2e4578d, by decide +kernel⟩
    · exact ⟨0x88b522c98b223468b1a9459d1644591227458d1a2cb8b222c98d3e2c88d1634591164c89d164488b1a2c68b224488b2234591163458d1a4c591222c68b2e2c68d1a2ce91165c58d164488d163468b3a2c98b1a4498b1a3458d16445913a3459f3e2c68b1a2c891222c693164c58d1634891165d78b222c88b1a3468b224c591165c5931a3458d222c88b262c993222c68d16445911644691164c68b1a2c88b3a5c88b224458d163459126d45911a2c98b1a2c68d262cba91634591163468d164488b222c68b4a4468b1a34597164458d224458d1a2c68b2e2c89f1a2c891163458d1674e91163488b3a2c68b1a4488b2644597165c58d1a34597222c88b222c88d1a2c69f16445931644891163468b262c88b263488b3a3458d1644597224c591262c68b1a2d291222c88d164458d1634691164c98b1a2c88b1a3468b26445931634593263458d1a2cb8b2e2c6933a2c68d1634591164488d165c98b1a2c68b3a4ce8b1a44591163458d224c591222cf8b222c68d1a2c897164459d164468d163488b222c98b264c88b1a3459316945911a445971a2c68b262c8912e2c991163458d1644f93164c68b222c68b1a3488b224c58d164458d1a345972e2c88b1a2ce911a2c68d16445931634891163468b1a2cb8b3a7468b264c58d16345913a4458d222c98b1a2c693222c891167459f163468d1644f8b262c88b223468b1a5c597164459d265c58d1a2c88b222d78d2e2c88d16345911644891164498b1a2c68b227c98b2234591163458d1a44593222c68b3e2c68d1a2cb91167458d164488d163468b222c88b1a5cb8b1a3458d164c59122345912e2c68b1a2c991222c693164458d163489d164498b222ce8b1a3468b2244591164c5971a3458d262c88b222c89d222c68d165c5911674691164468b1a2cb8b22a4f8b225c58d1634591224c5931a2ce8b1a2c68d3a2c8911634591163468d164488b3e2c68b224468b1a34591164c58d3a7458d1a2c68b262cb931a2c991163458d1644891, by decide +kernel⟩
    · exact ⟨0x17224c891229499d227468d3a448912644b91224498d1a44b9d3a9489122748931a34893264c8a9265ce9122346913a448913a74991264c68d224489d2274891224d28d1a4c99326448912e44b911a354972644b97264c89122346a522448973e5c8934a7468d224499126448913a7528d1a5c9a92244893224c8911a34e9d227cb9d3e448912e3469122449ab2e44e972ebc68d225c89d22448932e4c88d1a74e912244b914a448911a349912674b97224489f2234691225c993224ce934a4468d3a44b912244e9d3e4498d1a5c891227c89d224489d1a34897264c99122454912e346913a5cf914a74f93224468d227489122bcb9722d498d1a448912644b912244ba51a34b9d3e4c891224c89322346a5525c8a92e5ce91224468d26448913a4cb914a7cf8d1a44893227c891224c9971a34eaf3a448913a4499122346932644e935294891229468d224489d3e4c893265c98d1a44b913e4489126a57911a3499322448a5225c8912234693225ce932644891264468d2244e972e449a92e7488d1a4c893224489d3e7c8971a34b912244991264489176346912eed59d2244897224c68d224cb9f225cb9d3a4488d1a45491224499f2644ea91a34891225c89d224489326346932e5d4912244e912e4468d2e4c991265c99d224488d1a748912274e97224c9931a348912e44e912244b933a34693264c891225c89d224468d3aa489d3a5c991224528d1a448912e5d2913a4cb9d1a34893225c8912274eaf223469726448912644991224468d2e44b973a7c891227488d1a4489f269489d3aacb911a349913a44891264cb913e34697224489d224c891224c68d225c99d2e448913e44b8d1a44f9d26449932e4c8911a3489722448933a5c89326346912244b913a448913a7468d4a949932244893227488d1a5cb9f224cb9f52448911a34991224549d3a44b9f2634691224c893224489d567c68d3a7ce912244f91264488d1aace912e74e9d224489f1a34891224cb9322bcf975234691, by decide +kernel⟩
    · exact ⟨0x1a2c58b162c68d2e5c68d162c58b164488d1a94b8b162c58b2e5dd911a3458b162c58d225ce9f222c58b162c6911a44897162c58b164468d2e34e8b162c58b1aa488d1a5c58b162c59d1a348911a2c58b162cb913a34691162c58b1644e97227c68b162c58b2234891224458b162c58d1a4469f4a2c58b162c8911a3488d162c58b16346ab223468b162c58b2e5c68d2e9458b162c5912244e8d1a2c58b162c6972294891162c58b163528d4a44e8b162c58b22346911a5c58b162c58d2e7c68d222c58b162d28d1a5cb8d162c58b16448911a34e8b162c58b227ce9d223458b162c5971a44b9f2e2c58b162c68d2234891162c58b165c88d1a5c68b162c58b1a34b911a3458b162c5912e34691222c58b162cb9d225c68d162c58b16348972e44b8b162c58b1a44691224458b162c5971a3488d6a2c58b162c6912234691162c58b16ac68d3a4468b162c58b2294e8d1a7458b162c591224489d1a2c58b162cb8d3a44b91162c58b163469d1a5c88b162c58b224468d223458b162c58d1a5ce8d1a2c58b162cb9d1a34fab162c58b16ac891223468b162c58b1a45a973a4458b162c58d3e348979e2c58b162c88d1a44691162c58b1634e911a34b8b162c58b2234697223458b162c5af227468d222c58b162cb977644b8d162c58b16446916a7488b162c58b1a3488d224458b162c591c2346911a2c58b162c68d224468d162c58b1674b8d1a5c88b162c58b2e45a971a3458b162c58d22448912e2c58b162c6971a94897162c58b167468d2e34e8b162c58b1a4488d1a4458b162c5971a34f971a2c58b162c8976a346bb162c58b1644b91224468b162c58b3e3489d2e5c58b162c58d1a5c6913a2c58b162d4911a3488d162c58b163469d223468b162c58b224468d2e4458b162c59d2e4528d1a2c58b162c6a53e74897162c58b163488d227cb8b162c58b3e346911a4458b162c58d227c68d222c58b162c88d1a4488d162c58b1644b971a34b8b162c58b2e748973a3458b162c597, by decide +kernel⟩
    · exact ⟨0x44697264c8971a3468d224c88d2e94891263468d1a4cb9f1a44991264c68d1a34e932234993269488d1a34693224469d4a4499d1a3468d3a4498d26448932e3468d1a4ceab1a4c89d3a4c68d1a349913e34b972644b8d1a3469122ac693224d5971a3468d225c98d2244b934a3468d1a74e911a4499d2e4468d1a348972634993225c88d1a34691264c6914a4e1931a3468d2e5ce8d2274e93223468d1a7c8931a4cb97224468d1a3499326352912e4498d1a3469d4a5c6a52e4c9931a3468d264c88d567cb912e3468d1a449911a4cb91224c68d1a34b9f2634893224cf8d1a3469326446ab2e752911a3468d264488d3e4c893263468d1a7c8971a4c8912ebc68d1a349933a34b912e4cb8d1a3469f224c693264c89d1a3468d2244f8d2644baf263468d1a44b9d1a448933a7468d1a34b932234893267488d1a346912e4c6933a449911a3468d2274e8d224d29d263468d1a4ce931a449ab2e4468d1a34b912634e97264488d1a3469d2e5c693225c8931a3468d564c98d265ce973a3468d1a4c9911a5c9b5224c68d1a3489d2234ba5224498d1a34693264c6915644e9d1a3468d264c88d265c993223468d1a748911a7499126bc68d1a349912635591225c98d1a34693567469d224c9931a3468d2e44b8d264c9912e3468d1a4489d1abc89d267c68d1a348972634891264cf8d1a346934a44691265cb911a3468d227cb8d3e74897223468d1a4499d1a449932e5c68d1a34ea5263489d3e4c88d1a3469722ec697265c8911a3468d265c98d2644b913a3468d1a5c9931aad5934a4c68d1a34f97223499d3a4498d1a3469126446933a448971a3468d264c98d224c893263468d1a5ce911a74b93264468d1a349912234b97225ce8d1a34693225c69322449931a3468d3e5c98d2e449933e3468d1a4c8931a5cea5224c68d1a348913a34b91264c98d1a34691267c691224cf971a3468d264c88d2274b93223468d1a457931a4c991264468d1a348af4a348932e7498d1a34693, by decide +kernel⟩
    · exact ⟨0x68d16349913e2cb8d164498b1a5c691165c68b1a3459d1a3488b224c58d222c6912e3459d1a2cb91164468d222c68d163488b2634b8d167488b1a445913a4468b1a345931a2c98d3a5c58d222c69716346a51a2c893164c68b224468d1635e8b4a3458d1a4498b1a4459d222c6931a345971a2c88d164488d262c691163468b1a44e91167c68b227458d2234b8b4a3458d1a2d28d1a445913a2c69d1634b911a2ce8d164488b223469d163468b1a5c5931a4468b2e4458d262ce93263458d1a2c88d164c6bd222c693163488b1a3528d164498b26345973e3468b1a4459f1a2c68d224c58d762cba5163488d1a2c88d164468b265c69f1634b8b1a3458d225c88b22345932e2c69f1a5c5911a2c68d164468d2e2c9911634b8b1a4488d164c68b2e745971a3488b1a3458d2e2c98d26345974a2c69116948911a2c68d164c68b26348a5163498b1a4458d1a4468b265c5911a2cb971a3458d222c88d1634693222c697164488b1a4468d167468b2e34591263488b1a7c58d1a2c6972e5c59f1a2cb911634e8d522c98d163468b3a34693164488b1a5c58d4a4c68b223459d2e2c88d1a4458d1a2c6a516446911a2c891163488b224cf8d163468b22345911a44e8b1a4458d262c68d3a34593222c88d167488d1a2c693169468b1a348911634b8b2e5c58d3a3468b52345911a2c8931a5c58d3a2c68d1634e91222ce8d164498b1a7c691164468b1a345971a3488b2e4c58d222c69326345911a2cf91164c68d262c68d163488b223488d165cb8b1a4c593225c68b1a345911a2cb8d3e5c58d262c69f16346971a2c893165c68b225c68d163488b2e3458d1a5c98b1a445912e2c6911a345971a2c98d164c88d222c691163468b1a44e97164c68b264458d223488b223458d1a2cb8d1a4c593262c69116349911a2cb8d164528b2634691163468b1a4c5971aa468b225c58d222c9912e3458d1a2ce8d1644697222c697163488b1a34b8d167488b4a34591263468b1af45971a2c68d, by decide +kernel⟩
    · exact ⟨0xd162c5a9225c5971a2c68b162c6af522ce91163458b163488d165c88b262c58b1a3468b1a74591162c58d223458d2e2d28b162c9911a2c68d164458b164c897163488b1a2c58b7a4488b2674591162c5911a44593262c88b162c68d222c89316a458b167468d165c68b262c58b3a3498b1a3458d162c5934a945931a2c68b162c99d2e2c88d163458b1634991164488b1a2c58b1a7468b224c597162c58d1a3458d222cb8b162c6911a2c691165c58b164498d163468b222c58b2244b8b1a4458d162c5915e44591262c88b162c88d262d59d164c58b1634691164cb8b222c58b3a3468b2634591162c5931a4458d1a2c68b162c893222cb8d163458b165cb91164468b1a2c58b1a5c88b264c58d162c58d2234591262ce8b162c68d1a2c691164458b1635d8d1635a8b4a2c58b227468b1a34597162c5933a7458d3a2c68b162c8935e2c891164c58b169469d164c88b3a2c58b1a3528b2644591162c5911a3459d1a2d28b162c88d222c68d163458b164489d16bc68b1a2c58b3a4488b523458d162c58d224c597222c68b162c6911a2c99d164458b163468d1634b8b222c58b1a4c68b1a4c593162c593263458d1a2c98b162d291262c697163458b1694b97164c88b222c58b2e3558b224c5a5162c58d1a44591222c98b162cb8d1a2c88d165c58b164469d163468b1a2c58b2644b8b3a3458d162c591265c5971a2c68b162c6912e2c991163458b1634e8d164498b222c58b1a3468b1a745a9162c58d223458d522c88b162dd911a2c68d164458b165c891163498b1a2c58b229488b3a5c591162c5c31a44591522d58b162c68d222c99d165c58b164c68d164468b262c58b2634e8b1a3458d162c59d3a4c5911a2c68b162c897222c88d163458b16349a5164498b1a2c58b1a4c68b2244593162c58d1a3458d222ce8b162c6971a2c691164458b164488d163468b262c58b224c88b1a5c58d162c5912294593262cb8b162c98d222c993164458b1634693167488b222c58b, by decide +kernel⟩
    · exact ⟨0x264c68d165c68b1a2c58d1a4c98b1a7c58d162cb8d1a345971a2cb8b164c6971a2c693163458b3e3528d163468b262c58d2e4c68b1a4c58d162c98d1a7c58d522cb8b16349971a2ce9d164c58b1a34697163468b262c58d3a3468b264c58d162c69d1a9458d1a2c98b165cb8d262cb8d163458b1a34993164c68b1a2c5932e3468b2e3458d162c68d267458d2e2c68b164c68d1a2ce8d164c58b4a3578d1634e8b1a2c59d1a5c68b1a34597162c693263458d262c68b164c68d2e2c69d165c58b1a7498d165da8b262c58d1a34b8b1a345a5162c6ab1a34593262c68b1634f8d262c68d164c58b2e5c693167468b1a2c58d1aa4f8b263458d162c9931a345a51a2c68b16346933a2c697163458b263468d164c68b3e2c5971a5c68b1a4c58d162d28d263458d1a2ce8b16349931a2c69d163458b26346931634e8b3a2c58d6a4c68b3e7c593162c68d1a7458d1a2c98b1634b8d1a2c9ab163458b1a5c693163468b3a2c59f2634f8b263458d162c68d265c5a51a2c68b16a4e8d1a2cb8d163458b1a34b97163498b1a2c5931a3468b2634597162ce8d2e3458d4a2c68b16746931a2c68d167c58b1a4d28d1634b8b1a2c5931a3498b1a5c593162c69326345972e2c98b163468d3a2c68d167458b1ad468d164c98b1a2c58d2e3498b1a34597162ce931a4c5931a2c68b1634697262dd8d163458b26a468d171c68b1a2c58d1a5cb8b1a4c58d162d28d1a345931a2c98b165c69d1a2c6b5163458b2e3498d163468b3e2c58d264c68b1a5c58d162ce8d1a4c58d3e2c98b16349971a2cb93167458b1a3469d163468b3e2c58d2e3468b3a5c58d162c69f1a4c58d1a2d28b164c98d2e2c98d163458b1a34e93167468b1a2c59d263468b2e3458d162c68d3a7c58d262c68b167468d1a2c98d164c58b2e3498d163498b1a2c59d1a4c68b1a3459d162c6973a3458d3e2c68b164c68d562c697164c58b1a4cb8d16bc98b262c58d1a34f8b1a34593162c6971a345933a2c68b163498d, by decide +kernel⟩
    · exact ⟨0x2cf8d262c591163469d1634e91162c98b3a9468b224468b1634593224458d1a4c58b3a2c693222c8931a2c597164ce8d1674891162c68b3a3488b1a4cb8b164458d2274593223458b222c98d1a2c88d222c59116449931634f93162ce8b3e4488b223468b16345931a7c593227458b2e2c691262c891262c58d164498d164c6b5162d28b1a34e8b1a4c88b16445912634593223458b1a2c991262c68d222c5931634897164dd8d162c88b564468b267c88b163459d1a4458d224c58b222c691222ce9d1a2c593164468d1644697162c98b2674e8b1a4488b165c59326445931a3458b1a2c88d3e2cb914a2c59116349931644991162c68b227c68b223498b164c58d1a4458d264458b222cb931a2ce911a2c58d16948931634697162c98b1a5c88b264468b1694591563459f2e4458b1a2c88d222c691222c59d16348ab164498d162c98b223468b2634e8b1644593224c58d264458b262cb93222c88d1a2c58d1674691164cb93162c98b1a4c88b224c98b1634593263459d1a4458b262c68d222c69f2e2c591164488d169488d162c68b264cf8b1a3488b164458d4a5c5914a3458b262cb911a2c893222c58d164c6ab1634893162c98b1a4498b224468b165c5911a345971a4c58b3e2c89f262c693222c5911645291164c68d162c68b2e3498b225c88b165c58d224c5933a5c58b1a2ce911a2c98d222c593163469116348a5162c88b264468b4a4c68b1634591264458d1a7458b262c69d262c9911a2c59316d498d1674993162c68b2234e8b1a4498b164458d3a4c5913a3458b222c88d1a2c88d262c59d164c8911634991162c88b2674f8b3e3468b16345971a4c591225c58b3a2c697222c991262c58d1644b8d16ac691162c88b1a3488b1a4488b16d45972234591263458b1a2c8916a2c68d3e2c5911634893167cb8d162cb8b264c68b2244e8b163459d1a4458d265c58b262c693222c8971a2c5a5164c68d1694691162c98b2e4c88b1a94b8b1644591224c593, by decide +kernel⟩
    · exact ⟨0x5911a4459d222cb8b162c68d862c893164458b164468d167468b222c58b3a4488b1a3458d162c5971a445931a2c68b162ce91262c89d163458b1634991164468b222c58b1ad468b3a7458d162c58d1a3458d222c98b162cb911a2c691164c58b16349a5163468b222c58b224468b26bc58d162c593264458d222c88b162c98d2e2ce9116ec58b16346911644b8b222c58b223468b2e34591162c5974a4458d1a2c68b162c88d222cb8d163458b16748931644b8b1a2c58b1a74e8b4a34591162c58d2234591262c68b162c68d1a2c691164458b16bc88d163498b2e2c58b1a5c88b1a34591162c5a526345973a2c68b162c893222c691164c58b16a469d164488b6a2c58b1a34b8b2274591162c5911a345a51a2c98b162d293222c68d163458b165c693164c68b1a2c58b224488b225c58d162c58d26a459d1a2c88b162c6971a2d497163458b163468d163488b3a2c58b3a4468b1a4c591162c58d6a4c58d1a2c88b162d4911a2c897163458b164d791163488b222c58b263548b224c593162c58d1a44591222c88b162da8d1a2c98d165c58b1644e91163468b1a2c58b3a3498b223458d162c591264c5914a2c68b162c6913a2d48d165c58b1634b8d164488b1a2c58b1a3468b1a44593162c591223458d3a2c88b162c69d262c68d164458b164c98d16a4e8b1a2c58b224488b1a4459d162c5a91a745913a2c88b162c68d4a2ce93164458b165c68d164468b4a2c58b265c88b1a3458d162c5971a4c5911a2c68b162c897222c891163458b1634b97165c68b262c58b1a7468b524458d162c58d1a3458d222cb8b162c8a51a2c693164458b1634893163468b4a2c58b264c68b224458d162c59d22bc58d222cb8b162c88d222c897164458b163469716bc88b222c58b2e3468b2634597162c591224458d1a2c68b162c98d3a2c88d163458b164499d165da8b1a2c58b1a4488b2234593162c58d4a345b5222c68b162c68d1a2c693167458b164528d163488b222c58b, by decide +kernel⟩
    · exact ⟨0xd162c6a522448931a2c88b164cb8d2244e91163458b2e348911a45d8b262c593225c6912234591162c88d2ea488d3a2c68b1644fbb1a44e91167458b2274897223488b262c59f1a749932244591162c69126348913a2ce8b164488d2274691165c58b1a7489d1a5c88b262c5912234b932234591162ce91225c693222c68b163489d224cf8d164458b3a446912e4c88b1a2c5a51a4488d2274591162c99122348971a2c88b16446912244697163458b3a5ce8d227488b222c59d3a448931a945ab162c98d2e44891262c88b16349931a4489d164c58b2294691223488b2e2c58d2644e8d2244593162c9911a74b911a2c88b16448933e348a9163458b1a44b91264468b2e2c5912e34e9f264458d162c88d224c691222c88b165c8911a44e8d164458b2234f912635d8b1a2c59d22446972644593162cf93224498d3a2c88b165c691264499d164458b1a4c88d2274b8b222c5932e348911a44591162c69322446913a2c98b167c88d224488d164458b22f559d1a4528b1a2c58d3a748912e34597162c8931a7c891222c68b164c6a52634891164458b2244e8d224468b262c5911a5c8a51a4458d162c89d2234e93222c98b1644891264c691164458b2e3489d224c88b222c58d22746973aa4591162cb911a44e8d222c98b1634f9122348ab164458b564469d224c68b222c591264488d3a5c58d162c69d26448931a2c88b167c98d224c89d163458b26349911a4498b222c591265c6912234593162c88d2e4488d222c68b16452911a44891167458b2644e933e3488b222c5911a4d491227c593162c6912e34b91222d58b164498d3a7c691164c58b1a448971a4488b222c59d2234e912634591162c8913a446bd262c68b1634891227c98d16bc58b264c6913a44e8b1a2c59f1a44e8d527c591162c89d223489f1a2c88b165c69d2244691163458b3a4c88d2644e8b3a2c597224c8911aec591162c88d2eec8913a2cb8b1634b931a44e9116ec58b224c697223488b, by decide +kernel⟩
    · exact ⟨0x162cb8b162cf97267498b167458b164cb93265c58b3a2c58b2e4cb933a2c593162c593564c9c3162c98b162c9974a5c98b164c58b164cb9d2e4c58b3a2c58b524c9bb262c593162c59d265c997162cb8b162cb93265c98b167c58b164ce932eac58b262c58b3a4c99d2e2c597162c5973a74993162c98b162cfa52e4d78b164c58b164c99f264c58b262c58b267c997262c5bb162c593265c993162d28b162cb933a94b8b165c58b164c9a92e7c58b262c58b6a5c9933a2c59d162c5973a4d293162ce8b162c99d264ce8b16a458b165c99f267458b262c58b265c9933e2c593162c5932e5cf93162c98b162c9972e7498b16a458b165c9932e4c58b262c58b2e4cb933e2c59d162c59d264cb93162d28b162c997265cb8b164c58b16949933a5c58b3a2c58b3e74b93262c593162c5973a7c99d162c98b162c9933a4c98b164c58b164cb933a4c58b2e2c58b264ce93262c597162c59f265cf9d162cb8b162c9933a74e8b164c58b16ace93267c58b3e2c58b3a749a9262c59d162c5934a4c997162cb8b162d2933a4e38b164c58b164cb93267c58b262c58b2674f9f262c593162c5934a5ce93162d28b162cb93267498b164c58b165c99d267458b2e2c58b3a4c99f262c5ab162c5932e4d597162c98b162cb93265cf8b165c58b165ce97264c58b262c58b3a5d4932e2c593162c5932674993162c98b162c99d26a498b167458b164c997264c58b2e2c58b2e4d4973a2c59d162c5932694b9f162c98b162ce97264cb8b165c58b165ce933a4c58b2e2c58b26bc9933a2c597162c59f267499f162c98b162c99d264ce8b164c58b164cf973a4c58b262c58b26acf9d262c597162c59d264cb93162c98b162cf935e4ce8b167c58b165c9933a4c58b3a2c58b267499d4a2c593162c597264d4a5162ce8b162cb975e4c98b164c58b16f4b97269458b262c58b264cb93262c593162c5933a4cb93162cb8b162c9932e4c98b169458b169499d2e5c58b4a2c58b264ce97, by decide +kernel⟩
    · exact ⟨0x5c593164c593225c59d222c88b3e2c9972e2c99116445911644e91165d48b2e2ce8b224c88b224c59716745972e7c597262cb8b262c991262cb97165c59d165c893165c88b222c88b3a7cb8b2e5c59116445912e44591262c98b2e2ce9d222c897164c597164d293164ce8b2e2ce8b2e44e8b264459316a45972674597222c88b222c893522c993164c5911644b911644b8b4a2c98b564c98b227c5a5165c59d225c59d2e2cb8b262cb912e2d2911644597165cf97167488b222c88b225c88b2e7c59d16945912e445913a2cb8b2e2cb972e2cb971674597164c897165c98b522cb8b3a44b8b3e4459116445932e4c59d2e2c88b222c89f222c893165c59d165ce911644f8b2e2cf8b2e5c98b2e4c59316d459d2294597222c98b4a2c997262c99116445911644e97164cb8b262c88b224c88b225c597165c59d2674591262c98b262cf912e2cba5165c593165c893164c88b222ce8b2ed4f8b2e445911644591264459d2e2cb8b2e2c897222c897164c593164cb9716ad48b3a2cb8b2644b8b265c597165c597225c5a5222c88b222c9932e2de9316445911644b91164498b562c98b265c88b227c597165c5972e4c597262d48b2e2cb912e2cb9116945971674b9316bc88b222c88b225cb8b3a5c59316445913a445915e2cb8b562cb9d2e2c89d164c59d165c8ab165cb8b2e2d48b3e44e8b2644591164c5972e5c597222c88b222c893222c99716945971644b911644b8b2e2c98b3e4d78b525c597165c59d225c5973a2c98b262c9913e2cb911644591164e49d164cb8b222c88b225c88b225c597165c5932644591262cf8b2e2ce972e2cf931694593164c893167488b2e2cb8b2e7c98b3e445911644591525c59d3a2cb8b222c897222c893164c59d165cb9d1644e8b262cb8b264498b265c59d165c597225c593222c88b2e2cf932e2d59116445911644991164c98b262c98b227488b2274597164c597264c5933e2cb8b3a2cb913a2cb97165c593167489d, by decide +kernel⟩
    · exact ⟨0xe911a4c9915244e8d2234e9326348a5224499f1a4c69d224469d5ea49913a3488d3a44f8d26448913e746bb1a4c8911aa489d227c88d22354a93a34e91224d4911a44691224469f3a7489d2234f8d227c88d224489d264c6911a4489d1a44991564488d3a34e9322348913ea489d1a4c69122ac69f26449912234e8d5244e8d2244e933a7c6931a4499d1abc8a5224488d26349913a3489d2644f911a446913a74693224c8914a3488d227c88d227529d3a446911a7ce911a449912244e8d3e3489d223529322748931a4469f56746913e44893263498d3e4488d264d49f22d46911a748931a4c891224de8d26352912234f9156449911a4469d26a46932244f9d223488d224488d3a755913e4469d1a454911a44891267498d2234891263489d22748911a946933a44691224ce912634e8d224548d3e4c89d224469d1a7c8931a4489f3e94e8d26348936a34e913a448911a7469d227c69126748c3223488d224ce8d3a44f9122746911a44e911a4529326bc88d223619f223489d22448af1a7c6917a4469d4a44e91263488d3a7cf8d224c8913a746a91a748911abc99d3a4498d2234f913a34f9122449931a4c69d224469322ac89d223488d3a4c98d26448a526446911a448911a7cf9d224c88d3a34893223489122a4e9d1a4469122746913a449912234e8d527488d2244993224c69d1a448931a74e913a4488d5e34991263489126bc9931af46913a746ab224c8912234e8d3e4498d227cf913a446911a4499f1a7489f2245e8d223489d22348933e4d2911a44693264469152448914a3498d227488d267489322946911a74e9d1a44e91227d78d3a349912234eab3a748931a4469d227c69d224489d3e3548d3a4488d3e44e913e446911a94e9f1abc8913a4c88d223489122349935e455911aac69126446912244f933a3488d224558d227c89322446a51a749911a448a93a44e8d3e348913e34e9f224c8911a7c6a92274691224c9af263528d227c98d, by decide +kernel⟩
    · exact ⟨0x11162c58b164468d1a3498b162c58b225c88d1a3458b162c5971a448911a2c58b162ce912234893162c58b16a4893224c68b162c58b1a34991224458b162c58d1a3469d222c58b162c8971a3468d162c58b1634e9d263468b162c58b2644691225c58b162c591224c88d222c58b162c6912e4c991162c58b163468d3a4488b162c58b223468d1a4c58b162c5913e4468d1a2c58b162cf8d264498d162c58b164c8911a7488b162c58b2244991263458b162c58d1a449914a2c58b162c68d1a34893162c58b164c88d1a3468b162c58b1a449911a3458b162c5972634891222c58b162c8932244691162c58b16349912644f8b162c58b1a346a9224458b162c5931a3468d2e2c58b162c8912e3468d162c58b164c69f264c68b162c58b224c88d224458b162c59122449911a2c58b162c68d225cb93162c58b163468d1a7c88b162c58b3e4468d1a3458b162c58d224c88d1a2c58b162c8af1a4c893162c58b164c991223548b162c58b1a44893227458b162c58d1a34893222c58b162c98d1a34691162c58b16449911a3468b162c58b2234893223458b162c591264c691222c58b162c991264488d162c58b1634693225c88b162c58b1a3468d264458b162c5913e3468d1a2c58b162c691224c68d162c58b164498d264c98b162c58b2644b911a4458b162c58d224489d222c58b162c68d1a44f93162c58b164468d1a3498b162c58b2e5c88d1a3458b162c5931a449911a2c58b162c9912634991162c58b164d593224468b162c58b1a34891264458b162c58d1a34691262c58b162c8931a3468d162c58b1634893223468b162c58b2244691264458b162c593224c98d222c58b162c6932294891162c58b163468d2644e8b162c58b223468d1a4c58b162c593225c68d1a2c58b162c98d224498d162c58b16448a51a4ce8b162c58b224c8a9223458b162c58d1a44891262c58b162c68d1a34893162c58b169488d1a3468b162c58b1a5c9911a3458b162c591, by decide +kernel⟩
    · exact ⟨0x224c8912244b932e7488d1a749a92644e9122448931a34991224cb933a4c89322346913e749932245297265c68d2644891227499f6a4488d1a7cb93224c8912244b971a34891264ce93524499122346ab265cb91225cb93269468d22448912e4d5932244e8d1a5c9912e4489122749971a34897567c997224c89122346932e4c8913a4cba53e4468d22448934aec991225c98d1a5c8af2244891265c99d1a34e933a4cb912e4489122346932e4489d267499d227c68d22449972e4c891267d48d1a44e9122448973a4ce911a34b932e5c8a9224489126346a92244b9326949912e4468d224d2933a448934a5c98d1a4c8912244997265c8911a349bb2e4499122448932e34691224cb972e4c897224468d3e7c997224499726a4e8d1a44891225c99d3a448931a34b93227c89122449932e34691265c9af2644991224468d4a4c991225cb932e4c88d1a448912e4ceaf2244e931a349912644891225cb9726346932674997224c891224468d2e5c8912e5c9933a44b8d1a4489d2674991227c9971a3489722448913a4e193223469f4a4d5912644891225c68d26448a52674ea5227488d1a4499d2e4c8912e4cb931a3549122448933e4ce912234697265c8972244891524c68d2244b933e4cb91564488d1a4cb9726448933a5c9af1a348912244e9d265c89126346972e44f9122448932e7468d22949932e4c897224488d1a7499722449973a4c9911a34891224cb932e4489d3a346a5224c891224499d267468d265cb972645291224488d1a4ce91224e193525c8931a348912e4cf9f22449a926346912e44891224c997264468d3a4d293224c8912244e8d1a4c8912e5c99726449911a3489f2674b9122749bd4a3469322448912e5cf93224468d3a4ce912644891225c98d1a448972e4c99f22748911a34e932e4c8912e4cb97263469122448972674991227c68d267489322448912e4cb8d1a44b933af4b9156448911a34b972644897265c99d2234691, by decide +kernel⟩
    · exact ⟨0x3488b3a44e8d165c88b1a4c5913e4488b1a3459f1a2cb8d2274591222c69116346911a2cb93164468b224468d1634e8b225c58d1a4488b1a4459d222c8931a3459f1a2c88d164c8912e2c691163468b1a4cb91167468b225c58d223498b264c58d1a2d28d1a44591222ce9f16349931a2c88d164488b22346af163468b1a4c591525c68b4a4458d3a2c89d52f458d1a2c98d164c691222ce911634b8b1a3498d1644b8b22345ab223468b1a445973a2c68d224458d3e2cba5167488d1a2c88d164468b2e9489f1634f8b1a3458d229488b22345914a2c6971a4459d222c68d164468d222cba5164488b1a4488d164468b4a445931a3488b1a3458d562c8913e34597262c691165c991222c68d164c68b3e34b93164498b1a4458d1a4468b22745971a2c8931a3458d222c89f16346932e2c691164c88b264468d167468b2e3459122d4b8b1a4c58d1a2c6914a745971a2ce971634e8d222c99f163468b2e3469d164488b224458d264468b26345913a2c88d1a4458d1a2c693165ce911a2cf91163488b2274b91163468b223459d1a4548b224458d222c68d26345973e2c88d164488d1a2c69d165c88b1a34891163488b4a745932e3468b22345911a2c891227458d4a2c68d1634e97222c98d164498b1a7469d164488b1a345931a3488b2e4459d3a2c69126345911a2c891164c68d262c68d1634f8b225c88d164c98b1abc5932244b8b1a345911a2da8d224c593562c697163469f1a2c897164468b264c68d163488b3a4458d1a7c88b1a74591222ce911a345911a2cf8d165cf97222c693163468b1a44e9d165c68b564458d263488b224458d1a2cb8d1a4c5912e2c89116348911a2c88d165ce8b2234691163468b1a4c591267468b224458d222cb91224458d1a2cb8d164469f3a2c897163488b1a3498d167c88b3a345913a3468b1aac593262c68d224c58d222c891165d28d1a2c98d164468b2244f911634e8b1a3458d2e4488b2634593222c69f, by decide +kernel⟩
    · exact ⟨0x98b162c891222c68d164c58b16ac893164c68b1a2c58b263498b264c58d162c59d22445933a2c88b162c68d222d78d164458b163468d164c98b1a2c58b267468b1a3459d162c593264c58d1a2c68b162c6934a2ce9d163458b164c98d164488b522c58b1a74e8b1a4c593162c58d1a345914a2cf8b162c98d1a2c691167458b16a4eab163468b3a2c58b224498b523458d162c5911a4c59d222c68b162c89f262c9a9167458b1634691164c68b262c58b1a3468b3a4c58d162c59d223458d1a2c88b162d291222c68d163458b1634991164c98b1a2c58b3e4c68b2674593162c58d264458d3e2c98b162c68d1a2c993164c58b164c68d163528b3a2c58b264c98b1a34593162c5a926745911a2c68b162c88d3a2c893163458b164cebb164488b262c58b1a3498b3a3459f162c58d1a34593222c68b162c89d1a2c68d164458b1644993163468b1a2c58b1a4488b3a4c58d162c5932234593562c88b162c691262c693164458b163468d167498b222c58b3e3468b1a4c591162c59d3a4458d1a2c98b162c993222c88d163458b16946a9164ce8b1a2c58b4a4c98b4aa4593162c58d1a7c5911a2c98b162c68d1a2c89d163458b164498d163468b262c58b3e4ce8b1a3458d162c58d267c593222c68b162c8911a2cf91164c58b1634993163488b222c58b1a3468b264c59d162c5911a3458d262cf8b162c991262c68d164458b164c89316a468b1a2c58b263488b267c58d162c59d4a44593262c88b162c68d222da8d164c58b163468d164498b1a2c58b567468b1a34593162c593264c58d1a2c68b162c6933a2c891163458b167498d1644e8b262c58b1a4d28b1a4c593162c58d1a34591222ce8b162c98d1a2c691164c58b164489d163468b3e2c58b224cf8b263458d162c5911a745a9262c68b162c891222cf9d167458b1634693164c68b222c58b1a3468b3a4c58d162c593223458d1a2c88b162c9a5222c68d163458b1634e91164ce8b1a2c58b, by decide +kernel⟩
    · exact ⟨0xd1a7c68b3a44597162c99d1a3458d222cb8b163469d262c693164c58b1a4468d165c68b2e2c591263498b1a4458d162c69d224c5911a2c98b163488d222c88d163458b223469f164488b1a2c58d2e4c68b4a34593162c88d1a4458d1a2c68b165c6911a2c991163458b264498d163468b222c59f1a4488b1a5c58d162c68d223459d7a2c88b1644e8d1a2c697164458b1a34891163488b222c58d263468b2e34591162c8911a4458d222c68b16349a9222c88d165c58b1a4469d164468b1a2c5911a3498b2e5c58d162c69d5e345911a2c88b164c68d2e2c68d163458b223488d1644e8b1a2c591227468b1a34591162c88d264458d222c68b16346911a2c991164c58b3e4468d163488b222c58d1a4c98b1a5c591162c6911a345911a2ce8b164ce8d222c6af163458b1a5c897164468b222c58d263488b223458d162c88d1a445935e2c68b16348971a2cf8d167458b3a34691163468b1a2c59d1a5c68b227458d162c891223458d1a2ce8b16446a52e2c691163458b1a3488d164488b2e2c591223468b1a4c591162c68d3a7458d222c88b163498d1a2c98d164c58b2244691163488b1a2c58d2244f8b2634591162c6911a5c5931a2c68b165c68d222c89d163458b1a7488d164c68b222c5911a34e8b1a3458d162c98d2234591222c68b1644b931a2c68d164458b2234e91163488b1a2c58d1a5c68b224459d162cb911a3458d3a2cf8b16346912e2c693167c58b1a5c68d164468b222c597263498b1a4458d162c69122445911a2c88b163488d262c88d163458b2234691167c88b1a2c58d224468b3a345a5162c98d1a4c58d1a2c68b165c69f1a2cb9f163458b264488d163468b3a2c5931a4488b1a4c58d162c68d22345912e2c88b167d28d1a2c691164458b1a35a911634b8b222c58d223468b3a34597162cba51a4458d222c68b163489d3a2c88d165c58b1a4469f164c68b1a2c5911a34e8b224458d162c69322345911a2ce8b164468d, by decide +kernel⟩
    · exact ⟨0x1644691162d28b2e34b8b1a3488b16a459d22445971a3458b1a2cf91222cb8d4a2c58d1634e911694b97162c68b1a7468b225ce8b163458d1a3458d3a4458b222c6a51a2c6971a2c591165c88d163468d162c88b2e7528b1a4468b16445912ed45913a3458b1a2c88d222c891222c59f16346971644891162cb8b223468b3a34b8b165c5911a7458d1a4458b4a2c8973a2cf8d1a2c58d1644891165c691162c68b1a4488b227c88b163458d223459d2e4458b1a2c68d1a2c6973a2c597163488d163488d162c88b3aa468b1a3468b16445912e4458d3a3458b2e2ce9d222c8971a2c58d165c6971694e9f162c88b1a34e8b2244b8b164459f1a345911a7458b222c88d4a2c68d2e2c5911644f91164468d162c68b525ce8b223488b163458d227459d225c58b1a2c6911a2d291222c58d163468d1634891162c88b1a4468b1a7c68b165c591223458d1a3458b3a2ce912e2c69d1a2c597165c891167d28d162c68b3a3488b4a44f8b164458d1a4459d4abc58b222c88d1a2c88d2e2c59d165c6911634691162c88b2e7d28b4a3468b163459d225c5911a7c58b1a2c6973a2c8912e2c58d1634e8d1645297162c68b1a3468b1a4488b165c58d3e3458d223458b3a2c8911a2c68d1a2c59f164489d163488d162ce8b225cf8b2e4468b16345911a4459d2e4458b2e2c68d222c897222c5a5167468d167c691162ce8b3a3488b1a34b8b167459722445a51a3458b1a2cba5222cb8d2e2c58d1634b911644e9d162c68b1a5c68b225c88b163458d1a3458d4a7458b222c6911a2c6911a2c5911674f8d163468d162c88b225ce8b1aa468b16445913a44591223458b1a2cb8d2e2c891222c59d16346a5167489f162dd8b223468b3e3488b165c5911a7458d1a4458b222c891222cb8d1a2c58d16448911644691162c68b1a4548b2e5c88b163458d223459f3a7458b1a2c68d1a2c6912e2c5911634b8d1634f8d162c88b227468b1a3468b165c59d3a4458d, by decide +kernel⟩
    · exact ⟨0x2c88d1a2ce8d163458b1634e91163488b1a2c58b1a3468b2234597162c58d223458d262c68b162c6931a2c68d164458b167488d163488b1a2c58b1a3488b1a5c591162c5913e34591262c88b162c68d222c68d164c58b167468d164488b1a2c58b263528b1a34591162c5911a4c5971a2c68b162c693222c88d163458b165c68d167468b1a2c58b1a44e8b1a4c58d162c58d1a345911a2c88b162c6931a2c69d163458b163488d163468b2e2c58b264c68b1a4458d162c58d1a7458d262c98b162c8911a2c9ab167458b1634693163468b222c58b4a3468b3e4458d162c5911a4458d1a2c88b162c88d262c88d163458b1635291167468b1a2c58b2e3468b223458d162c58d227458d222c68b162c68d1a2c98d164458b1634f8d163488b1a2c58b1a4c68b1a3459d162c591223458d3a2c68b162c68d3e2c691164458b16d498d164c98b222c58b1a3488b1a34597162c5931a34591222c68b162c88d3e2c68d167458b1644691169468b1a2c58b1a5cb8b2e3458d162c59d1a345931a2c68b162c691222c693163458b163468d164468b222c58b1a4c68b1b2458d162c58d223458d1a2c98b162c9911a2c691163458b1634693163498b222c58b227c68b2244593162c58d1a4458d1a2ce8b162c88d1a2c89d163458b164c693163468b222c58b3a3548b263458d162c58d22445971a2c68b162d28d1a2c88d163458b1634e931634b8b1a2c58b1a3468b263459f162c58d2e3458d222c68b162c6911a2c68d164c58b164488d163498b1a2c58b1a34e8b1a5c591162c5932e34593262ce8b162c68d222c68d167c58b164c68d165c88b1a2c58b223498b1a34591162c5911a445911a2c68b162c69d222c98d163458b164468d164468b1a2c58b1a4498b1a4458d162c58d1a345931a2c88b162c6911a2c691163458b163498d163468b222c58b227468b1a4c58d162c58d1a4458d262c98b162cb9f1a2d491164458b1634693163468b2e2c58b, by decide +kernel⟩
    · exact ⟨0x88b164c9912e4c68d164458b5635291227528b1a2c58d265c697225c597162c99d1a4498d262cb8b163469f2e3489d164c58b3a4c68d227468b3a2c5913a74f8d1a5c58d162c6913a4d2911a2d58b1694e8d3e74893163458b2234f9d1a44f8b2e2c58d3a446932634593162c88d1a94e8d222c68b164c8911a34991165c58b2e44b91263468b222c5931a4cfb5567458d162c6932234e93262c98b165cf8d2e4469f164458b1a348931a4cf8b222c59d2e346913a34591162c993264468d3e2c68b16352972274b8d164c58b224c69d2244b8b1a2c5931a7cb8d264459f162c6972e348971a2c98b169468d264c691163458b3e74b8d1a44b8b2e2c591227c99d1a34597162c88d225cb97222c68b16352a51a75291164458b3a44693263488b262c58d1a7c88d3b94591162c9911a34e931a2cf8b165ce91223469d163458b1a748ab227c68b222c59d2634ebb264c58d162d28d3a4469f562c88b16355931a4c88d16bc58b56346913a3498b1a2c591264c68d22945af162cb9d3a4c88d1a2c98b16446973e44e9f163458b1a4558d264488b3a2c5972e34b9d1ad4593162c68d264c691262d58b1644b8d1a5c98d167c58b224d2931a3488b1a2c58d2244bb52e34593162c9911a44b9d3e2c68b16746972634993164c58b1b1c88d3a5c68b2e2c5931a349911a7458d162cea5223469d2e2c88b164ce93224468d164458b5e34e913a4498b1a2c58d3a7469f2e5c59d162c89d1a4c88d3a2cb8b163469d3a35e91165c58b224c68d227c68b3a2c59d227498d1a4458d162c6932ed4e911a2d78b164488d3a4c893163458b22348971a7488b262c58d264c6935634591162cb8d1a74b8d222c68b164c89d1a34fa5164458b2e449974a3468b262c5931a4489d2e7458d162c6972234893262c88b16ece8d2e7c697164458b1a349911a4d78b222c59d3e346932234593162c99f264468d2e2c68b16349a54a4488d164c58b4a74697225c88b, by decide +kernel⟩
    · exact ⟨0xb163458b165c6972e7458b1a2c58b2244b8d2e2c58d162c58d2e44b97162c88b162c69f1a5da8b163458b163468d3a3458b2e2c58b2e4468d1a2c591162c58d22d4b8d162c88b162cb911a44b8b163458b165ce913a3458b222c58b223489f5e2c59d162c58d1a44691162cb8b162cb8d1a3548b165c58b17848971a3458b1a2c58b2235591222c58d162c5a94a5c691162c68b162c697227488b169458b163488d2e4458b1a2c58b1a346971a2c591162c591223468d162cb8b162c697225c68b164458b1644e8d4a7458b1a2c58b224489d1a2c597162c5971a748a5162c88b162c68d2e34f8b164458b167468d1a5c58b222c58b3e5c88d1a2c58d162c5911a44bab162c68b162cb9f223488b163458b1634ebd225c58b3e2c58b1a446913a2c58d162c58d1a3488d162c88b162cb9d1a3468b165c58b1634b913a3458b522c58b2e44697222c58d162c5973e5cb8d162c88b162c88d2e44b8b167c58b16346911a5c58b222c58b223468d4a2c597162c591224468d162c68b162cb8d4a44b8b163458b165c8971aa458b1a2c58b1a448912e2c591162c58d2e34b91162c68b162c68d1a7468b167c58b167cb8d1a3458b2e2c58b1a5ce911a2c597162c59722348a9162c68b162c8972e4468b164458b167469f2e4458b2e2c58b1a3488d222c59f162c5971a34691162cb8b162cb9f3a3468b163458b164469d22a458b1a2c58b225c88d2e2c58d162c58d5e5d297162cb8b162c6911a7488b163458b163468d223458b222c58b2e4468d1a2c591162c58d224488d162c88b162cb971a5c88b163458b1644e912e3458b2e2c58b3a34891222c59f162c58d1abc697162ce8b162cb8d1a34f8b167458b1644bbb1a3458b1a2c58b2e34e97222c58d162c5913a44691162c68b162c6912e7c88b165c58b1634b8d2ea458b1a2c58b1a346911a2c59d162c5912e3468d162c88b162c6975e5c68b165c58b164488d2e4458b1a2c58b2e44b91, by decide +kernel⟩
    · exact ⟨0x1a2cf8b262d591262c893163459116a4b93170c68b222c68b3a3498b225c58d164458d3e44591222c98b1a2c9931a2c88d164c59f163499d163488b1a2c98b2e4468b26445931634591267458d222c88b222c6913a2c99116a4593164498d1644b8b222c98b223498b1a745ab164c59322445d3562c88b262c98d3a2cf8d16445a916a4891165ce8b1a2c88b225c88b263459116345931a44591262c68b222c693222ce97167c58d164c88d164468b262c88b1a7ce8b1a4458d164459d3a34591262c98b1a2c89d222c691164c59116349931644b8b3a2e38b225c68b2244593164c5931a7458d222c98b2e2c8932e2c9911644591164469f164c68b262c98b224c88b224c58d167c591227c5931a2e78b1a2c98d222cb9d16345931634893167488b222c68b264468b2e34591164458d2e4458d262c68b3a2ce9f1a2c897164c58d164d591163498b3a2cb8b1a44e8b224c5971644593263459d222c88b222c98d262c693164c5911644b91164488bc22c88b2e3498b2234593165c5913e4c591222c68b3a2d591262c98d167458d1644693164c88b1a2c88b1a44b8b2e44593163459126345911a2c88b262c6913a2c6971634593165c88d164c98b222c68b3a44f8b1a44591164c58d224459d3e2c88b222c8931a2cf971644593164c6911634e8b2e2c88b26a488b3a4c59316ac5971a745911a2c98b222c99d262c9911634591164cb9f164468b562c68b223488b224458d164458d264c591262c98b1a2c89f1a2c88d167c5931634893163488b1a2cf8b225c68b3a445911634591224c58d222cb8b3e2c697222c8a91644593164488d16a4b8b262cb8b263488b1a5c591164c59d2274593222c88b262cf8d222c98d16445911644991164c98b1a2c98b264c88b2234597163459d1a4459f2e2c68b262c691522c89716ac58d164ce8d165c68b222c88b1a5cb8b1a7458d16445913a34591222cb8b1a2c99f2e2c693165c59d1634993, by decide +kernel⟩

  obtain ⟨_, hqhi, hqp, hphi⟩ := quotient_bounds (by decide : 5 ≤ 29) ha hc hac hca hf hg
  by_contra hn
  have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
  obtain ⟨mods,hmods⟩ := rows_29 q hq hqhi
  have hpMem : p ∈ List.range' (q+1) (29*29+2-q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcheck := List.all_eq_true.mp hmods p hpMem
  simp only [Bool.and_eq_true] at hcheck
  exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
    (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))

end OMA.CrystalOddMultipliers

theorem proofH2 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro a c m p q hlo hhi ho hcop hac hca ha hc hf hg hq
  have ht : m = 27 ∨ m = 29 := by
    obtain ⟨k,hk⟩ := ho
    omega
  rcases ht with rfl | rfl
  · exact OMA.CrystalOddMultipliers.multiplier_27 ha hc hac hca hq hf hg
  · exact OMA.CrystalOddMultipliers.multiplier_29 ha hc hac hca hq hf hg

end Asm2

namespace Asm3

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H2.R1.H2.R1

/-!
# Odd crystal multiplier 31, quotient at least five

At fixed m the two quadratic equations eliminate c, leaving an integer polynomial in a
(the eliminant of the parent reduction). For every quotient pair with p different from q,
a table entry gives a modulus at which the eliminant has no root; Lean checks every residue.
Each row of moduli is stored in chunks of 32, so that looking one up stays cheap in the kernel.
At m = 31 the row (p, q) = (140, 5) has the integer root a = 1: there the eliminant
factors as a linear factor times a cubic with no root modulo 11, as at multiplier 17
upstream, and 3 <= a excludes the linear factor.
-/

namespace OMA.CrystalOddMultipliers

private theorem quotient_bounds {m a c p q : ℕ} (hm : 5 ≤ m) (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hac : a ≤ c) (hca : c ≤ m*a)
    (hf : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hg : (c + m*a)^2 = q*((c+1)*(m*a+1))) :
    4 ≤ q ∧ q < m+3 ∧ q ≤ p ∧ p < m*m+3 := by
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (5 : ℤ) ≤ c := by exact_mod_cast hc
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hca' : (c : ℤ) ≤ m*a := by exact_mod_cast hca
  have hf' : ((a : ℤ) + m*c)^2 = p*((a+1)*(m*c+1)) := by exact_mod_cast hf
  have hg' : ((c : ℤ) + m*a)^2 = q*((c+1)*(m*a+1)) := by exact_mod_cast hg
  have hp0 : 0 < ((a : ℤ)+1)*(m*c+1) := by positivity
  have hq0 : 0 < ((c : ℤ)+1)*(m*a+1) := by positivity
  have ma : (15 : ℤ) ≤ m*a := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-5 by omega) (show 0 ≤ (a : ℤ)-3 by omega)]
  have qlo : (3 : ℤ)*((c+1)*(m*a+1)) < ((c : ℤ)+m*a)^2 := by
    nlinarith [sq_nonneg ((c : ℤ)-m*a),
      mul_nonneg (show 0 ≤ (c : ℤ)-5 by omega) (show 0 ≤ (m : ℤ)*a-3 by omega)]
  have qhi : ((c : ℤ)+m*a)^2 < ((m : ℤ)+3)*((c+1)*(m*a+1)) := by
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (c : ℤ) by omega)
    have ha2 := mul_le_mul_of_nonneg_left hac' (show 0 ≤ (m : ℤ)^2*a by positivity)
    have hsum : ((c : ℤ)+m*a)^2 ≤ ((m : ℤ)+3)*(m*a*c) := by nlinarith only [hc2,ha2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (c+1)*(m*a+1))
      (by positivity))
  have phi : ((a : ℤ)+m*c)^2 < ((m : ℤ)^2+3)*((a+1)*(m*c+1)) := by
    have hacm : (a : ℤ) ≤ m*c := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (c : ℤ) by omega)]
    have ha2 := mul_le_mul_of_nonneg_left hacm (show 0 ≤ (a : ℤ) by omega)
    have hc2 := mul_le_mul_of_nonneg_left hca' (show 0 ≤ (m : ℤ)^2*c by positivity)
    have hsum : ((a : ℤ)+m*c)^2 ≤ ((m : ℤ)^2+3)*(m*a*c) := by nlinarith only [ha2,hc2]
    exact hsum.trans_lt (mul_lt_mul_of_pos_left (by nlinarith : (m : ℤ)*a*c < (a+1)*(m*c+1))
      (by positivity))
  rw [hg'] at qlo qhi
  rw [hf'] at phi
  have hqp : q ≤ p := by
    let x : ℤ := a + m*c
    let y : ℤ := c + m*a
    let z : ℤ := m*a*c+1
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hz : 0 < z := by dsimp [z]; positivity
    have hxy : y ≤ x := by
      dsimp [x,y]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (sub_nonneg.mpr hac')]
    have h1 : x^2 = (p : ℤ)*(z+x) := by dsimp [x,z]; linear_combination hf'
    have h2 : y^2 = (q : ℤ)*(z+y) := by dsimp [y,z]; linear_combination hg'
    have h : 0 ≤ x^2*(z+y)-y^2*(z+x) := by
      rw [show x^2*(z+y)-y^2*(z+x) = (x-y)*((x+y)*z+x*y) by ring]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    rw [h1,h2] at h
    have hh : (q : ℤ)*((z+x)*(z+y)) ≤ p*((z+x)*(z+y)) := by
      calc
        _ = q*(z+y)*(z+x) := by ring
        _ ≤ p*(z+x)*(z+y) := sub_nonneg.mp h
        _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hh (by positivity) : (q : ℤ) ≤ p)
  have hqlo : 3 < q := by exact_mod_cast lt_of_mul_lt_mul_right qlo hq0.le
  have hqhi : q < m+3 := by exact_mod_cast lt_of_mul_lt_mul_right qhi hq0.le
  have hphi : p < m*m+3 := by
    have hp' := lt_of_mul_lt_mul_right phi hp0.le
    rw [pow_two] at hp'
    exact_mod_cast hp'
  exact ⟨by omega, hqhi, hqp, hphi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem multiplier_31 {a c p q : ℕ}
    (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 31*a) (hq : 5 ≤ q)
    (hf : (a + 31*c)^2 = p*((a+1)*(31*c+1)))
    (hg : (c + 31*a)^2 = q*((c+1)*(31*a+1))) : p = q := by
  let l (m p q a : ℤ) : ℤ := (m^3*q-2*m^3-m*p+2*m)*a+m*m*q-m*p

  let v (m p q a : ℤ) : ℤ := (1-m^4)*a^2+(m^3*q-p)*a+m*m*q-p

  let b (m q a : ℤ) : ℤ := (2*m-m*q)*a-q

  let d (m q a : ℤ) : ℤ := m*m*a^2-m*q*a-q

  let eliminant (m p q a : ℤ) : ℤ :=
    v m p q a ^ 2 - b m q a * v m p q a * l m p q a + d m q a * l m p q a ^ 2

  have eliminant_zero {m p q a c : ℤ}
      (hf : (a+m*c)^2=p*((a+1)*(m*c+1)))
      (hg : (c+m*a)^2=q*((c+1)*(m*a+1))) : eliminant m p q a = 0 := by
    have hb : c^2 + b m q a*c + d m q a = 0 := by
      dsimp [b, d]
      linear_combination hg
    have hl : l m p q a*c + v m p q a = 0 := by
      dsimp [l, v]
      linear_combination hf - m^2 * hg
    have hv : v m p q a = -(l m p q a*c) := by linarith
    dsimp [eliminant]
    rw [hv]
    linear_combination (l m p q a)^2 * hb

  have eliminant_modEq {m p q a a' r : ℤ} (h : a ≡ a' [ZMOD r]) :
      eliminant m p q a ≡ eliminant m p q a' [ZMOD r] := by
    have hl : l m p q a ≡ l m p q a' [ZMOD r] := by
      dsimp [l]
      exact (((h.mul_left _).add_right _).sub_right _)
    have hv : v m p q a ≡ v m p q a' [ZMOD r] := by
      dsimp [v]
      exact ((((h.pow 2).mul_left _).add (h.mul_left _)).add_right _).sub_right _
    have hb : b m q a ≡ b m q a' [ZMOD r] := by
      dsimp [b]
      exact (h.mul_left _).sub_right _
    have hd : d m q a ≡ d m q a' [ZMOD r] := by
      dsimp [d]
      exact ((((h.pow 2).mul_left _).sub (h.mul_left _)).sub_right _)
    dsimp [eliminant]
    exact ((hv.pow 2).sub ((hb.mul hv).mul hl)).add (hd.mul (hl.pow 2))

  let excludes (m p q r : ℕ) : Bool :=
  (List.range r).all fun a => decide (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) a % r ≠ elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) a % r)

  have excludes_sound {m p q r : ℕ} (hr : 0 < r)
      (h : excludes m p q r = true) (a : ℤ) : eliminant m p q a ≠ 0 := by
    let residue := (a % (r : ℤ)).toNat
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    have hcast : (residue : ℤ) = a % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hlt : residue < r := by
      exact_mod_cast (show (residue : ℤ) < r from hcast ▸ Int.emod_lt_of_pos a hr')
    have hn := List.all_eq_true.mp h residue (List.mem_range.mpr hlt)
    have hEl : elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue % r ≠
        elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue % r :=
      of_decide_eq_true hn
    -- eliminant = elimNatA - elimNatB, so a vanishing eliminant forces equal residues
    have hne : eliminant m p q (residue : ℤ) % (r : ℤ) ≠ 0 := by
      intro hz
      apply hEl
      have hsplit : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) =
          eliminant (m : ℤ) (p : ℤ) (q : ℤ) (residue : ℤ) := by
        simp only [elimNatA, elimNatB, eliminant, v, b, d, l]
        push_cast
        ring
      have hsub : ((elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) -
          elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue) % (r : ℤ) = 0 := by
        rw [hsplit]
        exact hz
      have hEm : (elimNatA (m^8 + 2*m^6*p + 2*m^6*q + m^4*p^2 + m^4*q^2 + 6*m^4 + 2*m^2*p + 2*m^2*q + 1) (2*m^6*p + m^5*p*q^2 + 6*m^5*q + 2*m^4*p^2 + 4*m^4*p*q + 4*m^3*p*q + 2*m^3*q^2 + m^2*p^2*q + 6*m^2*p + 2*m*q) (m^6*q^2 + m^5*p*q^2 + m^4*p^2 + m^4*p*q^2 + 2*m^4*p*q + 4*m^4*q + 6*m^3*p*q + m^2*p^2*q + 2*m^2*p*q + 4*m^2*p + m^2*q^2 + m*p^2*q + p^2) (2*m^5*q^2 + 2*m^4*p*q^2 + 2*m^3*p*q + 2*m^2*p*q + 2*m*p^2*q + 2*p^2) (m^4*q^2 + m^3*p*q^2 + m*p^2*q + p^2) residue : ℤ) % (r : ℤ) =
          (elimNatB (m^6*p*q + 4*m^6 + 4*m^4*p + 4*m^4*q + m^2*p*q + 4*m^2) (2*m^7*q + m^6*p*q + 3*m^5*p*q + 2*m^5*q^2 + m^4*p*q^2 + 6*m^4*p + m^3*p^2*q + 6*m^3*q + 2*m^2*p^2 + 3*m^2*p*q + m*p*q + 2*p) (2*m^6*q + 3*m^5*p*q + 2*m^4*p + 4*m^4*q^2 + 2*m^3*p^2*q + 2*m^3*p*q^2 + 4*m^2*p^2 + 2*m^2*q + 3*m*p*q + 2*p) (2*m^4*p*q + m^3*p^2*q + m^3*p*q^2 + 2*m^3*q^2 + m^2*p^2*q + 2*m^2*p^2 + m^2*p*q^2 + 2*m*p*q) (m^2*p^2*q + m^2*p*q^2 + 2*m^2*p*q) residue : ℤ) % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      rw [← Int.natCast_mod, ← Int.natCast_mod] at hEm
      exact_mod_cast hEm
    have hmod : a ≡ (residue : ℤ) [ZMOD r] := by
      rw [hcast]
      exact (Int.mod_modEq a r).symm
    intro hz
    have he := (eliminant_modEq (m := m) (p := p) (q := q) hmod).eq
    rw [hz, Int.zero_emod] at he
    exact hne he.symm




  let checkRow (m q : ℕ) (W : ℕ) : Bool :=
    (List.range' (q+1) (m*m+2-q)).all fun p =>
      let r := (W >>> (7 * (p - q - 1))) &&& 127
      decide (0 < r) && excludes m p q r

  let checkQ5 (mods : Array (Array ℕ)) : Bool :=
    (List.range' 6 958).all fun p =>
      if p = 140 then true
      else
        let r := (mods.getD ((p-6)/32) #[]).getD ((p-6)%32) 0
        decide (0 < r) && excludes 31 p 5 r

  have row31 : ∃ mods : Array (Array ℕ), checkQ5 mods = true := by
    exact ⟨#[#[17, 17, 17, 11, 11, 11, 17, 13, 11, 17, 17, 17, 13, 17, 11, 11, 11, 17, 13, 11, 13, 17, 19, 17, 17, 11, 11, 11, 17, 17, 11, 13], #[19, 13, 17, 17, 11, 11, 11, 41, 17, 11, 29, 17, 13, 17, 13, 11, 11, 11, 27, 13, 11, 17, 31, 17, 19, 13, 11, 11, 11, 17, 17, 11], #[13, 27, 29, 37, 17, 11, 11, 11, 13, 29, 11, 17, 19, 13, 17, 17, 11, 11, 11, 13, 41, 11, 17, 17, 47, 17, 13, 11, 11, 11, 17, 17], #[11, 17, 13, 31, 29, 27, 11, 11, 11, 31, 17, 11, 17, 13, 27, 13, 17, 11, 11, 11, 13, 19, 11, 17, 17, 17, 13, 17, 11, 11, 11, 19], #[17, 11, 17, 17, 17, 19, 0, 11, 11, 11, 17, 31, 11, 37, 13, 17, 19, 17, 11, 11, 11, 17, 13, 11, 19, 17, 17, 13, 31, 11, 11, 11], #[17, 13, 11, 13, 17, 17, 17, 27, 11, 11, 11, 17, 17, 11, 13, 71, 13, 17, 29, 11, 11, 11, 17, 17, 11, 19, 31, 13, 17, 13, 11, 11], #[11, 17, 13, 11, 17, 17, 17, 17, 13, 11, 11, 11, 17, 17, 11, 13, 17, 19, 17, 17, 11, 11, 11, 13, 17, 11, 27, 29, 13, 17, 17, 11], #[11, 11, 13, 17, 11, 31, 17, 17, 17, 13, 11, 11, 11, 37, 17, 11, 17, 13, 17, 47, 17, 11, 11, 11, 17, 17, 11, 17, 13, 29, 13, 17], #[11, 11, 11, 13, 19, 11, 17, 27, 17, 13, 17, 11, 11, 11, 37, 31, 11, 17, 17, 27, 17, 19, 11, 11, 11, 17, 17, 11, 17, 13, 53, 41], #[19, 11, 11, 11, 29, 13, 11, 17, 17, 31, 13, 17, 11, 11, 11, 19, 13, 11, 13, 17, 17, 29, 17, 11, 11, 11, 41, 17, 11, 13, 17, 13], #[27, 29, 11, 11, 11, 17, 19, 11, 31, 17, 13, 47, 13, 11, 11, 11, 17, 13, 11, 43, 17, 17, 17, 13, 11, 11, 11, 17, 37, 11, 13, 17], #[17, 17, 31, 11, 11, 11, 13, 17, 11, 17, 27, 13, 17, 27, 11, 11, 11, 13, 17, 11, 19, 31, 17, 17, 13, 11, 11, 11, 17, 17, 11, 17], #[13, 17, 17, 17, 11, 11, 11, 17, 17, 11, 19, 13, 29, 13, 17, 11, 11, 11, 13, 17, 11, 31, 31, 27, 13, 17, 11, 11, 11, 19, 17, 11], #[27, 17, 17, 17, 17, 11, 11, 11, 41, 17, 11, 17, 13, 17, 31, 17, 11, 11, 11, 17, 13, 11, 17, 29, 19, 13, 17, 11, 11, 11, 17, 13], #[11, 13, 19, 17, 17, 17, 11, 11, 11, 31, 53, 11, 13, 17, 13, 17, 27, 11, 11, 11, 17, 17, 11, 17, 17, 13, 19, 13, 11, 11, 11, 27], #[13, 11, 17, 17, 31, 17, 13, 11, 11, 11, 37, 27, 11, 13, 17, 17, 29, 17, 11, 11, 11, 13, 17, 11, 17, 17, 13, 19, 19, 11, 11, 11], #[13, 19, 11, 27, 17, 17, 27, 13, 11, 11, 11, 17, 19, 11, 19, 13, 17, 17, 29, 11, 11, 11, 17, 19, 11, 17, 13, 17, 13, 29, 11, 11], #[11, 13, 17, 11, 17, 29, 17, 13, 41, 11, 11, 11, 17, 17, 11, 29, 27, 17, 17, 17, 11, 11, 11, 17, 17, 11, 17, 13, 17, 17, 17, 11], #[11, 11, 17, 13, 11, 19, 17, 19, 13, 17, 11, 11, 11, 17, 13, 11, 13, 29, 29, 17, 17, 11, 11, 11, 19, 17, 11, 13, 17, 13, 17, 17], #[11, 11, 11, 19, 17, 11, 17, 41, 13, 27, 13, 11, 11, 11, 17, 13, 11, 17, 19, 19, 29, 13, 11, 11, 11, 17, 31, 11, 13, 37, 17, 17], #[17, 11, 11, 11, 13, 19, 11, 17, 17, 13, 17, 29, 11, 11, 11, 13, 17, 11, 17, 17, 19, 37, 13, 11, 11, 11, 31, 17, 11, 17, 13, 27], #[17, 17, 11, 11, 11, 27, 19, 11, 17, 13, 17, 13, 17, 11, 11, 11, 13, 17, 11, 17, 17, 17, 13, 19, 11, 11, 11, 17, 29, 11, 19, 17], #[17, 31, 17, 11, 11, 11, 17, 29, 11, 27, 13, 17, 17, 19, 11, 11, 11, 17, 13, 11, 17, 17, 17, 13, 29, 11, 11, 11, 17, 13, 11, 13], #[19, 17, 17, 29, 11, 11, 11, 17, 17, 11, 13, 31, 13, 17, 17, 11, 11, 11, 17, 17, 11, 17, 17, 13, 17, 13, 11, 11, 11, 17, 13, 11], #[29, 17, 27, 17, 13, 11, 11, 11, 17, 17, 11, 13, 37, 29, 17, 17, 11, 11, 11, 13, 17, 11, 19, 17, 13, 17, 17, 11, 11, 11, 13, 17], #[11, 17, 29, 17, 29, 13, 11, 11, 11, 17, 17, 11, 17, 13, 29, 27, 17, 11, 11, 11, 17, 27, 11, 17, 13, 17, 13, 17, 11, 11, 11, 13], #[43, 11, 17, 17, 19, 13, 31, 11, 11, 11, 17, 17, 11, 17, 17, 19, 27, 19, 11, 11, 11, 41, 17, 11, 17, 13, 19, 17, 17, 11, 11, 11], #[31, 13, 11, 17, 17, 17, 13, 17, 11, 11, 11, 27, 13, 11, 13, 17, 17, 31, 31, 11, 11, 11, 17, 19, 11, 13, 17, 13, 19, 17, 11, 11], #[11, 17, 41, 11, 31, 17, 13, 17, 13, 11, 11, 11, 17, 13, 11, 17, 17, 17, 17, 13, 11, 11, 11, 17, 17, 11, 13, 19, 17, 17, 19, 11], #[11, 11, 13, 17, 11, 31, 19, 13, 17, 17, 11, 11, 11, 13, 17, 11, 17, 17, 17, 17, 13, 11, 11, 11, 17, 17, 11, 29, 13, 31]], by decide +kernel⟩

  have no_cubic_root {A B C D a r : ℤ}
      (hr : 0 < r)
      (hc : ∀ z : ℤ, 0 ≤ z → z < r →
        ¬ (((A*z+B)*z+C)*z+D ≡ 0 [ZMOD r])) :
      ((A*a+B)*a+C)*a+D ≠ 0 := by
    intro h
    let z := a % r
    have hz : a ≡ z [ZMOD r] := (Int.mod_modEq _ _).symm
    have h₁ := (hz.mul_left A).add_right B
    have h₂ := (h₁.mul hz).add_right C
    have h₃ := (h₂.mul hz).add_right D
    rw [h] at h₃
    exact hc z (Int.emod_nonneg _ hr.ne') (Int.emod_lt_of_pos _ hr) h₃.symm

  have exceptional140 {a : ℤ} (ha : 3 ≤ a) : eliminant 31 140 5 a ≠ 0 := by
    have hn : ((2235813841*a-325830119)*a-15659281)*a-140121 ≠ 0 := by
      apply no_cubic_root (r := 11) (by decide)
      intro z h₀ h₁
      interval_cases z <;> decide
    rw [show eliminant 31 140 5 a =
        225*(a-1)*(((2235813841*a-325830119)*a-15659281)*a-140121) by
      dsimp [eliminant, l, v, b, d]
      ring]
    exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) hn

  have equal_q5_m31 {a c p : ℕ}
      (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 31*a)
      (hf : (a+31*c)^2 = p*((a+1)*(31*c+1)))
      (hg : (c+31*a)^2 = 5*((c+1)*(31*a+1))) : p = 5 := by
    obtain ⟨_, _, hle, hhi⟩ := quotient_bounds (by decide : 5 ≤ 31) ha hc hac hca hf hg
    by_contra hne
    have hroot : eliminant 31 p 5 a = 0 :=
      eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg)
    have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
    by_cases h140 : p = 140
    · subst p
      exact exceptional140 ha' hroot
    obtain ⟨mods, hmods⟩ := row31
    have hpMem : p ∈ List.range' 6 958 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hcheck := List.all_eq_true.mp hmods p hpMem
    simp only [h140, if_false, Bool.and_eq_true] at hcheck
    exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ) hroot

  have rows_31 (q : ℕ) (hq : 6 ≤ q) (hhi : q < 34) :
      ∃ W : ℕ, checkRow 31 q W = true := by
    interval_cases q
    · exact ⟨0x111a343870e4458b161c387262c58b0e1c38b22a48870e1c58d162c3870e44e8b161c387162c98d0e1c38b16445870e1c6971a2c3870e2c58b261c387162c58d0e1c3971a746870e1c68b162c3870e3458b161c38716349930e1c38b1a2c5870e1c697162c3870e2c58d3a1c387162c98b0e1c38d1a4c5870e1c58b16343870e2c58b2e1c387225c6910e1c393162c5870e1cf8b162c3870e2c98d261c387164c58b0e1c3971a2c5870e1c58b1a343870e2c591161c3871a3468b0e1c38b162ce870e1c58b16343870e74b931a1c3871a2c58b0e1c391162c5870e1c58d26343870e2c68b161c3871a5c58b0e1c38b16346870e1c58b3a2c3870e4c68d161c387162c5930e1c38b162cb870e1ce9322443870e3458b161c3875e2c58b0e1c38b22349870e1c593162c3870e5c68b161c387162ce8d0e1c38b16345870e1c6971a2c3870e2c58b221c387162c58d0e1c38d264cb870e1c68b162c3870e5c58b161c387163488d0e1c38b3a2c5870e1c6bb162c3870e2c58d221c387162d28b0e1c39d1a445870e1c58b164c3870e2c58b1a1c38726348930e1c3af162c5870e1c68b162c3870e2c68d4a1c387165c58b0e1c38d1a2c5870e1c58b26343870e2c58d161c387264c68b0e1c38b162c6870e1c58b16343870e34b8d3e1c3871a2c58b0e1c393162c5870e1c58d1a343870e2c88b161c3871a3458b0e1c38b16449870e1c58b3e2c3870e4489d161c387162c59f0e1c38b162c8870e1c88d2e343870e5c58b161c3871a2c58b0e1c38b2e346870e1c58d162c3870e4468b161c387162c9970e1c38b16345870e1c99d262c3870e2c58b1a1c387162c58d0e1c38d4a349870e1ce8b162c3870e5c58b161c387163548d0e1c38b3e2c5870e1c693162c3870e2c5c3221c387162c68b0e1c38d26945870e1c58b167c3870e2c58b221c3871a3488d0e1c3a5162c5870e1c68b162c3870e2ce8d2e1c387163458b0e1c3931a2c5870e1c58b1a7c3870e2c58d161c3872634f8b0e1c38b162c6870e1c58b164c3870e3468d221c387222c58b0e1c38d162c5870e1c5932e343870e2c98b161c3872e4c58b0e1c38b16446870e1c58b262c3870e34f8d161c387162c58d0e1c38b162ce870e1c98d1a343870e3458b161c3871a2c58b0e1c38b3a94b870e1c58d162c387, by decide +kernel⟩
    · exact ⟨0xe35287261c8871a5c3910e4c3914a1c9871a1c88d0e7c38d0e74f87221c6871a443910e443972e1c687521cb910e343970e448871a1c68726943970e943911a1c8873e1cb8d0e943910e346871a1c8871a743970e7c38d221c887361cb910e4438d0e44687361c6873e4c39f0e3438d261c887261c8970e343910e448871a1c9873a6c38d0e3439f221c887221ce8d0e4c39b0e74687261ce871a3438d0e4438d261cf872e1c6930e4439d0e4c8873e1c68722343910e34391361d5871a1c6910e443930e5c8871a1cd87225c38d0e943973a1c6871a1c99d0e443930e446872e1c887223439f0e4c38d1a1c687221c6910e443910e34e87261c9873e4439f0e343911a1c9871a1cb930e4c38d0e34e87221cd874a4438d0e44391261c687221c8970e3438d0e4c887221cb875e343910e4c3911a1cb87261c68d0e343910e34b87221d2871a943930e44391221cb871a1cb8d0e4438d0e4c887221c6871a6c3930e5c39f221c687261c8910e343910e749871a1c687227c3910e7c3971a1c987221c88d0e443910e346871a1d4871a443910e7c38d221c887521c8ab0e6c38d0e7c6872e1c6873a6c3910e3438d2e1cd87221c8910e343970e7de871a1c887264438d0e343af261ce872e1c98d0eec3930e44687261c8871a3438d0e4c38d361c887261c6910e6c3910e44f87221c68722343930e3439b221c8871a1c6910e443a50e449871a1d287267438d0e443933a1c6871a1c89b0e7c3910e44687361c9872e343910e4438d1a1c687221c6970e4c3ab0e348872e1c987224439d0e343931a1cb871a1c89d0e4438d0e348872e1c887225c38d0e44391261c687361cb910e3438d0e6c887221cf8722343970e743a91a1d287221c68d0e343970e35587521c8871a443970ea439b3e1c8871a1cb8d0e4438d0e5cf873a1c6871a443930e74391221c687221c9970e343930e449871a1c68726443af0e443911a1c887221c88d0e5c3930e346871a1c9871a443910e5c38d5e1c9872e1d2930e4c38d0e74687221c687224c39b0e3438d221ce872e1c99b0e343910e4c8871a1c8873a5c38d0e34397221cf87261c88d0e7c3910e4c687261ce871a3438d0e9438d221cd87221c6930e443910e449873a1c68726343910e3439f221c8871a1c6970e4c3930e6c987, by decide +kernel⟩
    · exact ⟨0x1c3910e1c38b0e1cb870e1cd870e2c3870e4c3871a1c387161c38b0e1c3910e1d7870e1c5870e2c3870eac3871a1c387161c3910e1c38d0e1cb870e1c8870e2c3870e4c3871a1c387161c3910e1c38d0e1c5870e1c9870e443870e2c387161c3872e1c38d0e1c38b0e1c5870e1c8870e7c3870e2c387221c387361c38d0e1c38d0e1c5870e1c6870e743870e2c387221c3872e1c38b0e1c3910e1c8870e1c5870e2c3870e44387221c387161c38b0e1c3910e1c6870e1c5870e7c3870e4c387221c387221c38b0e1c3930e1c6870e1c5870e443870e34387161c3872e1c3910e1c38b0e1c5870e1c8870e4c3870e2c387161c387221c3910e1c38b0e1c6870e1c8870e343870e34387161c387221c3910e1c38b0e1d5870e1c8870e2c3870e343872e1c387161c38b0e1c3910e1c8870e1c5870e2c3870e44387221c387161c3970e1c3ab0e1c8870e1cb870e2c3870e443871a1c387161c3970e1c3910e1c5870e1d2870e443870e2c387161c3871a1c3b50e1c38b0e1c5870e1cb870e6c3870e2c3871a1c387221c39d0e1c38d0e1c5870e1c8870e443870e2c3871a1c387221c38b0e1c38d0e1ce870e1c5870e2c3870e4c387221c387161c38b0e1c38d0e1c9870e1c5870e443870e74387221c387221c38b0e1c3970e1cf870e1c5870e443870e4c387161c387221c38d0e1c38b0e1c5870e1c6870e443870e2c387161c3874a1c3930e1c38b0e1c6870e1c6870e5c3870e34387161c387261c3910e1c38b0e1c6870e1c8870e2c3870e34387221c387161c38b0e1c3910e1c6870e1c5870e2c3870e34387221c387161c3970e1c3910e1c8870e1c8870e2c3870e34387221c387161c3910e1c39b0e1c5870e1c8870e343870e2c387161c3871a1c3910e1c38b0e1c5870e1c8870e343870e2c3871a1c3871a1c3910e1c3930e1c5870e1c8870e443870e2c3871a1c3871a1c38b0e1c38d0e1cb870e1c5870e2c3870e443871a1c387161c38b0e1c38d0e1c8870e1c5870ed43870e443871a1c387221c38b0e1c38d0e1c8870e1c5870e443870e44387161c387221c38d0e1c38b0e1c5870e1c6870e443870e2c387161c387261c38d0e1c38b0e1c8870e1c6870e4c3870e44387161c387221c38d0e1c38b0e1c6870e1c6870e2c3870e7c3872e1c387161c38b, by decide +kernel⟩
    · exact ⟨0x591222c58d162c58b1a2cb8d162c68b162c58d1634f8b164c58b162c88b1a4458b262c58b1674597262c58d162c58b222cb8d162c68b162c58d165c68b164458b162c98b1a5c58b262c58b164459d262c59f162c58b2e2c88d162c68b162c58d164c68b165c58b162c68b1a7458b3a2c58b165c58d222c591162c58b3e2cb9f162c68b162c58d164468b163458b162c68b1a4c58b222c58b165c58d2e2c59d162c58b262c891162c68b162c59d167c68b163458b162c68b3a3458b522c58b164458d222c593162c58b2e2cf9d162c88b162c591164c68b163458b162c68b523458b222c58b163458d262c597162c58b222c6af162c98b162c5931644b8b163458b162c68b2e3458b1a2c58b163458d262c597162c58b262c691162c88b162c593164cb8b163458b162c88b223458b1a2c58b163459d1a2c591162c58b2e2c69d162cb8b162c5a9164488b167458b162cb8b263458b1a2c58b16345971a2c597162c58b1a2c691162cb8b162c59f1634b8b164458b162c88b2e5c58b1a2c58b16345b51a2c58d162c58b1a2c693162c98b162c591163498b16a458b162c98b224c58b1a2c58b164c59d1a2c58d162c58b1a2c88d162c98b162c597163488b164458b162cb8b2e4c58b2e2c58b16445911a2c58d162c58b1a2c98d162c88b162c58d1634b8b167458b162d28b1a4458b262c58b167c5972e2c58d162c58b1a2c98d162c68b162c58d163488b16a458b162c98b1a7c58b222c58b164459d522c58d162c58b3a2cf8d162c68b162c58d167468b164c58b162c88b1a7458b262c58b1674591262c591162c58b4a2ce8d162c68b162c58d164468b169458b162c68b1a4458b222c58b164c58d2e2c593162c58b222c891162c68b162c58d165c68b163458b162c68b1a7458b2e2c58b164c58d222c597162c58b2e2c99d162c68b162c597165c68b163458b162c68b223458b522c58b167458d262c591162c58b222c997162d48b162c593165c68b163458b162c68b2e3458b3e2c58b163458d2e2c59f162c58b3a2c697162c88b162c59716a548b163458b162c68b223458b1a2c58b163458d222c591162c58b262c693162cb8b162c591164488b163458b162c98b2e3458b1a2c58b163459f1a2c59d162c58b2e2c691162da8b162c593164cf8b167458b, by decide +kernel⟩
    · exact ⟨0xb164439d2e4488b2e1c58b262c9970e5c5912e2c587165cf91222c393162ce8b221cb911674f8b0e445a9266c987224458b222c3933a44597361c59316448930e2c893162c8875294ba9166c38b165c5913a1c98b224c58b0e2cb91224c587222c5c716443af262cd97161cf8b224499b0e4488b16a4587364488b2e4438b2e2c8912e1c5937a2c5910e6c8917a2c987162c98b3e5c391164cb8b161c59d224548b0e4c58b222cb8722445a97a2c397165c99d261c89d162c88b0e5c891165d287164c5912e7c38b3e6c58b221cb9b2e745910e2c591165c987222cb9d162c38b2245293161cd8b16445a90ebcb8b3a44587262c8a526d4391262c593161c891362c8910e2cd8b225ce87165c98b165c391227c98b221c58b3a2c99d0e4459f222c58716448933e2c397162c88b261c897165c88b0e5c59726ac887266c58b362c39122945932e1c5911674b910e2c997162cf872e7499b164438b1644597361c88b2ea458b0e2c8934a445872e2c59116d439f2e2c891161c88b266cb910e74e8b165c587225ce8b224c38b222cb935e1c59f222c59b0e4499d262c887162c98b3a4439f164488b161c5913e4cd8b0e4c58b262c8872e94591222c39d1674b91221cb91162d58b0e44e93164cb871644593224438b3a4458b3e1c9a9264459f0e2c59d164c8872e2cb9b162c38b524c891161ce8b169459f0e5cf8b225c587222cd9f22443932e2c597161cd93222cb930e2c88b2e74987164488b164439f267488b4a1c58b3a2c8910e7c5912e2c587164ce9b3e2c391162cb8b221cbaf164498b0e5c59f2245487224458b3a2c393364c5932e1c59316448970e2c891162c987266c891167438b164c591221cb8b364c58b0e2d491224c587222c59d16743a9222c9a5161cb8b26448930e94b8b16445873e4488b2e6c38b362c9973e1c5913a2c5910e74991222c987162cf8b2274391164cb8b161c597364cf8b0e4458b222de872644597262c39716448932e1c89b162c88b0e4cb93169488716a45913e5c38b225c58b261c991225c5910e2c5971644f872e2cb93162c38b2244d9d161c88b167459b0e4488b2644587262c891567c3973a2c591161c8914a2cb910e2c98b3e5ce87169498b167c3af224498b3a1c58b222cf9d0e445933a2c587164cf97, by decide +kernel⟩
    · exact ⟨0x2e2c8870e2c691162c387164c68b161c38b163468b0e1c58b225c5870e4c58d1a2c3871a2c5911a1c38d162cb8d0e1c89116346870e3468b16bc3875e5c58b221c38b363458d0e1c58d1a2c5870e2c693162c387162cb8d161c38b163488b0e1c68b1a345870e7c58b3e44387222c58d221c38d3e2c98d0e1c68d162c6870e4498b16343871634d8b221c38b223458b0e1c5931a2c5870e2c58d262c387162ce8d161c38d164468b0e1c68b165c8870e3458b1a3438722345913e1c3911a2c5970e1c691162c6870e2c68d16343871674b8b161c38b1a4458b0e1c58b1a345870e2c58d222c387222c693161c393162c6910e1c68b16346870e3498b2e5c3871a4458b1a1c3931a2c5970e1c58d1a2c8870e2cf91162c387163468b161c38b16a468b0e1c58b26345870e7c58d1a2c3871a2c5911a1c393162c98d0e1c88d16348870e3468b16343871a4458b2e1c38b3e3458d0e1c58d3a2c5870e2c68d162c387162cd9f161c38b163498b0e1cb8b2e345870e3458b1a44387222c58d221c38d3a2c98d0e1c88d162c6870e4468b164c387163488b1a1c38b223458b0e1c59d1a2c5870e2c5915e2c387162c68d161c38d164488b0e1c68b166c6870e4c58b1a343871a3458d3a1c39b4a2c5930e1c691162c6870e2c68d1634387163488b161c38b1a4458b0e1c58b1a5c5870e2c58d1a2c387222ce93161c397162c6910e1c68b16446870e3468ba234387227c58b1a1c38d1a2c5970e1c5911a2d5870e2c98d162c387163468b161c38b167468b0e1c58b2e345870e3458d2e2c3871a2c58d1a1c39f162c8910e1c88d16348870e3498b16343871a3458b1a1c38b56bc58d0e1c58d222c5870e2c88d162c387162c69b161c38b1634b8b0e1cb8b3a345870e3458b1a343871a2c59d2e1c38d2e2c68d0e1c98d162cf870e4c68b164c387164488b1a1c38b1a3458b0e1c59f222c5870e2c5911a2c387162c68d161c38d163488b0e1c88b164c6870e5c58b1a443871a3458d1a1c38d262c5910e1c69d162c6870e2c69b164c387163468b161c38b264458b0e1c58b1a445870e2c5931a2c3871a2cb8d161c391162c6910e1c68b165c6870e5c68b2234387223458b221c38d1a2c58d0e1c5911a2c9870e2cb8d162c387163488b161c38b163468b0e1c58b, by decide +kernel⟩
    · exact ⟨0x2d78d167c58b2634593164488b1a2c593262c68b224c593162c891165c58d1a2c88b164468b262c991163458b2e4c58d164488b262c593222cb8b1a7459f162c68d164c5933a2c88b1644b8b1a2cb91164c58b2674591163488b3a2c58d222c98b2634591162cf91164c5913a2c68b164c98b222c997165c58b1a4c591165c68b262c59f1a2d48b2e4458d162ce931634591262c88b16d488b222c68d165c58b223459116a498b1a2c59f262c68b2244593162c993164c58d262cb8b163468b262c9ab164458b224c58d167c88b262c5932e2c88b1a44593162c691164c5911a2c98b164488b262c993163458b224c597164c88b2e2c58d3e2c88b2634593162cb8d165c5a9262c68b164c88b1a2c893164458b2e4c591163468b262c5911a2c88b2eac58d162c9931634593222c88b164c98b2e2c693164458b1a34591165cb8b262c591262c68b264c5ab162cf93165c58d222cb8b1634e8b262c88d165c58b2244593165c98b1a2c591262c98b2e4459d162c6a916445911a2c98b164c68b262c893163458b224458d164c98b222c5913a2c98b1a34593162cb8d1644593222c68b164c88b1a2c997164458b2644593163558b222c58d1a2c88b564c593162c89d1634593262cf8b16ac98b262c691164458b1a7c593164468b222c593222c88b267c58d162c893164459f262c98b163498b2e2c88d164c58b3e34593164498b1a2c591222c68b264c591162c89f164c58d1a2d58b167468b222c891163458b264458d164498b522c591222c98b1a5c591162c68d164c597222c98b164da8b1a2c991164c58b26445931634b8b222c58d222c98b2234591162c99316445932e2c68b164558b222c997164c58b1a7459d165c68b222c5931a2cf8b224c58d162cb9116345932e2c98b1644b8b222c68d165c58b263459f164488b1a2c593262c68b224c593162c891165c58d3e2c88b163468b262c991167c58b2e4c58d164488b3a2c593222c98b1a4c59f162c691164c5971a2c88b164498b262cb91163458b265c591164c88b262c58d222c98b3a34591162c98d165c591262c68b164cb8b1a2c99f164c58b224c591163468b262c5931a2d48b264458d162c9ab16345913a2c88b167488b222c693164c58b1a34591164c98b2e2c59f262c68b2244593, by decide +kernel⟩
    · exact ⟨0x593221c387163458d0e1c393167c6870e1c68d16443870e4458d161c3871a345910e1c38b1a445870e1c69316343870e2c991161c387262c69b0e1c38b22345870e1cf8b224c3870e2c68b1a1c3871a2c89f0e1c38d1a2c6870e1c88b222c3870e3468b3e1c387164c68b0e1c38d1a2c8870e1c58d262c3870e345971a1c38716a4b8b0e1c39316348870e1c59716343870e7c59f261c387223458d0e1c38d171c5870e1c68d16343870e2c891161c3871a345970e1c38b22345870e1c68b365c3870e2c691161c3871a2c98d0e1c38b3e2c6870e1c88b1a443870e4c98b1a1c387222c98b0e1c3911a2c6870e1c597222c3870e3468b1a1c387166c98b0e1c38d16348870e1c5c31a2c3870e34591221c38716345930e1c38d166c6870e1c69116343870e6c58d161c387224458d0e1c38b1aec5870e1cf8d16343870e2c893161c3871a2c68d0e1c38b224c5870e1c68b1a7c3870e2d28b221c3871a2c8910e1c3971a2d2870e1c68b222c3870e3548b1a1c387164468b0e1c39f222c6870e1c58d262c3870e5c58d1a1c387164d48b0e1c38d16346870e1c59116343870e3458d221c38722445910e1c38d167c5870e1c88d16443870e2cb93161c3871a7c58d0e1c38b26345870e1c98b1a343870e2c691161c3874a2c68d0e1c38b222c8870e1c68b1a343870e94d8b1a1c3871a2c68b0e1c393262cf870e1c58d222c3870e4468b261c387165cb8b0e1c38d167c6870e1c5931a2c3870e4458d1a1c38716345a50e1c39b16346870e1c69716443870e3458d161c387224c58d0e1c38b1a345870e1c99116443870e2c691161c387262d2970e1c38b22445870e1c68b3e343870e2c88b261c387222c68d0e1c3971a2c8870e1c88b1a2c3870e34d8b521c387163468b0e1c391262c6870e1c58d1a2c3870e4458d221c387163498b0e1c39116448870e1c5a516343870e345911a1c387264459f0e1c39316345870e1da8d16a43870e2c68d161c3871a445930e1c38b1a345870e1cf8b4a343870e2c68d161c3873e2c6930e1c38b1a2c8870e1c88b3e5c3870e3498b1a1c3871a2c88b0e1c39b3e2cb870e1c59f1a2c3870e5c68b261c387163468b0e1c38d1644f870e1c58d1a2c3870e4c5911a1c38716345bd0e1c3911634b870e1c68d166c387, by decide +kernel⟩
    · exact ⟨0x7169438b0e4c38b2e1c5873a1c58b0e2c3930e2c5871a1c587162c3970e2c38d161c987161cd8b0e5c38b0eac587261c5871a4c38b0e2c38d2e1c5872e1c5930e2c3930e2cd87161c687164c38b0e3438b161c5872e1c58b0e7c38b0e2c5871a1c5873a2c38d0e2c393161cb87161c68b0e7438b0e4c687161c5872e3438b0e5c38b2e1c5871a1c5a50e2c39b0e2c987161c987162c38b0e3438b161c687161c58b0e4c38b0e4c5872e1c5873a2c38d0e2c39d161c687161ce970e2c38b0e34987161cd87163438b0e5c38b1a1c5875e1c59d0e2c38d0e2c587161d287162c3970e2c38b161cf87161c98b0e3438b0e74587261c587262c3970e2c397361c587161c98d0e2c3930e2ce87161cb87164c38b0e4c38b1a1c5878e1c58b0e2c39d0e2c587261c587162c39b0e2c3ab161ce87161ce8b0e5c38b0e6c5871a1c5873a7c38b0e2c3932e1c5872e1c5930e2c39f0e2c687161c987165c38b0e7c38b161c587261c58b0e4c38b0e2c5872e1c5871a2c3930e2c38d161cb87161d88b0e4c38b0e5c987161c5872ebc38b0e3438b261c5872e1c59f0e2c3970e2c987161c987162c38b0e9438b161cd87161c58b0e4c38b0eac5873a1c587262c39f0e2c38d161cb87161c69b0e2c38b0e7cf87161ce87165c38b0e3438b2e1c5871a1c5970e2c3930e2c587161cd87162c38d0e2c38b161c687161cb8b0e5c38b0e34587261c587262c3970e2c3ab1a1c587161c6930e2c38d0e2e887161cb87164c38b0e5c38b4a1c5871a1c58b0e2c38d0e2c5873a1c587162c3af0e2c393161c687161cf8b0e3438b0e4c5873e1c5871a9438b0e2c3931a1c587261c58d0e2c3ab0e2c987161c687165c38b0e7c38b161c587261c58b0e4c38b0e2c5871a1c5875e2c3930e2c397161cb87161cf8b0e3438b0ec4687161c587367c38b0e5c38b3e1c5873e1c58d0e2c3970e2c687161cb87162c38b0e3438b161ce87161c58b0e6c38b0e5c587261c587262c38d0e2c39b161c987161c9930e2c38b0ec4d87161cb87163438b0e4c38b3a1c587361c5930e2c3970e2c587161ce87162c39f0e2c38b161cb87161c68b0e5c38b0e94587261c5872e2c3970e2c3932e1c587161ce930e2c3970e2cd87161c987167438b0e7c38b1a1c587261c58b0e2c3970e2c587, by decide +kernel⟩
    · exact ⟨0xe1d7870e1c6870e443870e343871a1c3872e1c38d0e1c38d0e1cf870e1c6870e743870e5c387221c3874a1c3970e1c38d0e1c6870e1c6870e343870e943873a1c3873e1c38d0e1c39d0e1c6870e1ce870e5c3870e343872e1c3871a1c38d0e1c3910e1c6870e1c6870e5c3870e34387221c3872e1c3910e1c3970e1c8870e1c6870e343870e343871a1c3872e1c3910e1c3970e1c6870e1ce870e343870e443874a1c3871a1c39d0e1c38d0e1c6870e1cb870e343870e343872e1c3871a1c39d0e1c39d0e1cf870e1c8870e443870e343871a1c3871a1c38d0e1c3ab0e1c8870e1cb870e343870e443871a1c3873e1c3970e1c38d0e1c8870e1c6870e343870e5c3871a1c3871a1c3970e1c38d0e1ce870e1cf870e443870e5c3873e1c3871a1c38d0e1c38d0e1c6870e1cb870e7c3870e443871a1c387221c38d0e1c3910e1c8870e1c6870e443870e343871a1c387221c38d0e1c38d0e1ce870e1c6870e443870e743872e1c3873a1c3970e1c38d0e1c6870e1c6870e343870e7c387221c3874a1c38d0e1c3970e1c6870e1c8870e5c3870e343872e1c3871a1c38d0e1c3910e1c6870e1c6870e443870e34387221c3873a1c3910e1c3910e1d4870e1c6870e343870e343871a1c3872e1c39f0e1c39d0e1c6870e1c8870e343870e7c3873e1c3871a1c3910e1c38d0e1c6870e1ce870e343870e343872e1c3871a1c3970e1c3910e1c8870e1c8870e5c3870e343871a1c3871a1c38d0e1c3970e1c8870e1c8870e343870e5c3871a1c3874a1c3910e1c38d0e1ce870e1c6870e343870e443871a1c3871a1c39d0e1c38d0e1c8870e1cf870e743870e5c3874a1c3871a1c38d0e1c38d0e1c6870e1c8870e443870e443871a1c387221c38d0e1c39f0e1c8870e1c6870e443870e343871a1c3873e1c38d0e1c38d0e1c8870e1c6870e5c3870e5c3874a1c387221c3970e1c38d0e1c6870e1c6870e343870e743872e1c3872e1c38d0e1c3910e1c6870e1ce870e743870e34387221c3871a1c38d0e1c3910e1c6870e1c6870e443870e34387221c387221c39f0e1c39f0e1ce870e1c6870e343870e343871a1c3874a1c3970e1c3910e1c6870e1cb870e343870ea4387221c3871a1c3970e1c38d0e1c6870e1c8870e343870e343872e1c3871a1c391, by decide +kernel⟩
    · exact ⟨0x5c893164cb8b162cb91225c88b264458b164c997224459b222c58b3e5c893222cba9162c5933e44897164cf8b162c9bd2e7c88b265c58b1644b9f225c597262c58b227c991222c897162c5912e5cd931644b8b162c99126ac88b225c58b16448932e44597222c58b3e4549b3e2c891162c5913644b93165c88b162d29122bcf8b224c58b16449912e4c59b222c58b2245791262c897162c5972644897164488b162c9915e44b8b264c58b165c8913e44597222c58b2e5d291222c991162c5ab2644b91164cb8b162c9932244d8b2eec58b16a4f9326445a52e2c58b225cb91522c997162c5913e948911644d8b162c8972e4cb8b224c58b166c89326445913e2c58b2244b97222d291162c593224cf9f164488b162c893225cb8b2e4458b167c8912e6c5912e2c58b225c8a5262cb91162c591224c897164498b162d493224498b224458b167c89b224c5a54a2c58b3644897222cb91162c593265c891164c88b162cba5225c88b3e5c58b167cf91224c5932e2c58b2e4cf9f222c99f162c591266c89716ad48b162c897264488b225c58b1644ba9526c591362c58b2644b97222c897162c591225c991165c88b162d791264cb8b224458b1644b912e4c59f222c58b26448972e2c89f162c5912644b9716ec88b162c8913644b8b22a458b165d491224c591222c58b5e44991362c993162c5972244b91165c88b162cd9f3e4488b2e4458b165c9915e44597262c58b264c8912e2c993162c59f2e5cb91165cb8b162c8974a4498b267c58b164499722445912e2c58b224cb933e2c8a5162c597224c9911644b8b162c891365c88b264458b164c89f365c591222c58b226c8932e2cf91162c597224499f1644b8b162c897226c98b364458b1644893226c5912e2c58b2e4c8913e2c891162c59b225c897166cb8b162cb91225c88b4a4458b165cf932244593222c58b364c897222d2a5162c59f2e44893165cd8b162cb932e5c88b4a4c58b164499722ac593262c58b225d491222c89f162c591526c9931644b8b162cb912ebc88b225c58b164489f264459f222c58b3e449934a2c891162c5912e44d9f164c88b162c991225cb8b225c58b1645d912694597222c58b22449912e2c897162c5933644893164488b162c9912644b8b2ea458b165c891, by decide +kernel⟩
    · exact ⟨0x691261c58b1a2c58b0e7468d162c587162c591264438b162d28b161c68d224458b0e3458b16446871a2c58b262c38b263498d161c593162c58d0e4c68b162c687162cb8d1a4c38b163458b161c9911a2c58b0e2c58b1a4cb87162c593162c38d1a34b8b161c68b162c6970e3458b165c587164488d262c38b2e2c58b1a1cb91162c58d0e2c5912234687162c88b162c391225c58b161c58b16346910e2c58b1a2c5873e3468d162c391162c5971a1c68b162c88b0e2c6a52234587163458b164c38d222c58b1a1c58b224c98d0e2c58d162c587225c88b162c38b162c68d1a1c58b163458b0e3488d1a2c587262c58b265c397162c591161c58d1a4c98b0e2c68b162c8871a3458b164c38b1644997221c58b262c58b0e34997162c587162c5911a3438b162c88b161c88d2e3458b0e4458b16348871a2c58b1a2c38b2634693161c58d162c5930e4468b162c687162c697224438b164458b161c68d222c58b0e2c58b1a4c687162c597162c391363488b161cb8b162c68d0e4458b1634587164c98d1a2c38b222c58b2e1cf93162c5930e2c58d1a44987162c68b162c38d1a3458b161c58b16446910e2c58b2e2c5871a4c98d162c38d162c5911a1cd8b162c68b0e2c8912e34587163458b16343932e2c58b221c58b1a346970e2c58d162c587223468b162c38b162cb911a1c58b164458b0e34691222c5871a2c58b225c38d162c59b161c5932e4488b0e2d58b162c6872e4458b163438b165c68d1a1c58b2e2c58b0e3498d162c587162c58d224c38b162c68b161c98d1a5c58b0e3458b1644f871a2c58b1a2c38b1a94893161c593162c58d0e3488b162c687162c6911a3438b169458b161c88d222c58b0e2c58b1a35787162c58d162c393223468b161c88b162cb910e7c58b16445871634691522c38b1a2c58b2e1c68d162c5910e2c5911a44687162c98b162c393223458b161c58b164468d0e2c58b1a2c5872644b8d162c38d162c58d261c88b162c88b0e2c68d1a4c587163458b163438d1a2c58b221c58b225c6970e2c59b162c5871a45a8b162c38b162c8971a1c58b164c58b0e44897262c587262c58b1a34391162c58d161c5911a3468b0e2c88b162cf87223458b164438b16348911a1c58b1a2c58b0e34697162c587162c59f, by decide +kernel⟩
    · exact ⟨0x1d1a4c3877644e9f1a1c391223488d0e1d29126348870e4469d1a443874a9469d221c38d52348930e1c88d224c9870e4469f224c3871a7c8913a1c38d264c8a50e1cf9f224c6870e4c89d5e74387269488d3a1c393224498d0e1d2a51a4c6870e7489d1a443872234f8d561c39f22349910e1c6911a449870e7c6a53a443872234e91221c38d264cf910e1c69d52449870e44f913e343872274991261c39d3a446930e1c9a93a446870e4ce8d3a34387264498d3a1c3a51a4469f0e1c9911a748870e34e8d26743872634e93221c3911a749930e1c6914aa48870e3489d22a43873a449931a1c3915e7c8910e1dd933e348870e449b52234387224c69f1a1c3913e7c6930e1d78d2234f870e4d48d224c3871a7c693261c3931a7cf930e1c98d2294f870e348913e443871a748933a1c393227548d0e1c89f524cf870e4c8a51a443872244e911a1c39d2234e8d0e1c8933e348870e7c6931a443872274691261c38d2634f9d0e1c88d3a449870e7c691224c3871a74e91261c38d3e44ea50e1c99126746870e7cf91264c387264488d221c3933a44e8d0e1c9911a746870e452931a7c3872634f8d221c391223489d0e1c6911a4c8870e4469f22443873e34fa5221c38d267489f0e1c693224cf870e44fa922343873a4c8913e1c39326946930e1ce93227c6870e7488d5e34387567488d561c3931a446910e1ce9d1a4c9870e3488d3e4438722349ab3e1c3931a4ce910e1c6912644e870e3489d4a4438722952911a1c39326749910e1c8a53a349870e449913a34387224c6911a1c3a9264469f0e1ce8d3e349870eac98d3a743871a446a9261c3b51a44e930e1cf8d227c8870e352914a743871a4499f221c3913e4c98d0e1c9913a748870e448931ad438726449a51a1c3914a3488d0e1c99d52348870e4469d1a7c387224c6933e1c38d3a348930e1ce8d2244e870e7469f22ac3871a4c8933e1c38d22749930e1ce9322746870e4c8914a44387524c88d261c39f22ace8d0e1c89d1aac6870e4c8931a44387223498d261c3932234f910e1c6a91a448870e4c6933a4438722349913a1c38d3e44fa50e1c6a53e44e870e4c99122343873aa4f91261c39f264469f0e1d5913e4c6870e7498d26343873e4488d221c3af1a446a50e1c991, by decide +kernel⟩
    · exact ⟨0x163468d2e2c58d167c88b1a4468d162c68b1a4c5973e3498b163458d222c891527458b1a2c69f16446914a2c58d163468b3634e8d162c88b1a4c58d1a4468b165c597262c88d1a3458b262c893167c69d1a2c591164c68b224c88d162c68b3e3458d224498b164458d1a2c69f1a4c58b262c88d163488d222c593164c68b1a34691162c68b264458d3a3468b163458d222c8971a7c58b1a2c69d164c993222c58d1634e8b223499b162c68b1a3459f1a4c68b164458d3a2c68d263458b262cd91164468d1a2c59b167c98b223488d162c88b263459d3a6c68b16345911a2c691225c58b3e2c68d163488d222c59d164468b1a4c697162c88b363458d1a3488b1634597262c6911a3458b1a2c691167c98d262c58d163498b2e44b91162c68b1a4c5931a4488b163458d1a2c98d263458b262c69116346911a2c59d164cb8b263468d162c88b224c5911a7468b16745931a2c991263458b1a2c98d1634d933a2c59f163468b1a44693162cb8b363458d263618b164459f1a2c68d1a5c58b1a2c893163488d1a2c58d1634e8b2244691162c68b1a6c593265cb8b163458d222c88d224458b1a2c68d16ac6911a2c591163488b1a34e8d162c98b224c5ab1a3468b164c593262cd8d223458b262ce8d165ce9f1a2c58d164468b1a7c893162c98b1a3458d2e3488b16445911a2c6931a4c58b562c98d163468d222c58d164c98b1a7468d162c68b1a445912234b8b163458d2e2c89f227458b1a2c693165c693262c58d163468b3e3488d162c98b1aa458d1a4c68b167c591262cb8d1a3458b222c99116446911a2c593167c68b264488d162c68b223458d26bc98b166c58d1a2c6911a4458b3a2d48d163498d222c593165c68b1a34697162c68b224458d263468b163458d262cf971a4458b1a2c6931645ea5262c58d163488b2634991162c68b1a345931abc68b167458d222c68d3a3458b2e2c993164468d1a2c591164cf8b263498d162c88b223459b224468b16345931a2c691264458b2e2c68d163498d522c591165c68b1a5c691162cb8b2e3458d1a3498b1634591222c69d1a3458b1a2c697164c88d222c58d1634e8b3e4c891162c68b1a445971a4d28b163458d1a2c88d223458b262c69316346a51a2c591164498b223468d162c98b, by decide +kernel⟩
    · exact ⟨0x2c69d0e1c38b162c5870e1c98b16743870e2c68b1a1c3871a2c58b0e1c38d3a2c5870e1c58b262c3870e2c68b161c3871674b8b0e1c38b162c9870e1c58b262c3870e5c5971a1c387162c58b0e1c393162cb870e1c58d164c3870e7458b161c3871a3458b0e1c38b167c5870e1c593162c3870e2ce93161c387162c5970e1c38b164c5870e1c68b3e943870e2c58b161c387262c58d0e1c38b362c6870e1c98b162c3870e5c68b161c387162ce8b0e1c38b1a2c5870e1c5932e2c3870e2c58b261c387162cf8b0e1c39d167c9870e1c58b162c3870e3458b361c387164c58d0e1c3a9162c5870e1cd9f162c3870e2c58d161c387163458b0e1c38b1a745870e1c58b16343870e2c597161c3871a2c6970e1c38b162c5870e1ce8b164c3870e2cb8b261c3871a2c58b0e1c397262c5870e1c58b2e2c3870e2c98b161c387166c68b0e1c38b162c9870e1c58b2e2c3870e3459f1a1c387162c58b0e1c38d162ce870e1c59b16743870e4c58b161c387265c58b0e1c38b164c5870e1c597162c3870e2cb93161c387162c58d0e1c38b16345870e1c98b1a4c3870e2c58b161c3871a2c58d0e1c38b262c9870e1c68b162c3870e6d48b161c387162cd8b0e1c38b3a2c5870e1c5934a2c3870e2c58b1a1c387162c98b0e1c39716346870e1c58b162c3870e4c58b2e1c387163459b0e1c38d162c5870e1c69d162c3870e2c58d161c387167c58b0e1c38b1a5c5870e1c58b164c3870e2c59d161c3873a2d48d0e1c38b162c5870e1ce8b16343870e2c98b261c387362c58b0e1c3971a2c5870e1c58b262c3870e2cb8b161c387167c68b0e1c38b162cf870e1c58b2e2c3870e4c5933a1c387162c58b0e1c39b162c6870e1c59716343870e5c58b161c387267c58b0e1c38b16345870e1c58d162c3870e2c69d161c387162c59f0e1c38b16345870e1cd8b3a4c3870e2c58b161c3872e2c5970e1c38b262c9870e1d48b162c3870ed4d8b161c387162c68b0e1c38b3a2c5870e1c58d1a2c3870e2c58b2e1c387162c98b0e1c38d164c9870e1c58b162c3870e4c58b261c38716345930e1c39b162c5870e1c693162c3870e2c59d161c387169458b0e1c38b26345870e1c58b16743870e2c58d161c3872e2c9930e1c38b162c5870e1c68b165c387, by decide +kernel⟩
    · exact ⟨0x38b3a1c8878e1c59d0e2c3910e44687221c887162c38b0e3438d161c887161c5910e5c38b0e7c587221c9872e3438d0e2c393161c9871a1c6970e2c38b0e44887161c987163438d0e4438b221c5871a1c69f0e4c3910e2c587161d587222c3930e2c38b1a1c687161c68b0e4439d0e34987221c587222c3910e443ab1a1c587161c8910e2c38d0e2c887521d487167c38b0e7c39d1a1c687221c58b0e2c38d0e345873e1c58716443930e2c393161c887221c88d0e3438b0e345874a1c8871a4438b0e2c3912e1c5873a1c58d0e3438d0e2ce87161c6871a4c3910e4438b161c587221c98b0e3438b0e2c8871a1c5871a2c3a50e4c3973a1c887161c98b0e743910e4c687161c5871a5c38b0e4438b221e787261c5910e2c3910e446871a1c687162c38b0e3438d161c887161c5930e9438b0e445871a1c987227c38d0e2c38d161c887221c8970e2c38b0e5c687161cb87163438d0e3438b221c5873a1c69d0e443a50e2c587161c8873a2c38d0e2c38b521cf87161c68b0e4c3970e5c887221c587222c38d0e4c39f261c587161c6910e2c39d0e2cb87261ce87163438b0e4c3911a1c6871a1c58b0e2c3910e34587221c587165c3930e2c391161c6871a1d8910e9438b0e34587221ce87264438b0e2c3971a1c587221c59f0e3438d0e2c887161ce8726443910e4438b161c5873e1cb8b0e3438b0e2c887221c5871a2c39f0eec391221c987161c88b0e3438d0e4ce87161c5871a4c38b0e4438b261cf87261c58d0e2c3910e948871a1c687162c38b0e9439f161cb87161c58d0e5c38b0e445871a1c6871a4439d0e2c38d161c887221c8910e2c38b0e4c687161c68716443910e3438b521c587261c8910e5c3930e2c587161ce87262c38d0e2c38b2e1c887161c98b0e7c3930e44687221c587522c38d0e3438d3a1c587161c6910e2c3910e2e387261c887163438b0e34391221cf871a1c58b0e2c3910e44587221c587163438d0e2c39d161c6871a1c6970ebc38b0e44587261cb87223438b0e2c39f1a1c5871a1c5930e443910e2cb87161d58722443910e4438b161c5871a1cf8b0e4438b0e2c8873e1c5872e2c3930e443911a1c687161c88b0e3438d0e34887161c587224438b0e7438b1a1d487221c58d0e2c38d0e35587, by decide +kernel⟩
    · exact ⟨0x70e6c3870ebc387161c3871a1c38b0e1c38b0e1c5870e1c5870e2c3870e2c387161c387161c38d0e1c38b0e1d5870e1c6870e4c3870e343871a1c387221c3910e1c3930e1c8870e1c6870e2c3870e44387161c387161c38b0e1c38b0e1c5870e1c5870e2c3870e2c3874a1c387161c3910e1c3910e1c6870e1c8870e5c3870e34387221c3871a1c38d0e1c3970e1c5870e1c9870e2c3870e2c387161c387161c38b0e1c38b0e1c5870e1c5870e343870e2c3871a1c387221c39d0e1c38d0e1c8870e1cb870e343870e44387221c3871a1c38b0e1c38d0e1c5870e1c5870e2c3870e2c387161c387161c38b0e1c38b0e1c8870e1c5870e443870e343871a1c387221c38d0e1c3910e1c9870e1c6870e443870e6c387161c387221c38b0e1c38b0e1c5870e1c5870e2c3870e2c387161c387161c3910e1c38b0e1c6870e1ce870e443870e44387221c3871a1c38d0e1c3910e1c6870e1c9870e2c3870e34387161c387161c38b0e1c38b0e1c5870e1c5870e2c3870e2c3871a1c387161c3910e1c3910e1c8870e1c6870e343870e44387221c3872e1c3910e1c38d0e1c5870e1c8870e2c3870e2c387161c387161c38b0e1c38b0e1c5870e1c5870e443870e2c387221c3871a1c38d0e1c3930e1cf870e1c8870ebc3870e343871a1c387221c38b0e1c3930e1c5870e1c5870e2c3870e2c387161c387161c38b0e1c38b0e1c8870e1c5870e343870e443872e1c3871a1c3910e1c38d0e1c6870e1c8870e5c3870e44387161c3871a1c38b0e1c38b0e1c5870e1c5870e2c3870e2c387161c387161c38d0e1c38b0e1c8870e1c6870e443870e443871a1c387221c39d0e1c38d0e1c8870e1c6870e2c3870e44387161c387161c38b0e1c38b0e1c5870e1c5870e2c3870e2c387261c387161c38d0e1c3970e1c6870e1cb870e443870e343873a1c387221c38d0e1c3910e1c5870e1c6870e2c3870e2c387161c387161c38b0e1c38b0e1c5870e1c5870e343870e2c387221c387221c3910e1c38d0e1c6870e1cb870e343870e44387221c3871a1c38b0e1c3910e1c5870e1c5870e2c3870e2c387161c387161c38b0e1c38b0e1ce870e1c5870e5c3870e343871a1c387261c3910e1c3910e1c8870e1c6870e343870e44387161c3873a1c38b, by decide +kernel⟩
    · exact ⟨0x166d48b222c5972e2cd8b2e5c59d162cb9716445913e2cb8b16bcb8b862c897164458b225c59b1674b8b4a2c591362c88b3e44597162cfaf165c591222cd8b166c88b2e2ce9b165c58b22445971644b8b2e2c597562ce8b2e4459d162c89d166c5973a2cf8b167488b2e2c891164458b2e5c59d165cb8b222c591222c88b525c5a5162cb97164459f222d28b165d28b2e2cb9f164458b364459716acd8b2e2c5a92e2c88b525c591162ce9d165c59b3e2cb8b165d28b222c89d167c58b3e6c597164558b222c5912e2cb8b365c597162c89d1644597222d58b165cd8b3a2c891167458b2e4459f165cb8b362c591222cb8b226c597162ce9716bc59f222cb8b1644b8b3a2cd97167458b2e44597164488b222c59d362cb8b2eec591162c891164459b4a2cb8b167d58b222d291165c58b2e6c5a5165ce8b222c597222cf8b2e7c59b162cd9716445972e2c88b165cb8b3a2cb97165c58b3a745911644b8b6a2c5972e2cd8b225c591162c89b165c5975e2cb8b1644b8b222cd91165c58b3a5c59b164488b2e2c59f222cb8b3e94597162c891167c5913e2cd8b166ce8b2e2cb91167c58b225c5971674b8b2e2c597222ce8b2244591162cbab166c5af3a2c88b164488b222cb97167c58b2e5c591165c88b2e2c59f2e2cd8b3e5c591162d591169459f2e2cf8b165ce8b222cea5164458b3694597165cd8b3a2c59f2e2c88b227c597162d49d165c5912e2c88b1644f8b362cb9f16ac58b226c591165c88b3a2c5a52e2cb8b224459b162cb91166c5972e2cb8b164488b562c897167458b2e5c59d16a488b362c5913a2cb8b2e6c597162ce91165c591222c88b16acb8b3a2cd97164458b224459116a4f8b2e2c597362c88b2e445ab162cfa5165c5973e2c88b167488b2e2cf97165c58b2e6c591165cb8b222c5973e2cf8b3a7459b162cb9716445912e2ce8b165cb8b2e2c89f164458b225c59d166cb8b2e2c5912e2c88b3a445a9162cb9b165c591222cb8b167c88b2e2cb9d166c58b22445971644d8b2e2c5a9362cb8b3a44597162c89f16745974a2cd8b165c88b3e2c891164458b3a5c597165cb8b222c591222c88b2e5c597162cd9f164459f222ce8b165cb8b3e2ce97164458b2e44597165cf8b2e2c5a52e2c88b3a6c591, by decide +kernel⟩
    · exact ⟨0x2c6ab0e4c68b222c687163498b227438d164468b1a1c5931a2cb8b0e3458d1a2c88716345932e2c393163468b1a1c691164468b0e3458d16349872e4458d1a2c38b1a745a51a1cb9d163458d0e2c98d1634b872e2c697163438b1a5c597161c68b3a3458d0e2c88b22745871a2c68d16743911a2cf91161c98b1a2c88d0e3498b2234587163468b1a44391222c68b3a1c58d262cb8d0e7458d1a2c687167468b1a2c393163528b1a1c58d163498b0e345911a2c6871a5c591222c38d163458d221c88d1644f8b0e2c68d16446871a44591163438b1a3458d2e1c88b26345930e2c69116445873e2c68d163438b3a2c98d161c88b1a5c58d0e5c68b1a5c5871a2c98b1a3438d4a2ce97161c5911a2c69f0e4468b522c687163468b223438d164488b1a1c58d1a2c68b0e445971a2c887163458d222c393163468b1a1c691164468b0e4458d16346873a3458d222c38b1a4c58d1a1c697164c5910e2c88d1634e87262cb91163438b1a34591161c68b225c58d0e2c68b3e34587222c98d164438d1a2c691161c88b1a2c88d0e3488b3e34587163468b1a343911a2c68b261c58d3a2c68d0e3458d222d287164c68b1a2c3af1644b8b1a1c58d1634b8b0e345913a2c6871a345971a2c39f16a458d221c68d163488b0e2cb8d164c6871a44597167c38b1a3458d1a1ce8b223459d0e2c69116345871a2c693164438b2e2c68d161c88b2e7c58d0e5c68b1a4c5871a2c88b1a3438d1a2d28d161c59f222c6910e3468b1a2c687167c68b263438d163618b261c58d1a2c68b0e5c5931a2c887163458d1a2c38d1634b8b4a1c691163468b0e7c5911644687223458d222c38b224c58d1a1c68d16445910e2d59d1634e871a2cf8d163438b223459f161c68b1a745930e2c68b26345872e2ce8d165c38d1a2c68d161c68b1a2cb970e3528b1a345871634f8b223439f1a2c68b1a1c591262c68d0e3458d262c887165c88b1a2c38d164468b1a1c591163498b0e3458d222c88722345971a2c393164c5974a1c68d163468b0e2cb8d16449871a5c58d164438b1aa45931a1c88b1a3458d0e2c89116345871a2c691164438b222c68d161c68b223458d0e4c88b1a445871a2c68b1a443971a2cb8d161c58d222c8970e3468b1a2c687169468b, by decide +kernel⟩
    · exact ⟨0x58b1a1c38b222c58d0e1c5932e2c5870e2c98d162c387162c68b161c38b163488b0e1c58b264c5870e3458b222c3871a2c591221c38d162d5930e1c891162c8870e44f8b165c387164458b1a1c38b224458b0e1c597362c5870e2c597162c387162c68d161c38b163488b0e1c88b164c5870e5c58b22443871a2c591221c38d222c59b0e1c691162c9870e2c88b1644387166c88b161c38b224458b0e1c58b262c5870e2c5911a2c387162c98d161c393162c68b0e1c88b1644b870e4c58b5244387223458b221c38d1a2c5930e1c591162c8870e2c891162c387164c98b161c38b164458b0e1c58b2e4c5870e2c591222c387222c58d161c3ab162c6910e1cb8b16348870e44e8b165c387223458b221c38b1a2c5930e1c58d222c5870e2c891162c387162c98b161c38b164c88b0e1c58b22f45870e4458b222c387222c5931a1c393162c68d0e1c89b162c8870e6c88b1674387164458b2e1c38b1a3458b0e1c58d222c5870e2c591162c387162ce9f161c38b1644b8b0e1c88b16445870ea458b2244387222c5911a1c397522c58d0e1c891162c6870e2d58b16a4387164468b161c38b223458b0e1c58b1a2c5870e2c591222c387162ce93161c38d162c88b0e1c68b164c8870e7458b2244387364458b221c391262c58d0e1c591162c6870e2c99f162c387164488b161c38b163458b0e1c58b1a4c5870e2c58d222c387562c597161c38d162c8910e1c68b165cf870e34b8b1644387227c58b221c38b222c5970e1c591222c5870e2c897162c387162c88b161c38b164468b0e1c58b1a345870e4458b262c387222c591361c397162c8910e1c68d162c9870e3498b1644387164458b221c38b2e4458b0e1c591222c5870e2c591162c387162c991161c38b164468b0e1cb8b16345870e4458b1a74387222c59f221c3931a2c5910e1c98d162c8870e2c68b165c387164488b161c38b266c58b0e1c58b222c5870e2c591222c387162ce9d161c391162c88b0e1cd8b16346870e4458b1a44387224458b261c39b3a2c5910e1c58d162c8870e2c693162c387163488b161c38b164c58b0e1c58b22445870e2c591222c387222c593161c391162c98d0e1c88b16446870e7488b1634387224458b361c38b2e2c5910e1c591, by decide +kernel⟩
    · exact ⟨0x112244693563468d1a94b8d264c88d224468d1a349971a4cb9d1a7cb8d1a34691223499b5234d9f1a3468d225c69122446932e3468d1a7d48d2e44d8d224468d1a3499b1a74d931aa488d1a346912634b9f2e34b931a3468d3a44691226c693263468d1a5c98d224c88d224468d1a349931a6d7931a4528d1a346932e354973e3499b1a3468d22446912e746976a3468d1a4cb8d2e4488d22a468d1a34f971a7cb931a7c88d1a346973634b9b2634f9f1a3468d22446934a4c69f263468d1a5c88d224488d3e5c68d1a34b931a5c9911a4488d1a3469f3a34d932e349971a3468d2244693267c697263468d1a4528d224488d2e7c68d1a34d931a4c89f1a4488d1a346af3a3499736349911a3468d225c6a5367c6b5263468d1a4c88d224498d4a4c68d1a34f931a44e911a4488d1a346972634bab2e348931a3468d3a4c69726746932e3468d1a4488d22f498d266c68d1a349a91a5c8911a44b8d1a346936a349a53a34f911a3468d26a469f265c697363468d1a4488d3a6c98d2e7468d1a34d911a448911a7cf8d1a3469f3a3499722348911a3468d3e5c697264c69b3e3468d1a4488d364cf8d3a5c68d1a3489d1a448911a4cd8d1a3469f2e349912e348911a3468d26a46933a7c69d223468d1a4498d2694b8d2e6c68d1a34e911a448971a4cb8d1a346973e3489722348911a3468d267c69d3e4c691263468d1a7498d3e5ce8d364c68d1a348911a44b9d1a4c98d1a3469d2634e91223489b1a3468d264c6972e4c693223468d1a4cf8d367d28d26a468d1a348911a4ce971ad4b8d1a34693223489122354971a3468d2e7469f3e44691223468d1a5ce8d2e7498d2e5c68d1a348911a4ce931a6c98d1a346913e348912234baf1a3468d3e4c69f230c691223468d1a74b8d524ce8d264468d1a3489f1a4c99d1a5c98d1a3469322348913634f9b1a3468d3a4c6912e44691223468d1a5d58d26ada8d229468d1a34e971a5d2971a7c98d1a34691223489f2634d931a3468d2e4c6972244691263468d1aa498d3e7cb8d264468d1a34b931a7c9a51a4cf8d1a346912234d9d263499f1a3468d26446912244693363468d1a4cd8d265c88d224468d1a349971ad499d1a7d48d1a346912234b972634e971a3468d226c691, by decide +kernel⟩
    · exact ⟨0x264c8870e1c58b16743870e7459f2e1c387224cb8d0e1c39f162c5870e1cb9f16443870e2ce9d1a1c3874a3458b0e1c39d2e345870e1c58b1a743870e2c691161c38726349910e1c38b162ce870e1c68b227c3870e452972e1c387222c58b0e1c39d5e2c6870e1c59f3a443870e4488b161c3873a4c98b0e1c38b171c6870e1c5911a2c3870e3498d221c387162c59f0e1c39f165cf870e1c69722443870e3458b161c3873a445930e1c38b4a4c8870e1c99d162c3870e4c891161c387162c69d0e1c38b225c5870e1c98d22343870e2c58b221c3871a2c6930e1c3971a749870e1c88b162c3870e3488b261c387164c8910e1c391562c5870e1c9933e2c3870e2c5911a1c387164578b0e1c3972234b870e1c58b16343870e5c5931a1c3873a4469f0e1c38d162c5870e1c88d16743870e2c691221c3871a7458b0e1c38d227c5870e1c58b3a4c3870e2cb97161c3872e4488d0e1c38b162c8870e1c88b1a4c3870e5c9971a1c3872e2c58b0e1c391222cb870e1c5911a7c3870e7c68b161c3873a34e8b0e1c38b16457870e1c597262c3870e448933a1c387162c5910e1c393164c6870e1c8913a743870e7c58b161c387225c58d0e1c38b1a446870e1cf9f162c3870e3578d161c387162ce970e1c38b1a445870e1c6912e7c3870e2c58b3a1c387262cf910e1c3972ef4b870e1cb8b162c3870e44b8b3e1c38716446970e1c39d3a2c5870e1ce8d262c3870e2c58d3a1c387164c68b0e1c3911a748870e1c58b16743870e34591221c3871a5ce930e1c397162c5870e1cf9716443870e2c89d1a1c3873a4458b0e1c39d26345870e1c58b3a343870e2c691161c387227469d0e1c38b162d2870e1cb8b22443870e7c693221c3871a2c58b0e1c38d3e2ce870e1c59792443870e4c88b161c387267488b0e1c38b165cb870e1c59d1a2c3870e5cb911a1c387162c58d0e1c39d16349870e1c6931a443870e7458b161c3872e3459d0e1c38b2e5ce870e1c691162c3870e74b91161c387162da910e1c38b22745870e1cbab265c3870e2c58b221c387562c88d0e1c3931a446870e1c88b162c3870e34b8b2e1c38716348910e1c3911a2c5870e1c691222c3870e2c597221c387167cb8b0e1c39d2244f870e1c58b1634387, by decide +kernel⟩
    · exact ⟨0x1c6910e2c38d0e2c587221c687162c38b0e2c3911a1c587161c58b0e3438d0e2c5871a1c587224c3930e2c39b161c5871a1c98b0e2c38b0e2c6873a1c587164438b0e4c38d1a1c587361c58b0e343910e2c587161c5871aac38b0e2c38b161c887221c58b0e7438b0e348871a1c5871a2c38b0e7c3ab161c587161c59d0e3438b0e2c687161c687223438b0e4438b161de87261c58b0e2c38b0e6c687161c587162c3930e3438b161d287161d28d0e6c38b0e4c587161c6871a2c38b0e2c38b4a1c687161c5910e2c3910e46987161c687162c38d0e3438b161c587161c69b0e2c38b0e2c5871a1d487162c38d0e2c38d221c887161c68b0e2c38d0e7c587161c58716343910e2c38b3e1c5871a1c6910e2c39f0e2c587261ce87162c38b0e2c3911a1c587161c58b0e7c3910e2c587221c5871a3438d0e2c393161c5873a1c68b0e2c38b0e2d287261c587163438b0e7c3931a1c5871a1c58b0e3438d0e2c587161c587267438b0e2c38b161c6871a1c58b0e3438b0e44687521c5871a2c38b0e7438d161c587161c58d0e3438b0e2d587161c6871a4438b0e3438b161cd87261c58b0e2c38b0e34887161c587162c38d0e4438b161ce87161ce9b0e3438b0e44587161c687222c38b0e2c38b261c887161c58d0e2c3910e4c687161cd87162c3a50e3438b161c587161d78d0e2c38b0e2c5873e1c687162c38d0e2c38d221c687161c88b0e2c3bb0e6c587161c587163438d0e2c38b1a1c587221c69d0e2c3930e2c5871a1cf87162c38b0e2c38d5e1c587161c58b0e4438d0e2c587221c58736343930e2c38d161c5871a1c68b0e2c38b0e2c987221c58716d438b0e3439f1a1c5871a1c58b0e443910e2c587161c5871a3438b0e2c38b161c6873a1c58b0e9438b0e349873e1c587362c38b0e7c391161c587161c59b0e3438b0e2cf87161c8873a4438b0e4438b161c6871a1c58b0e2c38b0e74687161c587162c3910e4438b161c687161c98d0e3438b0e34587161c6871a2c38b0e2c38b1a1c887161c58d0e2c38d0e34e87161c687162c38d0e6c38b161c587161c8910e2c38b0e2c5871a1c687162c3910e2c38d221c887161c68b0e2c39b0e44587161c587164439b0e2c38b521c5871a1c88d0e2c39d0e2c587, by decide +kernel⟩
    · exact ⟨0x387561c387221c39f0e1c3910e1c8870e1c8870e443870e5c387221c387261c3910e1c3930e1ce870e1d5870e4c3870e6c387361c3872e1c3970e1c39d0e1c9870e1c9870e4c3870e743873a1c387221c3970e1c3910e1cd870e1ce870e443870e5c387221c387221c39b0e1c3910e1cb870e1c8870e443870e44387221c387261c3910e1c3bb0e1c8870e1ce870e4c3870e4c3873a1c387261c3970e1c3970e1c9870e1cb870e5c3870e5c3873e1c3872e1c3930e1c3910e1c9870e1c8870ea43870e5c387221c3873a1c3910e1c3910e1cb870e1c8870e4c3870e44387221c387221c3910e1c39b0e1c8870e1cb870e443870e4c3873a1c3872e1c3970e1c39d0e1c9870e1c9870e5c3870e4c3872e1c3873e1c3930e1c3a50e1ce870e1c8870e743870e44387261c387261c3910e1c3970e1c8870e1c8870e743870e443873e1c387221c3910e1c3910e1c8870e1cb870e443870e4c387221c3872e1c3970e1c39d0e1d2870e1c9870e5c3870e943874a1c3873a1c3930e1c3930e1cd870e1c9870e7c3870e44387261c387221c3970e1c3970e1c8870e1ce870e443870e44387261c387221c39d0e1c3910e1c8870e1c8870e443870e5c387221c3872e1c3910e1c3970e1ce870e1c9870e743870e7c3873a1c387521c39b0e1c3930e1cb870e1cf870e743870e5c387261c387221c3af0e1c3910e1cb870e1cd870e443870e74387221c387221c39d0e1c3910e1c9870e1c8870e443870e44387221c3872e1c3910e1c39d0e1c8870e1ce870e5c3870e6c387261c3873a1c39d0e1c3930e1cb870e1cb870e6c3870e5c3872e1c387261c39f0e1c3910e1cd870e1c8870e4c3870e4c387221c387261c3910e1c3910e1c9870e1c8870e5c3870e44387221c387221c3910e1c3930e1c8870e1cd870e443870e5c3873a1c3873e1c39d0e1c3970e1cb870e1d5870e4c3870e5c3872e1c387261c3970e1c3c30e1cb870e1c8870eac3870e44387361c3872e1c3910e1c3970e1c8870e1c8870e5c3870e44387561c387221c3910e1c3910e1c8870e1d5870e443870e5c387221c387261c3930e1c3970e1cb870e1d4870e743870e6c3872e1c3873a1c3ab0e1c3af0e1c9870e1cb870e6c3870e443873a1c387221c397, by decide +kernel⟩
    · exact ⟨0xb2644691162c68b224458d1a4c98b163458d222c8911a3458b1a2c68d164c991222c591163488b1a352c9162c68b224459f1a3468b164c58d1a2cb8d6a3458b262c89f163579f1a2c58d167c88b2234691162c88b1a345932e7c68b16445911a2c6912e7c58b1a2c98d163468d222c591163578b1a4c68d162c88b2e345b5223498b1634597262c68d225c58b1a2c697164c98d1a2c58d163468b2274891162de8b1a4c58d1a4488b1634591222ce8d1a3458b262c68d164469f1a2c59716a4e8b1a4c88d162c68b264459d1a34f8b167458d1a2c991223458b4a2cb8d1635497222c58d164468b1a3469d162c98b1a4458d3a3468b16445bd1a2ce9f1a4c58b1a2c8911634693262c58d163558b224468d162c68b1a345935e7ce8b164458d222c68d227c58b1a2c997164468d1a2c597163468b3e3498d162c88b224c58d2e4468b16345973a2c98d1a4458b222c68d165ce971a2c5a5164468b1a44f91162c68b2e3458d1a3488b164458d222c6ab1a3458b4a2c88d167488d262c58d164ce8b1a34e91162c68b1a4c591263468b163458d1a2c897224458b222c69316346933e2c58d164488b223468d162c98b1a345911aac68b16445973e2c693263458b1a2cb91164c68d3e2c597163468b224488d162cf8b223458d3e7cb8b16345911a2c68d1a4458b3a2c6ab163488d1a2c591164468b2eec69d162c68b224458d1a4c88b163458d2e2cb971a3458b1a2c68d1674ba5262c597163488b1a3489f162c68b2e945931a3468b167458d1a2c88d263458b3a2c99116349911a2c58d165c98b2634697162c88b1a34591227468b164c5931a2c691264458b1a2ce8d163468d262c591163488b1a4468d162cb8b3e34591223498b16345913a2c68d3a9458b1a2c6931644b8d1a2c58d163468b3a44891162c88b1a4458d1a5cb8b1634591222c88d1a3458b2e2c68d16a46911a2c591167488b1a4c98d162c68b22445a51a34e8b167c58d1a2cf9d563458b3e2c88d1634f9d4a2c58d16ac68b1a34691162c88b1a5c58d263468b16445911a2c8911a7c58b1a2ce931634697222c58d163498b3e7c68d162c68b1a345972244b8b164c58d2e2c68d224c58b1a2c89f167c68d1a2c591163468b223488d162d28b, by decide +kernel⟩
    · exact ⟨0x1634987164c58b162c38b267458b1a1c58b164c5a50e2c58d162c5872e2c98d162c38b162c593161cf8b165c58b0e2c98b264c5873a2c58b165c3931a2c593161c58b262c98d0e2c98b162c587165c98b167438b162cb8b1a1c58b4a2c58b0e4c5932e2c587162c58b1a2c39f162c68b161c58d1634b8b0e6c58b162cb871a4c58b262c38b16ac59b3a1c58d162c58b0e2c993162c687162c5bb164c38b164c58b161c98b2e4c58b0e2c58b164c587262c597162c38b262cb8d161c98b162c5930e4c68b164c587162c68b3e4c38b2e2c58b161c58d262c5930e2c58b262c987162ce8b162c38d164c98b161c58b162c68b0e7458b262c587164c58d3e2c393162c58b2e1d893162c68b0e2c5a9164c987163458b162c38b263458b3a1c58b164c5970e2c593162c5873e2c997162c38b162c597161c68b164c58b0e2cd8b2e34587262c58b1634393262c593161c58b3e2c6930e2c98b162c587165c98b164c38b162c68b3a1c58b1a2c58b0e3458d262c587162c58b262c39b162c98b161c593165c98b0e3458b162d487264c58b1a2c38b164c5931a1c597162c58b0e2c993162ce87162c59f164c38b164c58b161c98b263458b0e2c58b167c5871a2c59f162c38b1a2c993161cf8b162c5930e34d8b165c587162c98b2e7c38b262c58b161c5933e2c58d0e2c58b1a2c687162c98b162c3971635a8b161c58b162c98b0e4c58b1a2c587166c593262c38d162c58b261ce8d162c98b0e2c593165c98716ac58b162c38b2e4c58b261c58b164c5930e2c593162c587262cb8d162c38b162c58d161c98b164c58b0e2c98b1a5c5872e2c58b164c393262c597161c58b1a2c99b0e2c68b162c5871634f8b164c38b162d58b1a1c58b2e2c58b0e7c593262c587162c58b262c397162c68b161c593166c68b0e4c58b162cd8726a458b362c38b167c59f261c593162c58b0e2cd8d162c987162c593164c38b164c58b161c68b264c58b0e2c58b164c587262c593162c38b262cb93161cd8b162c58d0e5c98b1634587162c68b1a5c38b262c58b161c58d262c59b0e2c58b3e2c987162c68b162c393164cf8b161c58b162c98b0e3458b3a2c587165c5932e2c393162c58b261c99d162c98b0e2c5971674687165c58b, by decide +kernel⟩
    · exact ⟨0x2c58d0e1c6911a2c8870e2c98b1a343871634b8b161c3911a3468b0e1c58b2e2c9870e3458d222c38716ac9911a1c38d162c68b0e1c8911634e870e3458d3e34387267458b1a1c39b1a445970e1c58d16346870e2c88d162c3871a5c68d161c38b16445910e1c98b1a345870e2c8a526443871a2c593161c3933a2ce8d0e1c68b2234e870e4498b164c3871a5c68b1a1c38b2e2c88d0e1c58d262c5870e446911a2c387162c68b261c38d163468b0e1c58d227cb870e4c58b1a2c3871a445a52e1c38d1634f8d0e1c991162c6870e3469d165c387164458d221c38b263458b0e1ce931a4c5870e2c591166c387222cf8d161c38b26348910e1c68b16345870e5c68b224c387222c68d261c38d262c59d0e1c68d1a2c6870e2cb8b3a34387163488b161c391224c68b0e1c58b1a2c6870e7458d222c3871634b8d2e1c393162c68b0e1c69b164c8870e3458d1a34387223458b3e1c3911a3459b0e1c59316448870e2c68d162c3873e4cb91161c38b16445930e1d48b3a345870e2cd8d2234387362c593161c39d1a2c6930e1c88b26346870e3498b16743871a4468b1a1c38b1a2cb930e1c58d1a2c5870e34b9f3e2c387162c68b1a1c391164488b0e1c58d3634e870e4458b1a2c3871a4c5911a1c3ab163488d0e1c88d162cb870ea46971634387164c591221c38b363458b0e1cd8d225c5870e2c58d16743871a2c99f161c38b1a3488d0e1c98b165c5870e3468b1a44387222c98d221c38d2e2c58d0e1c8911a2c6870e2c68b1a4c3871634b8b161c38d2e3488b0e1c58b1a2c6870e44591262c387163468d2e1c38d162c88b0e1c68d16a46870e5c59126343871a3458b261c3a54a5c5930e1c59116446870e2c88d162c3872e3498d161c38b167c58d0e1c68b1a5c5870e2c88d1a34387222c597161c3911a2c6910e1c68b26449870e3468b1634387224488b1a1c38b1a2c6b50e1c593222c5870e3498d262c387162c68b1a1c391167468b0e1c58d2e346870e3458b222c3871a4458d1a1c397164c9910e1c88d162c8870e34d93164438716345911a1c38b2e4c58b0e1c68d26345870e2c59f165c3871a2c691161c38b223498d0e1cd8b16345870e7c68b1a343871a2c6972e1c38d262c58d0e1c88d, by decide +kernel⟩
    · exact ⟨0x98b3a5c58b223458b1a445911a2c59d222c58d4a2c893162c893162cb8d164468b164c68b167488b1a3458b225c58b3a5c591222c5911a2c59d1a2c991162c68d162c9931634b8b165c88b164c68b2e4458b3a4458b1a3458d3a2c58d262c591262c691162d29d162c8ab167468b1634f8b163488b264458b1a4c58b2244597222c5911a2c58d222cb8d162c8a9162c6a5164cb8b164498b165c68b3a3458b263458b225c58d1a2c591222c591222c893162ce8d162d28d1644b8b163468b164c88b1a5c58b3e4458b3a34597222c591262c58d1a2c691162c691162cf93163488b1674b8b1674b8b223458b1a4458b1a74593222c58d222c591262c8ab162cb8d162c697164468b167c98b1634b8b26a458b264c58b3e3459d1a2c5971a2c591222c68d162c89f162cb91164ce8b164468b164468b2e7458b1a3458b264458d2e2c5a9222c5911a2c997162c891162c68d163558b163488b164cb8b1a4c58b227458b52445911a2c58d222c58d222ce91162c697162c993164488b164468b1634b8b2e3458b2e4c58b1a5c591562c593222c59d1a2cf8d162ce8d162c89d163468b1674f8b1645d8b224458b263458b22345974a2c58d1a2c593222c691162d293162c88d164c88b164498b163468b1a7458b1a7c58b227458d262c5917a2c59d222c98d162c691162c693165d58b163488b164488b22a458b2e3458b1a7c5911a2c591262c58d222c89d162c991162c98d165c68b164468b167cb8b1a3458b224458b2e4c59f222c5931a2c5931a2c89f162c68d162d797163488b165c88b164468b227458b26a458b1a3458d222c58d2e2c5913a2c693162cba5162ce91164c68b1634e8b163488b2e4458b1a5c58b264459f262c5911a2c58d3a2c98d162c893162c691165ce8b165c88b164468b2e3458b223458b224458d1a2c59f222c59d262c897162c88d162c98d1644e8b163468b165c88b1a4458b224c58b3e34591222c591222c58d1a2c691162c697162cfa9163498b165c88b165c98b3a3458b1a4458b1a4c5913a2c58d2e2c5912e2c891162cf8d162c697167468b164cf8b163488b3e4458b3e7458b22345931a2c5911a2c59d222c68d162c8a5162c893165ce8b164468b164c68b3a4c58b, by decide +kernel⟩

  have equal_qge6_m31 {a c p q : ℕ}
      (ha : 3 ≤ a) (hc : 5 ≤ c) (hac : a ≤ c) (hca : c ≤ 31*a) (hq : 6 ≤ q)
      (hf : (a + 31*c)^2 = p*((a+1)*(31*c+1)))
      (hg : (c + 31*a)^2 = q*((c+1)*(31*a+1))) : p = q := by
    obtain ⟨_, hqhi, hqp, hphi⟩ := quotient_bounds (by decide : 5 ≤ 31) ha hc hac hca hf hg
    by_contra hn
    have hp : q < p := lt_of_le_of_ne hqp (Ne.symm hn)
    obtain ⟨mods,hmods⟩ := rows_31 q hq hqhi
    have hpMem : p ∈ List.range' (q+1) (31*31+2-q) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hcheck := List.all_eq_true.mp hmods p hpMem
    simp only [Bool.and_eq_true] at hcheck
    exact excludes_sound (of_decide_eq_true hcheck.1) hcheck.2 (a : ℤ)
      (eliminant_zero (c := (c : ℤ)) (by exact_mod_cast hf) (by exact_mod_cast hg))
  by_cases he : q = 5
  · subst q
    exact equal_q5_m31 ha hc hac hca hf hg
  · exact equal_qge6_m31 ha hc hac hca (by omega) hf hg

end OMA.CrystalOddMultipliers

theorem proofH3 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro a c p q hcop hac hca ha hc hf hg hq
  exact OMA.CrystalOddMultipliers.multiplier_31 ha hc hac hca hq hf hg

end Asm3

namespace Asm4

/-!
# Crystal pairs with a large odd multiplier

Vieta descent and a growth bound reduce the H4 hypotheses to three recurrence
families. Divisibility and integer rounding exclude all three.
-/

namespace CrystalsLarge.CrystalsVieta

def Crystal (P x y : ℤ) : Prop :=
  (x + y) ^ 2 = P * ((x + 1) * (y + 1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem first_pair {P y : ℤ} (hy : 1 ≤ y) (h : Crystal P 1 y) :
    y = 2 * P - 1 := by
  unfold Crystal at h
  have hz : (y + 1) * (y + 1 - 2 * P) = 0 := by nlinarith [h]
  have he : y + 1 - 2 * P = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by omega)
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem vieta {P x y : ℤ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (h : Crystal P x y) :
    ∃ w : ℤ, 1 ≤ w ∧ w < x ∧ Crystal P w x ∧
      w + y + 2 * x = P * (x + 1) ∧
      (y + 1) * (w + 1) = (x - 1) ^ 2 := by
  let w : ℤ := P * (x + 1) - 2 * x - y
  have hsum : w + y + 2 * x = P * (x + 1) := by dsimp [w]; ring
  have hprod : (y + 1) * (w + 1) = (x - 1) ^ 2 := by
    dsimp [w]
    unfold Crystal at h
    nlinarith [h]
  have hw0 : 0 ≤ w := by
    by_contra hn
    have hwn : w + 1 ≤ 0 := by omega
    have hnonpos : (y + 1) * (w + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hwn
    nlinarith [hprod, sq_nonneg (x - 2)]
  have hnew : Crystal P w x := by
    unfold Crystal at h ⊢
    have hs0 : w + y + 2 * x - P * (x + 1) = 0 := by omega
    calc
      (w + x) ^ 2 = P * ((w + 1) * (x + 1)) +
          ((x + y) ^ 2 - P * ((x + 1) * (y + 1))) +
          (w - y) * (w + y + 2 * x - P * (x + 1)) := by ring
      _ = P * ((w + 1) * (x + 1)) := by rw [h, hs0]; ring
  have hw1 : 1 ≤ w := by
    by_contra hn
    have hw : w = 0 := by omega
    have he : x ^ 2 = P * (x + 1) := by
      simpa [Crystal, hw] using hnew
    have hPx : P < x := by
      by_contra hnPx
      have hle : x ≤ P := by omega
      have hp := mul_le_mul_of_nonneg_right hle (show 0 ≤ x + 1 by omega)
      nlinarith [he]
    have hle : P ≤ x - 1 := by omega
    have hp := mul_le_mul_of_nonneg_right hle (show 0 ≤ x + 1 by omega)
    nlinarith [he]
  have hwx : w < x := by
    by_contra hn
    have hp : (x + 1) * (x + 1) ≤ (y + 1) * (w + 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    nlinarith [hprod]
  exact ⟨w, hw1, hwx, hnew, hsum, hprod⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem small_coordinate_bound {P x y : ℤ} (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    2 * (y + 1) ≤ (x - 1) ^ 2 := by
  obtain ⟨w, hw, _, _, _, hp⟩ := vieta hx hxy h
  have hmul := mul_nonneg (show 0 ≤ y + 1 by omega) (show 0 ≤ w - 1 by omega)
  nlinarith [hp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem witnesses_aux (P : ℤ) (_hP : 5 ≤ P) :
    ∀ n : ℕ, ∀ x y : ℤ, x.toNat = n → 1 ≤ x → x ≤ y → Crystal P x y →
      ∃ u v t : ℤ, x = 2 * u + 1 ∧ y = 2 * v + 1 ∧ x + y = 2 * P * t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn hx hxy heq
    by_cases hx1 : x = 1
    · have hy : y = 2 * P - 1 := first_pair (by omega) (hx1 ▸ heq)
      refine ⟨0, P - 1, 1, ?_, ?_, ?_⟩ <;> omega
    · have hx2 : 2 ≤ x := by omega
      obtain ⟨w, hw, hwx, hnew, hsum, _⟩ := vieta hx2 hxy heq
      have hlt : w.toNat < n := by omega
      obtain ⟨u, v, t, hu, hv, ht⟩ := ih w.toNat hlt w x rfl hw (by omega) hnew
      have hPv := congrArg (fun z : ℤ => P * z) hv
      refine ⟨v, P * (v + 1 - t) - v - 1, v + 1 - t, hv, ?_, ?_⟩
      · nlinarith [hsum, hu, hv, ht, hPv]
      · nlinarith [hsum, hv, ht, hPv]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem witnesses {P x y : ℤ} (hP : 5 ≤ P) (hx : 1 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    ∃ u v t : ℤ, x = 2 * u + 1 ∧ y = 2 * v + 1 ∧ x + y = 2 * P * t :=
  witnesses_aux P hP x.toNat x y rfl hx hxy h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem odd_and_sum_dvd {P x y : ℤ} (hP : 5 ≤ P) (hx : 1 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    Odd x ∧ Odd y ∧ 2 * P ∣ x + y := by
  obtain ⟨u, v, t, hu, hv, ht⟩ := witnesses hP hx hxy h
  refine ⟨?_, ?_, ⟨t, ht⟩⟩
  · exact ⟨u, by omega⟩
  · exact ⟨v, by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem odd_product_quotient {P x y : ℤ} (hP : 5 ≤ P) (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    ∃ r : ℤ, 1 ≤ r ∧ Odd r ∧ P * (r + 1) = x + y ∧
      r * (x + y) = x * y + 1 ∧ x < 2 * r ∧ r < x := by
  obtain ⟨u, v, t, hu, hv, ht⟩ := witnesses hP (by omega) hxy h
  have htpos : 1 ≤ t := by
    by_contra hn
    have hmul : 2 * P * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  let r : ℤ := 2 * t - 1
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hodd : Odd r := by
    refine ⟨t - 1, ?_⟩
    dsimp [r]
    ring
  have hsum : P * (r + 1) = x + y := by dsimp [r]; nlinarith [ht]
  have hprod : r * (x + y) = x * y + 1 := by
    have hmul := congrArg (fun z : ℤ => z * (x + y)) ht
    have hzero : P * (r * (x + y) - (x * y + 1)) = 0 := by
      dsimp [r]
      unfold Crystal at h
      nlinarith [h, hmul]
    have hz := (mul_eq_zero.mp hzero).resolve_left (show P ≠ 0 by omega)
    omega
  have hupper : r < x := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ r - x by omega) (show 0 ≤ x + y by omega)
    nlinarith [hprod, sq_nonneg (x - 2)]
  have hlower : x < 2 * r := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ x - 2 * r by omega) (show 0 ≤ x + y by omega)
    have hxyprod := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y - x by omega)
    nlinarith [hprod]
  exact ⟨r, hr, hodd, hsum, hprod, hlower, hupper⟩

def S1 (P : ℤ) : ℤ := 2 * P - 1
def S2 (P : ℤ) : ℤ := 2 * (P - 1) ^ 2 - 1
def S3 (P : ℤ) : ℤ := 2 * P * (P - 2) ^ 2 - 1
def S4 (P : ℤ) : ℤ := 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1
def Growth (P : ℤ) : ℤ := 2 * P * (P - 3) ^ 3 - 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem growth_le_S4 {P : ℤ} (hP : 5 ≤ P) : Growth P ≤ S4 P := by
  have hz : 0 ≤ P - 5 := by omega
  have h2 : 0 ≤ (P - 5) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (P - 5) ^ 3 := pow_nonneg hz 3
  have hid : S4 P - Growth P =
      2 * (3 * (P - 5) ^ 3 + 29 * (P - 5) ^ 2 + 86 * (P - 5) + 81) := by
    unfold S4 Growth
    ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem families_aux (P : ℤ) (hP : 5 ≤ P) :
    ∀ n : ℕ, ∀ x y : ℤ, x.toNat = n → 1 ≤ x → x ≤ y → Crystal P x y →
      (x = 1 ∧ y = S1 P) ∨
      (x = S1 P ∧ y = S2 P) ∨
      (x = S2 P ∧ y = S3 P) ∨
      (x = S3 P ∧ y = S4 P) ∨ Growth P ≤ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn hx hxy heq
    by_cases hx1 : x = 1
    · left
      exact ⟨hx1, first_pair (by omega) (hx1 ▸ heq)⟩
    · obtain ⟨w, hw, hwx, hnew, hsum, _⟩ := vieta (by omega) hxy heq
      have hlt : w.toNat < n := by omega
      rcases ih w.toNat hlt w x rfl hw (by omega) hnew with
        h0 | h1 | h2 | h3 | hlarge
      · right; left
        refine ⟨h0.2, ?_⟩
        rw [h0.1, h0.2] at hsum
        unfold S1 at hsum
        unfold S2
        nlinarith [hsum]
      · right; right; left
        refine ⟨h1.2, ?_⟩
        rw [h1.1, h1.2] at hsum
        unfold S1 S2 at hsum
        unfold S3
        nlinarith [hsum]
      · right; right; right; left
        refine ⟨h2.2, ?_⟩
        rw [h2.1, h2.2] at hsum
        unfold S2 S3 at hsum
        unfold S4
        nlinarith [hsum]
      · right; right; right; right
        rw [h3.2]
        exact growth_le_S4 hP
      · right; right; right; right
        omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem three_families_or_large {P x y : ℤ} (hP : 5 ≤ P) (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    (x = 2 * P - 1 ∧ y = 2 * (P - 1) ^ 2 - 1) ∨
    (x = 2 * (P - 1) ^ 2 - 1 ∧ y = 2 * P * (P - 2) ^ 2 - 1) ∨
    (x = 2 * P * (P - 2) ^ 2 - 1 ∧
      y = 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1) ∨
    2 * P * (P - 3) ^ 3 - 1 ≤ x := by
  have hall := families_aux P hP x.toNat x y rfl (by omega) hxy h
  rcases hall with h0 | h1 | h2 | h3 | hlarge
  · omega
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr hlarge))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem growth_exceeds_cutoff {m P : ℤ} (hm : 3 ≤ m) (hP : m + 2 ≤ P) :
    (m ^ 2 - 1) ^ 2 < 2 * P * (P - 3) ^ 3 - 1 := by
  have hm0 : 0 ≤ m - 1 := by omega
  have hP0 : 0 ≤ P - 3 := by omega
  have hmon : 2 * (m + 2) * (m - 1) ^ 3 ≤ 2 * P * (P - 3) ^ 3 := by
    have hbase : m - 1 ≤ P - 3 := by omega
    have hcube := pow_le_pow_left₀ hm0 hbase 3
    calc
      2 * (m + 2) * (m - 1) ^ 3 ≤ 2 * (m + 2) * (P - 3) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (by omega)
      _ ≤ 2 * P * (P - 3) ^ 3 :=
        mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hP0 3)
  have hz : 0 ≤ m - 3 := by omega
  have h2 : 0 ≤ (m - 3) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (m - 3) ^ 3 := pow_nonneg hz 3
  have h4 : 0 ≤ (m - 3) ^ 4 := pow_nonneg hz 4
  have hid : 2 * (m + 2) * (m - 1) ^ 3 - 1 - (m ^ 2 - 1) ^ 2 =
      (m - 3) ^ 4 + 10 * (m - 3) ^ 3 + 32 * (m - 3) ^ 2 +
        40 * (m - 3) + 15 := by ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem three_families_of_cutoff {m P x y : ℤ} (hm : 3 ≤ m) (hP : m + 2 ≤ P)
    (hx : 2 ≤ x) (hxy : x ≤ y) (h : Crystal P x y)
    (hcut : x < (m ^ 2 - 1) ^ 2) :
    (x = 2 * P - 1 ∧ y = 2 * (P - 1) ^ 2 - 1) ∨
    (x = 2 * (P - 1) ^ 2 - 1 ∧ y = 2 * P * (P - 2) ^ 2 - 1) ∨
    (x = 2 * P * (P - 2) ^ 2 - 1 ∧
      y = 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1) := by
  rcases three_families_or_large (by omega : 5 ≤ P) hx hxy h with
    h1 | h2 | h3 | hlarge
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · have hgap := growth_exceeds_cutoff hm hP
    omega

end CrystalsLarge.CrystalsVieta

namespace CrystalsLarge.CrystalsFamily2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem keyIdentity
    {m v a c r s j : ℤ}
    (hb : m * c = (v - 1) * a - v)
    (hr : r = a - 2 * v)
    (hleft : m * r - s = (2 * j) * a)
    (hright : m * s - r = (2 * j) * c) :
    (m * (m ^ 2 - 1) - 2 * j * (m ^ 2 + v - 1)) * a =
      2 * v * (m * (m ^ 2 - 1) - j) := by
  have hcross :
      m * (m ^ 2 - 1) * r = 2 * j * (m ^ 2 * a + m * c) := by
    linear_combination (m ^ 2) * hleft + m * hright
  rw [hr, hb] at hcross
  linear_combination hcross

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem algebraImpossible
    {m v a j : ℤ}
    (hm : 3 ≤ m)
    (hv : m + 2 ≤ v)
    (ha : a = 2 * v ^ 2 - 1)
    (hj : 0 < j)
    (hjm : 2 * j < m)
    (hkey :
      (m * (m ^ 2 - 1) - 2 * j * (m ^ 2 + v - 1)) * a =
        2 * v * (m * (m ^ 2 - 1) - j)) : False := by
  let D : ℤ := m ^ 2 - 1
  let L : ℤ := m * D - j
  let K : ℤ := m * D - 2 * j * (m ^ 2 + v - 1)
  let z : ℤ := v * K - L

  have hmpos : 0 < m := by omega
  have hvpos : 0 < v := by omega
  have hvone : 1 ≤ v := by omega
  have hvsq : 1 ≤ v ^ 2 := by
    nlinarith only [hvone, sq_nonneg (v - 1)]
  have hapos : 0 < a := by nlinarith only [ha, hvsq]
  have hDge : 1 ≤ D := by
    dsimp [D]
    nlinarith only [hm, sq_nonneg (m - 1)]
  have hDpos : 0 < D := by omega
  have hmD : m ≤ m * D := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hDge (le_of_lt hmpos))
  have hjlt : j < m := by omega
  have hLpos : 0 < L := by
    dsimp [L]
    linarith only [hmD, hjlt]
  have hKa : K * a = 2 * v * L := by
    simpa only [K, L, D] using hkey

  have haz : a * z = L := by
    dsimp only [z]
    linear_combination v * hKa - L * ha
  have hzpos : 0 < z := by
    by_contra hn
    have hzle : z ≤ 0 := le_of_not_gt hn
    have hnonpos : a * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hapos) hzle
    linarith only [haz, hLpos, hnonpos]
  have hKz : K = 2 * v * z := by
    have hproduct : a * (K - 2 * v * z) = 0 := by
      linear_combination hKa - 2 * v * haz
    have hzero : K - 2 * v * z = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt hapos)
    linarith only [hzero]
  have haL : a * z + j = m * D := by
    calc
      a * z + j = L + j := by rw [haz]
      _ = m * D := by dsimp [L]; ring
  have hzrel : z * (a - 2 * v) = j * (2 * m ^ 2 + 2 * v - 3) := by
    have hKz' : m * D - 2 * j * (m ^ 2 + v - 1) = 2 * v * z := by
      simpa only [K] using hKz
    linear_combination haL + hKz'

  have hfirst : 0 < v - 1 - m := by omega
  have hsecond : 0 < v - 1 + m := by omega
  have hgap : 0 < (a - 2 * v) - (2 * m ^ 2 + 2 * v - 3) := by
    nlinarith only [ha, mul_pos hfirst hsecond]
  have hCpos : 0 < 2 * m ^ 2 + 2 * v - 3 := by
    nlinarith only [hvone, hv, hm, sq_nonneg m]
  have hrpos : 0 < a - 2 * v := by
    linarith only [hgap, hCpos]
  have hzj : z < j := by
    by_contra hn
    have hjz : j ≤ z := le_of_not_gt hn
    have hmul : j * (a - 2 * v) ≤ z * (a - 2 * v) :=
      mul_le_mul_of_nonneg_right hjz (le_of_lt hrpos)
    rw [hzrel] at hmul
    nlinarith only [hmul, mul_pos hj hgap]

  have hlinear : 2 * (j + z) * v = (m - 2 * j) * D := by
    have haL' : a * z + j = m * (m ^ 2 - 1) := by
      simpa only [D] using haL
    dsimp only [D]
    linear_combination haL' - hzrel
  have hquadratic : 2 * z * v ^ 2 + (j - z) = m * D := by
    linear_combination haL - z * ha

  let k : ℤ := m - 2 * j
  let w : ℤ := j + z
  let ell : ℤ := j - z
  let y : ℤ := m * w - k * z * v
  have hkpos : 0 < k := by dsimp only [k]; omega
  have hellpos : 0 < ell := by dsimp only [ell]; omega
  have htwo_v : 0 < 2 * v := by omega
  have hlinear' : 2 * w * v = k * D := by
    simpa only [w, k] using hlinear
  have hquadratic' : 2 * z * v ^ 2 + ell = m * D := by
    simpa only [ell] using hquadratic
  have hyproduct : k * ell = 2 * v * y := by
    dsimp only [y]
    linear_combination k * hquadratic' - m * hlinear'
  have hypos : 0 < y := by
    by_contra hn
    have hyle : y ≤ 0 := le_of_not_gt hn
    have hnonpos : (2 * v) * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt htwo_v) hyle
    have hpositive : 0 < k * ell := mul_pos hkpos hellpos
    linarith only [hyproduct, hpositive, hnonpos]
  have hynorm : y * D = w * ell := by
    have hproduct : (2 * v) * (y * D - w * ell) = 0 := by
      linear_combination (-ell) * hlinear' - D * hyproduct
    have hzero : y * D - w * ell = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt htwo_v)
    linarith only [hzero]
  have hwell : w * ell = j ^ 2 - z ^ 2 := by
    dsimp only [w, ell]
    ring

  have hjupper : j ≤ m - 1 := by omega
  have hsum_nonneg : 0 ≤ (m - 1) + j := by omega
  have hjsq : j ^ 2 ≤ (m - 1) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hjupper) hsum_nonneg
    nlinarith only [hprod]
  have hDgap : (m - 1) ^ 2 < D := by
    dsimp only [D]
    nlinarith only [hm]
  have hupper : w * ell < D := by
    nlinarith only [hwell, hjsq, hDgap, sq_nonneg z]
  have hyone : 1 ≤ y := by omega
  have hlower : D ≤ y * D := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hyone (le_of_lt hDpos))
  rw [hynorm] at hlower
  linarith only [hlower, hupper]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossFactorImpossible
    {m v a c r s j : ℤ}
    (hm : 3 ≤ m)
    (hv : m + 2 ≤ v)
    (ha : a = 2 * v ^ 2 - 1)
    (hj : 0 < j)
    (hjm : 2 * j < m)
    (hb : m * c = (v - 1) * a - v)
    (hr : r = a - 2 * v)
    (hleft : m * r - s = (2 * j) * a)
    (hright : m * s - r = (2 * j) * c) : False := by
  exact algebraImpossible hm hv ha hj hjm (keyIdentity hb hr hleft hright)

end CrystalsLarge.CrystalsFamily2

namespace CrystalsLarge.CrystalsGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem quotientOrder
    {a c m p q : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hm : 1 ≤ m) (hac : a ≤ c)
    (hp : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hq : (c + m*a)^2 = q*((c+1)*(m*a+1))) : q ≤ p := by
  let S := a + m*c
  let T := c + m*a
  let N := m*a*c
  have hm0 : 0 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hST : 0 ≤ S-T := by
    dsimp [S,T]
    nlinarith only [mul_nonneg (show 0 ≤ m-1 by omega) (sub_nonneg.mpr hac)]
  have hA : 0 < N+S+1 := by omega
  have hB : 0 < N+T+1 := by omega
  have hp' : S^2 = p*(N+S+1) := by
    dsimp [S,N]
    nlinarith only [hp]
  have hq' : T^2 = q*(N+T+1) := by
    dsimp [T,N]
    nlinarith only [hq]
  have hid : (p-q)*(N+S+1)*(N+T+1) =
      (S-T)*((S+T)*(N+1)+S*T) := by
    linear_combination -(N+T+1)*hp' + (N+S+1)*hq'
  have hright : 0 ≤ (S-T)*((S+T)*(N+1)+S*T) := by positivity
  by_contra hn
  have hneg : p-q < 0 := by omega
  have hleft : (p-q)*(N+S+1)*(N+T+1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hA) hB
  linarith only [hid,hright,hleft]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem firstCoordinateLower
    {a c m : ℤ} (hm : 3 ≤ m) (ha : 3 ≤ a) (hac : a < c)
    (haodd : Odd a) (hcodd : Odd c)
    (hsmall : 2*(m*c+1) ≤ (a-1)^2) : 2*m+5 ≤ a := by
  rcases haodd with ⟨u,hu⟩
  rcases hcodd with ⟨v,hv⟩
  have hca : a+2 ≤ c := by omega
  by_contra hn
  have hupper : a ≤ 2*m+3 := by omega
  have ht := mul_nonneg (sub_nonneg.mpr hupper) (show 0 ≤ a+1 by omega)
  have hcprod := mul_nonneg (show 0 ≤ m by omega) (sub_nonneg.mpr hca)
  nlinarith only [hm,hsmall,ht,hcprod]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem quotientBounds
    {a c m p q : ℤ} (hm : 3 ≤ m) (ha : 2*m+5 ≤ a)
    (hac : a ≤ c) (hcm : c ≤ m*a)
    (hp : (a+m*c)^2 = p*((a+1)*(m*c+1)))
    (hq : (c+m*a)^2 = q*((c+1)*(m*a+1))) :
    m+2 ≤ p ∧ q ≤ m+2 := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hm0 : 0 < m := by omega
  have hd1 : 0 < (a+1)*(m*c+1) := by positivity
  have hd2 : 0 < (c+1)*(m*a+1) := by positivity
  have hma : m*a ≤ m*c := mul_le_mul_of_nonneg_left hac (le_of_lt hm0)
  have ha2 : 2 ≤ a := by omega
  have hbase : 0 < a^2-(m+1)*a-1 := by
    nlinarith only [ha2,
      mul_nonneg (le_of_lt ha0) (show 0 ≤ a-m-2 by omega)]
  have hinc : 0 ≤ (m*c-m*a)*((m*c-m*a)+(m+1)*(a-1)) := by
    apply mul_nonneg (sub_nonneg.mpr hma)
    exact add_nonneg (sub_nonneg.mpr hma)
      (mul_nonneg (by omega : 0 ≤ m+1) (by omega : 0 ≤ a-1))
  have hpositive : 0 < (a+m*c)^2-(m+1)*((a+1)*(m*c+1)) := by
    have hh := mul_pos (show 0 < m+1 by omega) hbase
    nlinarith only [hh,hinc]
  have hplow : m+2 ≤ p := by
    by_contra hn
    have hle : p ≤ m+1 := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hd1)
    nlinarith only [hp,hpositive,hh]
  have hcsq : c^2 ≤ m*a*c := by
    nlinarith only [mul_nonneg (le_of_lt hc0) (sub_nonneg.mpr hcm)]
  have hasq : m^2*a^2 ≤ m*(m*a*c) := by
    nlinarith only [mul_nonneg (show 0 ≤ m^2*a by positivity) (sub_nonneg.mpr hac)]
  have hquad : (c+m*a)^2 ≤ (m+3)*(m*a*c) := by
    nlinarith only [hcsq,hasq]
  have hstrict : (c+m*a)^2 < (m+3)*((c+1)*(m*a+1)) := by
    have hh : 0 < (m+3)*(c+m*a+1) := by positivity
    nlinarith only [hquad,hh]
  have hqup : q ≤ m+2 := by
    by_contra hn
    have hle : m+3 ≤ q := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hd2)
    nlinarith only [hq,hstrict,hh]
  exact ⟨hplow,hqup⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossWitness
    {a c m r s : ℤ} (hcop : IsCoprime a c)
    (hbalance : r*(a+m*c) = s*(c+m*a)) :
    ∃ e : ℤ, m*r-s=e*a ∧ m*s-r=e*c := by
  have hc : a*(m*s-r)=c*(m*r-s) := by
    linear_combination -hbalance
  rcases hcop with ⟨u,v,hbez⟩
  refine ⟨u*(m*r-s)+v*(m*s-r), ?_, ?_⟩
  · linear_combination -(m*r-s)*hbez-v*hc
  · linear_combination -(m*s-r)*hbez+u*hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossEven
    {a m r s e : ℤ} (hm : Odd m) (ha : Odd a)
    (hr : Odd r) (hs : Odd s) (h : m*r-s=e*a) : Even e := by
  rcases hm with ⟨M,hM⟩
  rcases ha with ⟨A,hA⟩
  rcases hr with ⟨R,hR⟩
  rcases hs with ⟨S,hS⟩
  refine ⟨2*M*R+M+R-S-e*A, ?_⟩
  rw [hM,hA,hR,hS] at h
  linear_combination -h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossIdentities
    {a c m p q r s e : ℤ}
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (hp : p*(r+1)=a+m*c) (hq : q*(s+1)=c+m*a) :
    e*p*(r+1)=(m^2-1)*s ∧ e*q*(s+1)=(m^2-1)*r := by
  constructor
  · linear_combination e*hp-hleft-m*hright
  · linear_combination e*hq-m*hleft-hright

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossQuadratic
    {a c m r s e : ℤ}
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (hprod : r*(a+m*c)=m*a*c+1) :
    m^2*(r^2+s^2)=(2*m+(m-e)*(m^2-1))*r*s+e^2 := by
  have hsum : e*(a+m*c)=(m^2-1)*s := by
    linear_combination -hleft-m*hright
  have hN : e*(m*a*c+1)=(m^2-1)*r*s := by
    linear_combination -e*hprod+r*hsum
  have hmul : (m*r-s)*(m*s-r)=e^2*a*c := by
    linear_combination (m*s-r)*hleft+(e*a)*hright
  linear_combination -e*hN-m*hmul

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossRange
    {a c m r s e : ℤ} (hm : 3 ≤ m) (ha : 2*m+5 ≤ a)
    (hac : a ≤ c) (hr : 0 < r) (_hs : 0 < s)
    (hmeven : Odd m) (heeven : Even e)
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (_hprod : r*(a+m*c)=m*a*c+1)
    (hprod' : s*(c+m*a)=m*a*c+1) : 2 ≤ e ∧ e ≤ m-3 := by
  let D : ℤ := m^2-1
  let S : ℤ := a+m*c
  let T : ℤ := c+m*a
  let N : ℤ := m*a*c+1
  have hm0 : 0 < m := by omega
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hD : 0 < D := by dsimp [D]; nlinarith only [hm,sq_nonneg (m-1)]
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have heT : e*T=D*r := by
    dsimp [T,D]
    linear_combination -m*hleft-hright
  have he0 : 0 < e := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hT)
    have hpos := mul_pos hD hr
    linarith only [heT,hh,hpos]
  have heS : e*S=D*s := by
    dsimp [S,D]
    linear_combination -hleft-m*hright
  have heST : e*S*T=D*N := by
    have hsT : s*T=N := by simpa only [T,N] using hprod'
    linear_combination T*heS+D*hsT
  have haclarge : m+2 < a*c := by
    have hh := mul_nonneg (le_of_lt ha0) (sub_nonneg.mpr hac)
    have hh' := mul_nonneg (le_of_lt ha0) (show 0 ≤ a-1 by omega)
    nlinarith only [hh,hh',ha,hm]
  have hgap : 0 < S*T-(m+2)*N := by
    dsimp [S,T,N]
    nlinarith only [haclarge,mul_nonneg (le_of_lt hm0) (sq_nonneg (a-c))]
  have heD : e*(m+2) < D := by
    by_contra hn
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (le_of_lt hN)
    have hh' := mul_pos he0 hgap
    nlinarith only [heST,hh,hh']
  have heless : e < m-1 := by
    by_contra hn
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0 ≤ m+2 by omega)
    dsimp [D] at heD
    nlinarith only [hh,heD,hm]
  rcases heeven with ⟨j,hj⟩
  rcases hmeven with ⟨M,hM⟩
  constructor <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem uniformCutoff
    {a c m p q r s e : ℤ} (hm : 3 ≤ m) (hmodd : Odd m)
    (heeven : Even e) (_ha : 0 < a) (hac : a ≤ c)
    (hr : 0 < r) (hs : 0 < s) (har : a < 2*r) (hcs : c < 2*s)
    (hp : e*p*(r+1)=(m^2-1)*s)
    (hq : e*q*(s+1)=(m^2-1)*r) : a < (m^2-1)^2 := by
  let D : ℤ := m^2-1
  let delta : ℤ := D^2-e^2*p*q
  let W : ℤ := (r+1)*(s+1)
  let U : ℤ := r+s+1
  have hD : 0 < D := by dsimp [D]; nlinarith only [hm,sq_nonneg (m-1)]
  have hW : 0 < W := by dsimp [W]; positivity
  have hU : 0 < U := by dsimp [U]; omega
  have hmul : e^2*p*q*(r+1)*(s+1)=D^2*r*s := by
    dsimp [D]
    linear_combination (e*q*(s+1))*hp+((m^2-1)*s)*hq
  have hid : delta*W=D^2*U := by
    dsimp [delta,W,U]
    linear_combination -hmul
  have hdpos : 0 < delta := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hW)
    have hpos : 0 < D^2*U := by positivity
    linarith only [hid,hh,hpos]
  rcases hmodd with ⟨M,hM⟩
  rcases heeven with ⟨j,hj⟩
  have hfour : ∃ z : ℤ, delta=4*z := by
    refine ⟨(2*M*(M+1))^2-j^2*p*q, ?_⟩
    dsimp [delta,D]
    rw [hM,hj]
    ring
  rcases hfour with ⟨z,hz⟩
  have hdge : 4 ≤ delta := by omega
  have has : a < 2*s := lt_of_le_of_lt hac hcs
  have hbound : a*U < 4*W := by
    have hh := mul_pos (sub_pos.mpr has) hr
    have hh' := mul_pos (sub_pos.mpr har) hs
    dsimp [U,W]
    nlinarith only [hh,hh',har,hr,hs]
  by_contra hn
  have hlarge : D^2 ≤ a := by simpa only [D] using le_of_not_gt hn
  have hh := mul_nonneg (sub_nonneg.mpr hdge) (le_of_lt hW)
  have hh' := mul_nonneg (sub_nonneg.mpr hlarge) (le_of_lt hU)
  nlinarith only [hid,hbound,hh,hh']

end CrystalsLarge.CrystalsGlobal

namespace CrystalsLarge.CrystalsAnalysis

noncomputable def correction (e D A alpha r s : ℝ) : ℝ :=
  (D / e) * ((A - 1) * (r + s) + A - alpha) /
    ((r + 1) * (s + 1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem sumCorrection
    {p q r s e D A alpha : ℝ}
    (he : e ≠ 0) (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = D * s)
    (hq : e * q * (s + 1) = D * r)
    (hquad : r ^ 2 + s ^ 2 = A * (r * s) + alpha) :
    p + q = D * A / e - correction e D A alpha r s := by
  have hp' : p = D * s / (e * (r + 1)) := by
    apply (eq_div_iff (mul_ne_zero he hr)).2
    nlinarith only [hp]
  have hq' : q = D * r / (e * (s + 1)) := by
    apply (eq_div_iff (mul_ne_zero he hs)).2
    nlinarith only [hq]
  rw [hp', hq']
  unfold correction
  field_simp [he, hr, hs]
  linear_combination D * hquad

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem centerIdentity
    {m e k : ℝ} (hm : m ≠ 0) (he : e ≠ 0)
    (heq : e = m - k) :
    (m ^ 2 - 1) * ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) / e =
      (k * m + k ^ 2 + 2) + (k ^ 3 - 2 / m + k / m ^ 2) / e := by
  rw [heq] at he ⊢
  field_simp [hm, he]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem normalizeQuadratic
    {m e k r s : ℝ} (hm : m ≠ 0)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    r ^ 2 + s ^ 2 =
      ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) * (r * s) + e ^ 2 / m ^ 2 := by
  field_simp [hm]
  nlinarith only [hquad]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem coupledSumIdentity
    {m e k p q r s : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0) (heq : e = m - k)
    (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    p + q = (k * m + k ^ 2 + 2) +
        (k ^ 3 - 2 / m + k / m ^ 2) / e -
        correction e (m ^ 2 - 1)
          ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) (e ^ 2 / m ^ 2) r s := by
  have hh := sumCorrection he hr hs hp hq (normalizeQuadratic hm hquad)
  rw [centerIdentity hm he heq] at hh
  exact hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem sumReciprocalIdentity
    {p q r s e D A alpha : ℝ}
    (he : e ≠ 0) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hp : e * p * (r + 1) = D * s)
    (hq : e * q * (s + 1) = D * r)
    (hquad : r ^ 2 + s ^ 2 = A * (r * s) + alpha) :
    p + q + p / r + q / s = D * A / e + D * alpha / (e * r * s) := by
  have hp' : p * (r + 1) = D * s / e := by
    apply (eq_div_iff he).2
    nlinarith only [hp]
  have hq' : q * (s + 1) = D * r / e := by
    apply (eq_div_iff he).2
    nlinarith only [hq]
  have hrat : s / r + r / s = A + alpha / (r * s) := by
    field_simp [hr0, hs0]
    nlinarith only [hquad]
  calc
    p + q + p / r + q / s = p * (r + 1) / r + q * (s + 1) / s := by
      field_simp [hr0, hs0]
      ring
    _ = (D * s / e) / r + (D * r / e) / s := by rw [hp', hq']
    _ = (D / e) * (s / r + r / s) := by ring
    _ = (D / e) * (A + alpha / (r * s)) := by rw [hrat]
    _ = D * A / e + D * alpha / (e * r * s) := by
      field_simp [he, hr0, hs0]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem alternativeCorrectionIdentity
    {m e k p q r s : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    correction e (m ^ 2 - 1)
      ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) (e ^ 2 / m ^ 2) r s =
      p / r + q / s - (m ^ 2 - 1) * e / (m ^ 2 * r * s) := by
  let D : ℝ := m ^ 2 - 1
  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  let alpha : ℝ := e ^ 2 / m ^ 2
  have hqdr : r ^ 2 + s ^ 2 = A * (r * s) + alpha :=
    normalizeQuadratic hm hquad
  have hsum2 : p + q + p / r + q / s = D * A / e + D * alpha / (e * r * s) := by
    exact sumReciprocalIdentity he hr0 hs0 hp hq hqdr
  have hsum1 : p + q = D * A / e - correction e D A alpha r s :=
    sumCorrection he hr hs hp hq hqdr
  have hterm : D * alpha / (e * r * s) = (m ^ 2 - 1) * e / (m ^ 2 * r * s) := by
    dsimp only [D, alpha]
    field_simp [hm, he, hr0, hs0]
  change correction e D A alpha r s = _
  rw [hterm] at hsum2
  linarith only [hsum1, hsum2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem correctionBounds
    {a c r s e D A alpha : ℝ}
    (ha : 0 < a) (hac : a ≤ c)
    (hr : a / 2 < r) (hs : c / 2 < s)
    (he : 0 < e) (hD : 0 < D)
    (hA : 1 < A) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    0 < correction e D A alpha r s ∧
      correction e D A alpha r s < 4 * (D * A / e) / a := by
  have hr0 : 0 < r := by linarith only [ha, hr]
  have hs0 : 0 < s := by linarith only [ha, hac, hs]
  have hr1 : 0 < r + 1 := by linarith only [hr0]
  have hs1 : 0 < s + 1 := by linarith only [hs0]
  have hW : 0 < (r + 1) * (s + 1) := mul_pos hr1 hs1
  have hA0 : 0 < A := by linarith only [hA]
  have hU : 0 < r + s := add_pos hr0 hs0
  have hnum : 0 < (A - 1) * (r + s) + A - alpha := by
    have hprod : 0 < (A - 1) * (r + s) :=
      mul_pos (sub_pos.mpr hA) hU
    linarith only [hprod, hA, halpha1]
  have hfirst : 0 < correction e D A alpha r s := by
    unfold correction
    exact div_pos (mul_pos (div_pos hD he) hnum) hW
  have hfrac :
      ((A - 1) * (r + s) + A - alpha) /
        ((r + 1) * (s + 1)) <
        A * (1 / (r + 1) + 1 / (s + 1)) := by
    apply (div_lt_iff₀ hW).2
    have hclear :
        A * (1 / (r + 1) + 1 / (s + 1)) *
          ((r + 1) * (s + 1)) = A * (r + s + 2) := by
      field_simp [ne_of_gt hr1, ne_of_gt hs1]
      ring
    rw [hclear]
    nlinarith only [hU, hA0, halpha0]
  have hrr : 1 / (r + 1) < 2 / a := by
    apply (div_lt_div_iff₀ hr1 ha).2
    linarith only [hr]
  have hss : 1 / (s + 1) < 2 / a := by
    apply (div_lt_div_iff₀ hs1 ha).2
    linarith only [hs, hac]
  have hrecips : 1 / (r + 1) + 1 / (s + 1) < 4 / a := by
    calc
      1 / (r + 1) + 1 / (s + 1) < 2 / a + 2 / a := add_lt_add hrr hss
      _ = 4 / a := by rw [← add_div, show (2 : ℝ) + 2 = 4 by norm_num]
  have ht : 0 < D * A / e := div_pos (mul_pos hD hA0) he
  refine ⟨hfirst, ?_⟩
  calc
    correction e D A alpha r s =
        (D / e) * (((A - 1) * (r + s) + A - alpha) /
          ((r + 1) * (s + 1))) := by unfold correction; ring
    _ < (D / e) * (A * (1 / (r + 1) + 1 / (s + 1))) :=
      mul_lt_mul_of_pos_left hfrac (div_pos hD he)
    _ = (D * A / e) * (1 / (r + 1) + 1 / (s + 1)) := by ring
    _ < (D * A / e) * (4 / a) := mul_lt_mul_of_pos_left hrecips ht
    _ = 4 * (D * A / e) / a := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem secondQuotientBound
    {m a c p q : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hc : 0 < c)
    (hcma : c ≤ m * a) (hp : 2 * m + 3 < p)
    (hslope : (p - 3) * a < m * c) (hq : 0 < q)
    (heq : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1))) :
    q < m / 2 + 3 := by
  have hlow : 2 * m * a < (p - 3) * a := by
    exact mul_lt_mul_of_pos_right (by linarith only [hp]) ha
  have hc2 : 2 * a < c := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    nlinarith only [hlow, hslope]
  have hc_sq : c ^ 2 ≤ m * a * c := by
    have hh := mul_le_mul_of_nonneg_right hcma (le_of_lt hc)
    nlinarith only [hh]
  have hma2 : 0 < m ^ 2 * a := mul_pos (sq_pos_of_pos hm) ha
  have hma_sq : 2 * (m * a) ^ 2 < m ^ 2 * a * c := by
    have hh := mul_lt_mul_of_pos_left hc2 hma2
    nlinarith only [hh]
  have hnum : 2 * (c + m * a) ^ 2 < (m + 6) * (c * m * a) := by
    nlinarith only [hc_sq, hma_sq]
  have hden : c * m * a < (c + 1) * (m * a + 1) := by
    nlinarith only [hc, mul_pos hm ha]
  have hqmul := mul_lt_mul_of_pos_left hden hq
  have hcompare : (2 * q) * (c * m * a) < (m + 6) * (c * m * a) := by
    nlinarith only [hqmul, heq, hnum]
  have hq2 : 2 * q < m + 6 :=
    (mul_lt_mul_iff_left₀ (mul_pos (mul_pos hc hm) ha)).mp hcompare
  linarith only [hq2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilySlope
    {p a b : ℝ} (hp : 5 ≤ p)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hb : b = 2 * (p ^ 2 - 3 * p + 1) ^ 2 - 1) :
    (p - 3) * a < b := by
  have hp2 : 0 < p - 2 := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hp3 : 0 < p - 3 := by linarith only [hp]
  have hpoly : 0 < 2 * p * (p - 2) * (p - 3) := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) hp2) hp3
  rw [ha, hb]
  nlinarith only [hpoly, hp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem noIntegerInUnitInterval
    {z : ℤ} (hz0 : (0 : ℝ) < (z : ℝ)) (hz1 : (z : ℝ) < 1) : False := by
  have hz0' : 0 < z := by exact_mod_cast hz0
  have hz1' : z < 1 := by exact_mod_cast hz1
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyRounding
    {m e k p q a c t F eps : ℝ} {z : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e = m - k) (hk : 3 ≤ k)
    (hp : m + 2 ≤ p) (hq : q ≤ m + 2) (hq0 : 0 < q)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hc : 0 < c) (hcma : c ≤ m * a)
    (hslope : (p - 3) * a < m * c)
    (hsecond : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1)))
    (haD : a + 1 ≤ (m ^ 2 - 1) ^ 2)
    (ht : t = (m ^ 2 - 1) * ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) / e)
    (hF : F = (k ^ 3 - 2 / m + k / m ^ 2) / e)
    (heps0 : 0 < eps) (heps : eps < 4 * t / a)
    (hsum : p + q = (k * m + k ^ 2 + 2) + F - eps)
    (hz : (z : ℝ) = p + q - (k * m + k ^ 2 + 2)) : False := by
  have hm0 : 0 < m := by linarith only [hm]
  have he0 : 0 < e := by linarith only [he]
  have hk0 : 0 < k := by linarith only [hk]
  have hp0 : 0 < p := by linarith only [hm, hp]
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hm3 : 0 < m ^ 3 := pow_pos hm0 3
  have hkupper : k ≤ m - 2 := by linarith only [heq, he]
  have hem : e < m := by linarith only [heq, hk]

  have hD0 : 0 < m ^ 2 - 1 := by nlinarith only [hm, sq_nonneg (m - 1)]
  have hDlt : m ^ 2 - 1 < m ^ 2 := by linarith
  have hksq : 9 ≤ k ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hk) (by linarith only [hk] : 0 ≤ k + 3)
    nlinarith only [hh]
  have hkcube : 27 ≤ k ^ 3 := by
    have hh : 0 ≤ (k - 3) * (k ^ 2 + 3 * k + 9) := by
      apply mul_nonneg (sub_nonneg.mpr hk)
      positivity
    nlinarith only [hh]

  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  have hA0 : 0 < A := by
    dsimp only [A]
    exact div_pos (add_pos (by linarith only [hm0]) (mul_pos hk0 hD0)) hm2
  have hAm : A < m := by
    dsimp only [A]
    apply (div_lt_iff₀ hm2).2
    have hh := mul_le_mul_of_nonneg_right hkupper (le_of_lt hD0)
    have hgap : 0 < 2 * m ^ 2 - m - 2 := by
      nlinarith only [hm, sq_nonneg (m - 1)]
    nlinarith only [hh, hgap]
  have ht' : t = (m ^ 2 - 1) * A / e := by simpa only [A] using ht
  have ht0 : 0 < t := by rw [ht']; exact div_pos (mul_pos hD0 hA0) he0
  have het : e * t = (m ^ 2 - 1) * A := by
    rw [ht']
    field_simp [ne_of_gt he0]
  have hDA : (m ^ 2 - 1) * A < m ^ 3 := by
    have hh1 := mul_lt_mul_of_pos_right hDlt hA0
    have hh2 := mul_lt_mul_of_pos_left hAm hm2
    nlinarith only [hh1, hh2]
  have ht2 : 2 * t < m ^ 3 := by
    have hh := mul_nonneg (sub_nonneg.mpr he) (le_of_lt ht0)
    nlinarith only [hh, het, hDA]

  have hpm2 : m ≤ p - 2 := by linarith only [hp]
  have hpminus : 0 < p - 2 := by linarith only [hp, hm]
  have hpsq : m ^ 2 ≤ (p - 2) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hpm2)
      (le_of_lt (add_pos hpminus hm0))
    nlinarith only [hh]
  have hprod1 := mul_le_mul_of_nonneg_left hpsq (le_of_lt hp0)
  have hprod2 := mul_le_mul_of_nonneg_right hp (le_of_lt hm2)
  have habig : 2 * m ^ 3 < a := by
    nlinarith only [ha, hprod1, hprod2, hm, sq_nonneg (m - 1)]
  have ha0 : 0 < a := lt_trans (by positivity) habig
  have heps1 : eps < 1 := by
    have hh : 4 * t / a < 1 := by
      apply (div_lt_iff₀ ha0).2
      nlinarith only [ht2, habig]
    exact lt_trans heps hh

  have htwoinv : 2 / m < 1 := by
    apply (div_lt_iff₀ hm0).2
    linarith only [hm]
  have hkfrac : 0 < k / m ^ 2 := div_pos hk0 hm2
  have hnum26 : 26 < k ^ 3 - 2 / m + k / m ^ 2 := by
    linarith only [hkcube, htwoinv, hkfrac]
  have hF0 : 0 < F := by
    rw [hF]
    exact div_pos (by linarith only [hnum26]) he0
  have hzminus : (-1 : ℝ) < (z : ℝ) := by
    linarith only [hz, hsum, hF0, heps1]
  have hzminus' : (-1 : ℤ) < z := by exact_mod_cast hzminus
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
    have hzi : 0 ≤ z := by omega
    exact_mod_cast hzi
  have hsumLower : k * m + k ^ 2 + 2 ≤ p + q := by
    linarith only [hz, hz0]
  have hpLower : (k - 1) * m + k ^ 2 ≤ p := by
    nlinarith only [hsumLower, hq]
  have hp2m : 2 * m + 9 ≤ p := by
    have hh := mul_nonneg (sub_nonneg.mpr hk) (le_of_lt hm0)
    nlinarith only [hpLower, hksq, hh]

  have hqRefined : q < m / 2 + 3 :=
    secondQuotientBound hm0 ha0 hc hcma (by linarith only [hp2m])
      hslope hq0 hsecond
  let x : ℝ := (k - 1 / 2) * m
  have hx0 : 0 < x := by
    dsimp only [x]
    exact mul_pos (by linarith only [hk]) hm0
  have hpx : x < p := by
    dsimp only [x]
    nlinarith only [hsumLower, hqRefined, hksq]
  have hpmx : x < p - 2 := by
    dsimp only [x]
    nlinarith only [hsumLower, hqRefined, hksq]
  have hxsq : x ^ 2 < (p - 2) ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hpmx) (add_pos hpminus hx0)
    nlinarith only [hh]
  have hxcube : x ^ 3 < p * (p - 2) ^ 2 := by
    have hh1 := mul_lt_mul_of_pos_left hxsq hx0
    have hh2 := mul_lt_mul_of_pos_right hpx (sq_pos_of_pos hpminus)
    nlinarith only [hh1, hh2]
  have hDfour : (m ^ 2 - 1) ^ 2 < m ^ 4 := by
    have hh := mul_pos (sub_pos.mpr hDlt) (add_pos hm2 hD0)
    nlinarith only [hh]
  have hxcubeBound : 2 * x ^ 3 < m ^ 4 := by
    nlinarith only [hxcube, ha, haD, hDfour]
  have hmcube : 2 * (k - 1 / 2) ^ 3 < m := by
    apply (mul_lt_mul_iff_left₀ hm3).mp
    dsimp only [x] at hxcubeBound
    nlinarith only [hxcubeBound]
  have hkGrowth : k ^ 3 + k < 2 * (k - 1 / 2) ^ 3 := by
    have hh := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk)
    nlinarith only [hh, hk]
  have hecube : k ^ 3 < e := by
    linarith only [hmcube, hkGrowth, heq]

  have hfracSmall : k / m ^ 2 < 2 / m := by
    apply (div_lt_div_iff₀ hm2 hm0).2
    have hh := mul_pos hm0 (by linarith only [hkupper, hm0] : 0 < 2 * m - k)
    nlinarith only [hh]
  have hF1 : F < 1 := by
    rw [hF]
    apply (div_lt_iff₀ he0).2
    linarith only [hfracSmall, hecube]
  have htCenter : t = (k * m + k ^ 2 + 2) + F := by
    rw [ht, hF]
    exact centerIdentity (ne_of_gt hm0) (ne_of_gt he0) heq
  have hksqUpper : k ^ 2 ≤ (m - 2) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hkupper)
      (by linarith only [hm, hk] : 0 ≤ m - 2 + k)
    nlinarith only [hh]
  have hkmUpper := mul_le_mul_of_nonneg_right hkupper (le_of_lt hm0)
  have htSmall : t < 2 * m ^ 2 := by
    nlinarith only [htCenter, hF1, hksqUpper, hkmUpper, hm]
  have hepsSmall : eps < 4 / m := by
    have hh : 4 * t / a < 4 / m := by
      apply (div_lt_div_iff₀ ha0 hm0).2
      have htm := mul_lt_mul_of_pos_right htSmall hm0
      nlinarith only [htm, habig]
    exact lt_trans heps hh
  have heF : e * F = k ^ 3 - 2 / m + k / m ^ 2 := by
    rw [hF]
    field_simp [ne_of_gt he0]
  have hFLarge : 4 / m < F := by
    apply (div_lt_iff₀ hm0).2
    have hh := mul_pos (sub_pos.mpr hem) hF0
    nlinarith only [hh, heF, hnum26]
  have hepsF : eps < F := lt_trans hepsSmall hFLarge
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    linarith only [hz, hsum, hepsF]
  have hzone : (z : ℝ) < 1 := by
    linarith only [hz, hsum, hF1, heps0]
  exact noIntegerInUnitInterval hzpos hzone

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyImpossible
    {m e k p q a c r s : ℝ} {z : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e = m - k) (hk : 3 ≤ k)
    (hp : m + 2 ≤ p) (hq : q ≤ m + 2) (hq5 : 5 ≤ q)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hb : m * c = 2 * (p ^ 2 - 3 * p + 1) ^ 2 - 1)
    (hac : a ≤ c) (hcma : c ≤ m * a)
    (hr : a / 2 < r) (hs : c / 2 < s)
    (haD : a + 1 ≤ (m ^ 2 - 1) ^ 2)
    (hcrossp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hcrossq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2)
    (hsecond : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1)))
    (hz : (z : ℝ) = p + q - (k * m + k ^ 2 + 2)) : False := by
  have hm0 : 0 < m := by linarith only [hm]
  have he0 : 0 < e := by linarith only [he]
  have hk0 : 0 < k := by linarith only [hk]
  have hp5 : 5 ≤ p := by linarith only [hm, hp]
  have hp0 : 0 < p := by linarith only [hp5]
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hpsq : 9 ≤ (p - 2) ^ 2 := by
    nlinarith only [hp5, sq_nonneg (p - 5)]
  have hpprod := mul_le_mul_of_nonneg_left hpsq (le_of_lt hp0)
  have ha0 : 0 < a := by nlinarith only [ha, hpprod, hp5]
  have hc0 : 0 < c := lt_of_lt_of_le ha0 hac
  have hr0 : 0 < r := by linarith only [hr, ha0]
  have hs0 : 0 < s := by linarith only [hs, hc0]
  have hr1 : r + 1 ≠ 0 := ne_of_gt (by linarith only [hr0])
  have hs1 : s + 1 ≠ 0 := ne_of_gt (by linarith only [hs0])
  have hkupper : k ≤ m - 2 := by linarith only [he, heq]
  have hem : e < m := by linarith only [heq, hk]
  have hD0 : 0 < m ^ 2 - 1 := by nlinarith only [hm, sq_nonneg (m - 1)]
  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  let alpha : ℝ := e ^ 2 / m ^ 2
  let t : ℝ := (m ^ 2 - 1) * A / e
  let F : ℝ := (k ^ 3 - 2 / m + k / m ^ 2) / e
  let eps : ℝ := correction e (m ^ 2 - 1) A alpha r s
  have hAk : k < A := by
    dsimp only [A]
    apply (lt_div_iff₀ hm2).2
    nlinarith only [hkupper, hm]
  have hA1 : 1 < A := by linarith only [hAk, hk]
  have halpha0 : 0 ≤ alpha := by
    dsimp only [alpha]
    exact div_nonneg (sq_nonneg e) (le_of_lt hm2)
  have halpha1 : alpha < 1 := by
    dsimp only [alpha]
    apply (div_lt_iff₀ hm2).2
    have hh := mul_pos (sub_pos.mpr hem) (add_pos hm0 he0)
    nlinarith only [hh]
  have heps := correctionBounds ha0 hac hr hs he0 hD0 hA1 halpha0 halpha1
  have hsum : p + q = (k * m + k ^ 2 + 2) + F - eps :=
    coupledSumIdentity (ne_of_gt hm0) (ne_of_gt he0) heq hr1 hs1
      hcrossp hcrossq hquad
  have hslope : (p - 3) * a < m * c := thirdFamilySlope hp5 ha hb
  exact thirdFamilyRounding hm he heq hk hp hq (by linarith only [hq5])
    ha hc0 hcma hslope hsecond haD rfl rfl heps.1 heps.2 hsum hz

end CrystalsLarge.CrystalsAnalysis

namespace CrystalsLarge.CrystalsN1

noncomputable def delta (m k : ℝ) : ℝ := 2 / m - k / m ^ 2
noncomputable def epsilon (m e q r s D : ℝ) : ℝ :=
  1 / 2 + 3 / (2 * r) + q / s - D * e / (m ^ 2 * r * s)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem rootBounds {m e k r D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r)
    (hQ : e * r ^ 2 + (4 * e - 2 * D * k) * r + e * (4 * D + 3) = 0) :
    (2 * k - 1) * D < e * r ∧ e * r < 2 * D * k := by
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  have hD3 : 3 < D := by nlinarith [sq_nonneg (m - 33)]
  have hD0 : 0 < D := by linarith
  have hupper : e * r < 2 * D * k := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ e * r - 2 * D * k by linarith) hr0.le
    have hconst : 0 < e * (4 * D + 3) := mul_pos he0 (by linarith)
    have her : 0 < e * r := mul_pos he0 hr0
    nlinarith [hQ]
  let b : ℝ := 4 * e - 2 * D * k
  let C : ℝ := e ^ 2 * (4 * D + 3)
  let u : ℝ := e * r
  let R : ℝ := (2 * k - 1) * D
  let W : ℝ := (2 * k - 5) * e ^ 2 +
    (2 * k - 1) * (2 * k - 4) * e + (2 * k - 1) * (k ^ 2 - 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hfu : u ^ 2 + b * u + C = 0 := by
    have hh := congrArg (fun z : ℝ => e * z) hQ
    dsimp [u, b, C]
    nlinarith [hh]
  have hrr : 4 * D + 3 < r ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ r - (2 * m + 3) by linarith)
      (show 0 ≤ r + (2 * m + 3) by linarith)
    nlinarith [hD]
  have huC : C < u ^ 2 := by
    have hp := mul_pos (sq_pos_of_pos he0) (show 0 < r ^ 2 - (4 * D + 3) by linarith)
    dsimp [u, C]
    nlinarith [hp]
  have hderiv : 0 < 2 * u + b := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos hu.le (show 2 * u + b ≤ 0 by linarith)
    nlinarith [hfu, huC]
  have hK1 : 0 ≤ 2 * k - 6 := by linarith
  have hK2 : 0 ≤ 2 * k - 1 := by linarith
  have hK3 : 0 ≤ 2 * k - 4 := by linarith
  have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith [sq_nonneg (k - 3)]
  have hW : e ^ 2 ≤ W := by
    have hp : 0 ≤ (2 * k - 6) * e ^ 2 +
        (2 * k - 1) * (2 * k - 4) * e + (2 * k - 1) * (k ^ 2 - 1) := by
      positivity
    dsimp [W]
    nlinarith [hp]
  have hWD : 3 * e ^ 2 < W * D := by
    calc
      3 * e ^ 2 < e ^ 2 * D := by
        have hp := mul_pos (sq_pos_of_pos he0) (show 0 < D - 3 by linarith)
        nlinarith [hp]
      _ ≤ W * D := mul_le_mul_of_nonneg_right hW hD0.le
  have hRidentity : R ^ 2 + b * R + C = -W * D + 3 * e ^ 2 := by
    dsimp [R, b, C, W]
    rw [hD, hmrel]
    ring
  have hfR : R ^ 2 + b * R + C < 0 := by linarith [hRidentity, hWD]
  have hRu : R < u := by
    by_contra hn
    have hRu : 0 ≤ R - u := by linarith
    have hsum : 0 ≤ R + u + b := by linarith
    have hp := mul_nonneg hRu hsum
    nlinarith [hfu, hfR]
  exact ⟨hRu, hupper⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem coefficientCertificate {k : ℝ} (hk : 3 ≤ k) :
    338 * k ^ 3 * (2 * k - 1) ≤ 270 * (2 * k ^ 2 - k - 2) ^ 2 := by
  have hu : 0 ≤ k - 3 := by linarith
  have hf : 0 ≤ 202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180 := by
    have hid : 202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180 =
        202 * (k - 3) ^ 3 + 2053 * (k - 3) ^ 2 + 6624 * (k - 3) + 6669 := by ring
    have hp : 0 ≤ 202 * (k - 3) ^ 3 + 2053 * (k - 3) ^ 2 +
        6624 * (k - 3) + 6669 := by positivity
    linarith
  have hp := mul_nonneg hu hf
  have hid : 270 * (2 * k ^ 2 - k - 2) ^ 2 - 338 * k ^ 3 * (2 * k - 1) =
      2 * (k - 3) * (202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180) := by ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem upperRatios {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 0 < r) (hs : 0 < s) (hsrel : s = k * r - 2 * e)
    (hq : e * q * (s + 1) = D * r)
    (hlower : (2 * k - 1) * D < e * r) :
    3 * e / (2 * r) < 3 / 10 ∧
    e * q / s < e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 := by
  have he0 : 0 < e := by linarith
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDe : e ^ 2 < D := by
    have hp : 0 ≤ e * (k - 3) := mul_nonneg he0.le (by linarith)
    have hp2 : 0 ≤ (k - 3) ^ 2 := sq_nonneg _
    rw [hmrel] at hD
    nlinarith [hD]
  let K : ℝ := 2 * k - 1
  let U : ℝ := 2 * k ^ 2 - k - 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hU : 0 < U := by dsimp [U]; nlinarith [sq_nonneg (k - 3)]
  have hre : K * e < r := by
    have hp := mul_lt_mul_of_pos_left hDe hK
    have hpre : e * (K * e) < e * r := by dsimp [K] at *; nlinarith
    exact (mul_lt_mul_iff_right₀ he0).mp hpre
  have hr5e : 5 * e < r := by
    have hp := mul_nonneg (show 0 ≤ k - 3 by linarith) he0.le
    dsimp [K] at hre
    nlinarith
  have hsmall : 3 * e / (2 * r) < 3 / 10 := by
    apply (div_lt_iff₀ (show 0 < 2 * r by positivity)).2
    nlinarith [hr5e]
  have hUs : U * r < K * s := by
    dsimp [K, U] at *
    rw [hsrel]
    nlinarith [hre]
  have hUs2 : (U * r) ^ 2 < (K * s) ^ 2 := by
    have hp := mul_pos (show 0 < K * s - U * r by linarith)
      (show 0 < K * s + U * r by positivity)
    nlinarith [hp]
  have hstep1 : K * D * r * U ^ 2 < e * r ^ 2 * U ^ 2 := by
    have hp := mul_lt_mul_of_pos_right hlower (show 0 < r * U ^ 2 by positivity)
    dsimp [K]
    nlinarith [hp]
  have hstep2 : e * r ^ 2 * U ^ 2 < e * K ^ 2 * s ^ 2 := by
    have hp := mul_lt_mul_of_pos_left hUs2 he0
    nlinarith [hp]
  have hstep3 : D * r * U ^ 2 < e * K * s ^ 2 := by
    have hp : K * (D * r * U ^ 2) < K * (e * K * s ^ 2) := by
      nlinarith [hstep1, hstep2]
    exact (mul_lt_mul_iff_right₀ hK).mp hp
  have hstep4 : D * r * U ^ 2 < e * K * (s * (s + 1)) := by
    have hp : 0 < e * K * s := by positivity
    nlinarith [hstep3]
  have hqmul := congrArg (fun z : ℝ => z * U ^ 2) hq
  have hcross : e * q * U ^ 2 < e * K * s := by
    have hp : (e * q * U ^ 2) * (s + 1) < (e * K * s) * (s + 1) := by
      nlinarith [hstep4, hqmul]
    exact (mul_lt_mul_iff_left₀ (show 0 < s + 1 by linarith)).mp hp
  have hlarge : e * q / s < e * K / U ^ 2 := by
    apply (div_lt_div_iff₀ hs (sq_pos_of_pos hU)).2
    nlinarith [hcross]
  exact ⟨hsmall, hlarge⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem deltaBounds {m e k : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) :
    0 < delta m k ∧ delta m k < 2 / 33 := by
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < k := by linarith
  have hid : delta m k = (2 * m - k) / m ^ 2 := by
    unfold delta
    field_simp [ne_of_gt hm0]
  have hd0 : 0 < delta m k := by
    rw [hid]
    apply div_pos
    · linarith
    · positivity
  have hd2 : delta m k < 2 / m := by
    have hp : 0 < k / m ^ 2 := div_pos hk0 (sq_pos_of_pos hm0)
    unfold delta
    linarith
  have hm33 : 2 / m ≤ 2 / 33 := by
    apply (div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 33)).2
    linarith
  exact ⟨hd0, lt_of_lt_of_le hd2 hm33⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem epsilonBounds {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r) (hs : 2 * (r + 2) < s)
    (hq0 : 5 ≤ q) (hq : q ≤ m + 2) :
    1 / 2 < epsilon m e q r s D ∧ epsilon m e q r s D < 1 := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hqpos : 0 < q := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDm : D < m ^ 2 := by linarith
  have hes : e < s := by linarith
  have hDe : D * e < m ^ 2 * s := by
    calc
      D * e < m ^ 2 * e := mul_lt_mul_of_pos_right hDm he0
      _ < m ^ 2 * s := mul_lt_mul_of_pos_left hes (sq_pos_of_pos hm0)
  have hterm : D * e / (m ^ 2 * r * s) < 1 / r := by
    apply (div_lt_div_iff₀ (show 0 < m ^ 2 * r * s by positivity) hr0).2
    have hp := mul_lt_mul_of_pos_right hDe hr0
    nlinarith [hp]
  have h13 : 1 / r < 3 / (2 * r) := by
    apply (div_lt_div_iff₀ hr0 (show 0 < 2 * r by positivity)).2
    linarith
  have hqs0 : 0 < q / s := div_pos hqpos hs0
  have hlow : 1 / 2 < epsilon m e q r s D := by
    unfold epsilon
    linarith
  have hqs : q / s < 1 / 4 := by
    apply (div_lt_iff₀ hs0).2
    linarith
  have h3r : 3 / (2 * r) < 1 / 4 := by
    apply (div_lt_iff₀ (show 0 < 2 * r by positivity)).2
    linarith
  have hterm0 : 0 < D * e / (m ^ 2 * r * s) := by positivity
  have hupp : epsilon m e q r s D < 1 := by
    unfold epsilon
    linarith
  exact ⟨hlow, hupp⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem remainderLower {m e r s D : ℝ} (hm : 0 < m) (he : 0 < e)
    (hr : 0 < r) (hs : 2 * e < s) (hD : D < m ^ 2) :
    e / r < 3 * e / (2 * r) - D * e ^ 2 / (m ^ 2 * r * s) := by
  have hs0 : 0 < s := by linarith
  have hcross0 : 2 * D * e < m ^ 2 * s := by
    calc
      2 * D * e < 2 * m ^ 2 * e := by
        have hp := mul_lt_mul_of_pos_right hD he
        nlinarith
      _ < m ^ 2 * s := by
        have hp := mul_lt_mul_of_pos_left hs (sq_pos_of_pos hm)
        nlinarith
  have hterm : D * e ^ 2 / (m ^ 2 * r * s) < e / (2 * r) := by
    apply (div_lt_div_iff₀ (show 0 < m ^ 2 * r * s by positivity)
      (show 0 < 2 * r by positivity)).2
    have hp := mul_lt_mul_of_pos_right hcross0 (show 0 < e * r by positivity)
    nlinarith [hp]
  have hid : 3 * e / (2 * r) - e / (2 * r) = e / r := by
    field_simp [ne_of_gt hr]
    ring
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem twoRoundings {m e k q r s D : ℝ} {L H : ℤ}
    (hm : 0 < m) (he : 0 < e) (hk : 3 ≤ k) (hr : 0 < r) (hs : 0 < s)
    (hD : 0 < D) (hd : 0 < delta m k ∧ delta m k < 2 / 33)
    (heps : 1 / 2 < epsilon m e q r s D ∧ epsilon m e q r s D < 1)
    (hratios : 3 * e / (2 * r) < 3 / 10 ∧
      e * q / s < e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2)
    (hL : (L : ℝ) = (k ^ 3 - delta m k) / e - epsilon m e q r s D)
    (hH : (H : ℝ) = k ^ 3 - e * (L : ℝ) - e / 2) :
    L = 0 ∧ H = 1 ∧ e = 2 * (k ^ 3 - 1) := by
  have hk0 : 0 < k := by linarith
  have hK : 0 < 2 * k - 1 := by linarith
  have hU : 0 < 2 * k ^ 2 - k - 2 := by nlinarith [sq_nonneg (k - 3)]
  have hU2 : 0 < (2 * k ^ 2 - k - 2) ^ 2 := sq_pos_of_pos hU
  have hcube : 27 ≤ k ^ 3 := by
    have hp := mul_nonneg (show 0 ≤ k - 3 by linarith)
      (show 0 ≤ k ^ 2 + 3 * k + 9 by positivity)
    nlinarith [hp]
  have hF : 0 < (k ^ 3 - delta m k) / e :=
    div_pos (by linarith [hd.2]) he
  have hLgt : (-1 : ℝ) < (L : ℝ) := by linarith [hL, heps.2]
  have hLgtZ : (-1 : ℤ) < L := by exact_mod_cast hLgt
  have hLZ : 0 ≤ L := by omega
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLZ
  have hLmul : e * (L : ℝ) = k ^ 3 - delta m k - e * epsilon m e q r s D := by
    rw [hL]
    field_simp [ne_of_gt he]
  have hecube : e < 2 * k ^ 3 := by
    have hp := mul_nonneg he.le hLR
    have hep := mul_pos he (show 0 < epsilon m e q r s D - 1 / 2 by linarith [heps.1])
    nlinarith [hLmul, hd.1]
  have hHidentity : (H : ℝ) = e * (epsilon m e q r s D - 1 / 2) + delta m k := by
    nlinarith [hH, hLmul]
  have hHexpand : (H : ℝ) = 3 * e / (2 * r) + e * q / s -
      D * e ^ 2 / (m ^ 2 * r * s) + delta m k := by
    rw [hHidentity]
    unfold epsilon
    ring
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have hp := mul_pos he (show 0 < epsilon m e q r s D - 1 / 2 by linarith [heps.1])
    linarith [hHidentity, hd.1]
  have hcert := coefficientCertificate hk
  have hbound : e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 < 270 / 169 := by
    apply (div_lt_iff₀ hU2).2
    have hp := mul_lt_mul_of_pos_right hecube hK
    nlinarith [hcert, hp]
  have hnegative : 0 < D * e ^ 2 / (m ^ 2 * r * s) := by positivity
  have hHlt2 : (H : ℝ) < 2 := by
    linarith [hHexpand, hratios.1, hratios.2, hbound, hd.2]
  have hHposZ : (0 : ℤ) < H := by exact_mod_cast hHpos
  have hHlt2Z : H < (2 : ℤ) := by exact_mod_cast hHlt2
  have hHone : H = 1 := by omega
  have hHoneR : (H : ℝ) = 1 := by exact_mod_cast hHone
  have hLnot : ¬ 1 ≤ L := by
    intro hL1
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hep := mul_nonneg he.le (show 0 ≤ (L : ℝ) - 1 by linarith)
    have hethird : 3 * e < 2 * k ^ 3 := by nlinarith [hH, hHoneR, hep]
    have hbound90 : e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 < 90 / 169 := by
      apply (div_lt_iff₀ hU2).2
      have hp := mul_lt_mul_of_pos_right hethird hK
      nlinarith [hcert, hp]
    have hHlt1 : (H : ℝ) < 1 := by
      linarith [hHexpand, hratios.1, hratios.2, hbound90, hd.2]
    linarith
  have hLzero : L = 0 := by omega
  have hLzeroR : (L : ℝ) = 0 := by exact_mod_cast hLzero
  refine ⟨hLzero, hHone, ?_⟩
  have hh := hH
  rw [hLzeroR] at hh
  nlinarith [hh, hHoneR]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem finalRatios {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 0 < r) (hs : 2 * e < s) (hsrel : s = k * r - 2 * e)
    (hq : e * q * (s + 1) = D * r) (hupper : e * r < 2 * D * k)
    (heexact : e = 2 * (k ^ 3 - 1)) :
    1 - 1 / k ^ 3 < e * q / s ∧
    1 / k ^ 3 < 3 * e / (2 * r) - D * e ^ 2 / (m ^ 2 * r * s) := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDm : D < m ^ 2 := by linarith
  have hsr : s < k * r := by linarith [hsrel]
  have hs1r : s + 1 < k * r := by linarith [hsrel]
  have hss : s * (s + 1) < (k * r) ^ 2 := by
    calc
      s * (s + 1) < (k * r) * (s + 1) := mul_lt_mul_of_pos_right hsr hs1
      _ < (k * r) * (k * r) := mul_lt_mul_of_pos_left hs1r (mul_pos hk0 hr)
      _ = (k * r) ^ 2 := by ring
  have hqratio : e * q / s = D * r / (s * (s + 1)) := by
    rw [← hq]
    field_simp [ne_of_gt hs0, ne_of_gt hs1]
  have hfirst : D / (k ^ 2 * r) < e * q / s := by
    rw [hqratio]
    apply (div_lt_div_iff₀ (show 0 < k ^ 2 * r by positivity)
      (show 0 < s * (s + 1) by positivity)).2
    have hp := mul_lt_mul_of_pos_left hss hD0
    nlinarith [hp]
  have hsecond : e / (2 * k ^ 3) < D / (k ^ 2 * r) := by
    apply (div_lt_div_iff₀ (show 0 < 2 * k ^ 3 by positivity)
      (show 0 < k ^ 2 * r by positivity)).2
    have hp := mul_lt_mul_of_pos_right hupper (sq_pos_of_pos hk0)
    nlinarith [hp]
  have hratioValue : e / (2 * k ^ 3) = 1 - 1 / k ^ 3 := by
    rw [heexact]
    field_simp [ne_of_gt hk0]
  have hqfinal : 1 - 1 / k ^ 3 < e * q / s := by
    rw [← hratioValue]
    exact lt_trans hsecond hfirst
  have hk2 : 8 < k ^ 2 := by nlinarith [sq_nonneg (k - 3)]
  have hcube9 : 9 * k ≤ k ^ 3 := by
    have hp := mul_nonneg hk0.le (show 0 ≤ k ^ 2 - 9 by nlinarith [sq_nonneg (k - 3)])
    nlinarith [hp]
  have hke : k < e := by nlinarith [heexact, hcube9]
  have hm2e : m < 2 * e := by linarith
  have hD4 : D < 4 * e ^ 2 := by
    have hp := mul_pos (show 0 < 2 * e - m by linarith)
      (show 0 < 2 * e + m by positivity)
    nlinarith [hp, hD]
  have hsmall1 : e ^ 2 / (2 * D * k) < e / r := by
    apply (div_lt_div_iff₀ (show 0 < 2 * D * k by positivity) hr).2
    have hp := mul_lt_mul_of_pos_left hupper he0
    nlinarith [hp]
  have hsmall2 : 1 / (8 * k) < e ^ 2 / (2 * D * k) := by
    apply (div_lt_div_iff₀ (show 0 < 8 * k by positivity)
      (show 0 < 2 * D * k by positivity)).2
    have hp := mul_lt_mul_of_pos_right hD4 (show 0 < 2 * k by positivity)
    nlinarith [hp]
  have hsmall3 : 1 / k ^ 3 < 1 / (8 * k) := by
    apply (div_lt_div_iff₀ (show 0 < k ^ 3 by positivity)
      (show 0 < 8 * k by positivity)).2
    have hp := mul_pos (show 0 < k ^ 2 - 8 by linarith) hk0
    nlinarith [hp]
  have hremaining := remainderLower hm0 he0 hr hs hDm
  exact ⟨hqfinal, lt_trans hsmall3 (lt_trans hsmall2 (lt_trans hsmall1 hremaining))⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem n1Impossible {m e k q r s D : ℝ} {L H : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (hk : 3 ≤ k)
    (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r) (hs : 2 * (r + 2) < s)
    (hq0 : 5 ≤ q) (hqbound : q ≤ m + 2)
    (hsrel : s = k * r - 2 * e)
    (hpcross : e * (r + 3) * (r + 1) = 2 * D * s)
    (hqcross : e * q * (s + 1) = D * r)
    (hL : (L : ℝ) = (k ^ 3 - delta m k) / e - epsilon m e q r s D)
    (hH : (H : ℝ) = k ^ 3 - e * (L : ℝ) - e / 2) : False := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hs2e : 2 * e < s := by linarith
  have hQ : e * r ^ 2 + (4 * e - 2 * D * k) * r + e * (4 * D + 3) = 0 := by
    have hp := hpcross
    rw [hsrel] at hp
    nlinarith [hp]
  obtain ⟨hrootLower, hrootUpper⟩ := rootBounds hm he hk hmrel hD hr hQ
  have hd := deltaBounds hm he hk hmrel
  have heps := epsilonBounds hm he hk hmrel hD hr hs hq0 hqbound
  have hratios := upperRatios hm he hk hmrel hD hr0 hs0 hsrel hqcross hrootLower
  obtain ⟨hLzero, hHone, heexact⟩ :=
    twoRoundings hm0 he0 hk hr0 hs0 hD0 hd heps hratios hL hH
  have hfinal := finalRatios hm he hk hmrel hD hr0 hs2e hsrel hqcross hrootUpper heexact
  have hLmul : e * (L : ℝ) = k ^ 3 - delta m k - e * epsilon m e q r s D := by
    rw [hL]
    field_simp [ne_of_gt he0]
  have hHidentity : (H : ℝ) = e * (epsilon m e q r s D - 1 / 2) + delta m k := by
    nlinarith [hH, hLmul]
  have hHexpand : (H : ℝ) = 3 * e / (2 * r) + e * q / s -
      D * e ^ 2 / (m ^ 2 * r * s) + delta m k := by
    rw [hHidentity]
    unfold epsilon
    ring
  have hHoneR : (H : ℝ) = 1 := by exact_mod_cast hHone
  linarith [hfinal.1, hfinal.2, hd.1, hHexpand]

end CrystalsLarge.CrystalsN1

namespace CrystalsLarge.CrystalsAssembly

open CrystalsLarge.CrystalsVieta CrystalsLarge.CrystalsGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem firstFamilyIntegerImpossible
    {m e k p q r s : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (hk : 3 ≤ k)
    (hmrel : m=e+k) (heven : Even e)
    (hr : 2*m+3 ≤ r) (hs : 2*(r+2) < s)
    (hq5 : 5 ≤ q) (hqup : q ≤ m+2)
    (hsrel : s=k*r-2*e) (hpr : r+3=2*p)
    (hcrossp : e*p*(r+1)=(m^2-1)*s)
    (hcrossq : e*q*(s+1)=(m^2-1)*r)
    (hquad : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2) : False := by
  have hmR : (33:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have heR : (2:ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  have hkR : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hmrelR : (m:ℝ)=(e:ℝ)+(k:ℝ) := by exact_mod_cast hmrel
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith only [hmR]
  have he0 : (0:ℝ) < (e:ℝ) := by linarith only [heR]
  have hrR : 2*(m:ℝ)+3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hsR : 2*((r:ℝ)+2) < (s:ℝ) := by exact_mod_cast hs
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith only [hmR,hrR]
  have hs0 : (0:ℝ) < (s:ℝ) := by linarith only [hsR,hr0]
  have hr1 : (r:ℝ)+1 ≠ 0 := ne_of_gt (by linarith only [hr0])
  have hs1 : (s:ℝ)+1 ≠ 0 := ne_of_gt (by linarith only [hs0])
  have heqR : (e:ℝ)=(m:ℝ)-(k:ℝ) := by linarith only [hmrelR]
  have hcpR : (e:ℝ)*(p:ℝ)*((r:ℝ)+1)=((m:ℝ)^2-1)*(s:ℝ) := by
    exact_mod_cast hcrossp
  have hcqR : (e:ℝ)*(q:ℝ)*((s:ℝ)+1)=((m:ℝ)^2-1)*(r:ℝ) := by
    exact_mod_cast hcrossq
  have hquadR : (m:ℝ)^2*((r:ℝ)^2+(s:ℝ)^2)=
      (2*(m:ℝ)+(k:ℝ)*((m:ℝ)^2-1))*((r:ℝ)*(s:ℝ))+(e:ℝ)^2 := by
    exact_mod_cast hquad
  have hsumR := CrystalsLarge.CrystalsAnalysis.coupledSumIdentity
    (ne_of_gt hm0) (ne_of_gt he0) heqR hr1 hs1 hcpR hcqR hquadR
  have hcor := CrystalsLarge.CrystalsAnalysis.alternativeCorrectionIdentity
    (ne_of_gt hm0) (ne_of_gt he0) (ne_of_gt hr0) (ne_of_gt hs0)
    hr1 hs1 hcpR hcqR hquadR
  have hprR : (r:ℝ)+3=2*(p:ℝ) := by exact_mod_cast hpr
  have hratio : (p:ℝ)/(r:ℝ)=1/2+3/(2*(r:ℝ)) := by
    field_simp [ne_of_gt hr0]
    nlinarith only [hprR]
  rw [hcor,hratio] at hsumR
  let L : ℤ := p+q-(k*m+k^2+2)
  have hLcast : (L:ℝ)=(p:ℝ)+(q:ℝ)-((k:ℝ)*(m:ℝ)+(k:ℝ)^2+2) := by
    dsimp [L]
    push_cast
    ring
  have hL : (L:ℝ)=((k:ℝ)^3-CrystalsLarge.CrystalsN1.delta (m:ℝ) (k:ℝ))/(e:ℝ)-
      CrystalsLarge.CrystalsN1.epsilon (m:ℝ) (e:ℝ) (q:ℝ) (r:ℝ) (s:ℝ) ((m:ℝ)^2-1) := by
    rw [hLcast]
    unfold CrystalsLarge.CrystalsN1.delta CrystalsLarge.CrystalsN1.epsilon
    linear_combination hsumR
  rcases heven with ⟨j,hj⟩
  let H : ℤ := k^3-e*L-j
  have hejR : (e:ℝ)=2*(j:ℝ) := by exact_mod_cast (show e=2*j by omega)
  have hH : (H:ℝ)=(k:ℝ)^3-(e:ℝ)*(L:ℝ)-(e:ℝ)/2 := by
    dsimp [H]
    push_cast
    nlinarith only [hejR]
  have hpcrossR : (e:ℝ)*((r:ℝ)+3)*((r:ℝ)+1)=2*((m:ℝ)^2-1)*(s:ℝ) := by
    rw [hprR]
    nlinarith only [hcpR]
  exact CrystalsLarge.CrystalsN1.n1Impossible hmR heR hkR hmrelR rfl hrR hsR
    (by exact_mod_cast hq5) (by exact_mod_cast hqup) (by exact_mod_cast hsrel)
    hpcrossR hcqR hL hH

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyIntegerImpossible
    {a c m p q r s e k : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e=m-k) (hk : 3 ≤ k)
    (hp : m+2 ≤ p) (hq : q ≤ m+2) (hq5 : 5 ≤ q)
    (ha : a=2*p*(p-2)^2-1)
    (hb : m*c=2*(p^2-3*p+1)^2-1)
    (hac : a ≤ c) (hcma : c ≤ m*a)
    (hr : a < 2*r) (hs : c < 2*s)
    (haD : a+1 ≤ (m^2-1)^2)
    (hcrossp : e*p*(r+1)=(m^2-1)*s)
    (hcrossq : e*q*(s+1)=(m^2-1)*r)
    (hquad : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2)
    (hsecond : (c+m*a)^2=q*((c+1)*(m*a+1))) : False := by
  apply CrystalsLarge.CrystalsAnalysis.thirdFamilyImpossible
    (m:=(m:ℝ)) (e:=(e:ℝ)) (k:=(k:ℝ)) (p:=(p:ℝ)) (q:=(q:ℝ))
    (a:=(a:ℝ)) (c:=(c:ℝ)) (r:=(r:ℝ)) (s:=(s:ℝ))
    (z:=p+q-(k*m+k^2+2))
  · exact_mod_cast hm
  · exact_mod_cast he
  · exact_mod_cast heq
  · exact_mod_cast hk
  · exact_mod_cast hp
  · exact_mod_cast hq
  · exact_mod_cast hq5
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hac
  · exact_mod_cast hcma
  · have hh : (a:ℝ) < 2*(r:ℝ) := by exact_mod_cast hr
    linarith only [hh]
  · have hh : (c:ℝ) < 2*(s:ℝ) := by exact_mod_cast hs
    linarith only [hh]
  · exact_mod_cast haD
  · exact_mod_cast hcrossp
  · exact_mod_cast hcrossq
  · exact_mod_cast hquad
  · exact_mod_cast hsecond
  · push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem integersImpossible
    {a c m p q : ℤ} (hm : 33 ≤ m) (hmOdd : Odd m)
    (hcop : IsCoprime a c) (hac : a < c) (hcm : c ≤ m*a)
    (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hp : (a+m*c)^2=p*((a+1)*(m*c+1)))
    (hq : (c+m*a)^2=q*((c+1)*(m*a+1))) (hq5 : 5 ≤ q) : False := by
  have hm3 : 3 ≤ m := by omega
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hm0 : 0 < m := by omega
  have hqp : q ≤ p := quotientOrder ha0 hc0 (by omega) (le_of_lt hac) hp hq
  have hp5 : 5 ≤ p := le_trans hq5 hqp
  have hamc : a ≤ m*c := by
    have hh := mul_nonneg (show 0 ≤ m-1 by omega) (le_of_lt hc0)
    nlinarith only [hh,hac]
  have hcrystalp : Crystal p a (m*c) := hp
  have hcrystalq : Crystal q c (m*a) := hq
  have hao := (odd_and_sum_dvd hp5 (by omega) hamc hcrystalp).1
  have hco := (odd_and_sum_dvd hq5 (by omega) hcm hcrystalq).1
  have hsmall := small_coordinate_bound (by omega : 2 ≤ a) hamc hcrystalp
  have halower : 2*m+5 ≤ a := firstCoordinateLower hm3 ha hac hao hco hsmall
  obtain ⟨hplower,hqupper⟩ := quotientBounds hm3 halower (le_of_lt hac) hcm hp hq
  obtain ⟨r,hr1,hro,hpr,hrN,har,hra⟩ :=
    odd_product_quotient hp5 (by omega : 2 ≤ a) hamc hcrystalp
  obtain ⟨s,hs1,hso,hqs,hsN,hcs,hsc⟩ :=
    odd_product_quotient hq5 (by omega : 2 ≤ c) hcm hcrystalq
  have hrN' : r*(a+m*c)=m*a*c+1 := by nlinarith only [hrN]
  have hsN' : s*(c+m*a)=m*a*c+1 := by nlinarith only [hsN]
  have hbalance : r*(a+m*c)=s*(c+m*a) := by linarith only [hrN',hsN']
  obtain ⟨e,hleft,hright⟩ := crossWitness hcop hbalance
  have heEven : Even e := crossEven hmOdd hao hro hso hleft
  obtain ⟨he2,heupper⟩ := crossRange hm3 halower (le_of_lt hac)
    (by omega : 0 < r) (by omega : 0 < s) hmOdd heEven hleft hright hrN' hsN'
  obtain ⟨hcrossp,hcrossq⟩ := crossIdentities hleft hright hpr hqs
  have hquad := crossQuadratic hleft hright hrN'
  have hcut : a < (m^2-1)^2 := uniformCutoff hm3 hmOdd heEven ha0
    (le_of_lt hac) (by omega : 0 < r) (by omega : 0 < s) har hcs hcrossp hcrossq
  have hcut1 : a+1 ≤ (m^2-1)^2 := by omega
  let k : ℤ := m-e
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hmrel : m=e+k := by dsimp [k]; ring
  have heq : e=m-k := by dsimp [k]; ring
  have hquad' : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2 := by
    simpa only [k,mul_assoc] using hquad
  rcases three_families_of_cutoff hm3 hplower (by omega : 2 ≤ a) hamc hcrystalp hcut with
    hfirst | hmiddle | hthird
  · obtain ⟨hfa,hfb⟩ := hfirst
    have hrpoly : p*(r-(a-2))=0 := by
      have hh := hpr
      rw [hfa,hfb] at hh
      rw [hfa]
      nlinarith only [hh]
    have hrform : r=a-2 := by
      have hh := (mul_eq_zero.mp hrpoly).resolve_left (show p ≠ 0 by omega)
      omega
    have hrbound : 2*m+3 ≤ r := by omega
    have hsrel : s=k*r-2*e := by
      dsimp [k]
      linear_combination -hleft+e*hrform
    have hsform : s=k*a-2*m := by
      dsimp [k]
      linear_combination -hleft+m*hrform
    have hsbound : 2*(r+2) < s := by
      have hh := mul_nonneg (sub_nonneg.mpr hk) (le_of_lt ha0)
      nlinarith only [hh,hsform,halower,hrform]
    have hpr3 : r+3=2*p := by omega
    exact firstFamilyIntegerImpossible hm he2 hk hmrel heEven hrbound hsbound hq5 hqupper
      hsrel hpr3 hcrossp hcrossq hquad'
  · obtain ⟨hfa,hfb⟩ := hmiddle
    let v : ℤ := p-1
    have hv0 : 0 < v := by dsimp [v]; omega
    have hav : a=2*v^2-1 := by simpa only [v] using hfa
    have hbv : m*c=(v-1)*a-v := by
      rw [hfa,hfb]
      dsimp [v]
      ring
    have hrpoly : p*(r-(a-2*v))=0 := by
      have hh := hpr
      rw [hfa,hfb] at hh
      rw [hfa]
      dsimp [v]
      nlinarith only [hh]
    have hrform : r=a-2*v := by
      have hh := (mul_eq_zero.mp hrpoly).resolve_left (show p ≠ 0 by omega)
      omega
    have hvbound : m+2 ≤ v := by
      by_contra hn
      have hvle : v ≤ m+1 := by omega
      have hh := mul_nonneg (show 0 ≤ m-(v-1) by omega) (le_of_lt ha0)
      have hma := mul_le_mul_of_nonneg_left (le_of_lt hac) (le_of_lt hm0)
      nlinarith only [hh,hma,hbv,hv0]
    rcases heEven with ⟨j,hj⟩
    have hej : e=2*j := by omega
    exact CrystalsLarge.CrystalsFamily2.crossFactorImpossible hm3 hvbound hav
      (by omega : 0 < j) (by omega : 2*j < m) hbv hrform
      (by simpa only [hej] using hleft) (by simpa only [hej] using hright)
  · obtain ⟨hfa,hfb⟩ := hthird
    exact thirdFamilyIntegerImpossible hm he2 heq hk hplower hqupper hq5 hfa hfb
      (le_of_lt hac) hcm har hcs hcut1 hcrossp hcrossq hquad' hq

end CrystalsLarge.CrystalsAssembly

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem proofH4 :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro a c m p q hm hmodd hcop hac hcm ha hc hp hq hq5
  exfalso
  have hac' : a < c := by
    by_contra hn
    have heq : c=a := by omega
    subst c
    have hone : a=1 := by simpa only [Nat.Coprime,Nat.gcd_self] using hcop
    omega
  apply CrystalsLarge.CrystalsAssembly.integersImpossible
    (a:=(a:ℤ)) (c:=(c:ℤ)) (m:=(m:ℤ)) (p:=(p:ℤ)) (q:=(q:ℤ))
  · exact_mod_cast hm
  · rcases hmodd with ⟨t,ht⟩
    refine ⟨(t:ℤ), ?_⟩
    exact_mod_cast ht
  · exact Nat.isCoprime_iff_coprime.mpr hcop
  · exact_mod_cast hac'
  · exact_mod_cast hcm
  · exact_mod_cast ha
  · exact_mod_cast hc
  · exact_mod_cast hp
  · exact_mod_cast hq
  · exact_mod_cast hq5

end Asm4

theorem proofH2 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.main Asm1.proofH1 Asm2.proofH2 Asm3.proofH3 Asm4.proofH4


end AsmChild2

theorem proofLarge : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.H2 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1.main AsmChild1.proofH1 AsmChild2.proofH2

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.H1 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.main proofSmall proofLarge
