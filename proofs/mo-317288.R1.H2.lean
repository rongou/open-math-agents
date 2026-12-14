import OMAReductions.R_mo_317288_R1

-- Step mo-317288.R1.H2: hypothesis H2 of reduction mo-317288.R1 = component 2 (under the binders n d hd) of the
-- root statement OMA.S_mo_317288.main. The body below is the ACCEPTED root proof proofs/mo-317288.lean vendored
-- verbatim, with only its final theorem renamed (OMA.solution -> oma_root_main_mo_317288); all credit to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
-- [R55 fix] The vendored root inlines its OWN older copy of the namespace OMA.R_mo_317288_R1 (a different R1 that it
-- assembles internally); it is renamed OMA.R_mo_317288_R1_rootcopy throughout the vendored body so it no longer collides with
-- the imported reduction module. The step tail below refers to the real imported OMA.R_mo_317288_R1.

-- OMAReductions.R_mo_317288_R1
section
-- Credit: @clf65577-spec
-- At word length l the two steps involve only 4*3^l
-- absolute pivots. Every finite row has an owner, forcing all other
-- (exceptional) columns into the kernel after elimination. The period extension to arbitrary higher digits is
-- proved below from the defining recurrence by telescoping Frobenius scales.
-- Digits are least significant first. H1 asks for cancellation above a seed row.
-- H2 obstructs cancellation down to and including that row.
namespace OMA.R_mo_317288_R1_rootcopy
open OMA.S_mo_317288

def H1 : Prop :=
  ∀ (l : List ℕ) (r : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → (r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 7) →
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) r l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    ∃ e ∈ degSet (9*n+1), e ≤ (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ)

def H2 : Prop :=
  ∀ (l : List ℕ) (r : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → (r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 7) →
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) r l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    ∀ e ∈ degSet (9*n+1), (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) ≤ e


namespace MonskyPeriod

open Polynomial OMA.S_mo_317288

/-- Cube a recurrence in commuting operators over a ring of characteristic 3. -/
theorem triple {R : Type*} [CommRing R] [CharP R 3]
    (f : ℕ → R) (q : ℕ) (a b : R)
    (h : ∀ j, f (j + 3*q) = - a * f j + b * f (j + q)) (j : ℕ) :
    f (j + 9*q) = -(a^3) * f j + b^3 * f (j + 3*q) := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have h6 := h (j + 6*q)
  have h4 := h (j + 4*q)
  have h33 := h (j + 3*q)
  have h2 := h (j + 2*q)
  have h1 := h (j + q)
  have h0 := h j
  ring_nf at h6 h4 h33 h2 h1 h0 ⊢
  linear_combination h6 + b*h4 - a*h33 + b^2*h2 - 2*a*b*h1 + a^2*h0 +
    (a^2*b*f (j+q) - a*b^2*f (j+q*2))*h3

/-- Exact recurrence at every power-of-three scale for the official basis. -/
theorem abasis_pow_three (k j : ℕ) :
    Abasis (j + 3 * 3^k) =
      -X^(9 * 3^k) * Abasis j + X^(3 * 3^k) * Abasis (j + 3^k) := by
  induction k generalizing j with
  | zero =>
    have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    have h2 : (2 : (ZMod 3)[X]) = -1 := by linear_combination h3
    simp only [pow_zero, mul_one, Abasis, h2, neg_one_mul]
  | succ k ih =>
    have h := triple Abasis (3^k) (X^(9*3^k)) (X^(3*3^k)) ih j
    rw [← pow_mul, ← pow_mul] at h
    rw [pow_succ]
    convert h using 1 <;> ring_nf

theorem abasis_bound (j : ℕ) : (Abasis j).natDegree ≤ 3*j-2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Abasis]
    | 1 => simp [Abasis]
    | 2 => simp [Abasis]
    | t + 3 =>
      have hr := abasis_pow_three 0 t
      simp only [pow_zero, mul_one] at hr
      rw [hr]
      apply natDegree_add_le_of_degree_le
      · by_cases ht : t = 0
        · simp [ht, Abasis]
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_neg, natDegree_X_pow]
          have := ih t (by omega)
          omega
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        have := ih (t+1) (by omega)
        omega

theorem a_add (f g : (ZMod 3)[X]) : A (f+g) = A f + A g := by
  unfold A
  apply sum_add_index <;> simp [add_smul]

theorem a_sum (s : Finset ℕ) (f : ℕ → (ZMod 3)[X]) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [A, sum_zero_index]
  | @insert i s hi ih => rw [Finset.sum_insert hi, a_add, ih, Finset.sum_insert hi]

theorem a_monomial (i : ℕ) (c : ZMod 3) :
    A (monomial i c) = c • Abasis (i/3) := by
  unfold A
  apply sum_monomial_index
  simp

theorem a_shift (q : ℕ) (f : (ZMod 3)[X]) :
    A (X^(3*q)*f) = ∑ i ∈ f.support, f.coeff i • Abasis (i/3+q) := by
  conv_lhs => rw [f.as_sum_support, Finset.mul_sum, a_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [X_pow_mul_monomial, a_monomial, show (i+3*q)/3 = i/3+q by omega]

/-- No degree or domain restriction is needed for the exact polynomial identity. -/
theorem a_pow_three (a : ℕ) (f : (ZMod 3)[X]) :
    A (X^(9*3^a)*f) + X^(9*3^a)*A f = X^(3*3^a)*A (X^(3*3^a)*f) := by
  have h := a_shift (3*3^a) f
  rw [show 3*(3*3^a) = 9*3^a by omega] at h
  rw [h, a_shift, A, sum_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [abasis_pow_three, mul_smul_comm, mul_smul_comm, ← smul_add]
  congr 1
  ring

theorem a_lt (k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f) (hk : f.natDegree ≤ k) :
    (A f).degree < (k : WithBot ℕ) := by
  rw [A, sum_def]
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro i hi
  have hi' := hf i hi
  have hle := (le_natDegree_of_mem_supp i hi).trans hk
  have hb := abasis_bound (i/3)
  refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt degree_le_natDegree ?_)
  exact WithBot.coe_lt_coe.mpr (show (Abasis (i/3)).natDegree < k by omega)

/-- Above the Frobenius error band, the simultaneous translation is exact up to sign. -/
theorem a_error_lt (a k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f) (hk : f.natDegree ≤ k) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (↑(k+6*3^a : ℕ) : WithBot ℕ) := by
  rw [a_pow_three, a_shift, Finset.mul_sum]
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro i hi
  have hi' := hf i hi
  have hle := (le_natDegree_of_mem_supp i hi).trans hk
  have hq : 0 < 3^a := Nat.pow_pos (by decide)
  rw [mul_smul_comm]
  refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt degree_le_natDegree ?_)
  refine WithBot.coe_lt_coe.mpr (show (X^(3*3^a) * Abasis (i/3+3^a)).natDegree < k+6*3^a from ?_)
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow]
  have hb := abasis_bound (i/3+3^a)
  omega

end MonskyPeriod

namespace MonskyPeriod

open Polynomial OMA.S_mo_317288

/-- Telescope all the way down to scale one, giving a wider leading-term band. -/
theorem error_tel (a k m t : ℕ) (f : (ZMod 3)[X])
    (hf : InDomain f) (hk : f.natDegree ≤ k) (hm : (A f).degree ≤ (m : WithBot ℕ))
    (hl : m+9*3^a ≤ t) (hr : 2*k+9*3^a+3 ≤ 2*t) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (t : WithBot ℕ) := by
  induction a generalizing t with
  | zero =>
    refine (a_error_lt 0 k f hf hk).trans_le (WithBot.coe_le_coe.mpr ?_)
    change k+6*3^0 ≤ t
    omega
  | succ a ih =>
    have hq : 0 < 3^a := Nat.pow_pos (by decide)
    have hmul : 3^(a+1) = 3^a*3 := pow_succ 3 a
    have he := ih (t-9*3^a) (by omega) (by omega)
    rw [a_pow_three, show 3*3^(a+1) = 9*3^a by omega]
    have rep : X^(9*3^a)*A (X^(9*3^a)*f) =
        (A (X^(9*3^a)*f) + X^(9*3^a)*A f) * X^(9*3^a) - A f * X^(18*3^a) := by
      rw [show 18*3^a = 9*3^a+9*3^a by omega, pow_add]
      ring
    rw [rep]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul_X_pow]
      have ht : (↑(9*3^a : ℕ) : WithBot ℕ) ≠ ⊥ := WithBot.coe_ne_bot
      have hx := WithBot.add_lt_add_right ht he
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 9*3^a ≤ t)] at hx
      exact hx
    · rw [degree_mul_X_pow]
      refine (add_le_add hm le_rfl).trans_lt ?_
      rw [← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr (show m+18*3^a < t by omega)

theorem a_tel (a k n : ℕ) (f : (ZMod 3)[X])
    (hf : InDomain f) (hk : f.natDegree ≤ k)
    (hn : (n : WithBot ℕ) ≤ (A f).degree) (hg : 2*k+3 ≤ 2*n+9*3^a) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (A f).degree + ↑(9*3^a : ℕ) := by
  have hne : A f ≠ 0 := by
    intro hz
    rw [hz, degree_zero] at hn
    exact (WithBot.bot_lt_coe n).not_ge hn
  rw [degree_eq_natDegree hne, ← Nat.cast_add]
  have hn' : n ≤ (A f).natDegree := WithBot.coe_le_coe.mp (hn.trans degree_le_natDegree)
  exact error_tel a k (A f).natDegree _ f hf hk degree_le_natDegree le_rfl (by omega)

end MonskyPeriod


namespace MonskySplit

open Polynomial OMA.S_mo_317288

theorem shift_inDomain (q : ℕ) (g : (ZMod 3)[X]) (hg : InDomain g) :
    InDomain (X ^ (9*q) * g) := by
  intro n hn
  rw [mem_support_iff, coeff_X_pow_mul'] at hn
  by_cases hk : 9*q ≤ n
  · rw [if_pos hk] at hn
    have hmod := hg (n - 9*q) (mem_support_iff.mpr hn)
    omega
  · simp [hk] at hn

theorem split_shift (q k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f)
    (hdeg : f.degree = ((k+9*q : ℕ) : WithBot ℕ)) :
    ∃ g h : (ZMod 3)[X], f = X ^ (9*q) * g + h ∧
      InDomain g ∧ g.degree = (k : WithBot ℕ) ∧ InDomain h ∧
      h.degree < ((9*q : ℕ) : WithBot ℕ) := by
  let N := 9*q
  let g := f /ₘ X ^ N
  let h := f %ₘ X ^ N
  have hsplit : f = X ^ N * g + h := by
    simpa [g, h, add_comm] using (modByMonic_add_div f (X ^ N)).symm
  have hhdeg : h.degree < (N : WithBot ℕ) := by
    simpa [h] using degree_modByMonic_lt f (monic_X_pow (R := ZMod 3) N)
  have hgcoeff (n : ℕ) : g.coeff n = f.coeff (n+N) := by
    have hNN : N ≤ n + N := by omega
    have hhcoeff : h.coeff (n+N) = 0 :=
      coeff_eq_zero_of_degree_lt (hhdeg.trans_le (WithBot.coe_le_coe.mpr hNN))
    conv_rhs => rw [hsplit]
    rw [coeff_add, coeff_X_pow_mul, hhcoeff, add_zero]
  have hgin : InDomain g := by
    intro n hn
    rw [mem_support_iff, hgcoeff] at hn
    have hmod := hf (n+N) (mem_support_iff.mpr hn)
    dsimp [N] at hmod
    omega
  have hhin : InDomain h := by
    intro n hn
    have hnz : h.coeff n ≠ 0 := mem_support_iff.mp hn
    have hlt : n < N := WithBot.coe_lt_coe.mp ((le_degree_of_ne_zero hnz).trans_lt hhdeg)
    apply hf n
    rw [mem_support_iff, hsplit, coeff_add, coeff_X_pow_mul', if_neg (not_le_of_gt hlt), zero_add]
    exact hnz
  have hsub : f - h = X ^ N * g := sub_eq_iff_eq_add.mpr hsplit
  have hshiftdeg : (X ^ N * g).degree = f.degree := by
    rw [← hsub]
    apply degree_sub_eq_left_of_degree_lt
    refine hhdeg.trans_le ?_
    rw [hdeg]
    exact WithBot.coe_le_coe.mpr (by dsimp [N]; omega)
  have hgnz : g ≠ 0 := by
    intro hg
    rw [hg, mul_zero, degree_zero, hdeg] at hshiftdeg
    exact WithBot.bot_ne_coe hshiftdeg
  have hgne := degree_eq_natDegree hgnz
  rw [mul_comm, degree_mul_X_pow, hdeg, hgne] at hshiftdeg
  have hgEq : ((g.natDegree + N : ℕ) : WithBot ℕ) = ((k+9*q : ℕ) : WithBot ℕ) :=
    (WithBot.coe_add g.natDegree N).trans hshiftdeg
  have hgnat : g.natDegree = k := by
    have := WithBot.coe_injective hgEq
    dsimp [N] at this
    omega
  exact ⟨g, h, hsplit, hgin, hgne.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hgnat),
    hhin, hhdeg⟩

end MonskySplit



namespace MonskyTranslationTel

open Polynomial OMA.S_mo_317288

theorem output_degree
  (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
  (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
    (A f).degree < (k : WithBot ℕ))
  (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (a k n : ℕ) (g r : (ZMod 3)[X])
    (hg : InDomain g) (hgdeg : g.degree = ↑k)
    (hr : InDomain r) (hrdeg : r.degree < ↑(9 * 3 ^ a : ℕ))
    (hn : (n : WithBot ℕ) ≤ (A g).degree)
    (gap : 2 * k + 3 ≤ 2 * n + 9 * 3 ^ a) :
    (A (X ^ (9 * 3 ^ a) * g + r)).degree = (A g).degree + ↑(9 * 3 ^ a : ℕ) := by
  have gNat : g.natDegree ≤ k := Polynomial.natDegree_le_of_degree_le hgdeg.le
  have rNat : r.natDegree ≤ 9 * 3 ^ a :=
    Polynomial.natDegree_le_of_degree_le hrdeg.le
  have rem := aLt (9 * 3 ^ a) r hr rNat
  have leadEq : (-(X ^ (9 * 3 ^ a) * A g)).degree =
      (A g).degree + ↑(9 * 3 ^ a : ℕ) := by
    rw [degree_neg, mul_comm, degree_mul_X_pow]
  have leadGe : (↑(n + 9 * 3 ^ a) : WithBot ℕ) ≤
      (-(X ^ (9 * 3 ^ a) * A g)).degree := by
    rw [leadEq]
    exact (WithBot.coe_add n (9 * 3 ^ a)).trans_le (add_le_add_left hn _)
  have errLt : (A (X ^ (9 * 3 ^ a) * g) + X ^ (9 * 3 ^ a) * A g).degree <
      (-(X ^ (9 * 3 ^ a) * A g)).degree := by
    rw [leadEq]
    exact aTel a k n g hg gNat hn gap
  have remLt : (A r).degree < (-(X ^ (9 * 3 ^ a) * A g)).degree :=
    rem.trans_le ((WithBot.coe_le_coe.mpr (by omega :
      9 * 3 ^ a ≤ n + 9 * 3 ^ a)).trans leadGe)
  have rep : A (X ^ (9 * 3 ^ a) * g + r) =
      -(X ^ (9 * 3 ^ a) * A g) +
        ((A (X ^ (9 * 3 ^ a) * g) + X ^ (9 * 3 ^ a) * A g) + A r) := by
    rw [aAdd]
    abel
  rw [rep, degree_add_eq_left_of_degree_lt
    ((degree_add_le _ _).trans_lt (max_lt errLt remLt)), leadEq]

theorem one_step_nat
    (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
    (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
      (A f).degree < (k : WithBot ℕ))
    (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (splitShift : ∀ (q k : ℕ) (f : (ZMod 3)[X]), InDomain f →
      f.degree = ↑(k + 9 * q) →
        ∃ g r, f = X ^ (9 * q) * g + r ∧ InDomain g ∧ g.degree = ↑k ∧
          InDomain r ∧ r.degree < ↑(9 * q))
    (shiftInDomain : ∀ (q : ℕ) (g : (ZMod 3)[X]), InDomain g →
      InDomain (X ^ (9 * q) * g))
    (a k n : ℕ)
    (h : IsLeast (degSet k) (↑(n : ℤ) : WithBot ℤ))
    (gap : 2 * k + 3 ≤ 2 * n + 9 * 3 ^ a) :
    IsLeast (degSet (k + 9 * 3 ^ a)) (↑((n : ℤ) + 9 * ((3 ^ a : ℕ) : ℤ)) : WithBot ℤ) := by
  have castMono : ∀ {a b : ℕ}, (a : ℤ) ≤ (b : ℤ) ↔ a ≤ b := by
    intro a b
    exact Int.ofNat_le
  have castShift : (n : ℤ) + 9 * ((3 ^ a : ℕ) : ℤ) = ((n + 9 * 3 ^ a : ℕ) : ℤ) := by
    push_cast
    norm_num
  rw [castShift]
  constructor
  · obtain ⟨g, hg, hgdeg, hout⟩ := h.1
    have hnLe : (n : WithBot ℕ) ≤ (A g).degree :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using hout.le)
    have hnGe : (A g).degree ≤ (n : WithBot ℕ) :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using hout.ge)
    have hz : InDomain (0 : (ZMod 3)[X]) := by simp [InDomain]
    have hd : (0 : (ZMod 3)[X]).degree < (↑(9 * 3 ^ a : ℕ) : WithBot ℕ) := by
      rw [degree_zero]
      exact WithBot.bot_lt_coe _
    have hs := output_degree aAdd aLt aTel a k n g 0 hg hgdeg hz hd hnLe gap
    refine ⟨X ^ (9 * 3 ^ a) * g, shiftInDomain (3 ^ a) g hg, ?_, ?_⟩
    · rw [mul_comm, degree_mul_X_pow, hgdeg]
      exact (WithBot.coe_add k (9 * 3 ^ a)).symm
    · rw [add_zero, le_antisymm hnGe hnLe] at hs
      have hss := hs.trans (WithBot.coe_add n (9 * 3 ^ a)).symm
      rw [hss, WithBot.map_coe]
  · intro d hd
    obtain ⟨f, hf, hfdeg, hout⟩ := hd
    obtain ⟨g, r, heq, hg, hgdeg, hr, hrdeg⟩ := splitShift (3 ^ a) k f hf hfdeg
    have hmem : (A g).degree.map (fun m : ℕ => (m : ℤ)) ∈ degSet k := ⟨g, hg, hgdeg, rfl⟩
    have hnLe : (n : WithBot ℕ) ≤ (A g).degree :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using h.2 hmem)
    have hs := output_degree aAdd aLt aTel a k n g r hg hgdeg hr hrdeg hnLe gap
    rw [hout, heq, hs]
    have hb : (↑(n + 9 * 3 ^ a) : WithBot ℕ) ≤ (A g).degree + ↑(9 * 3 ^ a : ℕ) :=
      (WithBot.coe_add n (9 * 3 ^ a)).trans_le (add_le_add_left hnLe _)
    have hz := (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mpr hb
    exact hz

theorem one_step_with
    (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
    (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
      (A f).degree < (k : WithBot ℕ))
    (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (splitShift : ∀ (q k : ℕ) (f : (ZMod 3)[X]), InDomain f →
      f.degree = ↑(k + 9 * q) →
        ∃ g r, f = X ^ (9 * q) * g + r ∧ InDomain g ∧ g.degree = ↑k ∧
          InDomain r ∧ r.degree < ↑(9 * q))
    (shiftInDomain : ∀ (q : ℕ) (g : (ZMod 3)[X]), InDomain g →
      InDomain (X ^ (9 * q) * g))
    (a j : ℕ) (e : ℤ)
    (h : IsLeast (degSet (3 * j + 1)) (↑e : WithBot ℤ))
    (gap : 2 * (3 * (j : ℤ) + 1) + 3 ≤ 2 * e + 9 * ((3 ^ a : ℕ) : ℤ)) :
    IsLeast (degSet (3 * j + 1 + 9 * 3 ^ a)) (↑(e + 9 * ((3 ^ a : ℕ) : ℤ)) : WithBot ℤ) := by
  obtain ⟨f, hf, hfdeg, hout⟩ := h.1
  cases hd : (A f).degree with
  | bot => simp [hd] at hout
  | coe n =>
    have he : e = (n : ℤ) := by simpa [hd] using hout
    subst e
    apply one_step_nat aAdd aLt aTel splitShift shiftInDomain a (3 * j + 1) n h
    exact_mod_cast gap

end MonskyTranslationTel


namespace MonskyDomain

open Polynomial OMA.S_mo_317288

private theorem domain_add {f g : (ZMod 3)[X]} (hf : InDomain f) (hg : InDomain g) :
    InDomain (f + g) := by
  intro i hi
  rcases Finset.mem_union.mp (support_add hi) with hi | hi
  · exact hf i hi
  · exact hg i hi

private theorem domain_smul (c : ZMod 3) {f : (ZMod 3)[X]} (hf : InDomain f) :
    InDomain (c • f) := by
  intro i hi
  exact hf i (support_smul c f hi)

private theorem domain_shift (q : ℕ) {f : (ZMod 3)[X]} (hf : InDomain f) :
    InDomain (X ^ (3 * q) * f) := by
  intro i hi
  rw [mem_support_iff, coeff_X_pow_mul'] at hi
  by_cases he : 3 * q ≤ i
  · rw [if_pos he] at hi
    have h := hf (i - 3 * q) (mem_support_iff.mpr hi)
    omega
  · simp [he] at hi

private theorem domain_mul_pow (n : ℕ) (hn : n % 3 = 1) :
    InDomain ((X : (ZMod 3)[X]) ^ n) := by
  intro i hi
  rw [support_X_pow, Finset.mem_singleton] at hi
  rwa [hi]

theorem abasis_domain (j : ℕ) : InDomain (Abasis j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Abasis, InDomain]
    | 1 =>
      simpa [Abasis] using domain_mul_pow 1 (by decide)
    | 2 =>
      simpa [Abasis] using domain_mul_pow 4 (by decide)
    | t + 3 =>
      have h₂ : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) := by
        exact (map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 2).symm
      rw [Abasis, h₂, mul_assoc, C_mul']
      exact domain_add (domain_smul 2 (domain_shift 3 (ih t (by omega))))
        (domain_shift 1 (ih (t + 1) (by omega)))

private theorem domain_sum (s : Finset ℕ) (f : ℕ → (ZMod 3)[X])
    (hf : ∀ i ∈ s, InDomain (f i)) : InDomain (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [InDomain]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact domain_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem a_domain (f : (ZMod 3)[X]) : InDomain (A f) := by
  rw [A, sum_def]
  exact domain_sum _ _ (fun i _ => domain_smul _ (abasis_domain (i / 3)))

theorem column_cases (n : ℕ) :
    ⊥ ∈ degSet (9 * n + 1) ∨
      ∃ j : ℕ, IsLeast (degSet (9 * n + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
  classical
  by_cases hb : ⊥ ∈ degSet (9 * n + 1)
  · exact Or.inl hb
  have finite_repr (d : WithBot ℤ) (hd : d ∈ degSet (9 * n + 1)) :
      ∃ j : ℕ, d = (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
    obtain ⟨f, hf, hfd, he⟩ := hd
    have hnz : A f ≠ 0 := by
      intro hz
      exact hb ⟨f, hf, hfd, by simp [hz]⟩
    let m := (A f).natDegree
    have hm : m % 3 = 1 := a_domain f m (natDegree_mem_support_of_nonzero hnz)
    have heq : m = 3 * (m / 3) + 1 := by omega
    refine ⟨m / 3, ?_⟩
    rw [he, degree_eq_natDegree hnz]
    change (↑(m : ℤ) : WithBot ℤ) = ↑(3 * ((m / 3 : ℕ) : ℤ) + 1)
    apply congrArg (fun x : ℤ => (x : WithBot ℤ))
    exact_mod_cast heq
  let input : (ZMod 3)[X] := X ^ (9 * n + 1)
  have hInput (d : WithBot ℤ) (h : d = (A input).degree.map (fun d : ℕ => (d : ℤ))) :
      d ∈ degSet (9 * n + 1) :=
    ⟨input, domain_mul_pow _ (by omega), degree_X_pow (9 * n + 1), h⟩
  let p : ℕ → Prop := fun j => (↑(3 * (j : ℤ) + 1) : WithBot ℤ) ∈ degSet (9 * n + 1)
  have hex : ∃ j, p j := by
    obtain ⟨j, he⟩ := finite_repr _ (hInput _ rfl)
    exact ⟨j, hInput _ he.symm⟩
  let j := Nat.find hex
  refine Or.inr ⟨j, Nat.find_spec hex, ?_⟩
  intro d hd
  obtain ⟨k, rfl⟩ := finite_repr d hd
  have hle : j ≤ k := Nat.find_min' hex hd
  apply WithBot.coe_le_coe.mpr
  have hle' : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
  omega

end MonskyDomain


namespace MonskyUnique

open Polynomial OMA.S_mo_317288

private theorem least_A_add (f g : (ZMod 3)[X]) : A (f + g) = A f + A g := by
  unfold A
  exact sum_add_index _ _ _ (by simp) (by simp [add_smul])

private theorem least_A_smul (a : ZMod 3) (f : (ZMod 3)[X]) : A (a • f) = a • A f := by
  unfold A
  rw [sum_smul_index _ _ _ (by simp), Polynomial.smul_sum]
  simp only [mul_smul]

private theorem least_not_lt {k l : ℕ} {e : ℤ}
    (hlt : k < l) (hk : IsLeast (degSet k) (e : WithBot ℤ))
    (hl : IsLeast (degSet l) (e : WithBot ℤ)) : False := by
  obtain ⟨f, hf, hfd, hef⟩ := hk.1
  obtain ⟨g, hg, hgd, heg⟩ := hl.1
  have hmono : StrictMono (fun d : ℕ => (d : ℤ)) := by
    intro d₁ d₂ hd
    exact Int.ofNat_lt.mpr hd
  have hsame : (A g).degree = (A f).degree :=
    hmono.withBot_map.injective (heg.symm.trans hef)
  have hfnz : A f ≠ 0 := by
    intro h
    simp [h] at hef
  have hgnz : A g ≠ 0 := by
    intro h
    simp [h] at heg
  have hlcf := leadingCoeff_ne_zero.mpr hfnz
  have hlcg := leadingCoeff_ne_zero.mpr hgnz
  let c := (A g).leadingCoeff / (A f).leadingCoeff
  have hc : c ≠ 0 := div_ne_zero hlcg hlcf
  let h := g - c • f
  have hdin : h.degree = (l : WithBot ℕ) := by
    dsimp [h]
    rw [degree_sub_eq_left_of_degree_lt, hgd]
    refine (degree_smul_le _ _).trans_lt ?_
    rw [hfd, hgd]
    exact WithBot.coe_lt_coe.mpr hlt
  have hdom : InDomain h := by
    intro n hn
    by_contra hmod
    have hfc : f.coeff n = 0 :=
      not_not.mp fun h => hmod (hf n (mem_support_iff.mpr h))
    have hgc : g.coeff n = 0 :=
      not_not.mp fun h => hmod (hg n (mem_support_iff.mpr h))
    apply (mem_support_iff.mp hn)
    simp [h, coeff_sub, coeff_smul, hfc, hgc]
  have hA : A h = A g - c • A f := by
    dsimp [h]
    simp only [sub_eq_add_neg, ← neg_smul, least_A_add, least_A_smul]
  have hsdeg : (c • A f).degree = (A g).degree := by
    rw [smul_eq_C_mul, degree_C_mul hc, hsame]
  have hslc : (c • A f).leadingCoeff = (A g).leadingCoeff := by
    rw [smul_eq_C_mul, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)]
    exact div_mul_cancel₀ _ hlcf
  have hltout : (A h).degree < (A g).degree := by
    rw [hA]
    exact (A g).degree_sub_lt_left hsdeg.symm hgnz hslc.symm
  have hltmap : (A h).degree.map (fun d : ℕ => (d : ℤ)) < (e : WithBot ℤ) := by
    rw [heg]
    exact hmono.withBot_map hltout
  exact (not_lt_of_ge (hl.2 ⟨h, hdom, hdin, rfl⟩)) hltmap

/-- A finite least output degree can occur for only one exact input degree. -/
theorem least_inj {k l : ℕ} {e : ℤ}
    (hk : IsLeast (degSet k) (e : WithBot ℤ))
    (hl : IsLeast (degSet l) (e : WithBot ℤ)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact (least_not_lt h hk hl).elim
  · exact h
  · exact (least_not_lt h hl hk).elim

end MonskyUnique


namespace MonskyOrdinary

open Polynomial OMA.S_mo_317288

private theorem small_image (f : (ZMod 3)[X]) (hf : InDomain f) (hd : f.natDegree ≤ 7) :
    A f = monomial 1 (f.coeff 4) + monomial 4 (f.coeff 7) := by
  have hs : f.support ⊆ ({1, 4, 7} : Finset ℕ) := by
    intro i hi
    have hr := hf i hi
    have hb := (le_natDegree_of_mem_supp i hi).trans hd
    simp
    omega
  rw [A, sum_def]
  calc
    _ = ∑ i ∈ ({1, 4, 7} : Finset ℕ), f.coeff i • Abasis (i / 3) :=
      Finset.sum_subset hs fun i _ hi => by simp [notMem_support_iff.mp hi]
    _ = _ := by
      simp [Abasis, smul_eq_C_mul, C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial]

private theorem top_coeff {f : (ZMod 3)[X]} {k : ℕ} (hd : f.degree = ↑k) :
    f.coeff k ≠ 0 := by
  have hn : f ≠ 0 := by
    intro h
    simp [h] at hd
  rw [← natDegree_eq_of_degree_eq_some hd, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

private theorem image_degree_four {f : (ZMod 3)[X]} (hf : InDomain f)
    (hd : f.degree = (4 : WithBot ℕ)) : (A f).degree = 1 := by
  have hn : f.natDegree = 4 := natDegree_eq_of_degree_eq_some hd
  have hz : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [small_image f hf (by omega), hz, monomial_zero_right, add_zero]
  exact degree_monomial 1 (top_coeff hd)

private theorem image_degree_seven {f : (ZMod 3)[X]} (hf : InDomain f)
    (hd : f.degree = (7 : WithBot ℕ)) : (A f).degree = 4 := by
  have hn : f.natDegree = 7 := natDegree_eq_of_degree_eq_some hd
  have h7 : (monomial 4 (f.coeff 7) : (ZMod 3)[X]).degree = 4 :=
    degree_monomial 4 (top_coeff hd)
  rw [small_image f hf (by omega), degree_add_eq_right_of_degree_lt _]
  · exact h7
  · rw [h7]
    exact (degree_monomial_le 1 _).trans_lt (by decide : (1 : WithBot ℕ) < 4)

private theorem base_zero : IsLeast (degSet 4) (↑(1 : ℤ) : WithBot ℤ) := by
  have hdom : InDomain (X ^ 4 : (ZMod 3)[X]) := by
    intro i hi
    rw [support_X_pow, Finset.mem_singleton] at hi
    subst i
    decide
  have hdeg : (X ^ 4 : (ZMod 3)[X]).degree = 4 := degree_X_pow 4
  refine ⟨⟨X ^ 4, hdom, hdeg, ?_⟩, ?_⟩
  · rw [image_degree_four hdom hdeg]
    rfl
  · rintro d ⟨f, hf, hd, rfl⟩
    rw [image_degree_four hf hd]
    exact le_rfl

private theorem base_one : IsLeast (degSet 7) (↑(4 : ℤ) : WithBot ℤ) := by
  have hdom : InDomain (X ^ 7 : (ZMod 3)[X]) := by
    intro i hi
    rw [support_X_pow, Finset.mem_singleton] at hi
    subst i
    decide
  have hdeg : (X ^ 7 : (ZMod 3)[X]).degree = 7 := degree_X_pow 7
  refine ⟨⟨X ^ 7, hdom, hdeg, ?_⟩, ?_⟩
  · rw [image_degree_seven hdom hdeg]
    rfl
  · rintro d ⟨f, hf, hd, rfl⟩
    rw [image_degree_seven hf hd]
    exact le_rfl

private theorem advance_three (j : ℕ)
    (h : IsLeast (degSet (3 * (j + 1) + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ)) :
    IsLeast (degSet (3 * (j + 3 + 1) + 1))
      (↑(3 * ((j + 3 : ℕ) : ℤ) + 1) : WithBot ℤ) := by
  have hg : 2 * (3 * ((j + 1 : ℕ) : ℤ) + 1) + 3 ≤
      2 * (3 * (j : ℤ) + 1) + 9 * ((3 ^ (0 : ℕ) : ℕ) : ℤ) := by
    push_cast
    omega
  have hn := MonskyTranslationTel.one_step_with MonskyPeriod.a_add MonskyPeriod.a_lt
    MonskyPeriod.a_tel MonskySplit.split_shift MonskySplit.shift_inDomain
    0 (j + 1) (3 * (j : ℤ) + 1) h hg
  convert hn using 2 <;> simp only [pow_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] <;> ring

/-- Every ordinary output row is occupied at the next input column. -/
theorem ordinary (j : ℕ) (h : j % 3 ≠ 2) :
    IsLeast (degSet (3 * (j + 1) + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
  let r := j % 3
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  have hj : j = r + 3 * (j / 3) := by dsimp [r]; omega
  have hp (q : ℕ) : IsLeast (degSet (3 * (r + 3 * q + 1) + 1))
      (↑(3 * ((r + 3 * q : ℕ) : ℤ) + 1) : WithBot ℤ) := by
    induction q with
    | zero =>
      rcases hr with h0 | h1
      · simpa [h0] using base_zero
      · simpa [h1] using base_one
    | succ q ih =>
      rw [show r + 3 * (q + 1) = r + 3 * q + 3 by omega]
      exact advance_three _ ih
  simpa only [← hj] using hp (j / 3)

end MonskyOrdinary

section

private theorem cases_digits (n : ℕ) :
    (∃ l : List ℕ, (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ n = List.foldr (fun (s x : ℕ) => 9*x+s) 0 l) ∨
    (∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧ n = List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact Or.inl ⟨[], by simp, hn⟩
    let s := n % 9
    have hs : n = 9*(n/9)+s := by dsimp [s]; omega
    by_cases h : s = 0 ∨ s = 1 ∨ s = 3
    · rcases ih (n/9) (by omega) with ⟨l, hl, he⟩ | ⟨l, r, u, hl, hr, he⟩
      · exact Or.inl ⟨s::l, by simpa using And.intro h hl, by simp only [List.foldr_cons]; omega⟩
      · exact Or.inr ⟨s::l, r, u, by simpa using And.intro h hl, hr, by simp only [List.foldr_cons]; omega⟩
    · exact Or.inr ⟨[], s, n/9, by simp, by dsimp [s] at *; omega, hs⟩

private theorem append_high (l : List ℕ) (u v : ℕ) :
    List.foldr (fun (s x : ℕ) => 9*x+s) (u+v) l = (List.foldr (fun (s x : ℕ) => 9*x+s) u l) + 9^l.length * v := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.foldr_cons, List.length_cons, ih, pow_succ]; ring

private theorem gap_bound (l : List ℕ) (g : ℤ) :
    8*(List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) g l)+1 ≤ (8*g+1)*9^l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    split <;> linarith

private theorem translate_many (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (n a : ℕ) (g : ℤ)
    (hg : 6*g+3 ≤ 9*(3:ℤ)^a)
    (h : IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ)) (v : ℕ) :
    let m := n+3^a*v
    IsLeast (degSet (9*m+1)) (↑(9*(m:ℤ)+1-3*g) : WithBot ℤ) := by
  dsimp only
  induction v with
  | zero => simpa using h
  | succ v ih =>
    let m := n+3^a*v
    have hi : IsLeast (degSet (3*(3*m)+1)) (↑(9*(m:ℤ)+1-3*g) : WithBot ℤ) := by
      rw [show 3*(3*m) = 9*m by ring]; exact ih
    have hx := hs a (3*m) (9*(m:ℤ)+1-3*g) hi (by push_cast; linarith)
    rw [show n+3^a*(v+1) = m+3^a by dsimp [m]; ring]
    rw [show 9*(m+3^a)+1 = 3*(3*m)+1+9*3^a by ring,
        show 9*((m+3^a:ℕ):ℤ)+1-3*g = (9*(m:ℤ)+1-3*g)+9*((3^a:ℕ):ℤ) by push_cast; ring]
    exact hx

private theorem seeds_extend (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (l : List ℕ) (r u : ℕ) (hl : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) := by
  let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
  have hp : 1 ≤ (9:ℤ)^l.length := by
    have : 0 < (9:ℤ)^l.length := by positivity
    omega
  have aux (b t v : ℕ) (ht : t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 7)
      (hu : 9*u+r = t+3^b*v)
      (he : (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) = (if t=6 then (10:ℤ) else if t=4 ∨ t=7 then 7 else 4))
      (hg : 6*g+3 ≤ 9*((9:ℤ)^l.length * 3^b)) :
      let n := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
      IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) := by
    have hx : 6*g+3 ≤ 9*(3:ℤ)^(2*l.length+b) := by
      rw [pow_add, pow_mul, show (3:ℤ)^2=9 by norm_num]; exact hg
    have hupp := h l t hl ht
    have hlow := hh l t hl ht
    rw [← he] at hupp hlow
    obtain ⟨e, he', hle⟩ := hupp
    have ht' : IsLeast (degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) t l)+1))
        (↑(9*((List.foldr (fun (s x : ℕ) => 9*x+s) t l : ℕ):ℤ)+1-3*g) : WithBot ℤ) :=
      ⟨(le_antisymm hle (hlow e he')) ▸ he', hlow⟩
    have hy := translate_many hs (List.foldr (fun (s x : ℕ) => 9*x+s) t l) (2*l.length+b) g hx ht' v
    rw [hu, append_high, ← mul_assoc]
    rw [pow_add, pow_mul, show (3:ℕ)^2=9 by norm_num] at hy
    exact hy
  have hb : 8*g+1 ≤ (8*(if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4)+1)*9^l.length := gap_bound l _
  by_cases he : r = 5 ∨ r = 8
  · have hrb : (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) = 4 := by rcases he with e | e <;> simp [e]
    rw [hrb] at hb
    apply aux 1 2 (3*u+r/3) (by simp) (by norm_num; omega) (by simpa using hrb)
    norm_num
    linarith
  · apply aux 2 r u (by omega) (by norm_num; omega) rfl
    split at hb
    · linarith
    · split at hb <;> linarith

-- Every compressed row 3*y+2 has an owner with a regular digit.
private theorem owners (y : ℕ) :
    ∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧
      3*((List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l : ℕ):ℤ) - (List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l) = 3*(y:ℤ)+2 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases ht : y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8
    · obtain ⟨l, r, u, hl, hr, hp⟩ := ih (y/9) (by omega)
      have aux (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 3)
          (he : 3*(y:ℤ)+2 = 9*(3*((y/9:ℕ):ℤ)+2)+3*(s:ℤ)-(if s=1 then -2 else 1)) :
          ∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧
            3*((List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l : ℕ):ℤ) - (List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l) = 3*(y:ℤ)+2 := by
        refine ⟨s::l, r, u, by simpa using And.intro hs hl, hr, ?_⟩
        simp only [List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [he, ← hp]
        ring
      rcases ht with h5 | h7 | h8
      · exact aux 0 (by simp) (by norm_num; omega)
      · exact aux 1 (by simp) (by norm_num; omega)
      · exact aux 3 (by simp) (by norm_num; omega)
    · have hc : y%9=0 ∨ y%9=1 ∨ y%9=2 ∨ y%9=3 ∨ y%9=4 ∨ y%9=6 := by omega
      rcases hc with h0 | h1 | h2 | h3 | h4 | h6
      · exact ⟨[], 2, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 4, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 6, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 5, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 7, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 8, y/9, by simp, by simp, by norm_num; omega⟩

private theorem disjoint_digits (l v : List ℕ) (r u : ℕ)
    (hl : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) (hv : ∀ s ∈ v, s=0 ∨ s=1 ∨ s=3) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    List.foldr (fun (s x : ℕ) => 9*x+s) 0 v ≠ List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => simp only [List.foldr_nil]; omega
    | cons a v =>
      have ha := hv a (by simp)
      simp only [List.foldr_nil, List.foldr_cons]
      omega
  | cons b l ih =>
    have hb := hl b (by simp)
    have hl' : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3 := fun x hx => hl x (by simp [hx])
    cases v with
    | nil =>
      have hh := ih [] hl' (by simp)
      simp only [List.foldr_nil, List.foldr_cons] at hh ⊢
      omega
    | cons a v =>
      have ha := hv a (by simp)
      have hh := ih v hl' (fun x hx => hv x (by simp [hx]))
      simp only [List.foldr_cons]
      omega

-- If the exceptional input produced any finite minimum it would
-- duplicate an occupied row, impossible by leading coefficient cancellation.
private theorem exceptional (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (hc : ∀ n : ℕ, ⊥ ∈ degSet (9*n+1) ∨
       ∃ j : ℕ, IsLeast (degSet (9*n+1)) (↑(3*(j:ℤ)+1) : WithBot ℤ))
    (hinj : ∀ {k l : ℕ} {e : ℤ}, IsLeast (degSet k) (↑e : WithBot ℤ) →
      IsLeast (degSet l) (↑e : WithBot ℤ) → k=l)
    (ho : ∀ j : ℕ, j%3 ≠ 2 →
      IsLeast (degSet (3*(j+1)+1)) (↑(3*(j:ℤ)+1):WithBot ℤ))
    (v : List ℕ) (hv : ∀ s ∈ v, s = 0 ∨ s = 1 ∨ s = 3) :
    ⊥ ∈ degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) 0 v)+1) := by
  let n := List.foldr (fun (s x : ℕ) => 9*x+s) 0 v
  rcases hc n with hzero | ⟨j, hj⟩
  · exact hzero
  exfalso
  by_cases he : j % 3 = 2
  · obtain ⟨l,r,u,hl,hr,hp⟩ := owners (j/3)
    have hz := seeds_extend hs h hh l r u hl hr
    let m := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    change IsLeast (degSet (9*m+1)) (↑(9*(m:ℤ)+1-3*g):WithBot ℤ) at hz
    change 3*(m:ℤ)-g = 3*((j/3:ℕ):ℤ)+2 at hp
    rw [show 9*(m:ℤ)+1-3*g=3*(j:ℤ)+1 by omega] at hz
    have hd : n ≠ m := disjoint_digits l v r u hl hv hr
    have := hinj hj hz
    omega
  · have := hinj hj (ho j he)
    omega

private theorem assemble (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (hker : ∀ l : List ℕ, (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → ⊥ ∈ degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) 0 l)+1)) :
    type_of% @OMA.S_mo_317288.main := by
  intro n d hd
  have hx (s : ℕ) (hsp : s = 0 ∨ s = 1 ∨ s = 3) :
      IsLeast (degSet (9*(9*n+s)+1))
        (d.map fun x => 9*x + 9*(s:ℤ)-8-3*(if s=1 then -2 else 1)) := by
    rcases cases_digits n with ⟨l, hl, hn⟩ | ⟨l, r, u, hl, hr, hn⟩
    · have he : d = ⊥ := le_bot_iff.mp (hd.2 (hn.symm ▸ hker l hl))
      rw [he, WithBot.map_bot]
      refine ⟨?_, fun _ _ => bot_le⟩
      rw [hn]
      exact hker (s::l) (by simpa using And.intro hsp hl)
    · have lo := seeds_extend hs h hh l r u hl hr
      have hi := seeds_extend hs h hh (s::l) r u (by simpa using And.intro hsp hl) hr
      simp only [List.foldr_cons, ← hn] at lo hi
      rw [hd.unique lo, WithBot.map_coe]
      convert hi using 2; push_cast; ring
  have h0 := hx 0 (by simp)
  have h1 := hx 1 (by simp)
  have h3 := hx 3 (by simp)
  norm_num at h0 h1 h3
  ring_nf at h0 h1 h3 ⊢
  exact ⟨h0,h1,h3⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_317288.main := by
  intro h hh
  have hs := MonskyTranslationTel.one_step_with MonskyPeriod.a_add MonskyPeriod.a_lt
    MonskyPeriod.a_tel MonskySplit.split_shift MonskySplit.shift_inDomain
  exact assemble hs h hh (exceptional hs h hh MonskyDomain.column_cases
    (@MonskyUnique.least_inj) MonskyOrdinary.ordinary)

end OMA.R_mo_317288_R1_rootcopy
end

-- MonskyDual
section
namespace MonskyDual

open Polynomial OMA.S_mo_317288 OMA.R_mo_317288_R1_rootcopy

def recurrenceCoeff : ℕ → ℕ → ZMod 3
  | 0, _ => 0
  | 1, i => if i = 1 then 1 else 0
  | 2, i => if i = 4 then 1 else 0
  | j + 3, i =>
    2 * (if 9 ≤ i then recurrenceCoeff j (i - 9) else 0) +
      (if 3 ≤ i then recurrenceCoeff (j + 1) (i - 3) else 0)

theorem coeff_eq_recurrence : ∀ j i, (Abasis j).coeff i = recurrenceCoeff j i
  | 0, i => by simp [Abasis, recurrenceCoeff]
  | 1, i => by simp [Abasis, recurrenceCoeff, coeff_X, eq_comm]
  | 2, i => by simp [Abasis, recurrenceCoeff, coeff_X_pow]
  | j + 3, i => by
    have h₂ : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) :=
      (map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 2).symm
    rw [Abasis, recurrenceCoeff, coeff_add, h₂, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_eq_recurrence j, coeff_eq_recurrence (j + 1)]

end MonskyDual
end

-- CloseSeeds
section
namespace MonskyCloseSeeds

open Polynomial OMA.S_mo_317288 OMA.R_mo_317288_R1_rootcopy

/-- The actual compressed matrix entry, with no new recurrence. -/
noncomputable def entry (i j : ℕ) : ZMod 3 := (Abasis j).coeff (3 * i + 1)

/-- A normalized exact-degree input column combination realizing the row. -/
def Primal (i j : ℕ) : Prop :=
  ∃ c : ℕ → ZMod 3, c j = 1 ∧
    (∑ k ∈ Finset.range (j + 1), c k * entry i k) ≠ 0 ∧
    ∀ r > i, (∑ k ∈ Finset.range (j + 1), c k * entry r k) = 0

private theorem recurrence_zero : ∀ j i, i % 3 ≠ 1 → MonskyDual.recurrenceCoeff j i = 0
  | 0, _, _ => rfl
  | 1, i, hi => by
    simp [MonskyDual.recurrenceCoeff, show i ≠ 1 by omega]
  | 2, i, hi => by
    simp [MonskyDual.recurrenceCoeff, show i ≠ 4 by omega]
  | j + 3, i, hi => by
    have h9 : (if 9 ≤ i then MonskyDual.recurrenceCoeff j (i - 9) else 0) = 0 := by
      split
      · exact recurrence_zero j _ (by omega)
      · rfl
    have h3 : (if 3 ≤ i then MonskyDual.recurrenceCoeff (j + 1) (i - 3) else 0) = 0 := by
      split
      · exact recurrence_zero (j + 1) _ (by omega)
      · rfl
    rw [MonskyDual.recurrenceCoeff, h9, h3]
    simp

/-- Convert a realization in compressed coefficient coordinates to an
    actual domain polynomial and its finite output degree. -/
theorem primal_mem {i j : ℕ} (h : Primal i j) :
    (↑((3 * i + 1 : ℕ) : ℤ) : WithBot ℤ) ∈ degSet (3 * j + 1) := by
  classical
  obtain ⟨c, hc, htop, hhigh⟩ := h
  let f : (ZMod 3)[X] :=
    ∑ k ∈ Finset.range (j + 1), monomial (3 * k + 1) (c k)
  have hf : InDomain f := by
    intro d hd
    by_contra hn
    apply (mem_support_iff.mp hd)
    dsimp [f]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_monomial, if_neg (by omega)]
  have hfcoeff : f.coeff (3 * j + 1) = 1 := by
    dsimp [f]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp [hc]
    · intro k _ hne
      rw [coeff_monomial, if_neg (by omega)]
  have hfdeg : f.degree = (↑(3 * j + 1 : ℕ) : WithBot ℕ) := by
    apply le_antisymm
    · apply (degree_le_iff_coeff_zero _ _).2
      intro d hd
      have hd' : 3 * j + 1 < d := WithBot.coe_lt_coe.mp hd
      dsimp [f]
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      have hkle := Finset.mem_range.mp hk
      rw [coeff_monomial, if_neg (by omega)]
    · exact le_degree_of_ne_zero (by rw [hfcoeff]; exact one_ne_zero)
  have hAf : A f = ∑ k ∈ Finset.range (j + 1), c k • Abasis k := by
    dsimp [f]
    rw [MonskyPeriod.a_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [MonskyPeriod.a_monomial, show (3 * k + 1) / 3 = k by omega]
  have hcoeff (d : ℕ) : (A f).coeff d =
      ∑ k ∈ Finset.range (j + 1), c k * (Abasis k).coeff d := by
    rw [hAf, finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  have hAdeg : (A f).degree = (↑(3 * i + 1 : ℕ) : WithBot ℕ) := by
    apply le_antisymm
    · apply (degree_le_iff_coeff_zero _ _).2
      intro d hd
      have hd' : 3 * i + 1 < d := WithBot.coe_lt_coe.mp hd
      rw [hcoeff]
      by_cases hmod : d % 3 = 1
      · have heq : d = 3 * (d / 3) + 1 := by omega
        rw [heq]
        exact hhigh (d / 3) (by omega)
      · apply Finset.sum_eq_zero
        intro k _
        rw [MonskyDual.coeff_eq_recurrence, recurrence_zero _ _ hmod, mul_zero]
    · exact le_degree_of_ne_zero (by rw [hcoeff]; exact htop)
  exact ⟨f, hf, hfdeg, (congrArg (WithBot.map (fun n : ℕ => (n : ℤ))) hAdeg).symm⟩

/-- Test the lower bound on every normalized compressed input.  This form
    accepts a direct unavoidable-output argument, without an explicit dual. -/
def Unavoidable (i j : ℕ) : Prop :=
  ∀ c : ℕ → ZMod 3, c j = 1 →
    ∃ r, i ≤ r ∧ (∑ k ∈ Finset.range (j + 1), c k * entry r k) ≠ 0

private theorem eval_actual_coeff (j r : ℕ) (f : (ZMod 3)[X])
    (hf : InDomain f) (hd : f.degree = (↑(3 * j + 1 : ℕ) : WithBot ℕ)) :
    (A f).coeff (3 * r + 1) =
      ∑ k ∈ Finset.range (j + 1), f.coeff (3 * k + 1) * entry r k := by
  classical
  have hdecomp : f = ∑ k ∈ Finset.range (j + 1), monomial (3 * k + 1) (f.coeff (3 * k + 1)) := by
    ext d
    rw [finsetSum_coeff]
    by_cases hm : d % 3 = 1
    · let k := d / 3
      have heq : d = 3 * k + 1 := by dsimp [k]; omega
      by_cases hk : k ≤ j
      · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
        · rw [heq, coeff_monomial_same]
        · intro a _ hne
          rw [coeff_monomial, if_neg (by omega)]
      · have hgt : f.degree < (d : WithBot ℕ) := by
          rw [hd]
          have hnat : 3 * j + 1 < d := by omega
          exact WithBot.coe_lt_coe.mpr hnat
        rw [coeff_eq_zero_of_degree_lt hgt]
        symm
        apply Finset.sum_eq_zero
        intro a ha
        have hmem := Finset.mem_range.mp ha
        rw [coeff_monomial, if_neg (by omega)]
    · have hz : f.coeff d = 0 := by
        by_contra hne
        exact hm (hf d (mem_support_iff.mpr hne))
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [coeff_monomial, if_neg (by omega)]
  conv_lhs => rw [hdecomp]
  rw [MonskyPeriod.a_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [MonskyPeriod.a_monomial, show (3 * k + 1) / 3 = k by omega,
    coeff_smul, smul_eq_mul, entry]

/-- Transport a normalized compressed noncancellation argument to any actual
    input of the exact degree, by scaling its nonzero leading coefficient. -/
theorem unavoidable_lower {i j : ℕ} (h : Unavoidable i j) :
    ∀ e ∈ degSet (3 * j + 1), (↑((3 * i + 1 : ℕ) : ℤ) : WithBot ℤ) ≤ e := by
  intro e he
  obtain ⟨f, hf, hd, hout⟩ := he
  have hfne : f ≠ 0 := by
    intro hz
    rw [hz, degree_zero] at hd
    exact WithBot.bot_ne_coe hd
  let a := f.coeff (3 * j + 1)
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [← natDegree_eq_of_degree_eq_some hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hfne
  let c := fun k : ℕ => a⁻¹ * f.coeff (3 * k + 1)
  have hc : c j = 1 := inv_mul_cancel₀ ha
  obtain ⟨r, hr, hrow⟩ := h c hc
  have hcoeff : (A f).coeff (3 * r + 1) ≠ 0 := by
    have hsum : (∑ k ∈ Finset.range (j + 1), c k * entry r k) =
        a⁻¹ * (A f).coeff (3 * r + 1) := by
      rw [eval_actual_coeff j r f hf hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [c, mul_assoc]
    intro hz
    apply hrow
    rw [hsum, hz, mul_zero]
  rw [hout]
  have hmono : Monotone (WithBot.map (fun n : ℕ => (n : ℤ))) :=
    (show StrictMono (fun n : ℕ => (n : ℤ)) from fun _ _ hlt =>
      Int.ofNat_lt.mpr hlt).withBot_map.monotone
  have hnat : (3 * i + 1 : ℕ) ≤ 3 * r + 1 := by omega
  have hrle : (↑(3 * i + 1 : ℕ) : WithBot ℕ) ≤ (↑(3 * r + 1 : ℕ) : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr hnat
  exact hmono (hrle.trans (le_degree_of_ne_zero hcoeff))

def Valid (w : List ℕ) : Prop := ∀ s ∈ w, s = 0 ∨ s = 1 ∨ s = 3
def Terminal (r : ℕ) : Prop := r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 7

def value (w : List ℕ) : ℕ := w.foldr (fun s n => 9 * n + s) 0
def digitBar (s : ℕ) : ℕ := if s = 0 then 3 else if s = 3 then 0 else 1
def bar (w : List ℕ) : List ℕ := w.map digitBar
def scale (w : List ℕ) : ℕ := 9 ^ w.length
def digitI (s : ℕ) : ℤ := if s = 0 then -1 else if s = 1 then 5 else 8
def psi (w : List ℕ) : ℤ := w.foldr (fun s n => 9 * n + digitI s) 0
def gapBase (r : ℕ) : ℕ := if r = 6 then 10 else if r = 4 ∨ r = 7 then 7 else 4

def seedI (w : List ℕ) (r : ℕ) : ℕ :=
  (3 * r - gapBase r + 1) * scale w - 1 - 3 * value (bar w)

def seedJ (w : List ℕ) (r : ℕ) : ℕ := 3 * r * scale w + 3 * value w

private theorem bar_valid (w : List ℕ) (_ : Valid w) : Valid (bar w) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  unfold digitBar
  split <;> try omega
  split <;> omega

private theorem value_lt_scale (w : List ℕ) (hw : Valid w) : value w < scale w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have hv := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    simp only [value, List.foldr_cons, scale, List.length_cons, pow_succ] at *
    omega

private theorem digitI_reflection (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 3) :
    digitI s = 8 - 3 * (digitBar s : ℤ) := by
  rcases hs with rfl | rfl | rfl <;> decide

theorem psi_reflection (w : List ℕ) (hw : Valid w) :
    psi w = (scale w : ℤ) - 1 - 3 * (value (bar w) : ℤ) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have hi := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    simp only [psi, List.foldr_cons, scale, List.length_cons, pow_succ,
      bar, List.map_cons, value, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hi ⊢
    rw [digitI_reflection a ha, hi]
    ring

private theorem input_fold (w : List ℕ) (r : ℕ) :
    w.foldr (fun s n => 9 * n + s) r = r * scale w + value w := by
  induction w with
  | nil => simp [scale, value]
  | cons a w ih =>
    simp only [List.foldr_cons, value, scale, List.length_cons, pow_succ] at ih ⊢
    rw [ih]
    ring

private theorem terminal_bound (r : ℕ) (hr : Terminal r) : gapBase r + 2 ≤ 3 * r := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem seedI_with_psi (w : List ℕ) (r : ℕ) (hw : Valid w) (hr : Terminal r) :
    (seedI w r : ℤ) = (3 * (r : ℤ) - (gapBase r : ℤ)) * (scale w : ℤ) + psi w := by
  have hv := value_lt_scale (bar w) (bar_valid w hw)
  rw [show scale (bar w) = scale w by simp [scale, bar]] at hv
  have hb := terminal_bound r hr
  have hle : 3 * scale w ≤ (3 * r - gapBase r + 1) * scale w :=
    Nat.mul_le_mul_right _ (by omega)
  have h₁ : 1 ≤ (3 * r - gapBase r + 1) * scale w := by omega
  have h₂ : 3 * value (bar w) ≤ (3 * r - gapBase r + 1) * scale w - 1 := by omega
  have hrg : gapBase r ≤ 3 * r := by omega
  unfold seedI
  rw [Nat.cast_sub h₂, Nat.cast_sub h₁, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hrg]
  push_cast
  rw [psi_reflection w hw]
  ring

private theorem input_gap_fold (w : List ℕ) (r : ℕ) (g : ℤ) (hw : Valid w) :
    3 * ((w.foldr (fun (s n : ℕ) => 9 * n + s) r : ℕ) : ℤ) -
      w.foldr (fun (s : ℕ) (e : ℤ) => 9 * e + (if s = 1 then -2 else 1)) g =
    (3 * (r : ℤ) - g) * (scale w : ℤ) + psi w := by
  induction w with
  | nil => simp [scale, psi]
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have he := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    simp only [List.foldr_cons, psi, scale, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ] at he ⊢
    have hd : 3 * (a : ℤ) - (if a = 1 then -2 else 1) = digitI a := by
      rcases ha with rfl | rfl | rfl <;> decide
    rw [← hd]
    push_cast at he ⊢
    linear_combination 9 * he

private theorem gapBase_cast (r : ℕ) (hr : Terminal r) :
    (gapBase r : ℤ) = if r = 6 then 10 else if r = 4 ∨ r = 7 then 7 else 4 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Index conversion preserves both the leading input degree and the exact finite row. -/
theorem seed_degrees (w : List ℕ) (r : ℕ) (hw : Valid w) (hr : Terminal r) :
    let n := w.foldr (fun (s x : ℕ) => 9 * x + s) r
    let g := w.foldr (fun (s : ℕ) (x : ℤ) => 9 * x + (if s = 1 then -2 else 1))
      (if r = 6 then (10 : ℤ) else if r = 4 ∨ r = 7 then 7 else 4)
    3 * seedJ w r + 1 = 9 * n + 1 ∧
    ((3 * seedI w r + 1 : ℕ) : ℤ) = 9 * (n : ℤ) + 1 - 3 * g := by
  dsimp only
  constructor
  · rw [input_fold, seedJ]
    ring
  · push_cast
    rw [seedI_with_psi w r hw hr, ← input_gap_fold w r _ hw, gapBase_cast r hr]
    ring

theorem h1_of_primal
    (h : ∀ w r, Valid w → Terminal r → Primal (seedI w r) (seedJ w r)) : H1 := by
  intro w r hw hr
  have hd := seed_degrees w r hw hr
  have hh := primal_mem (h w r hw hr)
  dsimp only at hd ⊢
  rw [hd.1, hd.2] at hh
  exact ⟨_, hh, le_rfl⟩

theorem h2_of_unavoidable
    (h : ∀ w r, Valid w → Terminal r → Unavoidable (seedI w r) (seedJ w r)) : H2 := by
  intro w r hw hr
  have hd := seed_degrees w r hw hr
  have hh := unavoidable_lower (h w r hw hr)
  dsimp only at hd ⊢
  rw [hd.1, hd.2] at hh
  exact hh

end MonskyCloseSeeds
end

-- NineBlocks
section
namespace Monsky.Ternary

abbrev K := ZMod 3

/-- A zero-extended shift of the row index. -/
def prev (S : ℕ → ℕ → K) (r c n : ℕ) : K :=
  if n ≤ r then S (r-n) c else 0

/-- Rows of each of the nine columns in the next two levels of the recurrence. -/
def table (b u d w e : K) (r c : ℕ) : K :=
  ([[b], [u,d], [0,b+w,e], [0,u,d,-b], [0,0,b+w,e-u,-d],
      [0,0,u,d,b-w,-e], [0,0,0,b+w,e+u,d,b],
      [0,0,0,u,d,w,e+u,d], [0,0,0,0,b+w,e,0,w,e]].getD c []).getD r 0

private theorem table_step (b u d w e : K) (r c : ℕ) (hr : r < 9) (hc : c < 6) :
    table b u d w e r (c+3) =
      prev (table b u d w e) r (c+1) 1 - prev (table b u d w e) r c 3 := by
  have doubleNeg (x : K) : -(x*2) = x := by
    calc
      -(x*2) = x*(-2) := by ring
      _ = x := by rw [show (-2 : K) = 1 by decide, mul_one]
  interval_cases c <;> interval_cases r <;>
    simp [table, prev]
  all_goals try ring_nf
  all_goals simp only [sub_eq_add_neg, doubleNeg]

/-- The ternary recurrence determines all nine block columns from the three
initial block columns. The same table supports both the next-scale decomposition
and the two-shift invariant at the next scale. -/
theorem nine_by_recurrence (S : ℕ → ℕ → K) (b u d w e : K)
    (hrec : ∀ r c, S r (c+3) = prev S r (c+1) 1 - prev S r c 3)
    (hbase : ∀ r < 9, ∀ c < 3, S r c = table b u d w e r c)
    (r c : ℕ) (hr : r < 9) (hc : c < 9) :
    S r c = table b u d w e r c := by
  induction c using Nat.strong_induction_on generalizing r with
  | h c ih =>
    by_cases h : c < 3
    · exact hbase r hr c h
    obtain ⟨j, rfl⟩ : ∃ j, c = j+3 := ⟨c-3, by omega⟩
    rw [hrec, table_step b u d w e r j hr (by omega)]
    unfold prev
    split
    · rw [ih (j+1) (by omega) (r-1) (by omega) (by omega)]
      split
      · rw [ih j (by omega) (r-3) (by omega) (by omega)]
      · rfl
    · split
      · rw [ih j (by omega) (r-3) (by omega) (by omega)]
      · rfl

/-- A matrix with compressed coefficients in increasing row and column order. -/
def blocked (F : ℕ → ℕ → K) (p i j r c : ℕ) : K :=
  F (r*p+i) (c*p+j)

/-- The all-row recurrence at a ternary scale before dividing the indices into blocks. -/
def recurrenceAt (F : ℕ → ℕ → K) (p : ℕ) : Prop :=
  ∀ i j, F i (j+3*p) =
    (if p ≤ i then F (i-p) (j+p) else 0) -
    (if 3*p ≤ i then F (i-3*p) j else 0)

theorem blocked_recurrence (F : ℕ → ℕ → K) (p i j : ℕ) (hp : 0 < p) (hi : i < p)
    (h : recurrenceAt F p) (r c : ℕ) :
    blocked F p i j r (c+3) =
      prev (blocked F p i j) r (c+1) 1 - prev (blocked F p i j) r c 3 := by
  have carry (n : ℕ) : n*p ≤ r*p+i ↔ n ≤ r := by
    constructor
    · intro hn
      by_contra hnr
      have hmul := Nat.mul_le_mul_right p (show r+1 ≤ n by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · intro hn
      have hmul := Nat.mul_le_mul_right p hn
      omega
  have hrow (n : ℕ) (hn : n ≤ r) : r*p+i-n*p = (r-n)*p+i := by
    rw [Nat.sub_mul]
    have hmul := Nat.mul_le_mul_right p hn
    omega
  have carry1 : p ≤ r*p+i ↔ 1 ≤ r := by simpa only [one_mul] using carry 1
  simp only [blocked, prev]
  rw [Nat.add_mul, add_right_comm (c*p) (3*p), h]
  simp only [carry1, carry 3, Nat.add_mul, one_mul, add_right_comm (c*p) p]
  split
  · rename_i h1
    have hr1 : r*p+i-p = (r-1)*p+i := by simpa only [one_mul] using hrow 1 h1
    rw [hr1]
    split
    · rename_i h3
      rw [hrow 3 h3]
    · rfl
  · split
    · rename_i h3
      rw [hrow 3 h3]
    · rfl


end Monsky.Ternary
end

-- NineBlocksInduction
section
namespace Monsky.Ternary

def reverseIndex (p i : ℕ) : ℕ := p-1-i

def B (F : ℕ → ℕ → K) (_p i j : ℕ) : K := F i j
def U (F : ℕ → ℕ → K) (p i j : ℕ) : K := F i (p+j)
def D (F : ℕ → ℕ → K) (p i j : ℕ) : K := F (p+i) (p+j)
def E (F : ℕ → ℕ → K) (p i j : ℕ) : K := B F p (reverseIndex p j) (reverseIndex p i)
def W (F : ℕ → ℕ → K) (p i j : ℕ) : K := U F p (reverseIndex p j) (reverseIndex p i)

variable (F : ℕ → ℕ → K)

/-- The terminal two-shift column and the self-adjointness of the middle block. -/
structure Phase (p : ℕ) : Prop where
  bottom : ∀ i j, i < p → j < p → F i (2*p+j) = 0
  middle : ∀ i j, i < p → j < p → F (p+i) (2*p+j) = B F p i j + W F p i j
  top : ∀ i j, i < p → j < p → F (2*p+i) (2*p+j) = E F p i j
  symmD : ∀ i j, i < p → j < p → D F p i j = D F p (reverseIndex p j) (reverseIndex p i)

theorem phase_table (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p)
    {i j : ℕ} (hi : i < p) (hj : j < p) {r c : ℕ} (hr : r < 9) (hc : c < 9) :
    blocked F p i j r c = table (B F p i j) (U F p i j) (D F p i j)
      (W F p i j) (E F p i j) r c := by
  apply nine_by_recurrence _ _ _ _ _ _ (blocked_recurrence F p i j hp hi rec) ?_ _ _ hr hc
  intro r hr c hc
  have above (h : c < r) : blocked F p i j r c = 0 := by
    apply triangular
    have hm := Nat.mul_le_mul_right p (show c+1 ≤ r by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  interval_cases c <;> interval_cases r <;>
    first | exact above (by decide) |
      simp [table, blocked, B, U, D, phase.bottom i j hi hj,
        phase.middle i j hi hj, phase.top i j hi hj]

private theorem splitIndex {p i : ℕ} (hi : i < 3*p) :
    ∃ a < 3, ∃ r < p, i = a*p+r := by
  have hp : 0 < p := by omega
  by_cases h₀ : i < p
  · exact ⟨0, by decide, i, h₀, by simp⟩
  by_cases h₁ : i < 2*p
  · exact ⟨1, by decide, i-p, by omega, by omega⟩
  exact ⟨2, by decide, i-2*p, by omega, by omega⟩

private theorem reverseBlock {p i a : ℕ} (hi : i < p) (ha : a < 3) :
    reverseIndex (3*p) (a*p+i) = (2-a)*p + reverseIndex p i := by
  interval_cases a <;> simp [reverseIndex] <;> omega

private theorem reverse_lt {p i : ℕ} (hi : i < p) : reverseIndex p i < p := by
  unfold reverseIndex
  omega

private theorem reverse_reverse {p i : ℕ} (hi : i < p) :
    reverseIndex p (reverseIndex p i) = i := by
  unfold reverseIndex
  omega

private theorem coordinate (a r p i : ℕ) :
    r*(3*p)+(a*p+i) = (3*r+a)*p+i := by ring

theorem phase_succ (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p) :
    Phase F (3*p) := by
  have step (i j) (hi : i < 3*p) (hj : j < 3*p) :
      F i (2*(3*p)+j)=0 ∧
      F (3*p+i) (2*(3*p)+j)=B F (3*p) i j+W F (3*p) i j ∧
      F (2*(3*p)+i) (2*(3*p)+j)=E F (3*p) i j ∧
      D F (3*p) i j=D F (3*p) (reverseIndex (3*p) j) (reverseIndex (3*p) i) := by
    obtain ⟨u, hu, i0, hi0, rfl⟩ := splitIndex hi
    obtain ⟨v, hv, j0, hj0, rfl⟩ := splitIndex hj
    have line (r c : ℕ) (hr : r < 9) (hc : c < 9) :
        F (r*p+i0) (c*p+j0) =
          table (B F p i0 j0) (U F p i0 j0) (D F p i0 j0) (W F p i0 j0) (E F p i0 j0) r c :=
      phase_table F triangular hp rec phase hi0 hj0 hr hc
    have flipped (r c : ℕ) (hr : r < 9) (hc : c < 9) :
        F (r*p+reverseIndex p j0) (c*p+reverseIndex p i0) =
          table (E F p i0 j0) (W F p i0 j0) (D F p i0 j0) (U F p i0 j0) (B F p i0 j0) r c := by
      have h := phase_table F triangular hp rec phase (reverse_lt hj0) (reverse_lt hi0) hr hc
      have hs := phase.symmD i0 j0 hi0 hj0
      simpa only [blocked, ← hs, E, W, reverse_reverse hi0, reverse_reverse hj0] using h
    have oneIdx (w t : ℕ) : 3*p+(w*p+t) = (3+w)*p+t := by ring
    simp only [B, U, D, E, W, reverseBlock hi0 hu, reverseBlock hj0 hv, coordinate, oneIdx]
    interval_cases u <;> interval_cases v <;>
      simp (disch := decide) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, line, flipped,
        table, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
        B, U, D, E, W, and_true, add_zero, zero_add]
  exact ⟨fun i j hi hj => (step i j hi hj).1,
    fun i j hi hj => (step i j hi hj).2.1, fun i j hi hj => (step i j hi hj).2.2.1,
    fun i j hi hj => (step i j hi hj).2.2.2⟩

theorem phase_pow (triangular : ∀ i j, j ≤ i → F i j = 0)
    (rec : ∀ a, recurrenceAt F (3^a)) (base : Phase F 1) (a : ℕ) : Phase F (3^a) := by
  induction a with
  | zero => exact base
  | succ a ih =>
    rw [pow_succ']
    exact phase_succ F triangular (Nat.pow_pos (by decide)) (rec a) ih


end Monsky.Ternary
end

-- TernaryBlockForms
section
namespace Monsky.Ternary

def blockEntry (rows : List (List K)) (r c : ℕ) : K :=
  (rows.getD r []).getD c 0

/-- The three matrices used in Schur induction, with rows in increasing
output-degree order and columns in increasing input-degree order. -/
theorem next_block_forms (b u d w e : K) (r c : ℕ) (hr : r < 3) (hc : c < 3) :
    table b u d w e r c =
      blockEntry [[b,u,0], [0,d,b+w], [0,0,e]] r c ∧
    table b u d w e (3+r) (3+c) =
      blockEntry [[-b,e-u,d], [0,-d,b-w], [0,0,-e]] r c ∧
    table b u d w e r (3+c) =
      blockEntry [[0,0,0], [u,0,0], [d,b+w,u]] r c := by
  interval_cases r <;> interval_cases c <;> simp [table, blockEntry]

theorem coefficient_block_forms (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p i j r c : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p)
    (hi : i < p) (hj : j < p) (hr : r < 3) (hc : c < 3) :
    let b := B F p i j
    let u := U F p i j
    let d := D F p i j
    let w := W F p i j
    let e := E F p i j
    blocked F p i j r c =
      blockEntry [[b,u,0], [0,d,b+w], [0,0,e]] r c ∧
    blocked F p i j (3+r) (3+c) =
      blockEntry [[-b,e-u,d], [0,-d,b-w], [0,0,-e]] r c ∧
    blocked F p i j r (3+c) =
      blockEntry [[0,0,0], [u,0,0], [d,b+w,u]] r c := by
  dsimp only
  have row (x y : ℕ) (hx : x < 9) (hy : y < 9) :=
    phase_table F triangular hp rec phase hi hj hx hy
  rw [row r c (by omega) (by omega), row (3+r) (3+c) (by omega) (by omega),
    row r (3+c) (by omega) (by omega)]
  exact next_block_forms _ _ _ _ _ r c hr hc


end Monsky.Ternary
end

-- BlockAction
section
namespace Monsky.Ternary

open Matrix
open scoped BigOperators

/-- Index the degree-ordered coordinates by the block, then the position in it. -/
def blockIndex {p : ℕ} (r : Fin 3) (i : Fin p) : Fin (3*p) :=
  finProdFinEquiv (r, i)

theorem blockIndex_val {p : ℕ} (r : Fin 3) (i : Fin p) :
    (blockIndex r i).val = r.val*p+i.val := by
  change i.val + p * r.val = _
  rw [Nat.mul_comm p, Nat.add_comm]

theorem blockIndex_rev {p : ℕ} (r : Fin 3) (i : Fin p) :
    (blockIndex r i).rev = blockIndex r.rev i.rev := by
  apply Fin.ext
  rw [Fin.val_rev, blockIndex_val, blockIndex_val, Fin.val_rev, Fin.val_rev]
  have hr := r.isLt
  have hi := i.isLt
  interval_cases r.val <;> omega

/-- Extract a block of a vector. -/
def vectorBlock {p : ℕ} (x : Fin (3*p) → K) (r : Fin 3) : Fin p → K :=
  fun i => x (blockIndex r i)

theorem vectorBlock_injective {p : ℕ} :
    Function.Injective (vectorBlock : (Fin (3*p) → K) → Fin 3 → Fin p → K) := by
  intro x y h
  funext i
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact congrFun (congrFun h r) j

theorem vectorBlock_eq_zero_iff {p : ℕ} (x : Fin (3*p) → K) :
    x = 0 ↔ vectorBlock x 0 = 0 ∧ vectorBlock x 1 = 0 ∧ vectorBlock x 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    apply vectorBlock_injective
    funext r
    exact Fin.cases h.1 (Fin.cases h.2.1 (Fin.cases h.2.2 (fun i => nomatch i))) r

/-- Restrict an infinite coefficient matrix to the indicated dimensions. -/
abbrev coefficientMatrix (F : ℕ → ℕ → K) (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  Matrix.of fun i j => F i.val j.val

theorem block_mulVec {p : ℕ} (M : Matrix (Fin (3*p)) (Fin (3*p)) K)
    (x : Fin (3*p) → K) (r : Fin 3) (i : Fin p) :
    vectorBlock (M *ᵥ x) r i =
      ∑ c : Fin 3, ∑ j : Fin p, M (blockIndex r i) (blockIndex c j) * vectorBlock x c j := by
  change (∑ j, M (blockIndex r i) j * x j) = _
  rw [← finProdFinEquiv.sum_comp (fun j => M (blockIndex r i) j * x j),
    Fintype.sum_prod_type]
  rfl

/-- The block vector action of the three matrices in the ternary induction. -/
theorem coefficient_block_action (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p)
    (x : Fin (3*p) → K) :
    let a := vectorBlock x 0
    let b := vectorBlock x 1
    let c := vectorBlock x 2
    let Bl := (coefficientMatrix (B F p) p).mulVecLin
    let Dl := (coefficientMatrix (D F p) p).mulVecLin
    let Ul := (coefficientMatrix (U F p) p).mulVecLin
    let Wl := (coefficientMatrix (W F p) p).mulVecLin
    let El := (coefficientMatrix (E F p) p).mulVecLin
    let Bx := (coefficientMatrix (B F (3*p)) (3*p)).mulVecLin x
    let Dx := (coefficientMatrix (D F (3*p)) (3*p)).mulVecLin x
    let Ux := (coefficientMatrix (U F (3*p)) (3*p)).mulVecLin x
    (vectorBlock Bx 0 = Bl a + Ul b ∧
      vectorBlock Bx 1 = Dl b + (Bl + Wl) c ∧
      vectorBlock Bx 2 = El c) ∧
    (vectorBlock Dx 0 = -Bl a + (El - Ul) b + Dl c ∧
      vectorBlock Dx 1 = -Dl b + (Bl - Wl) c ∧
      vectorBlock Dx 2 = -El c) ∧
    (vectorBlock Ux 0 = 0 ∧
      vectorBlock Ux 1 = Ul a ∧
      vectorBlock Ux 2 = Dl a + (Bl + Wl) b + Ul c) := by
  dsimp only
  have data (r s : Fin 3) (i j : Fin p) :
    let b := B F p i j
    let u := U F p i j
    let d := D F p i j
    let w := W F p i j
    let e := E F p i j
    coefficientMatrix (B F (3*p)) (3*p) (blockIndex r i) (blockIndex s j) =
      blockEntry [[b,u,0], [0,d,b+w], [0,0,e]] r s ∧
    coefficientMatrix (D F (3*p)) (3*p) (blockIndex r i) (blockIndex s j) =
      blockEntry [[-b,e-u,d], [0,-d,b-w], [0,0,-e]] r s ∧
    coefficientMatrix (U F (3*p)) (3*p) (blockIndex r i) (blockIndex s j) =
      blockEntry [[0,0,0], [u,0,0], [d,b+w,u]] r s := by
    simpa only [blocked, blockIndex_val, Matrix.of_apply, B, D, U, Nat.add_mul, Nat.add_assoc]
      using coefficient_block_forms F triangular hp rec phase i.isLt j.isLt r.isLt s.isLt
  have hB (r s : Fin 3) (i j : Fin p) := (data r s i j).1
  have hD (r s : Fin 3) (i j : Fin p) := (data r s i j).2.1
  have hU (r s : Fin 3) (i j : Fin p) := (data r s i j).2.2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    funext i <;>
    simp [block_mulVec, Fin.sum_univ_three, hB, hD, hU,
      blockEntry, Matrix.mulVec_apply, dotProduct, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- Pair polynomials by extracting the coefficient at degree `p-1`. -/
def reversePair {p : ℕ} (x y : Fin p → K) : K :=
  ∑ i, x i * y i.rev

theorem reversePair_blocks {p : ℕ} (x y : Fin (3*p) → K) :
    reversePair x y =
      reversePair (vectorBlock x 0) (vectorBlock y 2) +
      reversePair (vectorBlock x 1) (vectorBlock y 1) +
      reversePair (vectorBlock x 2) (vectorBlock y 0) := by
  unfold reversePair
  rw [← finProdFinEquiv.sum_comp (fun i => x i * y i.rev),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  change
    (∑ i : Fin p, x (blockIndex 0 i) * y (blockIndex 0 i).rev) +
    (∑ i : Fin p, x (blockIndex 1 i) * y (blockIndex 1 i).rev) +
    (∑ i : Fin p, x (blockIndex 2 i) * y (blockIndex 2 i).rev) = _
  simp only [blockIndex_rev, vectorBlock]
  rfl

/-- The coefficient pairing as the bilinear map used by the Schur step. -/
def reversePairing (p : ℕ) : (Fin p → K) →ₗ[K] (Fin p → K) →ₗ[K] K :=
  LinearMap.mk₂ K reversePair
    (fun x y z => by simp [reversePair, add_mul, Finset.sum_add_distrib])
    (fun a x y => by simp [reversePair, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y z => by simp [reversePair, mul_add, Finset.sum_add_distrib])
    (fun a x y => by simp [reversePair, smul_eq_mul, mul_left_comm, Finset.mul_sum])

@[simp] theorem reversePairing_apply {p : ℕ} (x y : Fin p → K) :
    reversePairing p x y = reversePair x y := rfl

theorem reversePair_symm {p : ℕ} (x y : Fin p → K) :
    reversePair x y = reversePair y x := by
  unfold reversePair
  rw [← Equiv.sum_comp (Fin.revPerm : Fin p ≃ Fin p) (fun i => y i * x i.rev)]
  apply Finset.sum_congr rfl
  intro i _
  change x i * y i.rev = y i.rev * x i.rev.rev
  rw [Fin.rev_rev, mul_comm]

theorem reversePair_nondegenerate {p : ℕ} {x : Fin p → K}
    (hx : ∀ y, reversePair x y = 0) : x = 0 := by
  funext i
  specialize hx (fun j => if j = i.rev then 1 else 0)
  unfold reversePair at hx
  rw [Finset.sum_eq_single i] at hx
  · simpa using hx
  · intro j _ hji
    have hjir : j.rev ≠ i.rev := fun h => hji (Fin.revPerm.injective h)
    simp [hjir]
  · simp

/-- Reversing both axes and transposing is adjoint for the coefficient pairing. -/
theorem reversePair_adjoint {p : ℕ} (M : Matrix (Fin p) (Fin p) K) (x y : Fin p → K) :
    reversePair (M.mulVecLin x) y =
      reversePair x ((Matrix.of fun i j : Fin p => M j.rev i.rev).mulVecLin y) := by
  simp only [reversePair, Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Fin.rev_rev]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (Fin.revPerm : Fin p ≃ Fin p) (fun i => x j * (M i.rev j * y i))]
  apply Finset.sum_congr rfl
  intro i _
  change M i j * x j * y i.rev = x j * (M i.rev.rev j * y i.rev)
  rw [Fin.rev_rev, mul_comm (M i j), mul_assoc]

theorem reverseIndex_fin {p : ℕ} (i : Fin p) : reverseIndex p i = i.rev.val := by
  rw [Fin.val_rev, reverseIndex]
  omega

theorem coefficient_adjoint (F : ℕ → ℕ → K) (p : ℕ) (x y : Fin p → K) :
    reversePairing p ((coefficientMatrix (B F p) p).mulVecLin x) y =
      reversePairing p x ((coefficientMatrix (E F p) p).mulVecLin y) ∧
    reversePairing p ((coefficientMatrix (U F p) p).mulVecLin x) y =
      reversePairing p x ((coefficientMatrix (W F p) p).mulVecLin y) := by
  simp only [reversePairing_apply]
  constructor
  · have h : (Matrix.of fun i j : Fin p => coefficientMatrix (B F p) p j.rev i.rev) =
        coefficientMatrix (E F p) p := by
      ext i j
      simp only [Matrix.of_apply, E, reverseIndex_fin]
    rw [reversePair_adjoint, h]
  · have h : (Matrix.of fun i j : Fin p => coefficientMatrix (U F p) p j.rev i.rev) =
        coefficientMatrix (W F p) p := by
      ext i j
      simp only [Matrix.of_apply, W, reverseIndex_fin]
    rw [reversePair_adjoint, h]

theorem coefficient_E_block_action (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p)
    (x : Fin (3*p) → K) :
    let a := vectorBlock x 0
    let b := vectorBlock x 1
    let c := vectorBlock x 2
    let Bl := (coefficientMatrix (B F p) p).mulVecLin
    let Dl := (coefficientMatrix (D F p) p).mulVecLin
    let Ul := (coefficientMatrix (U F p) p).mulVecLin
    let Wl := (coefficientMatrix (W F p) p).mulVecLin
    let El := (coefficientMatrix (E F p) p).mulVecLin
    let Ex := (coefficientMatrix (E F (3*p)) (3*p)).mulVecLin x
    vectorBlock Ex 0 = Bl a + (El + Ul) b ∧
    vectorBlock Ex 1 = Dl b + Wl c ∧
    vectorBlock Ex 2 = El c := by
  dsimp only
  have data (r s : Fin 3) (i j : Fin p) :
      coefficientMatrix (E F (3*p)) (3*p) (blockIndex r i) (blockIndex s j) =
        blockEntry [[B F p i j, E F p i j + U F p i j, 0],
          [0, D F p i j, W F p i j], [0, 0, E F p i j]] r s := by
    change E F (3*p) (blockIndex r i).val (blockIndex s j).val = _
    unfold E at ⊢
    rw [reverseIndex_fin (blockIndex s j), reverseIndex_fin (blockIndex r i),
      blockIndex_rev, blockIndex_rev, blockIndex_val, blockIndex_val]
    have h := (coefficient_block_forms F triangular hp rec phase
      j.rev.isLt i.rev.isLt s.rev.isLt r.rev.isLt).1
    change B F (3*p) (s.rev.val*p+j.rev.val) (r.rev.val*p+i.rev.val) = _ at h
    rw [h]
    have d : D F p j.rev i.rev = D F p i j := by
      simpa only [reverseIndex_fin] using (phase.symmD i j i.isLt j.isLt).symm
    have hr := r.isLt
    have hs := s.isLt
    have revrev (l : Fin p) : reverseIndex p (p - (l.val + 1)) = l.val := by
      have hl := l.isLt
      unfold reverseIndex
      omega
    have dsym : D F p (p - (j.val + 1)) (p - (i.val + 1)) = D F p i j := by
      simpa only [Fin.val_rev] using d
    simp only [Fin.val_rev]
    interval_cases r.val <;> interval_cases s.val <;>
      simp [blockEntry, E, W, reverseIndex_fin, Fin.val_rev, revrev, dsym, add_comm]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;>
    simp [block_mulVec, Fin.sum_univ_three, data, blockEntry, Matrix.mulVec_apply,
      dotProduct, add_mul, Finset.sum_add_distrib]

end Monsky.Ternary
end

-- SchurLift
section
namespace Monsky.Schur

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The radical of the restricted pairing `(k,l) ↦ P (U k) l` on the common kernel. -/
def rad (K : Submodule F V) (P : V →ₗ[F] V →ₗ[F] F) (U : V →ₗ[F] V) : Set V :=
  {k | k ∈ K ∧ ∀ l ∈ K, P (U k) l = 0}

/-- A vector in the lifted kernel is uniquely of the form
`(a₀ - X b, b, 0)` once a preimage choice `X` is fixed. -/
def isLift (K : Submodule F V) (P : V →ₗ[F] V →ₗ[F] F) (U : V →ₗ[F] V)
    (X : V → V) (a b c : V) : Prop :=
  c = 0 ∧ b ∈ rad K P U ∧ a + X b ∈ K

section

variable (K : Submodule F V) (P : V →ₗ[F] V →ₗ[F] F)
variable (B D E U W : V →ₗ[F] V) (X Y : V → V)
variable (symm : ∀ x y, P x y = P y x)
variable (adj : ∀ x y, P (U x) y = P x (W y))
variable (symmK : ∀ x ∈ K, ∀ y ∈ K, P (U x) y = P (U y) x)
variable (kerB : ∀ x, B x = 0 ↔ x ∈ K)
variable (kerD : ∀ x, D x = 0 ↔ x ∈ K)
variable (kerE : ∀ x, E x = 0 ↔ x ∈ K)
variable (orthB : ∀ x y, y ∈ K → P (B x) y = 0)
variable (orthD : ∀ x y, y ∈ K → P (D x) y = 0)
variable (preX : ∀ x ∈ rad K P U, B (X x) = U x)
variable (preY : ∀ x ∈ rad K P U, D (Y x) = W x)
variable (beta : ∀ x ∈ rad K P U, (∀ y ∈ rad K P U, P (Y x) (W y) = 0) → x = 0)

include symm adj symmK kerB kerD kerE orthB orthD preX preY beta

/-- The nuisance blocks disappear on the common kernel. The second row first puts
`c` in the radical and gives the preimage `-Y c` modulo the kernel. Testing
the first row against the radical then eliminates `c` by nonsingularity of β. -/
theorem kernel_lift
    (L M N : V →ₗ[F] V)
    (orthL : ∀ x y, y ∈ K → P (L x) y = 0)
    (killL : ∀ x ∈ K, L x = 0)
    (killM : ∀ x ∈ K, M x = 0)
    (killN : ∀ x ∈ K, N x = 0)
    (a b c : V) :
    ((B a + U b + L b + M c = 0) ∧ (D b + W c + N c = 0) ∧ E c = 0) ↔
      isLift K P U X a b c := by
  constructor
  · rintro ⟨hfirst, hmid, htop⟩
    have cK := (kerE c).mp htop
    have hmid' : D b + W c = 0 := by simpa only [killN c cK, add_zero] using hmid
    have cA : c ∈ rad K P U := ⟨cK, fun k hk => by
      calc
        P (U c) k = P (U k) c := symmK c cK k hk
        _ = P k (W c) := adj k c
        _ = P (W c) k := symm k (W c)
        _ = P (D b + W c) k := by
          simp [orthD b k hk]
        _ = 0 := by rw [hmid']; simp⟩
    have pairUb (k : V) (hk : k ∈ K) : P (U b) k = 0 := by
      have hp := congrArg (fun t => P t k) hfirst
      simpa [orthB a k hk, orthL b k hk, killM c cK] using hp
    have bY : b + Y c ∈ K := (kerD _).mp (by rwa [map_add, preY c cA])
    have c0 : c = 0 := beta c cA (fun k hk => by
      have pairSum : P (b + Y c) (W k) = 0 :=
        (adj _ _).symm.trans ((symmK _ bY k hk.1).trans (hk.2 _ bY))
      have pairB : P b (W k) = 0 := (adj _ _).symm.trans (pairUb k hk.1)
      simpa only [map_add, LinearMap.add_apply, pairB, zero_add] using pairSum)
    have bK : b ∈ K := (kerD b).mp (by simpa [c0] using hmid')
    have bA : b ∈ rad K P U := ⟨bK, pairUb⟩
    refine ⟨c0, bA, (kerB _).mp ?_⟩
    rw [map_add, preX b bA]
    simpa [c0, killL b bK] using hfirst
  · rintro ⟨rfl, bA, ha⟩
    have ha' := (kerB _).mpr ha
    rw [map_add, preX b bA] at ha'
    exact ⟨by simpa [killL b bA.1] using ha', by simp [(kerD b).mpr bA.1], map_zero E⟩

/-- The three actual block matrices at the next ternary scale have the same
kernel. The third is the block-reversed adjoint, written in coordinates. -/
theorem common_kernel_lift
    (orthE : ∀ x y, y ∈ K → P (E x) y = 0)
    (a b c : V) :
    (((B a + U b = 0) ∧ (D b + (B + W) c = 0) ∧ E c = 0) ↔ isLift K P U X a b c) ∧
    (((-B a + (E - U) b + D c = 0) ∧ (-D b + (B - W) c = 0) ∧ -E c = 0) ↔
      isLift K P U X a b c) ∧
    (((B a + (E + U) b = 0) ∧ (D b + W c = 0) ∧ E c = 0) ↔ isLift K P U X a b c) := by
  have hB : ∀ x ∈ K, B x = 0 := fun _ hx => (kerB _).mpr hx
  have hD : ∀ x ∈ K, D x = 0 := fun _ hx => (kerD _).mpr hx
  have hE : ∀ x ∈ K, E x = 0 := fun _ hx => (kerE _).mpr hx
  have lift := kernel_lift K P B D E U W X Y symm adj symmK kerB kerD kerE orthB orthD preX preY beta
  refine ⟨?_, ?_, ?_⟩
  · simpa [add_comm (B c) (W c), add_assoc] using
      lift 0 0 B (by simp) (by simp) (by simp) hB a b c
  · have bottom : -B a + (E - U) b + D c = -(B a + U b + (-E) b + (-D) c) := by
      simp only [LinearMap.sub_apply, LinearMap.neg_apply]
      abel
    have middle : -D b + (B - W) c = -(D b + W c + (-B) c) := by
      simp only [LinearMap.sub_apply, LinearMap.neg_apply]
      abel
    simpa only [bottom, middle, neg_eq_zero] using
      lift (-E) (-D) (-B) (by simpa [orthE])
        (by simpa using hE) (by simpa using hD) (by simpa using hB) a b c
  · simpa [add_comm (E b) (U b), add_assoc] using
      lift E 0 0 orthE hE (by simp) (by simp) a b c

end


end Monsky.Schur
end

-- KernelStep
section
namespace Monsky.Ternary

/-- The linear operator on a truncated coefficient vector. -/
abbrev coefficientOperator (F : ℕ → ℕ → K) (p : ℕ) :
    (Fin p → K) →ₗ[K] Fin p → K :=
  (coefficientMatrix F p).mulVecLin

abbrev coefficientKernel (F : ℕ → ℕ → K) (p : ℕ) : Submodule K (Fin p → K) :=
  LinearMap.ker (coefficientOperator (B F p) p)

abbrev coefficientRadical (F : ℕ → ℕ → K) (p : ℕ) : Set (Fin p → K) :=
  Monsky.Schur.rad (coefficientKernel F p) (reversePairing p)
    (coefficientOperator (U F p) p)

theorem coefficient_D_selfAdjoint (F : ℕ → ℕ → K) {p : ℕ} (phase : Phase F p)
    (x y : Fin p → K) :
    reversePairing p (coefficientOperator (D F p) p x) y =
      reversePairing p x (coefficientOperator (D F p) p y) := by
  have reflected : (Matrix.of fun i j : Fin p => coefficientMatrix (D F p) p j.rev i.rev) =
      coefficientMatrix (D F p) p := by
    ext i j
    change D F p j.rev i.rev = D F p i j
    simpa only [reverseIndex_fin] using (phase.symmD i j i.isLt j.isLt).symm
  rw [reversePairing_apply, reversePairing_apply, reversePair_adjoint, reflected]

/-- Identify all three next-scale kernels from the old kernel and its radical.
The old preimage choices are needed only on the radical. -/
theorem coefficient_kernel_step (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    {p : ℕ} (hp : 0 < p) (rec : recurrenceAt F p) (phase : Phase F p)
    (kerD : LinearMap.ker (coefficientOperator (D F p) p) = coefficientKernel F p)
    (kerE : LinearMap.ker (coefficientOperator (E F p) p) = coefficientKernel F p)
    (symmK : ∀ x ∈ coefficientKernel F p, ∀ y ∈ coefficientKernel F p,
      reversePairing p (coefficientOperator (U F p) p x) y =
        reversePairing p (coefficientOperator (U F p) p y) x)
    (X Y : (Fin p → K) → (Fin p → K))
    (preX : ∀ x ∈ coefficientRadical F p,
      coefficientOperator (B F p) p (X x) = coefficientOperator (U F p) p x)
    (preY : ∀ x ∈ coefficientRadical F p,
      coefficientOperator (D F p) p (Y x) = coefficientOperator (W F p) p x)
    (beta : ∀ x ∈ coefficientRadical F p,
      (∀ y ∈ coefficientRadical F p,
        reversePairing p (Y x) (coefficientOperator (W F p) p y) = 0) → x = 0)
    (x : Fin (3*p) → K) :
    let L := Monsky.Schur.isLift (coefficientKernel F p) (reversePairing p)
      (coefficientOperator (U F p) p) X (vectorBlock x 0) (vectorBlock x 1) (vectorBlock x 2)
    (x ∈ coefficientKernel F (3*p) ↔ L) ∧
    (x ∈ LinearMap.ker (coefficientOperator (D F (3*p)) (3*p)) ↔ L) ∧
    (x ∈ LinearMap.ker (coefficientOperator (E F (3*p)) (3*p)) ↔ L) := by
  dsimp only
  have symm (s t : Fin p → K) : reversePairing p s t = reversePairing p t s :=
    reversePair_symm s t
  have orthB (s t : Fin p → K) (ht : t ∈ coefficientKernel F p) :
      reversePairing p (coefficientOperator (B F p) p s) t = 0 := by
    have ht' : coefficientOperator (E F p) p t = 0 :=
      LinearMap.mem_ker.mp (by rwa [kerE])
    rw [(coefficient_adjoint F p s t).1, ht', map_zero]
  have orthD (s t : Fin p → K) (ht : t ∈ coefficientKernel F p) :
      reversePairing p (coefficientOperator (D F p) p s) t = 0 := by
    have ht' : coefficientOperator (D F p) p t = 0 :=
      LinearMap.mem_ker.mp (by rwa [kerD])
    rw [coefficient_D_selfAdjoint F phase, ht', map_zero]
  have orthE (s t : Fin p → K) (ht : t ∈ coefficientKernel F p) :
      reversePairing p (coefficientOperator (E F p) p s) t = 0 := by
    have ht' := LinearMap.mem_ker.mp ht
    rw [symm, ← (coefficient_adjoint F p t s).1, ht', map_zero, LinearMap.zero_apply]
  have hSchur := Monsky.Schur.common_kernel_lift
    (coefficientKernel F p) (reversePairing p)
    (coefficientOperator (B F p) p) (coefficientOperator (D F p) p)
    (coefficientOperator (E F p) p) (coefficientOperator (U F p) p)
    (coefficientOperator (W F p) p) X Y symm
    (fun s t => (coefficient_adjoint F p s t).2) symmK
    (fun _ => LinearMap.mem_ker.symm)
    (fun _ => by rw [← LinearMap.mem_ker, kerD])
    (fun _ => by rw [← LinearMap.mem_ker, kerE])
    orthB orthD preX preY beta orthE (vectorBlock x 0) (vectorBlock x 1) (vectorBlock x 2)
  obtain ⟨⟨hB₀, hB₁, hB₂⟩, ⟨hD₀, hD₁, hD₂⟩, _⟩ :=
    coefficient_block_action F triangular hp rec phase x
  obtain ⟨hE₀, hE₁, hE₂⟩ := coefficient_E_block_action F triangular hp rec phase x
  refine ⟨?_, ?_, ?_⟩
  · rw [coefficientKernel, LinearMap.mem_ker, vectorBlock_eq_zero_iff, hB₀, hB₁, hB₂]
    exact hSchur.1
  · rw [LinearMap.mem_ker, vectorBlock_eq_zero_iff, hD₀, hD₁, hD₂]
    exact hSchur.2.1
  · rw [LinearMap.mem_ker, vectorBlock_eq_zero_iff, hE₀, hE₁, hE₂]
    exact hSchur.2.2

end Monsky.Ternary
end

-- KernelImages
section
namespace Monsky.Ternary

open LinearMap

private theorem range_eq_orthogonal {p : ℕ}
    (f : (Fin p → K) →ₗ[K] Fin p → K) (S : Submodule K (Fin p → K))
    (hker : f.ker = S)
    (horth : ∀ x y, x ∈ S → reversePairing p x (f y) = 0) :
    f.range = LinearMap.BilinForm.orthogonal (reversePairing p) S := by
  have hnondeg : (reversePairing p).Nondegenerate := by
    refine ⟨fun x h => reversePair_nondegenerate h, fun x h => ?_⟩
    exact reversePair_nondegenerate (fun y => (reversePair_symm x y).trans (h y))
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y, rfl⟩ x hx
    exact horth x y hx
  · rw [LinearMap.BilinForm.finrank_orthogonal hnondeg]
    have hr := f.finrank_range_add_finrank_ker
    rw [hker] at hr
    omega

/-- All three coefficient maps have the same image, the orthogonal complement
of their common kernel. -/
theorem coefficient_range_common (F : ℕ → ℕ → K) {p : ℕ} (phase : Phase F p)
    (kerD : (coefficientOperator (D F p) p).ker = coefficientKernel F p)
    (kerE : (coefficientOperator (E F p) p).ker = coefficientKernel F p) :
    let S := LinearMap.BilinForm.orthogonal (reversePairing p) (coefficientKernel F p)
    (coefficientOperator (B F p) p).range = S ∧
    (coefficientOperator (D F p) p).range = S ∧
    (coefficientOperator (E F p) p).range = S := by
  dsimp only
  refine ⟨range_eq_orthogonal _ _ rfl ?_, range_eq_orthogonal _ _ kerD ?_,
    range_eq_orthogonal _ _ kerE ?_⟩
  · intro x y hx
    have hz : coefficientOperator (E F p) p x = 0 :=
      mem_ker.mp (by rwa [kerE])
    rw [show reversePairing p x (coefficientOperator (B F p) p y) =
      reversePairing p (coefficientOperator (B F p) p y) x from reversePair_symm _ _,
      (coefficient_adjoint F p y x).1, hz, map_zero]
  · intro x y hx
    have hz : coefficientOperator (D F p) p x = 0 :=
      mem_ker.mp (by rwa [kerD])
    rw [← coefficient_D_selfAdjoint F phase, hz, map_zero, LinearMap.zero_apply]
  · intro x y hx
    rw [← (coefficient_adjoint F p x y).1, mem_ker.mp hx, map_zero, LinearMap.zero_apply]

/-- The radical as a submodule, with the inherited coefficient-vector operations. -/
def coefficientRadicalSubmodule (F : ℕ → ℕ → K) (p : ℕ) : Submodule K (Fin p → K) :=
  coefficientKernel F p ⊓
    (LinearMap.BilinForm.orthogonal (reversePairing p) (coefficientKernel F p)).comap (coefficientOperator (U F p) p)

theorem mem_coefficientRadicalSubmodule {F : ℕ → ℕ → K} {p : ℕ} {x : Fin p → K} :
    x ∈ coefficientRadicalSubmodule F p ↔ x ∈ coefficientRadical F p := by
  change (x ∈ coefficientKernel F p ∧
    ∀ y ∈ coefficientKernel F p, reversePairing p y (coefficientOperator (U F p) p x) = 0) ↔
    (x ∈ coefficientKernel F p ∧
    ∀ y ∈ coefficientKernel F p, reversePairing p (coefficientOperator (U F p) p x) y = 0)
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun y hy => ?_⟩
  · exact (reversePair_symm _ _).trans (h y hy)
  · exact (reversePair_symm _ _).trans (h y hy)

private theorem exists_lift {p : ℕ} (S : Submodule K (Fin p → K))
    (f g : (Fin p → K) →ₗ[K] Fin p → K) (hg : ∀ x : S, g x.1 ∈ f.range) :
    ∃ l : S →ₗ[K] Fin p → K, ∀ x : S, f (l x) = g x.1 := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let g' := (g.domRestrict S).codRestrict f.range hg
  refine ⟨s.comp g', fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g' x))

/-- Choose the four linear preimage families on the radical, together with a
linear preimage for the source difference on the whole kernel. -/
theorem coefficient_preimages (F : ℕ → ℕ → K) {p : ℕ} (phase : Phase F p)
    (kerD : (coefficientOperator (D F p) p).ker = coefficientKernel F p)
    (kerE : (coefficientOperator (E F p) p).ker = coefficientKernel F p)
    (symmK : ∀ x ∈ coefficientKernel F p, ∀ y ∈ coefficientKernel F p,
      reversePairing p (coefficientOperator (U F p) p x) y =
        reversePairing p (coefficientOperator (U F p) p y) x) :
    let A := coefficientRadicalSubmodule F p
    let Bl := coefficientOperator (B F p) p
    let Dl := coefficientOperator (D F p) p
    let Ul := coefficientOperator (U F p) p
    let Wl := coefficientOperator (W F p) p
    ∃ X Z T Y : A →ₗ[K] Fin p → K,
      ∃ L : coefficientKernel F p →ₗ[K] Fin p → K,
        (∀ x : A, Bl (X x) = Ul x.1) ∧ (∀ x : A, Bl (Z x) = Wl x.1) ∧
        (∀ x : A, Dl (T x) = Ul x.1) ∧ (∀ x : A, Dl (Y x) = Wl x.1) ∧
        (∀ x : coefficientKernel F p, Dl (L x) = (Wl - Ul) x.1) := by
  dsimp only
  obtain ⟨hB, hD, _⟩ := coefficient_range_common F phase kerD kerE
  have hU (x : coefficientRadicalSubmodule F p) :
      coefficientOperator (U F p) p x.1 ∈ LinearMap.BilinForm.orthogonal (reversePairing p) (coefficientKernel F p)  := x.2.2
  have hW (x : coefficientRadicalSubmodule F p) :
      coefficientOperator (W F p) p x.1 ∈ LinearMap.BilinForm.orthogonal (reversePairing p) (coefficientKernel F p) := by
    intro y hy
    rw [← (coefficient_adjoint F p y x.1).2, symmK y hy x.1 x.2.1]
    exact (mem_coefficientRadicalSubmodule.mp x.2).2 y hy
  have hΔ (x : coefficientKernel F p) :
      (coefficientOperator (W F p) p - coefficientOperator (U F p) p) x.1 ∈
        LinearMap.BilinForm.orthogonal (reversePairing p) (coefficientKernel F p) := by
    intro y hy
    rw [LinearMap.sub_apply, map_sub, ← (coefficient_adjoint F p y x.1).2,
      symmK y hy x.1 x.2, show reversePairing p y (coefficientOperator (U F p) p x.1) =
        reversePairing p (coefficientOperator (U F p) p x.1) y from reversePair_symm _ _, sub_self]
  obtain ⟨X, hX⟩ := exists_lift _ _ _ (fun x => hB.symm ▸ hU x)
  obtain ⟨Z, hZ⟩ := exists_lift _ _ _ (fun x => hB.symm ▸ hW x)
  obtain ⟨T, hT⟩ := exists_lift _ _ _ (fun x => hD.symm ▸ hU x)
  obtain ⟨Y, hY⟩ := exists_lift _ _ _ (fun x => hD.symm ▸ hW x)
  obtain ⟨L, hL⟩ := exists_lift _ _ _ (fun x => hD.symm ▸ hΔ x)
  exact ⟨X, Z, T, Y, L, hX, hZ, hT, hY, hL⟩

end Monsky.Ternary
end

-- DigitOrder
section
namespace Monsky.DigitOrder

private theorem place_pos (l : ℕ) : 0 < (3 : ℕ) ^ l := Nat.pow_pos (by decide)

/-- The last l indices, omitting the most significant ternary digit. -/
def low (l : ℕ) (i : Fin (3 ^ (l + 1))) : Fin (3 ^ l) :=
  ⟨i.val % 3 ^ l, Nat.mod_lt _ (place_pos l)⟩

/-- The most significant ternary digit. -/
def top (l : ℕ) (i : Fin (3 ^ (l + 1))) : Fin 3 :=
  ⟨i.val / 3 ^ l, (Nat.div_lt_iff_lt_mul (place_pos l)).mpr (by
    calc
      i.val < 3 ^ (l + 1) := i.isLt
      _ = 3 * 3 ^ l := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ l) 3])⟩

/-- Adjoin a most significant ternary digit to a shorter word. -/
def append (l : ℕ) (t : Fin 3) (i : Fin (3 ^ l)) : Fin (3 ^ (l + 1)) :=
  ⟨3 ^ l * t.val + i.val, by
    have ht := Nat.mul_le_mul_left (3 ^ l) (show t.val ≤ 2 by have := t.isLt; omega)
    have hi := i.isLt
    rw [Nat.pow_succ]
    omega⟩

@[simp] theorem low_append (l : ℕ) (t : Fin 3) (i : Fin (3 ^ l)) :
    low l (append l t i) = i := by
  apply Fin.ext
  change (3 ^ l * t.val + i.val) % 3 ^ l = i.val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem top_append (l : ℕ) (t : Fin 3) (i : Fin (3 ^ l)) :
    top l (append l t i) = t := by
  apply Fin.ext
  change (3 ^ l * t.val + i.val) / 3 ^ l = t.val
  rw [Nat.mul_add_div (place_pos l), Nat.div_eq_of_lt i.isLt, Nat.add_zero]

@[simp] theorem append_top_low (l : ℕ) (i : Fin (3 ^ (l + 1))) :
    append l (top l i) (low l i) = i := by
  apply Fin.ext
  exact Nat.div_add_mod _ _

/-- The three allowed shifts in the kernel degree set. -/
def offset (t : Fin 3) : ℕ :=
  if t.val = 0 then 0 else if t.val = 1 then 3 else 9

private theorem offset_le : ∀ t : Fin 3, offset t ≤ 9 := by decide
private theorem offset_gap : ∀ t s : Fin 3, t < s → offset t + 3 ≤ offset s := by decide

/-- Increasing index for the sparse kernel degrees. The ternary digits
0, 1, 2 contribute the base-nine shifts 0, 3, 9 in their respective positions. -/
def degree : (l : ℕ) → Fin (3 ^ l) → ℕ
  | 0, _ => 0
  | l + 1, i => offset (top l i) * 9 ^ l + degree l (low l i)

@[simp] theorem degree_append (l : ℕ) (t : Fin 3) (i : Fin (3 ^ l)) :
    degree (l + 1) (append l t i) = offset t * 9 ^ l + degree l i := by
  simp [degree]

theorem degree_bound (l : ℕ) (i : Fin (3 ^ l)) : degree l i < 3 * 9 ^ l := by
  induction l with
  | zero => exact Nat.zero_lt_succ 2
  | succ l ih =>
    rw [degree, Nat.pow_succ]
    have hlo := ih (low l i)
    have htop := Nat.mul_le_mul_right (9 ^ l) (offset_le (top l i))
    omega

/-- The basis degrees have the same strict order as the word indices. -/
theorem degree_strictMono (l : ℕ) : StrictMono (degree l) := by
  induction l with
  | zero =>
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    simp only [Nat.pow_zero] at hi hj
    omega
  | succ l ih =>
    intro i j hij
    have hv : i.val < j.val := hij
    have ht : top l i ≤ top l j := Nat.div_le_div_right hv.le
    rw [degree, degree]
    rcases lt_or_eq_of_le ht with hlt | heq
    · have hg := Nat.mul_le_mul_right (9 ^ l) (offset_gap _ _ hlt)
      rw [Nat.add_mul] at hg
      have hb := degree_bound l (low l i)
      omega
    · have hi : 3 ^ l * (top l i).val + (low l i).val = i.val := Nat.div_add_mod _ _
      have hj : 3 ^ l * (top l j).val + (low l j).val = j.val := Nat.div_add_mod _ _
      rw [heq] at hi
      have hl : low l i < low l j := by
        change (low l i).val < (low l j).val
        omega
      rw [heq]
      exact Nat.add_lt_add_left (ih hl) _

/-- Reversing the global degree order complements every ternary digit.
This is the recursion step, with t.rev exchanging 0 and 2 and fixing 1. -/
theorem rev_append (l : ℕ) (t : Fin 3) (i : Fin (3 ^ l)) :
    (append l t i).rev = append l t.rev i.rev := by
  have htv : t.val + t.rev.val = 2 := by
    have ht := t.isLt
    simp only [Fin.val_rev]
    omega
  have hmul := congrArg (fun v : ℕ => 3 ^ l * v) htv
  rw [Nat.mul_add] at hmul
  have hi := i.isLt
  apply Fin.ext
  change 3 ^ (l + 1) - (3 ^ l * t.val + i.val + 1) = 3 ^ l * t.rev.val + i.rev.val
  have hir : i.rev.val = 3 ^ l - (i.val + 1) := Fin.val_rev i
  rw [Nat.pow_succ]
  omega

@[simp] theorem top_rev (l : ℕ) (i : Fin (3 ^ (l + 1))) :
    top l i.rev = (top l i).rev := by
  rw [← append_top_low l i, rev_append]
  simp

@[simp] theorem low_rev (l : ℕ) (i : Fin (3 ^ (l + 1))) :
    low l i.rev = (low l i).rev := by
  rw [← append_top_low l i, rev_append]
  simp

/-- Appending a digit gives the exact three-block recurrence for the degree set. -/
theorem degree_succ_iff (l n : ℕ) :
    (∃ i, degree (l + 1) i = n) ↔
      ∃ i, n = degree l i ∨ n = 3 * 9 ^ l + degree l i ∨ n = 9 * 9 ^ l + degree l i := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨low l i, ?_⟩
    rw [degree]
    have ht := (top l i).isLt
    by_cases h0 : (top l i).val = 0
    · simp [offset, h0]
    · by_cases h1 : (top l i).val = 1
      · simp [offset, h1]
      · simp [offset, h0, h1]
  · rintro ⟨i, hi | hi | hi⟩
    · exact ⟨append l 0 i, by simpa [offset] using hi.symm⟩
    · exact ⟨append l 1 i, by simpa [offset] using hi.symm⟩
    · exact ⟨append l 2 i, by simpa [offset] using hi.symm⟩

end Monsky.DigitOrder
end

-- State
section
namespace Monsky.Assembly
open Ternary
abbrev Arr := ℕ → ℕ → K
abbrev V (p : ℕ) := Fin p → K
abbrev Endo (p : ℕ) := V p →ₗ[K] V p
abbrev b (F : Arr) (p : ℕ) := coefficientOperator (B F p) p
abbrev d (F : Arr) (p : ℕ) := coefficientOperator (D F p) p
abbrev e (F : Arr) (p : ℕ) := coefficientOperator (E F p) p
abbrev u (F : Arr) (p : ℕ) := coefficientOperator (U F p) p
abbrev w (F : Arr) (p : ℕ) := coefficientOperator (W F p) p
abbrev P := reversePairing
abbrev N := coefficientKernel
abbrev A := coefficientRadical
abbrev Q (F : Arr) (p : ℕ) (x y : V p) := P p (u F p x) y
def diff (F : Arr) (p : ℕ) : Endo p := w F p - u F p
def ell (F : Arr) (p : ℕ) : Endo p := d F p - b F p - e F p
structure Common (F : Arr) (p : ℕ) where
  pos : 0 < p
  tri : ∀ i j, j ≤ i → F i j = 0
  recu : recurrenceAt F p
  phase : Phase F p
  kd : (d F p).ker = N F p
  ke : (e F p).ker = N F p
  sym : ∀ x ∈ N F p, ∀ y ∈ N F p, Q F p x y = Q F p y x
  X : Endo p
  Z : Endo p
  T : Endo p
  Y : Endo p
  J : Endo p
  hx : ∀ x ∈ A F p, b F p (X x) = u F p x
  hz : ∀ x ∈ A F p, b F p (Z x) = w F p x
  ht : ∀ x ∈ A F p, d F p (T x) = u F p x
  hy : ∀ x ∈ A F p, d F p (Y x) = w F p x
  hj : ∀ x ∈ N F p, d F p (J x) = diff F p x
variable {F : Arr} {p : ℕ}
def cut (x : V p) (i : ℕ) := ∀ j : Fin p, i < j.val → x j = 0
def atC (x : V p) (i : ℕ) : K := if h : i < p then x ⟨i,h⟩ else 0
def monic (x : V p) (i : ℕ) := cut x i ∧ atC x i = 1
def Sharp (F : Arr) (q I J : ℕ) :=
  (∀ x : V q, monic x J → ∃ t : Fin q, I ≤ t.val ∧ b F q x t ≠ 0) ∧
  (∃ x : V q, monic x J ∧ cut (b F q x) I ∧ atC (b F q x) I ≠ 0)
def Good (S : Set (V p)) (H : V p → V p → K) (i j : ℕ) :=
  (∃ x ∈ S, monic x i) ∧ (∃ y ∈ S, monic y j) ∧
  ∀ x ∈ S, ∀ y ∈ S, cut x i → cut y j → H x y = atC x i * atC y j

variable (C : Common F p)
def beta (x y : V p) := P p (C.Y x) (w F p y)
def alpha (x y : V p) := P p (C.T x) (w F p y)
def delta (x y : V p) := P p (C.T x) (u F p y)
def gamma (x y : V p) := P p (C.X x) (d F p (C.X y)) -
    P p (C.X x) (w F p y) - P p (w F p x) (C.X y)
def bigG (x y : V p) := P p (C.J x) (w F p y)
def bigH (x y : V p) := P p (C.J x) (diff F p y)
def Pre (F : Arr) (p : ℕ) (x a : V p) :=
   b F p a = u F p x ∨ b F p a = w F p x ∨ d F p a = u F p x ∨ d F p a = w F p x
def Supp (F : Arr) (p : ℕ) (x y : V p) :=
   ∀ a c, Pre F p x a → Pre F p y c →
     P p a (b F p c + d F p c) = 0 ∧ P p a (e F p c + d F p c) = 0
def OddPair (x y : V p) (v : K) :=
   beta C x y = v ∧ alpha C x y = -v ∧ delta C x y = 0 ∧ Supp F p x y ∧
   (ell F p (C.X x) = 0 ∨ ell F p (C.X y) = 0)
def pack (x y z : V p) : V (3*p) := fun j =>
  ![x,y,z] (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
def old (x : V p) := pack x 0 0
def lift (x : V p) := pack (-C.X x) x 0
def ND := ∀ x ∈ A F p, (∀ y ∈ A F p, beta C x y = 0) → x = 0
abbrev Idx (l : ℕ) := Fin (3^l)
abbrev deg := DigitOrder.degree
def Flag (F : Arr) (p l : ℕ) (i : Idx l) (x : V p) := x ∈ N F p ∧ cut x (deg l i)
structure Odd (C : Common F p) (l : ℕ) : Prop where
  size : p = 3*9^l
  rad : ∀ x ∈ N F p, x ∈ A F p
  hit : ∀ i : Idx l, ∃ x ∈ N F p, monic x (deg l i)
  cover : ∀ x ∈ N F p, x ≠ 0 → ∃ i : Idx l, cut x (deg l i) ∧ atC x (deg l i) ≠ 0
  pair : ∀ (i : Idx l) x y, Flag F p l i x → Flag F p l i.rev y →
     OddPair C x y (atC x (deg l i) * atC y (deg l i.rev))
end Monsky.Assembly
end

-- Targets
section
namespace Monsky.Assembly

/-- The two radical pivots followed by the two active pivots. -/
def AllSharp (F : Arr) : Prop :=
  ∀ (l : ℕ) (t : Idx l),
    let p := 3 * 9 ^ l
    let q := 3 * p
    let i := deg l t
    let j := deg l t.rev
    Sharp F (3 * p) (p - 1 - j) (2 * p + i) ∧
    Sharp F (3 * q) (q - 1 - j) (2 * q + i) ∧
    Sharp F (3 * q) (q - 1 - (p + j)) (q + (p + i)) ∧
    Sharp F (3 * q) (2 * q - 1 - (p + j)) (2 * q + (p + i))

end Monsky.Assembly
end

-- NineBlocksConcrete
section
namespace Monsky.Ternary

open Polynomial OMA.S_mo_317288
open OMA.R_mo_317288_R1_rootcopy.MonskyPeriod

/-- The original recurrence on the exponents that lie in the prescribed domain. -/
noncomputable def coeff (i j : ℕ) : K := (Abasis j).coeff (3*i+1)

theorem coeff_recurrenceAt (a : ℕ) : recurrenceAt coeff (3^a) := by
  intro i j
  unfold coeff
  rw [abasis_pow_three a j, neg_mul, coeff_add, coeff_neg,
    coeff_X_pow_mul', coeff_X_pow_mul']
  rw [show 9*3^a = 3*(3*3^a) by ring]
  simp only [show (3 * 3^a ≤ 3*i+1) ↔ 3^a ≤ i by omega,
    show (3*(3*3^a) ≤ 3*i+1) ↔ 3*3^a ≤ i by omega]
  by_cases h₁ : 3^a ≤ i <;> by_cases h₃ : 3*3^a ≤ i <;>
    simp only [h₁, h₃, if_true, if_false, sub_eq_add_neg]
  all_goals
    try rw [show 3*i+1-3*3^a = 3*(i-3^a)+1 by omega]
    try rw [show 3*i+1-3*(3*3^a) = 3*(i-3*3^a)+1 by omega]
  all_goals try abel

theorem coeff_zero_of_le (i j : ℕ) (hj : j ≤ i) : coeff i j = 0 := by
  unfold coeff
  apply coeff_eq_zero_of_natDegree_lt
  have := abasis_bound j
  omega

theorem coeff_phase_base : Phase coeff 1 := by
  constructor <;> intro i j hi hj
  all_goals
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i
    subst j
    simp [B, U, D, E, W, reverseIndex, coeff, Abasis, coeff_X, coeff_X_pow]

theorem coeff_phase (a : ℕ) : Phase coeff (3^a) :=
  phase_pow coeff coeff_zero_of_le coeff_recurrenceAt coeff_phase_base a

end Monsky.Ternary
end

-- Bridge
section
namespace Monsky.Bridge

open MonskyCloseSeeds Monsky.DigitOrder Monsky.Ternary Monsky.Assembly

private theorem value_snoc (w : List ℕ) (s : ℕ) :
    value (w ++ [s]) = s * scale w + value w := by
  induction w with
  | nil => simp [value, scale]
  | cons a w ih =>
    change 9 * value (w ++ [s]) + a = s * 9 ^ (w.length + 1) + (9 * value w + a)
    rw [ih, pow_succ]
    unfold scale
    ring

private theorem digit_offset (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 3) :
    ∃ t : Fin 3, offset t = 3 * s ∧ offset t.rev = 3 * digitBar s := by
  rcases hs with rfl | rfl | rfl
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩

/-- The list stores least significant digits first. Appending at its right
end therefore matches adjoining the most significant ternary digit. -/
theorem word_index (w : List ℕ) (hw : Valid w) :
    ∃ i : Fin (3 ^ w.length), degree w.length i = 3 * value w ∧
      degree w.length i.rev = 3 * value (bar w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, rfl, rfl⟩
  | append_singleton w s ih =>
    obtain ⟨i, hi, hr⟩ := ih (fun a ha => hw a (by simp [ha]))
    obtain ⟨t, ht, ht'⟩ := digit_offset s (hw s (by simp))
    rw [show (w ++ [s]).length = w.length + 1 by simp]
    refine ⟨append w.length t i, ?_, ?_⟩
    · rw [degree_append, ht, hi, value_snoc]
      unfold scale
      ring
    · rw [rev_append, degree_append, ht', hr,
        show bar (w ++ [s]) = bar w ++ [digitBar s] by simp [bar], value_snoc,
        show scale (bar w) = 9 ^ w.length by simp [scale, bar]]
      ring

variable {q I J : ℕ}

/-- Triangularity ensures zero extension agrees with the full coefficient
operator even on rows outside the finite window. -/
private theorem finite_sum (x : V q) (hj : J < q) (hx : cut x J) (r : ℕ) :
    atC (b coeff q x) r =
      ∑ k ∈ Finset.range (J + 1), atC x k * entry r k := by
  by_cases hr : r < q
  · rw [atC, dif_pos hr]
    change (∑ k : Fin q, entry r k.val * x k) = _
    calc
      _ = ∑ k : Fin q, atC x k.val * entry r k.val := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [atC, dif_pos k.isLt, mul_comm]
      _ = ∑ k ∈ Finset.range q, atC x k * entry r k :=
        Fin.sum_univ_eq_sum_range (fun k => atC x k * entry r k) q
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hk'
        simp only [Finset.mem_range] at hk hk'
        rw [atC, dif_pos hk, hx ⟨k,hk⟩ (show J < k by omega), zero_mul]
  · rw [atC, dif_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [show entry r k = 0 from coeff_zero_of_le r k (by omega), mul_zero]

theorem seed_sharp (h : AllSharp coeff) (w : List ℕ) (r : ℕ)
    (hw : Valid w) (hr : Terminal r) :
    ∃ q, Sharp coeff q (seedI w r) (seedJ w r) := by
  obtain ⟨i, hi, hi'⟩ := word_index w hw
  obtain ⟨h₂, h₆, h₄, h₇⟩ := h w.length i
  simp only [deg, hi, hi'] at h₂ h₆ h₄ h₇
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨3 * (3 * 9 ^ w.length), ?_⟩
    convert h₂ using 1 <;> norm_num [seedI, seedJ, scale, gapBase]
    omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₄ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₆ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega
  · refine ⟨3 * (3 * (3 * 9 ^ w.length)), ?_⟩
    convert h₇ using 1 <;> norm_num [seedI, seedJ, scale, gapBase] <;> omega

/-- The upper witness uses zero extension. For the lower bound any
normalized infinite input is truncated at its prescribed last column. -/
theorem sharp_transport (h : Sharp coeff q I J) : Primal I J ∧ Unavoidable I J := by
  obtain ⟨x, hx, hc, hn⟩ := h.2
  have hj : J < q := by
    by_contra hj
    have := hx.2
    simp [atC, hj] at this
  constructor
  · refine ⟨atC x, hx.2, ?_, ?_⟩
    · rwa [← finite_sum x hj hx.1]
    · intro r hr
      rw [← finite_sum x hj hx.1, atC]
      split
      · exact hc _ hr
      · rfl
  · intro c hc
    let y : V q := fun k => if k.val ≤ J then c k.val else 0
    have hy : monic y J := by
      constructor
      · intro k hk
        simp [y, Nat.not_le.mpr hk]
      · simp [atC, hj, y, hc]
    obtain ⟨r, hr, hn⟩ := h.1 y hy
    refine ⟨r.val, hr, ?_⟩
    have he : (∑ k ∈ Finset.range (J + 1), c k * entry r.val k) =
        ∑ k ∈ Finset.range (J + 1), atC y k * entry r.val k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [atC, dif_pos (show k < q by omega), y, if_pos (show k ≤ J by omega)]
    rw [he, ← finite_sum y hj hy.1, atC, dif_pos r.isLt]
    exact hn

theorem seeds (h : AllSharp coeff) (w : List ℕ) (r : ℕ)
    (hw : Valid w) (hr : Terminal r) :
    Primal (seedI w r) (seedJ w r) ∧ Unavoidable (seedI w r) (seedJ w r) := by
  obtain ⟨q, hq⟩ := seed_sharp h w r hw hr
  exact sharp_transport hq

theorem h1 (h : AllSharp coeff) : OMA.R_mo_317288_R1_rootcopy.H1 :=
  h1_of_primal fun w r hw hr => (seeds h w r hw hr).1

theorem h2 (h : AllSharp coeff) : OMA.R_mo_317288_R1_rootcopy.H2 :=
  h2_of_unavoidable fun w r hw hr => (seeds h w r hw hr).2

theorem close (h : AllSharp coeff) : type_of% @OMA.S_mo_317288.main :=
  OMA.R_mo_317288_R1_rootcopy.main (h1 h) (h2 h)


end Monsky.Bridge
end

-- Core
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ}
@[simp] theorem pack0 (x y z : V p) : vectorBlock (pack x y z) 0 = x := by
  funext j; simp [vectorBlock,pack,blockIndex]
@[simp] theorem pack1 (x y z : V p) : vectorBlock (pack x y z) 1 = y := by
  funext j; simp [vectorBlock,pack,blockIndex]
@[simp] theorem pack2 (x y z : V p) : vectorBlock (pack x y z) 2 = z := by
  funext j; simp [vectorBlock,pack,blockIndex]
theorem blocks_ext {x y : V (3*p)} (h0 : vectorBlock x 0 = vectorBlock y 0)
    (h1 : vectorBlock x 1 = vectorBlock y 1) (h2 : vectorBlock x 2 = vectorBlock y 2) : x = y := by
  apply vectorBlock_injective
  funext r
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i => nomatch i))) r
@[simp] theorem vb_zero (r : Fin 3) : vectorBlock (0 : V (3*p)) r = 0 := rfl
@[simp] theorem vb_add (x y : V (3*p)) (r : Fin 3) :
    vectorBlock (x+y) r = vectorBlock x r + vectorBlock y r := rfl
@[simp] theorem vb_sub (x y : V (3*p)) (r : Fin 3) :
    vectorBlock (x-y) r = vectorBlock x r - vectorBlock y r := rfl
@[simp] theorem vb_neg (x : V (3*p)) (r : Fin 3) :
    vectorBlock (-x) r = -vectorBlock x r := rfl
theorem ps (x y : V p) : P p x y = P p y x := reversePair_symm x y
theorem pb (x y : V (3*p)) : P (3*p) x y =
    P p (vectorBlock x 0) (vectorBlock y 2) + P p (vectorBlock x 1) (vectorBlock y 1) +
    P p (vectorBlock x 2) (vectorBlock y 0) := reversePair_blocks x y
theorem adjB (F : Arr) (x y : V p) : P p (b F p x) y = P p x (e F p y) :=
  (coefficient_adjoint F p x y).1
theorem adjU (F : Arr) (x y : V p) : P p (u F p x) y = P p x (w F p y) :=
  (coefficient_adjoint F p x y).2
theorem adjE (F : Arr) (x y : V p) : P p (e F p x) y = P p x (b F p y) := by
  rw [ps, ← adjB, ps]
theorem adjW (F : Arr) (x y : V p) : P p (w F p x) y = P p x (u F p y) := by
  rw [ps, ← adjU, ps]
variable (C : Common F p)
include C in
theorem adjD (x y : V p) : P p (d F p x) y = P p x (d F p y) :=
  coefficient_D_selfAdjoint F C.phase x y
theorem kb {x : V p} (h : x ∈ N F p) : b F p x = 0 := h
include C in
theorem kd {x : V p} (h : x ∈ N F p) : d F p x = 0 := by rwa [← LinearMap.mem_ker,C.kd]
include C in
theorem ke {x : V p} (h : x ∈ N F p) : e F p x = 0 := by rwa [← LinearMap.mem_ker,C.ke]
theorem step (nd : ND C) (x : V (3*p)) :
    x ∈ N F (3*p) ↔ vectorBlock x 2 = 0 ∧ vectorBlock x 1 ∈ A F p ∧
      vectorBlock x 0 + C.X (vectorBlock x 1) ∈ N F p :=
  (coefficient_kernel_step F C.tri C.pos C.recu C.phase C.kd C.ke C.sym C.X C.Y C.hx C.hy nd x).1
include C in
theorem b0 (x : V (3*p)) : vectorBlock (b F (3*p) x) 0 = b F p (vectorBlock x 0) + u F p (vectorBlock x 1) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.1
include C in
theorem b1 (x : V (3*p)) : vectorBlock (b F (3*p) x) 1 = d F p (vectorBlock x 1) + (b F p (vectorBlock x 2) + w F p (vectorBlock x 2)) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.2.1
include C in
theorem b2 (x : V (3*p)) : vectorBlock (b F (3*p) x) 2 = e F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.2.2
include C in
theorem d0 (x : V (3*p)) : vectorBlock (d F (3*p) x) 0 = -b F p (vectorBlock x 0) + (e F p (vectorBlock x 1) - u F p (vectorBlock x 1)) + d F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.1
include C in
theorem d1 (x : V (3*p)) : vectorBlock (d F (3*p) x) 1 = -d F p (vectorBlock x 1) + (b F p (vectorBlock x 2) - w F p (vectorBlock x 2)) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.2.1
include C in
theorem d2 (x : V (3*p)) : vectorBlock (d F (3*p) x) 2 = -e F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.2.2
include C in
theorem u0 (x : V (3*p)) : vectorBlock (u F (3*p) x) 0 = 0 :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.1
include C in
theorem u1 (x : V (3*p)) : vectorBlock (u F (3*p) x) 1 = u F p (vectorBlock x 0) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.2.1
include C in
theorem u2 (x : V (3*p)) : vectorBlock (u F (3*p) x) 2 = d F p (vectorBlock x 0) + (b F p (vectorBlock x 1) + w F p (vectorBlock x 1)) + u F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.2.2
include C in
theorem e0 (x : V (3*p)) : vectorBlock (e F (3*p) x) 0 = b F p (vectorBlock x 0) + (e F p (vectorBlock x 1) + u F p (vectorBlock x 1)) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).1
include C in
theorem e1 (x : V (3*p)) : vectorBlock (e F (3*p) x) 1 = d F p (vectorBlock x 1) + w F p (vectorBlock x 2) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).2.1
include C in
theorem e2 (x : V (3*p)) : vectorBlock (e F (3*p) x) 2 = e F p (vectorBlock x 2) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).2.2
include C in
theorem wpack (x : V (3*p)) : w F (3*p) x =
    pack (w F p (vectorBlock x 0)) (e F p (vectorBlock x 0) + u F p (vectorBlock x 0))
      (d F p (vectorBlock x 0) + w F p (vectorBlock x 1)) := by
  apply sub_eq_zero.mp
  apply reversePair_nondegenerate
  intro y
  change P (3*p) (_ - _) y = 0
  rw [map_sub, LinearMap.sub_apply, adjW, pb, pb, u0 C, u1 C, u2 C]
  simp only [pack0,pack1,pack2,map_add,LinearMap.add_apply,map_zero,adjD C,adjE,adjU,adjW]
  abel
include C in
theorem w0 (x : V (3*p)) : vectorBlock (w F (3*p) x) 0 = w F p (vectorBlock x 0) := by rw [wpack C,pack0]
include C in
theorem w1 (x : V (3*p)) : vectorBlock (w F (3*p) x) 1 = e F p (vectorBlock x 0) + u F p (vectorBlock x 0) := by rw [wpack C,pack1]
include C in
theorem w2 (x : V (3*p)) : vectorBlock (w F (3*p) x) 2 = d F p (vectorBlock x 0) + w F p (vectorBlock x 1) := by rw [wpack C,pack2]
theorem old_mem (nd : ND C) {x : V p} (hx : x ∈ N F p) : old x ∈ N F (3*p) := by
  rw [step C nd]
  simp only [old, pack0,pack1,pack2,map_zero,add_zero]
  exact ⟨True.intro, mem_coefficientRadicalSubmodule.mp (Submodule.zero_mem _),hx⟩
theorem lift_mem (nd : ND C) {x : V p} (hx : x ∈ A F p) : lift C x ∈ N F (3*p) := by
  rw [step C nd]
  simp [lift,hx]
theorem decomp (nd : ND C) {z : V (3*p)} (hz : z ∈ N F (3*p)) :
    ∃ x ∈ N F p, ∃ y ∈ A F p, z = old x + lift C y := by
  obtain ⟨h2,h1,h0⟩ := (step C nd z).mp hz
  refine ⟨_,h0,_,h1,?_⟩
  apply blocks_ext <;> simp [old,lift,h2]
theorem old_rad (nd : ND C) {x : V p} (hx : x ∈ N F p) : old x ∈ A F (3*p) := by
  refine ⟨old_mem C nd hx, fun y hy => ?_⟩
  obtain ⟨_,hm,_⟩ := (step C nd y).mp hy
  change Q F (3*p) (old x) y = 0
  unfold Q
  rw [pb,u0 C,u1 C,u2 C]
  simp only [old,pack0,pack1,pack2,kd C hx,map_zero,LinearMap.zero_apply,add_zero,zero_add]
  exact (C.sym _ hx _ hm.1).trans (hm.2 _ hx)
theorem Qlift {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p) :
    Q F (3*p) (lift C x) (lift C y) = gamma C x y := by
  unfold Q gamma
  rw [pb,u0 C,u1 C,u2 C]
  simp only [lift,pack0,pack1,pack2,kb hx.1,map_zero,LinearMap.zero_apply,add_zero,zero_add,
    map_neg,LinearMap.neg_apply,map_add,LinearMap.add_apply,adjD C,adjU]
  abel
end Monsky.Assembly
end

-- Flags
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}
theorem cut_mono {x : V p} {i j : ℕ} (h : cut x i) (le : i ≤ j) : cut x j :=
  fun k hk => h k (lt_of_le_of_lt le hk)
theorem over_cut {x : V p} {i j : ℕ} (h : cut x i) (lt : i < j) : atC x j = 0 := by
  unfold atC
  split
  · exact h _ lt
  · rfl
def Reads (F : Arr) (p l : ℕ) (H : V p → V p → K) :=
  ∀ i x y, Flag F p l i x → Flag F p l i.rev y → H x y = atC x (deg l i)*atC y (deg l i.rev)
theorem Odd.detect (h : Odd C l) (H : V p → V p → K) (hH : Reads F p l H)
    {i : Idx l} {x : V p} (hk : x ∈ N F p) (a : K)
    (read : ∀ y, Flag F p l i.rev y → H x y = a * atC y (deg l i.rev)) :
    Flag F p l i x ∧ atC x (deg l i) = a := by
  have hc : cut x (deg l i) := by
    by_cases h0 : x = 0
    · simp [h0,cut]
    obtain ⟨j,hj,hn⟩ := h.cover x hk h0
    by_cases le : j ≤ i
    · exact cut_mono hj ((DigitOrder.degree_strictMono l).monotone le)
    have lt : deg l j.rev < deg l i.rev :=
      DigitOrder.degree_strictMono l (Fin.rev_lt_rev.mpr (lt_of_not_ge le))
    obtain ⟨y,hy,hc,hm⟩ := h.hit j.rev
    have hv := hH j x y ⟨hk,hj⟩ ⟨hy,hc⟩
    rw [read y ⟨hy,cut_mono hc lt.le⟩,over_cut hc lt,hm,mul_zero,mul_one] at hv
    exact (hn hv.symm).elim
  obtain ⟨y,hy,hyc,hym⟩ := h.hit i.rev
  have hv := hH i x y ⟨hk,hc⟩ ⟨hy,hyc⟩
  rw [read y ⟨hy,hyc⟩,hym,mul_one,mul_one] at hv
  exact ⟨⟨hk,hc⟩,hv.symm⟩
theorem Odd.nonzero (h : Odd C l) {H : V p → V p → K} (hH : Reads F p l H)
    {x : V p} (hk : x ∈ N F p) (hz : ∀ y ∈ N F p, H x y = 0) : x = 0 := by
  by_contra hn
  obtain ⟨i,hc,ha⟩ := h.cover x hk hn
  obtain ⟨y,hy,hyc,hym⟩ := h.hit i.rev
  have hv := hH i x y ⟨hk,hc⟩ ⟨hy,hyc⟩
  rw [hz _ hy,hym,mul_one] at hv
  exact ha hv.symm
theorem Odd.betaGood (h : Odd C l) : Reads F p l (beta C) :=
  fun i x y hx hy => (h.pair i x y hx hy).1
theorem Odd.nd (h : Odd C l) : ND C :=
  fun x hx hz => h.nonzero h.betaGood hx.1 (fun y hy => hz y (h.rad y hy))
theorem signRules (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p)
    (su : Supp F p x y) :
    P p (C.X x) (u F p y) = -delta C x y ∧
    P p (C.X x) (w F p y) = -alpha C x y ∧
    P p (C.Z x) (u F p y) = -alpha C y x ∧
    P p (C.Z x) (w F p y) = -beta C x y := by
  have key (a c t : V p) (ha : Pre F p x a) (hc : Pre F p y c)
      (ht : b F p a = d F p t) : P p a (d F p c) = -P p t (d F p c) := by
    have eq := (su a c ha hc).2
    rw [map_add,← adjB,ht,adjD C] at eq
    exact eq_neg_of_add_eq_zero_right eq
  have hX := C.hx x hx
  have hZ := C.hz x hx
  have hT := C.ht y hy
  have hY := C.hy y hy
  have s1 := key _ _ _ (.inl hX) (.inr (.inr (.inl hT))) (hX.trans (C.ht x hx).symm)
  have s2 := key _ _ _ (.inl hX) (.inr (.inr (.inr hY))) (hX.trans (C.ht x hx).symm)
  have s3 := key _ _ _ (.inr (.inl hZ)) (.inr (.inr (.inl hT))) (hZ.trans (C.hy x hx).symm)
  have s4 := key _ _ _ (.inr (.inl hZ)) (.inr (.inr (.inr hY))) (hZ.trans (C.hy x hx).symm)
  rw [← adjD C (C.Y x),C.hy x hx,ps (w F p x),hT] at s3
  rw [hT] at s1
  rw [hY] at s2 s4
  exact ⟨s1,s2,s3,s4⟩
theorem Odd.flipped (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C y x (atC x (deg l i) * atC y (deg l i.rev)) := by
  simpa only [Fin.rev_rev,mul_comm] using h.pair i.rev y x hy (by simpa using hx)
theorem Odd.signs (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    let v := atC x (deg l i)*atC y (deg l i.rev)
    P p (C.X x) (u F p y) = 0 ∧ P p (C.X x) (w F p y) = v ∧
    P p (C.Z x) (u F p y) = v ∧ P p (C.Z x) (w F p y) = -v := by
  obtain ⟨hb,ha,hd,hs,_⟩ := h.pair i x y hx hy
  have hr := (h.flipped hx hy).2.1
  simpa only [hb,ha,hd,hr,neg_neg,neg_zero] using signRules C (h.rad _ hx.1) (h.rad _ hy.1) hs
theorem gamma_rule (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p)
    (su : Supp F p x y) (sv : Supp F p y x) :
    gamma C x y = delta C x y + alpha C x y + alpha C y x := by
  have h := (su _ _ (.inl (C.hx _ hx)) (.inl (C.hx _ hy))).1
  rw [map_add,C.hx _ hy,(signRules C hx hy su).1] at h
  unfold gamma
  rw [ps (w F p x),(signRules C hx hy su).2.1,(signRules C hy hx sv).2.1]
  linear_combination h
theorem Odd.gammaGood (h : Odd C l) : Reads F p l (gamma C) := by
  intro i x y hx hy
  obtain ⟨_,ha,hd,hs,_⟩ := h.pair i x y hx hy
  obtain ⟨_,ha',_,hs',_⟩ := h.flipped hx hy
  rw [gamma_rule C (h.rad _ hx.1) (h.rad _ hy.1) hs hs',hd,ha,ha']
  have hz : (3 : K) = 0 := by decide
  linear_combination -(atC x (deg l i)*atC y (deg l i.rev)) * hz
end Monsky.Assembly
end

-- EvenState
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
structure Even (C : Common F p) (C' : Common F (3*p)) (l : ℕ) : Prop where
  prev : Odd C l
  rad : ∀ z ∈ A F (3*p), ∃ x ∈ N F p, z = old x
  same : ∀ x ∈ A F (3*p), ∀ y ∈ A F (3*p),
    alpha C' x y = beta C' x y ∧ delta C' x y = beta C' x y ∧ Supp F (3*p) x y
  pair : Reads F p l (fun x y => beta C' (old x) (old y))
  g0 : ∀ x ∈ A F (3*p), ∀ y ∈ A F (3*p), bigG C' x y = 0
  h0 : ∀ x ∈ A F (3*p), ∀ y ∈ N F (3*p), bigH C' x y = 0
  gg : ∀ i x y, Flag F p l i x → Flag F p l i.rev y →
    bigG C' (lift C x) (old y) = -(atC x (deg l i)*atC y (deg l i.rev))
  hh : Reads F p l (fun x y => bigH C' (lift C x) (lift C y))
@[simp] theorem old_zero : old (0 : V p) = 0 := by apply blocks_ext <;> simp [old]
@[simp] theorem lift_zero (C : Common F p) : lift C 0 = 0 := by apply blocks_ext <;> simp [lift]
theorem betaSym (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p) :
    beta C x y = beta C y x := by
  unfold beta
  rw [← C.hy _ hy, ← adjD C, C.hy _ hx, ps]
theorem Even.nd (he : Even C C' l) : ND C' := by
  intro z hz hv
  obtain ⟨x,hx,rfl⟩ := he.rad _ hz
  have h0 := he.prev.nonzero he.pair hx (fun y hy => hv _ (old_rad C he.prev.nd hy))
  rw [h0,old_zero]
theorem Even.gamma0 (he : Even C C' l) {x y : V (3*p)} (hx : x ∈ A F (3*p)) (hy : y ∈ A F (3*p)) :
    gamma C' x y = 0 := by
  obtain ⟨ha,hd,hs⟩ := he.same _ hx _ hy
  obtain ⟨ha',_,hs'⟩ := he.same _ hy _ hx
  rw [gamma_rule C' hx hy hs hs',ha,hd,ha', betaSym C' hy hx]
  have hz : (3 : K) = 0 := by decide
  linear_combination (beta C' x y)*hz
theorem liftOldQ (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ N F p) :
    Q F (3*p) (lift C x) (old y) = 0 := by
  unfold Q
  rw [pb,u2 C]
  simp only [old,lift,pack0,pack1,pack2,map_zero,add_zero,zero_add,kb hx.1,
    map_add,LinearMap.add_apply,adjD C,kd C hy,adjW,ps x]
  exact (C.sym _ hy _ hx.1).trans (hx.2 _ hy)
theorem Even.radNext (he : Even C C' l) (x : V (3*(3*p))) (hx : x ∈ N F (3*(3*p))) :
    x ∈ A F (3*(3*p)) := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨a,ha,b₁,hb,rfl⟩ := decomp C' he.nd hx
  obtain ⟨c,hc,f,hf,rfl⟩ := decomp C' he.nd hy
  have h1 := (old_rad C' he.nd ha).2 _ hy
  have h2 := liftOldQ C' hb hc
  have h3 := (Qlift C' hb hf).trans (he.gamma0 hb hf)
  change Q _ _ _ _ = 0 at h1 ⊢
  unfold Q at h1 h2 h3 ⊢
  rw [map_add (u _ _),map_add (P _),LinearMap.add_apply,h1,map_add,h2,h3,add_zero,add_zero]
end Monsky.Assembly
end

-- SchurPivot
section
namespace Monsky.Schur

open scoped BigOperators

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

section Blocks

variable (K : Submodule F V) (P : V →ₗ[F] V →ₗ[F] F)
variable (B D E U W : V →ₗ[F] V)
variable (symm : ∀ x y, P x y = P y x)
variable (adj : ∀ x y, P (U x) y = P x (W y))
variable (symmK : ∀ x ∈ K, ∀ y ∈ K, P (U x) y = P (U y) x)
variable (kerB : ∀ x, B x = 0 ↔ x ∈ K)
variable (kerD : ∀ x, D x = 0 ↔ x ∈ K)
variable (kerE : ∀ x, E x = 0 ↔ x ∈ K)
variable (orthB : ∀ x y, y ∈ K → P (B x) y = 0)
variable (orthD : ∀ x y, y ∈ K → P (D x) y = 0)
variable (surjB : ∀ y, (∀ k ∈ K, P y k = 0) → ∃ x, B x = y)
variable (surjD : ∀ y, (∀ k ∈ K, P y k = 0) → ∃ x, D x = y)

include kerB kerE orthD symm adj in
/-- Pair the middle output with a kernel vector after the highest output vanishes. -/
theorem Q_top_test (b z g : V) (htop : E z = 0) (hg : g ∈ K) :
    P (D b + (B + W) z) g = P (U g) z := by
  have hz := (kerE z).mp htop
  simpa [orthD b g hg, (kerB z).mpr hz, symm (W z) g] using (adj g z).symm

include kerD orthB in
/-- Pair the first output when the high input is zero and the middle output vanishes. -/
theorem Q_middle_test (a b g : V) (hmid : D b = 0) (hg : g ∈ K) :
    b ∈ K ∧ P (B a + U b) g = P (U b) g := by
  exact ⟨(kerD b).mp hmid, by simp [orthB a g hg]⟩

include symm adj symmK kerB kerD kerE orthB orthD in
/-- If the upper outputs vanish, the highest input belongs to the radical.
The low block then tests against the radical as the negative Schur pairing. -/
theorem beta_top_test (Y : V → V)
    (preY : ∀ x ∈ rad K P U, D (Y x) = W x)
    (a b z : V) (htop : E z = 0) (hmid : D b + (B + W) z = 0) :
    z ∈ rad K P U ∧
      ∀ g ∈ rad K P U, P (B a + U b) g = -P (Y z) (W g) := by
  have hz := (kerE z).mp htop
  have hm : D b + W z = 0 := by
    simpa [(kerB z).mpr hz] using hmid
  have hr : z ∈ rad K P U := ⟨hz, fun g hg => by
    have hh := congrArg (fun y => P y g) hmid
    change P (D b + (B + W) z) g = P 0 g at hh
    rw [Q_top_test K P B D E U W symm adj kerB kerE orthD b z g htop hg,
      symmK g hg z hz, map_zero, LinearMap.zero_apply] at hh
    exact hh⟩
  have hb : b + Y z ∈ K := (kerD _).mp (by rwa [map_add, preY z hr])
  refine ⟨hr, fun g hg => ?_⟩
  have hs : P (b + Y z) (W g) = 0 :=
    (adj _ _).symm.trans ((symmK _ hb g hg.1).trans (hg.2 _ hb))
  have hn : P b (W g) = -P (Y z) (W g) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, LinearMap.add_apply] using hs
  simpa [orthB a g hg.1, adj] using hn

include kerD surjB in
/-- Matching the Q row permits an exact middle-input lift with first output h. -/
theorem Q_middle_lift (b h : V) (hb : b ∈ K)
    (hh : ∀ g ∈ K, P h g = P (U b) g) :
    ∃ a, B a + U b = h ∧ D b = 0 := by
  obtain ⟨a, ha⟩ := surjB (h - U b) (fun g hg => by simp [hh g hg])
  exact ⟨a, by rw [ha, sub_add_cancel], (kerD b).mpr hb⟩

include symm adj kerB kerE surjD in
/-- Matching the adjoint Q row permits an exact highest-input lift with middle output h. -/
theorem Q_top_lift (z h : V) (hz : z ∈ K)
    (hh : ∀ g ∈ K, P h g = P (U g) z) :
    ∃ b, D b + (B + W) z = h ∧ E z = 0 := by
  obtain ⟨b, hb⟩ := surjD (h - W z) (fun g hg => by
    simp [hh g hg, adj g z, symm g (W z)])
  refine ⟨b, ?_, (kerE z).mpr hz⟩
  simp [hb, (kerB z).mpr hz]

include adj kerB kerD kerE surjB in
/-- If h matches the negative Schur row, a correction in the common kernel
can match the whole first output. The solveQ premise is the range-annihilator
identity for the restricted Q pairing. -/
theorem beta_top_lift (Y : V → V)
    (preY : ∀ x ∈ rad K P U, D (Y x) = W x)
    (solveQ : ∀ x, (∀ g ∈ rad K P U, P x g = 0) →
      ∃ k ∈ K, ∀ g ∈ K, P x g = P (U k) g)
    (z h : V) (hz : z ∈ rad K P U)
    (hh : ∀ g ∈ rad K P U, P h g = -P (Y z) (W g)) :
    ∃ a b, B a + U b = h ∧ D b + (B + W) z = 0 ∧ E z = 0 := by
  obtain ⟨k, hk, hq⟩ := solveQ (h + U (Y z)) (fun g hg => by simp [hh g hg, adj])
  let b := k - Y z
  obtain ⟨a, ha⟩ := surjB (h - U b) (fun g hg => by
    have ht : P h g + P (U (Y z)) g = P (U k) g := by simpa using hq g hg
    simp only [b, map_sub, LinearMap.sub_apply]
    rw [← ht]
    abel)
  exact ⟨a, b, by rw [ha, sub_add_cancel],
    by simp [b, (kerB z).mpr hz.1, (kerD k).mpr hk, preY z hz], (kerE z).mpr hz.1⟩

end Blocks

/-- Extend a functional on a subspace that vanishes on its intersection with
a second subspace. The extension kills that second subspace. -/
theorem extend_annihilating (S T : Submodule F V) (f : Module.Dual F S)
    (h : ∀ x : S, (x : V) ∈ T → f x = 0) :
    ∃ g : Module.Dual F V, (∀ x ∈ T, g x = 0) ∧ ∀ x : S, g x = f x := by
  let L := T.mkQ.comp S.subtype
  have hker : f ∈ L.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    apply h
    change L x = 0 at hx
    simpa [L] using hx
  rw [← L.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨g, hg⟩ := hker
  refine ⟨g.comp T.mkQ, fun x hx => ?_, fun x => ?_⟩
  · have hz : T.mkQ x = 0 := by simpa using hx
    exact (congrArg g hz).trans (map_zero g)
  · exact DFunLike.congr_fun hg x

/-- Symmetry identifies the image of the restricted pairing with the
annihilator of its radical. -/
theorem solveQ_of_finite [FiniteDimensional F V]
    (K : Submodule F V) (P : V →ₗ[F] V →ₗ[F] F) (U : V →ₗ[F] V)
    (symmK : ∀ x ∈ K, ∀ y ∈ K, P (U x) y = P (U y) x)
    (x : V) (hx : ∀ g ∈ rad K P U, P x g = 0) :
    ∃ k ∈ K, ∀ g ∈ K, P x g = P (U k) g := by
  let A : K →ₗ[F] Module.Dual F K :=
    { toFun := fun k => (P (U k)).comp K.subtype
      map_add' := by
        intro a b
        ext g
        simp
      map_smul' := by
        intro r a
        ext g
        simp }
  let f : Module.Dual F K := (P x).comp K.subtype
  have hf : f ∈ A.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro g hg
    apply hx g ⟨g.property, ?_⟩
    intro l hl
    have hg' := DFunLike.congr_fun (LinearMap.mem_ker.mp hg) (⟨l, hl⟩ : K)
    exact hg'
  rw [← A.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨q, hq⟩ := hf
  let k := (Module.evalEquiv F K).symm q
  refine ⟨k, k.property, fun g hg => ?_⟩
  have ht : q (A ⟨g, hg⟩) = P x g := DFunLike.congr_fun hq (⟨g, hg⟩ : K)
  have he : P (U g) k = q (A ⟨g, hg⟩) :=
    Module.apply_evalEquiv_symm_apply F K (A ⟨g, hg⟩) q
  exact ht.symm.trans (he.symm.trans (symmK g hg k k.property))

section Reversal

variable {p : ℕ}

/-- The coefficient reversal pairing on vectors indexed in increasing degree. -/
def reversalPair : (Fin p → F) →ₗ[F] (Fin p → F) →ₗ[F] F where
  toFun h :=
    { toFun := fun y => ∑ i : Fin p, h i.rev * y i
      map_add' := by
        intro a b
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro y
    change (∑ i, (a i.rev + b i.rev) * y i) = ∑ i, a i.rev * y i + ∑ i, b i.rev * y i
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro y
    change (∑ i, (r * a i.rev) * y i) = r * ∑ i, a i.rev * y i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem reversalPair_apply (h y : Fin p → F) :
    reversalPair h y = ∑ i : Fin p, h i.rev * y i := rfl

theorem reversalPair_symm (x y : Fin p → F) :
    reversalPair x y = reversalPair y x := by
  rw [reversalPair_apply, reversalPair_apply]
  refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) (fun i _ => ?_)
  change x i.rev * y i = y i.rev.rev * x i.rev
  simp [mul_comm]

@[simp] theorem reversalPair_single (h : Fin p → F) (i : Fin p) :
    reversalPair h (Pi.single i 1) = h i.rev := by
  rw [reversalPair_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The reversal pairing represents every linear functional on the full window. -/
theorem reversalPair_surjective :
    Function.Surjective (reversalPair : (Fin p → F) → Module.Dual F (Fin p → F)) := by
  intro f
  let h (i : Fin p) := f (Pi.single i.rev 1)
  refine ⟨h, ?_⟩
  apply LinearMap.ext
  intro y
  have hs : ∑ i : Fin p, y i • (Pi.single i 1 : Fin p → F) = y := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne hne.symm]
    · simp
  rw [reversalPair_apply]
  conv_rhs => rw [← hs]
  simp [h, map_sum, map_smul, mul_comm]

/-- Vectors supported at degrees strictly below d. -/
def cutoff (d : Fin p) : Submodule F (Fin p → F) where
  carrier := {x | ∀ i, d ≤ i → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    exact smul_eq_zero_of_right c (ha i hi)

/-- Finite row reversal. A functional vanishing on the part of a subspace below
degree d has a representative whose degrees are at most the reverse of d. -/
theorem reversal_represent (S : Submodule F (Fin p → F)) (d : Fin p)
    (f : Module.Dual F S) (h : ∀ x : S, (x : Fin p → F) ∈ cutoff d → f x = 0) :
    ∃ v : Fin p → F, (∀ i, d.rev < i → v i = 0) ∧
      ∀ x : S, reversalPair v x = f x := by
  obtain ⟨g, hg, hgS⟩ := extend_annihilating S (cutoff d) f h
  obtain ⟨v, hv⟩ := reversalPair_surjective g
  subst g
  refine ⟨v, fun i hi => ?_, hgS⟩
  have hmem : (Pi.single i.rev 1 : Fin p → F) ∈ cutoff d := by
    intro j hj
    have hd : i.rev < d := Fin.rev_lt_iff.mpr hi
    exact Pi.single_eq_of_ne (ne_of_gt (lt_of_lt_of_le hd hj)) 1
  simpa using hg _ hmem

/-- The pairing below the reverse cutoff reads only the product of the two
matching terminal coordinates. -/
theorem reversalPair_at_cutoff (v x : Fin p → F) (d : Fin p)
    (hv : ∀ i, d.rev < i → v i = 0) (hx : ∀ i, d < i → x i = 0) :
    reversalPair v x = v d.rev * x d := by
  rw [reversalPair_apply, Finset.sum_eq_single d]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hi | hi
    · rw [hv i.rev (Fin.rev_lt_rev.mpr hi), zero_mul]
    · rw [hx i hi, mul_zero]
  · simp

/-- A nonzero pairing against a vector of degree at most d forces a nonzero
output coefficient at or above the reversed degree. -/
theorem reversal_lower_index (v x : Fin p → F) (d : Fin p)
    (hx : ∀ i, d < i → x i = 0) (hn : reversalPair v x ≠ 0) :
    ∃ i, d.rev ≤ i ∧ v i ≠ 0 := by
  by_contra! h
  apply hn
  rw [reversalPair_at_cutoff v x d (fun i hi => h i hi.le) hx, h d.rev le_rfl, zero_mul]

/-- The upper witness has its required terminal coefficient whenever the
functional is nonzero on the corresponding test vector. -/
theorem reversal_represent_exact (S : Submodule F (Fin p → F)) (d : Fin p)
    (f : Module.Dual F S) (h : ∀ x : S, (x : Fin p → F) ∈ cutoff d → f x = 0)
    (x : S) (hx : ∀ i, d < i → (x : Fin p → F) i = 0) (hn : f x ≠ 0) :
    ∃ v : Fin p → F, (∀ i, d.rev < i → v i = 0) ∧ v d.rev ≠ 0 ∧
      ∀ y : S, reversalPair v y = f y := by
  obtain ⟨v, hv, hf⟩ := reversal_represent S d f h
  refine ⟨v, hv, fun hzero => hn ?_, hf⟩
  rw [← hf x, reversalPair_at_cutoff v x d hv hx, hzero, zero_mul]

end Reversal

end Monsky.Schur
end

-- Cuts
section
namespace Monsky.Assembly
open Ternary

variable {p : ℕ} (x : V (3*p)) {i : ℕ}

theorem atC_block (r : Fin 3) (hi : i < p) :
    atC x (r.val*p+i) = atC (vectorBlock x r) i := by
  have he := blockIndex_val r ⟨i,hi⟩
  have hr : r.val*p+i < 3*p := he ▸ (blockIndex r ⟨i,hi⟩).isLt
  simp only [atC, dif_pos hi, dif_pos hr, vectorBlock]
  exact congrArg x (Fin.ext he.symm)

theorem atC0 (hi : i < p) : atC x i = atC (vectorBlock x 0) i := by
  simpa using atC_block x 0 hi

theorem cut0 (hi : i < p) : cut x i ↔
    cut (vectorBlock x 0) i ∧ vectorBlock x 1 = 0 ∧ vectorBlock x 2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact h (blockIndex 0 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 1 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro ⟨h₀,h₁,h₂⟩ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change i < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · exact h₀ j (by simpa using ht)
    · exact congrFun h₁ j
    · exact congrFun h₂ j

theorem monic0 (hi : i < p) : monic x i ↔
    monic (vectorBlock x 0) i ∧ vectorBlock x 1 = 0 ∧ vectorBlock x 2 = 0 := by
  simp only [monic, cut0 x hi, atC0 x hi]
  tauto

theorem atC1 (hi : i < p) : atC x (p+i) = atC (vectorBlock x 1) i := by
  simpa using atC_block x 1 hi

theorem cut1 (hi : i < p) : cut x (p+i) ↔
    cut (vectorBlock x 1) i ∧ vectorBlock x 2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      exact h (blockIndex 1 j) (by rw [blockIndex_val]; simp; omega)
    · funext j
      exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro ⟨h₁,h₂⟩ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change (p+i) < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · simp at ht; omega
    · exact h₁ j (by simpa using ht)
    · exact congrFun h₂ j

theorem monic1 (hi : i < p) : monic x (p+i) ↔
    monic (vectorBlock x 1) i ∧ vectorBlock x 2 = 0 := by
  simp only [monic, cut1 x hi, atC1 x hi]
  tauto

theorem atC2 (hi : i < p) : atC x (2*p+i) = atC (vectorBlock x 2) i := by
  simpa using atC_block x 2 hi

theorem cut2 (_hi : i < p) : cut x (2*p+i) ↔
    cut (vectorBlock x 2) i := by
  constructor
  · intro h j hj
    exact h (blockIndex 2 j) (by rw [blockIndex_val]; simp; omega)
  · rintro h₂ t ht
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change (2*p+i) < (blockIndex k j).val at ht
    change vectorBlock x k j = 0
    rw [blockIndex_val] at ht
    fin_cases k
    · simp at ht; omega
    · simp at ht; omega
    · exact h₂ j (by simpa using ht)

theorem monic2 (hi : i < p) : monic x (2*p+i) ↔
    monic (vectorBlock x 2) i := by
  simp only [monic, cut2 x hi, atC2 x hi]

end Monsky.Assembly
end

-- Pivot
section
namespace Monsky.Assembly

open Monsky.Ternary

theorem pairing_eq (p : ℕ) : reversePairing p = Schur.reversalPair := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [reversePairing_apply, reversePair_symm, Schur.reversalPair_apply]
  simp only [reversePair, mul_comm]

variable {F : Arr} {p i j : ℕ}

private theorem revval (hj : j < p) : (⟨j,hj⟩ : Fin p).rev.val = p-1-j := by
  rw [Fin.val_rev]
  change p - (j + 1) = _
  omega

private theorem coord (x : V p) (t : Fin p) : atC x t.val = x t := by
  simp [atC, t.isLt]

private theorem revAt (hj : j < p) (v y : V p)
    (hv : cut v (p-1-j)) (hy : cut y j) :
    P p v y = atC v (p-1-j) * atC y j := by
  rw [← revval hj] at hv ⊢
  rw [coord, show atC y j = y ⟨j,hj⟩ from coord y ⟨j,hj⟩]
  change reversePairing p v y = _
  rw [pairing_eq]
  exact Schur.reversalPair_at_cutoff v y ⟨j,hj⟩ hv hy

private theorem represent (hj : j < p) (S : Submodule K (V p))
    (f : Module.Dual K (V p)) (y : V p) (hy : y ∈ S) (hmy : monic y j)
    (hf : ∀ g ∈ S, cut g j → atC g j = 0 → f g = 0) (hn : f y ≠ 0) :
    ∃ v : V p, cut v (p-1-j) ∧ atC v (p-1-j) ≠ 0 ∧
      ∀ g ∈ S, P p v g = f g := by
  have hz (x : S) (hx : (x : V p) ∈ Schur.cutoff ⟨j,hj⟩) : f x = 0 := by
    apply hf x x.property
    · exact fun t ht => hx t ht.le
    · rw [show atC (x : V p) j = (x : V p) ⟨j,hj⟩ from coord _ ⟨j,hj⟩]
      exact hx _ le_rfl
  obtain ⟨v,hv,hv',he⟩ := Schur.reversal_represent_exact S ⟨j,hj⟩
    (f.comp S.subtype) hz ⟨y,hy⟩ hmy.1 hn
  rw [← revval hj]
  refine ⟨v,hv,?_,fun g hg => ?_⟩
  · rwa [coord]
  · change reversePairing p v g = f g
    rw [pairing_eq]
    exact he ⟨g,hg⟩

private theorem nonzero_of_good {S : Set (V p)} {H : V p → V p → K}
    (h : Good S H i j) {x y : V p} (hx : x ∈ S) (hy : y ∈ S)
    (hix : monic x i) (hjy : monic y j) : H x y ≠ 0 := by
  rw [h.2.2 x hx y hy hix.1 hjy.1, hix.2, hjy.2, one_mul]
  exact one_ne_zero

private theorem lower {q I : ℕ} (v : V q)
    (h : cut v I → atC v I = 0 → False) : ∃ t : Fin q, I ≤ t.val ∧ v t ≠ 0 := by
  by_contra! hn
  apply h (fun t ht => hn t ht.le)
  unfold atC
  split
  · exact hn _ le_rfl
  · rfl

variable (C : Common F p)

private theorem kerB (x : V p) : b F p x = 0 ↔ x ∈ N F p := Iff.rfl
include C in
private theorem kerD (x : V p) : d F p x = 0 ↔ x ∈ N F p := by
  rw [← LinearMap.mem_ker, C.kd]
include C in
private theorem kerE (x : V p) : e F p x = 0 ↔ x ∈ N F p := by
  rw [← LinearMap.mem_ker, C.ke]
include C in
private theorem orthB (x y : V p) (hy : y ∈ N F p) : P p (b F p x) y = 0 := by
  rw [adjB, ke C hy, map_zero]
include C in
private theorem orthD (x y : V p) (hy : y ∈ N F p) : P p (d F p x) y = 0 := by
  rw [adjD C, kd C hy, map_zero]
include C in
private theorem surjB (y : V p) (hy : ∀ k ∈ N F p, P p y k = 0) :
    ∃ x, b F p x = y := by
  change y ∈ (coefficientOperator (B F p) p).range
  rw [(coefficient_range_common F C.phase C.kd C.ke).1]
  exact fun x hx => (ps x y).trans (hy x hx)
include C in
private theorem surjD (y : V p) (hy : ∀ k ∈ N F p, P p y k = 0) :
    ∃ x, d F p x = y := by
  change y ∈ (coefficientOperator (D F p) p).range
  rw [(coefficient_range_common F C.phase C.kd C.ke).2.1]
  exact fun x hx => (ps x y).trans (hy x hx)

/-- A monic radical input has its first attainable output in the low block. -/
theorem sharpBeta (hi : i < p) (hj : j < p) (h : Good (A F p) (beta C) i j) :
    Sharp F (3*p) (p-1-j) (2*p+i) := by
  have hr : p-1-j < p := by omega
  obtain ⟨y,hy,hmy⟩ := h.2.1
  constructor
  · intro x hx
    apply lower
    intro hc hz
    rw [monic2 x hi] at hx
    rw [cut0 _ hr, b1 C, b2 C] at hc
    rw [atC0 _ hr] at hz
    obtain ⟨ha,he⟩ := Schur.beta_top_test (N F p) (P p) (b F p) (d F p) (e F p)
      (u F p) (w F p) ps (adjU F) C.sym kerB (kerD C) (kerE C) (orthB C) (orthD C)
      C.Y C.hy (vectorBlock x 0) (vectorBlock x 1) (vectorBlock x 2) hc.2.2 hc.2.1
    have hh := he y hy
    rw [← b0 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx hmy (neg_eq_zero.mp hh.symm)
  · obtain ⟨z,hz,hmz⟩ := h.1
    let f := -((P p (C.Y z)).comp (w F p))
    obtain ⟨v,hv,hn,he⟩ := represent hj (coefficientRadicalSubmodule F p) f y
      (mem_coefficientRadicalSubmodule.mpr hy) hmy (by
        intro g hg hg' hg0
        change -beta C z g = 0
        rw [h.2.2 z hz g (mem_coefficientRadicalSubmodule.mp hg) hmz.1 hg', hg0, mul_zero, neg_zero])
      (neg_ne_zero.mpr (nonzero_of_good h hz hy hmz hmy))
    obtain ⟨a,t,h0,h1,h2⟩ := Schur.beta_top_lift (N F p) (P p) (b F p) (d F p)
      (e F p) (u F p) (w F p) (adjU F) kerB (kerD C) (kerE C) (surjB C) C.Y C.hy
      (Schur.solveQ_of_finite _ _ _ C.sym) z v hz
      (fun g hg => he g (mem_coefficientRadicalSubmodule.mpr hg))
    refine ⟨pack a t z,?_,?_,?_⟩
    · rwa [monic2 _ hi,pack2]
    · rw [cut0 _ hr,b0 C,b1 C,b2 C,pack0,pack1,pack2,h0]
      exact ⟨hv,h1,h2⟩
    · rwa [atC0 _ hr,b0 C,pack0,pack1,h0]

private theorem representQ (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j)
    (z : V p) (hz : z ∈ N F p) (hmz : monic z i) :
    ∃ v : V p, cut v (p-1-j) ∧ atC v (p-1-j) ≠ 0 ∧
      ∀ g ∈ N F p, P p v g = Q F p z g := by
  obtain ⟨y,hy,hmy⟩ := h.2.1
  apply represent hj (N F p) (P p (u F p z)) y hy hmy _ (nonzero_of_good h hz hy hmz hmy)
  intro g hg hc ha
  change Q F p z g = 0
  rw [h.2.2 z hz g hg hmz.1 hc, ha, mul_zero]

include C in
/-- The middle input has minimum output degree in the low block. -/
theorem sharpMid (hi : i < p) (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j) :
    Sharp F (3*p) (p-1-j) (p+i) := by
  have hr : p-1-j < p := by omega
  constructor
  · intro x hx
    obtain ⟨y,hy,hmy⟩ := h.2.1
    apply lower
    intro hc hz
    rw [monic1 x hi] at hx
    rw [cut0 _ hr, b1 C, hx.2, map_zero, map_zero, add_zero, add_zero] at hc
    rw [atC0 _ hr] at hz
    obtain ⟨ha,hh⟩ := Schur.Q_middle_test (N F p) (P p) (b F p) (d F p) (u F p)
      (kerD C) (orthB C) (vectorBlock x 0) (vectorBlock x 1) y hc.2.1 hy
    rw [← b0 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx.1 hmy hh.symm
  · obtain ⟨z,hz,hmz⟩ := h.1
    obtain ⟨v,hv,hn,he⟩ := representQ hj h z hz hmz
    obtain ⟨a,h0,h1⟩ := Schur.Q_middle_lift (N F p) (P p) (b F p) (d F p)
      (u F p) (kerD C) (surjB C) z v hz he
    refine ⟨pack a z 0,?_,?_,?_⟩
    · rw [monic1 _ hi,pack1,pack2]
      exact ⟨hmz,rfl⟩
    · rw [cut0 _ hr,b0 C,b1 C,b2 C,pack0,pack1,pack2,h0]
      simp only [map_zero,add_zero,h1,and_true]
      exact hv
    · rwa [atC0 _ hr,b0 C,pack0,pack1,h0]

include C in
/-- For the high input the same Q row determines the middle output. -/
theorem sharpTop (hi : i < p) (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j) :
    Sharp F (3*p) (2*p-1-j) (2*p+i) := by
  have hr : p-1-j < p := by omega
  rw [show 2*p-1-j = p+(p-1-j) by omega]
  constructor
  · intro x hx
    obtain ⟨y,hy,hmy⟩ := h.2.1
    apply lower
    intro hc hz
    rw [monic2 x hi] at hx
    rw [cut1 _ hr, b2 C] at hc
    rw [atC1 _ hr] at hz
    have ha := (kerE C _).mp hc.2
    have hh := Schur.Q_top_test (N F p) (P p) (b F p) (d F p) (e F p) (u F p)
      (w F p) ps (adjU F) kerB (kerE C) (orthD C) (vectorBlock x 1) (vectorBlock x 2) y hc.2 hy
    rw [LinearMap.add_apply, ← b1 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx hmy ((C.sym _ ha y hy).trans hh.symm)
  · obtain ⟨z,hz,hmz⟩ := h.1
    obtain ⟨v,hv,hn,he⟩ := representQ hj h z hz hmz
    obtain ⟨t,h1,h2⟩ := Schur.Q_top_lift (N F p) (P p) (b F p) (d F p) (e F p)
      (u F p) (w F p) ps (adjU F) kerB (kerE C) (surjD C) z v hz
      (fun g hg => (he g hg).trans (C.sym z hz g hg))
    rw [LinearMap.add_apply] at h1
    refine ⟨pack 0 t z,?_,?_,?_⟩
    · rwa [monic2 _ hi,pack2]
    · rw [cut1 _ hr,b1 C,b2 C,pack1,pack2,h1]
      exact ⟨hv,h2⟩
    · rwa [atC1 _ hr,b1 C,pack1,pack2,h1]

end Monsky.Assembly
end

-- GoodPivots
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem boundIndex (h : Odd C l) (t : Idx l) : deg l t < p :=
  lt_of_lt_of_eq (DigitOrder.degree_bound l t) h.size.symm

theorem Odd.goodRad (h : Odd C l) (t : Idx l) :
    Good (A F p) (beta C) (deg l t) (deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ A F p, monic x (deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.hit i
    exact ⟨x,h.rad x hx,hm⟩
  exact ⟨hit t, hit t.rev, fun x hx y hy cx cy =>
    h.betaGood t x y ⟨hx.1,cx⟩ ⟨hy.1,cy⟩⟩

theorem Even.goodRad (h : Even C C' l) (t : Idx l) :
    Good (A F (3*p)) (beta C') (deg l t) (deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ A F (3*p), monic x (deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.prev.hit i
    refine ⟨old x,old_rad C h.prev.nd hx,?_⟩
    rw [monic0 _ (boundIndex h.prev i)]
    simp [old,hm]
  refine ⟨hit t,hit t.rev,?_⟩
  intro x hx y hy cx cy
  obtain ⟨a,ha,rfl⟩ := h.rad x hx
  obtain ⟨c,hc,rfl⟩ := h.rad y hy
  have hi := boundIndex h.prev t
  have hj := boundIndex h.prev t.rev
  rw [cut0 _ hi] at cx
  rw [cut0 _ hj] at cy
  have ca : cut a (deg l t) := by simpa [old] using cx.1
  have cc : cut c (deg l t.rev) := by simpa [old] using cy.1
  rw [atC0 _ hi,atC0 _ hj]
  simpa only [old,pack0] using h.pair t a c ⟨ha,ca⟩ ⟨hc,cc⟩

/-- Old components pair to zero in either slot. At the middle-block
cutoff the lifted coordinates alone therefore determine the pairing. -/
theorem Odd.goodActive (h : Odd C l) (t : Idx l) :
    Good (↑(N F (3*p))) (Q F (3*p)) (p + deg l t) (p + deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ N F (3*p), monic x (p + deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.hit i
    refine ⟨lift C x,lift_mem C h.nd (h.rad x hx),?_⟩
    rw [monic1 _ (boundIndex h i)]
    simp [lift,hm]
  refine ⟨hit t,hit t.rev,?_⟩
  intro x hx y hy cx cy
  obtain ⟨a,ha,z,hz,rfl⟩ := decomp C h.nd hx
  obtain ⟨c,hc,f,hf,rfl⟩ := decomp C h.nd hy
  have hi := boundIndex h t
  have hj := boundIndex h t.rev
  rw [cut1 _ hi] at cx
  rw [cut1 _ hj] at cy
  have cz : cut z (deg l t) := by simpa [old,lift] using cx.1
  have cf : cut f (deg l t.rev) := by simpa [old,lift] using cy.1
  have h1 := (old_rad C h.nd ha).2 _ hy
  have h2 := liftOldQ C hz hc
  have h3 := (Qlift C hz hf).trans (h.gammaGood t z f ⟨hz.1,cz⟩ ⟨hf.1,cf⟩)
  change Q _ _ _ _ = 0 at h1
  unfold Q at h1 h2 h3 ⊢
  rw [map_add (u _ _),map_add (P _),LinearMap.add_apply,h1,map_add,h2,h3,
    zero_add,zero_add,atC1 _ hi,atC1 _ hj]
  simp only [vb_add,old,lift,pack1,zero_add]

theorem allSharp {F : Arr}
    (states : ∀ l, ∃ (C : Common F (3*9^l)) (C' : Common F (3*(3*9^l))), Even C C' l) :
    AllSharp F := by
  intro l t
  obtain ⟨C,C',h⟩ := states l
  have hi := boundIndex h.prev t
  have hj := boundIndex h.prev t.rev
  have ai : 3*9^l + deg l t < 3*(3*9^l) := by omega
  have aj : 3*9^l + deg l t.rev < 3*(3*9^l) := by omega
  exact ⟨sharpBeta C hi hj (h.prev.goodRad t),
    sharpBeta C' (by omega) (by omega) (h.goodRad t),
    sharpMid C' ai aj (h.prev.goodActive t),
    sharpTop C' ai aj (h.prev.goodActive t)⟩

end Monsky.Assembly
end

-- BaseThree
section
namespace Monsky.Ternary

open Matrix

private abbrev BaseVector := Fin 3 → K

private def b₃ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0,1,0], ![0,0,1], ![0,0,0]]
private def d₃ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0,-1,0], ![0,0,-1], ![0,0,0]]
private def u₃ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0,0,0], ![1,0,0], ![0,1,1]]
private def w₃ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1,0,0], ![1,0,0], ![0,1,0]]

private theorem baseMatrices (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    (rec : recurrenceAt F 1) (phase : Phase F 1) (hU : F 0 1 = 1) :
    coefficientMatrix (B F 3) 3 = b₃ ∧
    coefficientMatrix (D F 3) 3 = d₃ ∧
    coefficientMatrix (U F 3) 3 = u₃ ∧
    coefficientMatrix (E F 3) 3 = b₃ ∧
    coefficientMatrix (W F 3) 3 = w₃ := by
  have hB : F 0 0 = 0 := triangular 0 0 (by decide)
  have hD : F 1 1 = 0 := triangular 1 1 (by decide)
  have entries (i j : Fin 3) := coefficient_block_forms F triangular (by decide : 0 < 1)
    rec phase (by decide : 0 < 1) (by decide : 0 < 1) i.isLt j.isLt
  have h (i j : Fin 3) :
      B F 3 i j = b₃ i j ∧ D F 3 i j = d₃ i j ∧ U F 3 i j = u₃ i j := by
    have hh := entries i j
    fin_cases i <;> fin_cases j <;>
      simpa [B, D, U, W, E, reverseIndex, blocked, blockEntry, hB, hD, hU, b₃,d₃,u₃] using hh
  have hb : coefficientMatrix (B F 3) 3 = b₃ := by ext i j; exact (h i j).1
  have hd : coefficientMatrix (D F 3) 3 = d₃ := by ext i j; exact (h i j).2.1
  have hu : coefficientMatrix (U F 3) 3 = u₃ := by ext i j; exact (h i j).2.2
  refine ⟨hb,hd,hu,?_,?_⟩
  · ext i j
    change B F 3 (reverseIndex 3 j) (reverseIndex 3 i) = _
    rw [reverseIndex_fin, reverseIndex_fin, (h j.rev i.rev).1]
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    change U F 3 (reverseIndex 3 j) (reverseIndex 3 i) = _
    rw [reverseIndex_fin, reverseIndex_fin, (h j.rev i.rev).2.2]
    fin_cases i <;> fin_cases j <;> decide

/-- Unit vector for the unique base kernel generator. -/
def e0 : BaseVector := ![1,0,0]

abbrev baseX (x : BaseVector) : BaseVector := ![0,0,x 0]
abbrev baseZ (x : BaseVector) : BaseVector := ![0,x 0,x 0]
abbrev baseT (x : BaseVector) : BaseVector := -baseX x
abbrev baseY (x : BaseVector) : BaseVector := -baseZ x

/-- Concrete base data, including all four preimages and both supplementary operators. -/
theorem baseThree (F : ℕ → ℕ → K)
    (triangular : ∀ i j, j ≤ i → F i j = 0)
    (rec : recurrenceAt F 1) (phase : Phase F 1) (hU : F 0 1 = 1) :
    let Bl := coefficientOperator (B F 3) 3
    let Dl := coefficientOperator (D F 3) 3
    let Ul := coefficientOperator (U F 3) 3
    let Wl := coefficientOperator (W F 3) 3
    let El := coefficientOperator (E F 3) 3
    let P := reversePairing 3
    (∀ x, Bl x = 0 ↔ ∃ a : K, x = a • e0) ∧
    El = Bl ∧ Dl = -Bl ∧
    (∀ x y, Bl x = 0 → Bl y = 0 → P (Ul x) y = 0) ∧
    (∀ x, Bl x = 0 →
      Bl (baseX x) = Ul x ∧ Bl (baseZ x) = Wl x ∧
      Dl (baseT x) = Ul x ∧ Dl (baseY x) = Wl x) ∧
    (P (baseY e0) (Wl e0) = 1 ∧ P (baseT e0) (Wl e0) = -1 ∧
      P (baseT e0) (Ul e0) = 0) ∧
    Bl + Dl = 0 ∧ El + Dl = 0 := by
  dsimp only
  obtain ⟨hB,hD,hU₃,hE,hW⟩ := baseMatrices F triangular rec phase hU
  simp only [coefficientOperator,hB,hD,hU₃,hE,hW]
  have hneg : d₃.mulVecLin = -b₃.mulVecLin := by
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [b₃,d₃,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_three]
  have ba (x : BaseVector) : b₃.mulVecLin x = ![x 1,x 2,0] := by
    funext i
    fin_cases i <;> simp [b₃,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_three]
  have ua (x : BaseVector) : u₃.mulVecLin x = ![0,x 0,x 1+x 2] := by
    funext i
    fin_cases i <;> simp [u₃,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_three]
  have wa (x : BaseVector) : w₃.mulVecLin x = ![x 0,x 0,x 1] := by
    funext i
    fin_cases i <;> simp [w₃,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_three]
  have zeroes {x : BaseVector} (hx : b₃.mulVecLin x = 0) : x 1 = 0 ∧ x 2 = 0 := by
    rw [ba] at hx
    exact ⟨congrFun hx 0, congrFun hx 1⟩
  refine ⟨?_,trivial,hneg,?_,?_,?_,by rw [hneg,add_neg_cancel],by rw [hneg,add_neg_cancel]⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨h1,h2⟩ := zeroes hx
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i <;> simp [e0,h1,h2]
    · rintro ⟨a,rfl⟩
      rw [map_smul,ba]
      have h : (![e0 1,e0 2,0] : BaseVector) = 0 := by decide
      rw [h,smul_zero]
  · intro x y hx hy
    obtain ⟨hx1,hx2⟩ := zeroes hx
    obtain ⟨hy1,_⟩ := zeroes hy
    rw [ua]
    have hrev : (1 : Fin 3).rev = 1 := by decide
    simp [reversePair,Fin.sum_univ_three,hx1,hx2,hrev,hy1]
  · intro x hx
    obtain ⟨h1,h2⟩ := zeroes hx
    simp only [hneg,LinearMap.neg_apply,map_neg,neg_neg,ba,ua,wa,h1,h2,zero_add]
    constructor <;> first |rfl| exact ⟨rfl,rfl,rfl⟩
  · rw [wa,ua]
    decide


end Monsky.Ternary
end

-- Construct
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ}

private def basal (z : V 3) : Endo 3 where
  toFun x := x 0 • z
  map_add' x y := add_smul (x 0) (y 0) z
  map_smul' r x := (smul_smul r (x 0) z).symm

private theorem basal_unit (z : V 3) : basal z Ternary.e0 = z := one_smul K z

theorem baseOdd (tri : ∀ i j, j ≤ i → F i j = 0)
    (rec1 : recurrenceAt F 1) (ph1 : Phase F 1)
    (rec3 : recurrenceAt F 3) (ph3 : Phase F 3) (hU : F 0 1 = 1) :
    ∃ C : Common F 3, Odd C 0 := by
  obtain ⟨hk,he,hd,hq,hpre,heval,hbd,hed⟩ := baseThree F tri rec1 ph1 hU
  change e F 3 = b F 3 at he
  change d F 3 = -b F 3 at hd
  have ker (x : V 3) : x ∈ N F 3 ↔ ∃ a : K, x = a • Ternary.e0 := hk x
  have h0 : Ternary.e0 ∈ N F 3 := (ker _).mpr ⟨1,(one_smul _ _).symm⟩
  have rad (x : V 3) (hx : x ∈ N F 3) : x ∈ A F 3 :=
    ⟨hx,fun y hy => hq x y hx hy⟩
  have extend (g h : Endo 3) (z : V 3) (hz : g z = h Ternary.e0)
      (x : V 3) (hx : x ∈ N F 3) : g (basal z x) = h x := by
    obtain ⟨a,rfl⟩ := (ker x).mp hx
    rw [map_smul,basal_unit,map_smul,hz,map_smul]
  obtain ⟨hX,hZ,hT,hY⟩ := hpre Ternary.e0 h0
  let C : Common F 3 := {
    pos := by decide
    tri := tri
    recu := rec3
    phase := ph3
    kd := by rw [hd,LinearMap.ker_neg]
    ke := by rw [he]
    sym := fun x hx y hy => (hq x y hx hy).trans (hq y x hy hx).symm
    X := basal (baseX Ternary.e0)
    Z := basal (baseZ Ternary.e0)
    T := basal (baseT Ternary.e0)
    Y := basal (baseY Ternary.e0)
    J := basal (baseY Ternary.e0) - basal (baseT Ternary.e0)
    hx := fun x hx => extend _ _ _ hX x hx.1
    hz := fun x hx => extend _ _ _ hZ x hx.1
    ht := fun x hx => extend _ _ _ hT x hx.1
    hy := fun x hx => extend _ _ _ hY x hx.1
    hj := fun x hx => by
      simp only [LinearMap.sub_apply,map_sub,diff]
      exact congrArg₂ (· - ·) (extend _ _ _ hY x hx) (extend _ _ _ hT x hx) }
  have zeroL (x : V 3) : ell F 3 x = 0 := by
    rw [ell,he,hd]
    funext i
    change -b F 3 x i - b F 3 x i - b F 3 x i = 0
    have h3 : (3 : K) = 0 := by decide
    linear_combination -(b F 3 x i) * h3
  have supp (x y : V 3) : Supp F 3 x y := by
    intro a z _ _
    rw [he,hd,LinearMap.neg_apply,add_neg_cancel,map_zero]
    exact ⟨rfl,rfl⟩
  have ca (a : K) : cut (a • Ternary.e0) 0 := by
    intro t ht
    fin_cases t <;> simp [Ternary.e0] at ht ⊢
  have va (a : K) : atC (a • Ternary.e0) 0 = a := by simp [atC,Ternary.e0]
  refine ⟨C,rfl,rad,?_,?_,?_⟩
  · intro i
    exact ⟨1 • Ternary.e0,(ker _).mpr ⟨1,rfl⟩,ca 1,va 1⟩
  · intro x hx hn
    obtain ⟨a,rfl⟩ := (ker x).mp hx
    refine ⟨0,ca a,?_⟩
    change atC (a • Ternary.e0) 0 ≠ 0
    rw [va]
    exact fun h => hn (by rw [h,zero_smul])
  · intro i x y hx hy
    obtain ⟨a,rfl⟩ := (ker x).mp hx.1
    obtain ⟨z,rfl⟩ := (ker y).mp hy.1
    change OddPair C _ _ (atC (a • Ternary.e0) 0 * atC (z • Ternary.e0) 0)
    rw [va,va]
    refine ⟨?_,?_,?_,supp _ _,.inl (zeroL _)⟩
    all_goals simp only [beta,alpha,delta,C,map_smul,LinearMap.smul_apply,basal_unit,smul_eq_mul]
    · rw [heval.1]; ring
    · rw [heval.2.1]; ring
    · rw [heval.2.2]; ring


private theorem extendPre (S : Submodule K (V p)) (g h : Endo p)
    (f : S →ₗ[K] V p) (hf : ∀ x : S, g (f x) = h x.1) :
    ∃ f' : Endo p, ∀ x ∈ S, g (f' x) = h x := by
  obtain ⟨f',he⟩ := f.exists_extend
  refine ⟨f',fun x hx => ?_⟩
  have ht : f' x = f ⟨x,hx⟩ := LinearMap.congr_fun he ⟨x,hx⟩
  rw [ht]
  exact hf ⟨x,hx⟩

private theorem makeCommon (hp : 0 < p) (tri : ∀ i j, j ≤ i → F i j = 0)
    (rec' : recurrenceAt F p) (phase' : Phase F p)
    (hd : (d F p).ker = N F p) (he : (e F p).ker = N F p)
    (hs : ∀ x ∈ N F p, ∀ y ∈ N F p, Q F p x y = Q F p y x) :
    Nonempty (Common F p) := by
  obtain ⟨X,Z,T,Y,J,hx,hz,ht,hy,hj⟩ := coefficient_preimages F phase' hd he hs
  obtain ⟨X',hx'⟩ := extendPre _ _ _ X hx
  obtain ⟨Z',hz'⟩ := extendPre _ _ _ Z hz
  obtain ⟨T',ht'⟩ := extendPre _ _ _ T ht
  obtain ⟨Y',hy'⟩ := extendPre _ _ _ Y hy
  obtain ⟨J',hj'⟩ := extendPre _ _ _ J hj
  exact ⟨⟨hp,tri,rec',phase',hd,he,hs,X',Z',T',Y',J',
    fun x h => hx' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => hz' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => ht' x (mem_coefficientRadicalSubmodule.mpr h),
    fun x h => hy' x (mem_coefficientRadicalSubmodule.mpr h),hj'⟩⟩

variable (C : Common F p)

/-- On the new kernel only two blocks contribute. Their cross terms are adjoint. -/
private theorem nextSym (nd : ND C) (x : V (3*p)) (hx : x ∈ N F (3*p))
    (y : V (3*p)) (hy : y ∈ N F (3*p)) : Q F (3*p) x y = Q F (3*p) y x := by
  obtain ⟨xz,xm,_⟩ := (step C nd x).mp hx
  obtain ⟨yz,ym,_⟩ := (step C nd y).mp hy
  unfold Q
  simp only [pb,u0 C,u1 C,u2 C,xz,yz,kb xm.1,kb ym.1,map_zero,zero_add,add_zero,
    map_add,LinearMap.add_apply]
  rw [adjU,adjU,adjD C,ps (vectorBlock x 0) (d F p (vectorBlock y 0)),
    ps (vectorBlock x 0) (w F p (vectorBlock y 1)),
    ps (vectorBlock y 0) (w F p (vectorBlock x 1))]
  abel

theorem nextCommon (nd : ND C) (rec' : recurrenceAt F (3*p)) (phase' : Phase F (3*p)) :
    Nonempty (Common F (3*p)) := by
  have h := coefficient_kernel_step F C.tri C.pos C.recu C.phase C.kd C.ke C.sym
    C.X C.Y C.hx C.hy nd
  refine makeCommon (Nat.mul_pos (by decide) C.pos) C.tri rec' phase' ?_ ?_ (nextSym C nd)
  · ext x
    exact (h x).2.1.trans (h x).1.symm
  · ext x
    exact (h x).2.2.trans (h x).1.symm

end Monsky.Assembly
end

-- Extra
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}

variable (h : Odd C l) {i : Idx l} {x y : V p}
  (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
include h hx hy

private theorem opp {a z : V p} (ha : Pre F p x a) (hz : Pre F p y z) :
    P p a (e F p z) = -P p a (d F p z) := by
  have ht := ((h.pair i x y hx hy).2.2.2.1 a z ha hz).2
  rw [map_add] at ht
  exact eq_neg_of_add_eq_zero_left ht

private theorem xu_w :
    P p (C.X x) (u F p y) = 0 ∧
    P p (C.X x) (w F p y) = atC x (deg l i) * atC y (deg l i.rev) :=
  ⟨(h.signs hx hy).1, (h.signs hx hy).2.1⟩

private theorem y_eval :
    P p (C.Y x) (u F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p (C.Y x) (e F p (C.X y)) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p (C.T x) (e F p (C.X y)) = 0 ∧
    P p (C.X x) (e F p (C.X y)) = 0 := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have hx' : Flag F p l i.rev.rev x := by rwa [Fin.rev_rev]
  have ht := (h.pair i.rev y x hy hx').2.1
  have hs := xu_w h hy hx'
  rw [Fin.rev_rev, mul_comm] at ht hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← C.ht y ay, ← adjD C, C.hy x ax, ps]
    exact ht
  · rw [opp h hx hy (Or.inr (Or.inr (Or.inr (C.hy x ax)))) (Or.inl (C.hx y ay)),
         ← adjD C, C.hy x ax, ps, hs.2]
  · rw [opp h hx hy (Or.inr (Or.inr (Or.inl (C.ht x ax)))) (Or.inl (C.hx y ay)),
         ← adjD C, C.ht x ax, ps, hs.1, neg_zero]
  · rw [← adjB F, C.hx x ax, ps, hs.1]

-- Evaluate the E term without choosing any inverse of D on LX.
-- When LXy = 0, the middle preimage differs from a sum of named
-- preimages only by a kernel vector.
private theorem suppN {c n : V p} (hc : Flag F p l i.rev c)
    (hd : d F p n = -u F p y - w F p c ∨
      (d F p n = e F p (C.X y) - w F p c ∧ ell F p (C.X y) = 0)) :
    P p (e F p (C.X x)) n = - P p (C.X x) (d F p n) := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have ac := h.rad _ hc.1
  have ht {z m : V p} (hz : Flag F p l i.rev z) (hm : Pre F p z m) :
      P p (C.X x) (b F p m) = -P p (C.X x) (d F p m) := by
    have hh := ((h.pair i x z hx hz).2.2.2.1 _ m (Or.inl (C.hx x ax)) hm).1
    rw [map_add] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hT := ht hy (Or.inr (Or.inr (Or.inl (C.ht y ay))))
  have hY := ht hc (Or.inr (Or.inr (Or.inr (C.hy c ac))))
  have hX := ht hy (Or.inl (C.hx y ay))
  have same (m : V p) (eqd : d F p n = d F p m) : b F p n = b F p m := by
    have hk : n - m ∈ (d F p).ker := by rw [LinearMap.mem_ker, map_sub, eqd, sub_self]
    rw [C.kd] at hk
    have hh := kb hk
    rwa [map_sub, sub_eq_zero] at hh
  rw [adjE F]
  rcases hd with hd | ⟨hd, he⟩
  · have eqd : d F p n = d F p (-C.T y - C.Y c) := by
      rw [map_sub, map_neg, C.ht y ay, C.hy c ac, hd]
    rw [same _ eqd, eqd]
    simp only [map_sub, map_neg, hT, hY]
    abel
  · change d F p (C.X y) - b F p (C.X y) - e F p (C.X y) = 0 at he
    rw [sub_eq_zero, C.hx y ay] at he
    have eqd : d F p n = d F p (C.X y - C.T y - C.Y c) := by
      rw [map_sub, map_sub, C.ht y ay, C.hy c ac, hd, he]
    rw [same _ eqd, eqd]
    simp only [map_sub, hT, hY, hX]
    abel

private theorem g_value {c n : V p} (hc : Flag F p l i.rev c)
    (hc' : atC c (deg l i.rev) = atC y (deg l i.rev))
    (hd : d F p n = -u F p y - w F p c) :
    -P p (C.X x) (u F p c) - P p (e F p (C.X x)) n =
      -(atC x (deg l i) * atC y (deg l i.rev)) := by
  rw [suppN h hx hy hc (Or.inl hd), hd, map_sub, map_neg,
    (xu_w h hx hy).1, (xu_w h hx hc).1, (xu_w h hx hc).2, hc']
  abel

private theorem h_value {c n : V p} (hc : Flag F p l i.rev c)
    (hc' : atC c (deg l i.rev) = -atC y (deg l i.rev))
    (hd : d F p n = e F p (C.X y) - w F p c) :
    -P p (C.X x) (u F p c) - P p (e F p (C.X x)) n =
      atC x (deg l i) * atC y (deg l i.rev) := by
  have ax := h.rad _ hx.1
  rw [(xu_w h hx hc).1, neg_zero, zero_sub]
  rcases (h.pair i x y hx hy).2.2.2.2 with he | he
  · change d F p (C.X x) - b F p (C.X x) - e F p (C.X x) = 0 at he
    rw [sub_eq_zero, C.hx x ax, ← C.ht x ax] at he
    have ha := (h.pair i x c hx hc).2.1
    unfold alpha at ha
    rw [← he, map_sub, LinearMap.sub_apply, adjD C, adjD C, hd, map_sub, map_sub,
      (y_eval h hx hy).2.2.2, (y_eval h hx hy).2.2.1, (xu_w h hx hc).2, ha, hc']
    have h3 : (3 : K) = 0 := by decide
    linear_combination -(atC x (deg l i) * atC y (deg l i.rev)) * h3
  · rw [suppN h hx hy hc (Or.inr ⟨hd,he⟩), hd, map_sub,
      (y_eval h hx hy).2.2.2, (xu_w h hx hc).2, hc', mul_neg]
    abel

omit h hx hy

private theorem source (C : Common F p) {t : V (3*p)} {a s : V p}
    (ht : d F (3*p) t = pack a s 0) :
    vectorBlock t 2 ∈ N F p ∧
    d F p (vectorBlock t 1) = -s - w F p (vectorBlock t 2) ∧
    ∀ z ∈ N F p, P p (vectorBlock t 1) (w F p z) = -P p a z := by
  have hc : vectorBlock t 2 ∈ N F p := by
    rw [← C.ke, LinearMap.mem_ker, ← neg_eq_zero, ← d2 C, ht, pack2]
  refine ⟨hc, ?_, ?_⟩
  · have hm := d1 C t
    rw [ht, pack1, kb hc, zero_sub] at hm
    rw [hm]
    abel
  · intro z hz
    have ha := d0 C t
    rw [ht, pack0, kd C hc, add_zero] at ha
    rw [ha, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
      map_sub, LinearMap.sub_apply, adjB F, adjE F, adjU F, ke C hz, kb hz, map_zero, map_zero]
    abel

private theorem betaTop (h : Odd C l) {n c s a z : V p} (hc : c ∈ N F p)
    (hn : d F p n = -s - w F p c)
    (ha : ∀ z ∈ N F p, P p n (w F p z) = -P p a z) (hz : z ∈ N F p) :
    beta C c z = -P p (C.Y z) s + P p a z := by
  have hw : w F p c = -s - d F p n := by rw [hn]; abel
  unfold beta
  rw [← C.hy z (h.rad _ hz), ← adjD C, C.hy c (h.rad _ hc), hw, ps, map_sub, map_neg,
    ← adjD C, C.hy z (h.rad _ hz), ps (w F p z), ha z hz]
  abel

private theorem diffLift (C : Common F p) {x : V p} (hx : x ∈ N F p) :
    diff F (3*p) (lift C x) = pack (-w F p (C.X x)) (-e F p (C.X x)) 0 := by
  apply blocks_ext <;>
    simp only [diff, LinearMap.sub_apply, vb_sub, w0 C, w1 C, w2 C, u0 C, u1 C, u2 C,
      lift, pack0, pack1, pack2, map_neg, map_zero, kb hx] <;> abel

private theorem wOld (C : Common F p) {y : V p} (hy : y ∈ N F p) :
    w F (3*p) (old y) = pack (w F p y) (u F p y) 0 := by
  rw [wpack C]
  simp only [old, pack0, pack1, ke C hy, kd C hy, map_zero, zero_add]

private theorem diffValue (C : Common F p) {x : V p} (hx : x ∈ N F p) (t : V (3*p)) :
    P (3*p) (diff F (3*p) (lift C x)) t =
      -P p (C.X x) (u F p (vectorBlock t 2)) - P p (e F p (C.X x)) (vectorBlock t 1) := by
  rw [diffLift C hx, pb, pack0, pack1, pack2, map_neg, LinearMap.neg_apply,
    map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply, adjW F]
  abel

/-- Mixed difference-source pairing on the active by radical rectangle. -/
theorem extraG (h : Odd C l) (C' : Common F (3*p)) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigG C' (lift C x) (old y) = -(atC x (deg l i) * atC y (deg l i.rev)) := by
  have ht := C'.hy _ (old_rad C h.nd hy.1)
  obtain ⟨hc, hn, ha⟩ := source C (ht.trans (wOld C hy.1))
  have H := h.detect (beta C) h.betaGood (i := i.rev) hc (atC y (deg l i.rev)) (by
    intro z hz
    rw [Fin.rev_rev] at hz ⊢
    have hyz : P p (w F p y) z = 0 := by
      rw [adjW F, ps]
      exact (h.rad z hz.1).2 _ hy.1
    rw [betaTop h hc hn ha hz.1, hyz, add_zero, (y_eval h hz hy).1, neg_neg, mul_comm])
  unfold bigG
  rw [← ht, ← adjD C', C'.hj _ (lift_mem C h.nd (h.rad _ hx.1)), diffValue C hx.1]
  exact g_value h hx hy H.1 H.2 hn

/-- Difference-difference pairing on the active by active rectangle. -/
theorem extraH (h : Odd C l) (C' : Common F (3*p)) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigH C' (lift C x) (lift C y) = atC x (deg l i) * atC y (deg l i.rev) := by
  have ht := C'.hj _ (lift_mem C h.nd (h.rad _ hy.1))
  obtain ⟨hc, hn, ha⟩ := source C (ht.trans (diffLift C hy.1))
  have H := h.detect (beta C) h.betaGood (i := i.rev) hc (-atC y (deg l i.rev)) (by
    intro z hz
    have hyz := (xu_w h hy hz).1
    rw [Fin.rev_rev] at hz ⊢
    rw [betaTop h hc hn ha hz.1, map_neg, neg_neg, map_neg, LinearMap.neg_apply, adjW F,
      hyz, neg_zero, add_zero, (y_eval h hz hy).2.1, neg_mul, mul_comm])
  rw [neg_neg] at hn
  unfold bigH
  rw [← ht, ← adjD C', C'.hj _ (lift_mem C h.nd (h.rad _ hx.1)), diffValue C hx.1]
  exact h_value h hx hy H.1 H.2 hn

end Monsky.Assembly
end

-- OldPairs
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ} (C : Common F p) (C' : Common F (3*p))

theorem old_r_beta {k r n : V p} (hk : k ∈ N F p) (hr : r ∈ A F p)
    (hn : d F p n = diff F p k - w F p r)
    (hw : ∀ l ∈ N F p, P p n (w F p l) = 0)
    (a : V p) (ha : a ∈ A F p) : beta C r a = bigG C k a := by
  have h := hw a ha.1
  rw [← C.hy a ha, ← adjD C, hn, ← C.hj k hk, ← C.hy r hr, map_sub,
    LinearMap.sub_apply, adjD C, adjD C, C.hy a ha] at h
  exact (sub_eq_zero.mp h).symm

private theorem old_r_delta {k r n l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p)
    (hn : d F p n = diff F p k - w F p r)
    (hw : P p n (w F p l) = 0) :
    P p n (u F p l) = -bigH C k l + bigG C l r := by
  have h : P p n (diff F p l) = bigH C k l - bigG C l r := by
    unfold bigH bigG
    rw [← C.hj l hl, ← adjD C, hn, ← C.hj k hk, map_sub, LinearMap.sub_apply,
      adjD C, ps (w F p r)]
  rw [diff, LinearMap.sub_apply, map_sub, hw] at h
  linear_combination -h

include C in
theorem old_r_rad {k c n : V p} (hk : k ∈ N F p) (hc : c ∈ N F p)
    (hn : d F p n = -(u F p k) - w F p c) : c + k ∈ A F p := by
  refine ⟨(N F p).add_mem hc hk, fun l hl => ?_⟩
  have hd : d F p l = 0 := LinearMap.mem_ker.mp (by rwa [C.kd])
  have h := adjD C n l
  rw [hn, hd, map_zero, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
    ps (w F p c), ← adjU] at h
  change -(Q F p k l) - Q F p l c = 0 at h
  rw [C.sym l hl c hc] at h
  change P p (u F p (c + k)) l = 0
  rw [map_add, map_add, LinearMap.add_apply]
  change Q F p c l + Q F p k l = 0
  linear_combination -h

include C in
theorem old_U {k : V p} (hk : k ∈ N F p) :
    u F (3*p) (old k) = pack 0 (u F p k) 0 := by
  apply blocks_ext <;> simp only [old,pack0,pack1,pack2,map_zero,add_zero, u0 C, u1 C, u2 C, kd C hk]

include C in
theorem old_W {k : V p} (hk : k ∈ N F p) :
    w F (3*p) (old k) = pack (w F p k) (u F p k) 0 := by
  apply blocks_ext <;> simp only [old,pack0,pack1,pack2,map_zero,zero_add,add_zero, w0 C, w1 C, w2 C, kd C hk, ke C hk]

include C in
theorem old_Diff {k : V p} (hk : k ∈ N F p) :
    diff F (3*p) (old k) = old (w F p k) := by
  rw [diff, LinearMap.sub_apply, old_W C hk, old_U C hk]
  apply blocks_ext <;> simp [old]

include C in
theorem old_top {k : V p} (hk : k ∈ N F p) {a : V (3*p)} (ha : Pre F (3*p) (old k) a) :
    vectorBlock a 2 ∈ N F p := by
  rw [← C.ke, LinearMap.mem_ker]
  rcases ha with h | h | h | h <;>
    have h' := congrArg (fun z => vectorBlock z 2) h <;>
    simpa only [old_U C hk, old_W C hk, b2 C, d2 C, pack2, neg_eq_zero] using h'

theorem old_T (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ∃ t n c, C'.T (old k) = pack t n c ∧ c+k ∈ A F p ∧
      d F p n = diff F p k - w F p (c+k) ∧
      (∀ l ∈ N F p, P p n (w F p l) = 0) ∧ b F p t = e F p n - u F p n := by
  let a := C'.T (old k)
  let t := vectorBlock a 0
  let n := vectorBlock a 1
  let c := vectorBlock a 2
  have ha : d F (3*p) a = u F (3*p) (old k) := C'.ht _ (old_rad C nd hk)
  have hc : c ∈ N F p := old_top C hk (.inr (.inr (.inl ha)))
  have hT : a = pack t n c := by apply blocks_ext <;> simp [t,n,c]
  rw [hT, old_U C hk] at ha
  have hn : d F p n = -(u F p k) - w F p c := by
    have h1 := congrArg (fun z => vectorBlock z 1) ha
    simp only [d1 C, pack1, pack2, kb hc, zero_sub] at h1
    rw [← h1]
    abel
  have ht : b F p t = e F p n - u F p n := by
    have h0 := congrArg (fun z => vectorBlock z 0) ha
    simp only [d0 C, pack0, pack1, pack2, kd C hc, add_zero] at h0
    exact neg_add_eq_zero.mp h0
  refine ⟨t, n, c, hT, old_r_rad C hk hc hn, ?_, ?_, ht⟩
  · rw [hn, diff, LinearMap.sub_apply, map_add]
    abel
  · intro l hl
    have h := adjB F t l
    rw [ht, map_sub, LinearMap.sub_apply, adjE, adjU, kb hl, ke C hl] at h
    simpa only [map_zero, zero_sub, neg_eq_zero] using h

theorem old_T_zero (nd : ND C) {k : V p} (hk : k ∈ N F p)
    (hG : ∀ a ∈ A F p, bigG C k a = 0) :
    ∃ t n, C'.T (old k) = pack t n (-k) ∧ d F p n = diff F p k ∧
      (∀ l ∈ N F p, P p n (w F p l) = 0) ∧ b F p t = e F p n - u F p n := by
  obtain ⟨t,n,c,hT,hr,hn,hw,ht⟩ := old_T C C' nd hk
  have h := nd _ hr (fun a ha => (old_r_beta C hk hr hn hw a ha).trans (hG a ha))
  rw [h, map_zero, sub_zero] at hn
  rw [eq_neg_of_add_eq_zero_left h] at hT
  exact ⟨t,n,hT,hn,hw,ht⟩

theorem old_r (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ∃ r ∈ A F p, (∀ a ∈ A F p, beta C r a = bigG C k a) ∧
      ∀ l ∈ N F p, delta C' (old k) (old l) = -bigH C k l + bigG C l r := by
  obtain ⟨t,n,c,hT,hr,hn,hw,_⟩ := old_T C C' nd hk
  refine ⟨c+k, hr, old_r_beta C hk hr hn hw, fun l hl => ?_⟩
  simp only [delta, hT, old_U C hl, pb, pack0, pack1, pack2, map_zero, zero_add, add_zero]
  exact old_r_delta C hk hl hn (hw l hl)

theorem old_alpha (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    alpha C' (old k) (old l) = delta C' (old k) (old l) - Q F p k l := by
  obtain ⟨t,n,c,hT,hr,_⟩ := old_T C C' nd hk
  have h : P p (u F p (c+k)) l = 0 := hr.2 l hl
  rw [map_add, map_add, LinearMap.add_apply, adjU] at h
  simp only [alpha, delta, hT, old_U C hl, old_W C hl, pb, pack0, pack1, pack2, map_zero, zero_add, add_zero,Q]
  linear_combination h

include C in
theorem old_J_aux {k s : V p} (hk : k ∈ N F p) (hs : b F p s = -diff F p k) :
    d F (3*p) (pack s (-k) 0) = diff F (3*p) (old k) := by
  rw [old_Diff C hk]
  apply blocks_ext <;> simp only [d0 C, d1 C, d2 C, old, pack0,pack1,pack2, map_neg,
    map_zero, ke C hk, kd C hk, hs, diff, LinearMap.sub_apply] <;> abel

include C in
theorem old_J {k : V p} (hk : k ∈ N F p) :
    ∃ s, d F (3*p) (pack s (-k) 0) = diff F (3*p) (old k) := by
  obtain ⟨hb,hd,_⟩ := coefficient_range_common F C.phase C.kd C.ke
  have hh : -diff F p k ∈ (b F p).range := by
    rw [hb, ← hd]
    exact ⟨-C.J k, by rw [map_neg, C.hj k hk]⟩
  obtain ⟨s, hs⟩ := hh
  exact ⟨s, old_J_aux C hk hs⟩

theorem old_bigG (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    bigG C' (old k) (old l) = -Q F p k l := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigG, ← C'.hy _ (old_rad C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hy _ (old_rad C nd hl), old_W C hl, pb]
  simp only [pack0,pack1,pack2,map_zero,LinearMap.zero_apply,map_neg,LinearMap.neg_apply,
    add_zero, zero_add]
  rw [ps]
  exact congrArg Neg.neg (C.sym l hl k hk)

theorem old_bigH (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    bigH C' (old k) (old l) = 0 := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigH, ← C'.hj _ (old_mem C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hj _ (old_mem C nd hl), old_Diff C hl, pb]
  simp only [old,pack0,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero]

theorem old_bigH_lift (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ A F p) :
    bigH C' (old k) (lift C l) = 0 := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigH, ← C'.hj _ (lift_mem C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hj _ (lift_mem C nd hl), pb]
  simp only [diff,LinearMap.sub_apply,vb_sub, w2 C,w1 C,u2 C,u1 C,lift,pack0,pack1,pack2,
    kb hl.1, map_zero,LinearMap.zero_apply,add_zero,zero_add,sub_self,add_sub_cancel_right]
  rw [← adjB, map_neg (b F p), kb hk, neg_zero, map_zero, LinearMap.zero_apply]

theorem old_beta (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    beta C' (old k) (old l) = delta C' (old k) (old l) + Q F p k l := by
  have hk' := old_rad C nd hk
  have hl' := old_rad C nd hl
  have hg : bigG C' (old k) (old l) = beta C' (old k) (old l) - alpha C' (old k) (old l) := by
    unfold bigG beta alpha
    rw [← C'.hy _ hl', ← adjD C', C'.hj _ hk'.1, diff, LinearMap.sub_apply,
      ← C'.hy _ hk', ← C'.ht _ hk', map_sub, LinearMap.sub_apply, adjD C', adjD C']
  rw [old_bigG C C' nd hk hl, old_alpha C C' nd hk hl] at hg
  have h3 : (3 : K) = 0 := by decide
  linear_combination -hg - (Q F p k l) * h3

include C in
theorem bd_top {a : V (3*p)} (ha : vectorBlock a 2 ∈ N F p) :
    b F (3*p) a + d F (3*p) a = old (e F p (vectorBlock a 1)) := by
  apply blocks_ext <;> simp only [vb_add,old,pack0,pack1,pack2,b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,
    kb ha,kd C ha] <;> abel

include C in
private theorem bd_top_pair {a c : V (3*p)} (ha : vectorBlock a 2 ∈ N F p)
    (hc : vectorBlock c 2 ∈ N F p) : P (3*p) a (b F (3*p) c + d F (3*p) c) = 0 := by
  rw [bd_top C hc, pb]
  simp only [old,pack0,pack1,pack2,map_zero,zero_add,← adjB,kb ha,LinearMap.zero_apply]

include C' in
theorem old_supp (_nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    Supp F (3*p) (old k) (old l) := by
  intro a c ha hc
  have hx := old_top C hk ha
  have hy := old_top C hl hc
  refine ⟨bd_top_pair C hx hy, ?_⟩
  rw [map_add, ← adjB, ← adjD C', ps (b F (3*p) a), ps (d F (3*p) a), ← map_add]
  exact bd_top_pair C hy hx

include C in
theorem ell_top {a : V (3*p)} (ha : vectorBlock a 2 ∈ N F p) :
    ell F (3*p) a = 0 := by
  have h3 : (3 : K) = 0 := by decide
  apply blocks_ext <;> simp only [ell,LinearMap.sub_apply,vb_sub,vb_zero,
    b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,e0 C,e1 C,e2 C,kd C ha,kb ha,ke C ha]
  · funext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
    linear_combination -(b F p (vectorBlock a 0) i + u F p (vectorBlock a 1) i)*h3
  · funext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
    linear_combination -(d F p (vectorBlock a 1) i + w F p (vectorBlock a 2) i)*h3
  · abel

theorem old_ell (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ell F (3*p) (C'.X (old k)) = 0 :=
  ell_top C (old_top C hk (.inl (C'.hx _ (old_rad C nd hk))))

end Monsky.Assembly
end

-- OddEven
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}

private theorem oddG (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigG C x y = -(atC x (deg l i) * atC y (deg l i.rev)) := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have hg : bigG C x y = beta C x y - alpha C x y := by
    unfold bigG beta alpha
    rw [← C.hy _ ay, ← adjD C, ← adjD C, ← adjD C, C.hj _ hx.1, C.hy _ ax, C.ht _ ax,
      diff, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  rw [hg, (h.pair _ _ _ hx hy).1, (h.pair _ _ _ hx hy).2.1]
  have h3 : (3 : K) = 0 := by decide
  linear_combination (atC x (deg l i) * atC y (deg l i.rev)) * h3

private theorem oddH (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) : bigH C x y = 0 := by
  have hu : P p (C.J x) (u F p y) = alpha C y x - delta C y x := by
    rw [← C.ht _ (h.rad _ hy.1), ← adjD C, C.hj _ hx.1, ps, diff,
      LinearMap.sub_apply, map_sub]
    rfl
  unfold bigH diff
  rw [LinearMap.sub_apply, map_sub, hu]
  change bigG C x y - _ = 0
  rw [oddG h hx hy, (h.flipped hx hy).2.1, (h.flipped hx hy).2.2.1, sub_zero, sub_self]

/-- The active summand detects its own coefficients through the old gamma pairing. -/
private theorem radEven (h : Odd C l) (z : V (3*p)) (hz : z ∈ A F (3*p)) :
    ∃ x ∈ N F p, z = old x := by
  obtain ⟨x,hx,y,hy,rfl⟩ := decomp C h.nd hz.1
  have h0 : y = 0 := by
    apply h.nonzero h.gammaGood hy.1
    intro t ht
    have at' := h.rad _ ht
    have hk := lift_mem C h.nd at'
    have qa := hz.2 _ hk
    have qb := (old_rad C h.nd hx).2 _ hk
    change P (3*p) (u F (3*p) (old x + lift C y)) (lift C t) = 0 at qa
    change P (3*p) (u F (3*p) (old x)) (lift C t) = 0 at qb
    rw [map_add, map_add, LinearMap.add_apply, qb, zero_add] at qa
    rw [← Qlift C hy at']
    exact qa
  exact ⟨x, hx, by rw [h0, lift_zero, add_zero]⟩

private theorem evenBeta (h : Odd C l) (C' : Common F (3*p)) :
    Reads F p l (fun x y => beta C' (old x) (old y)) := by
  intro i x y hx hy
  have q0 : Q F p x y = 0 := (h.rad _ hx.1).2 _ hy.1
  obtain ⟨r,hr,hrb,hrd⟩ := old_r C C' h.nd hx.1
  have hc := h.detect (beta C) h.betaGood (i := i) hr.1 (-atC x (deg l i)) (by
    intro z hz
    rw [hrb z (h.rad _ hz.1), oddG h hx hz, neg_mul])
  have hg := oddG h hy (show Flag F p l i.rev.rev r by simpa only [Fin.rev_rev] using hc.1)
  rw [Fin.rev_rev, hc.2, mul_neg, neg_neg, mul_comm] at hg
  change beta C' (old x) (old y) = _
  rw [old_beta C C' h.nd hx.1 hy.1, q0, add_zero, hrd y hy.1, oddH h hx hy,
    neg_zero, zero_add, hg]

/-- Transfer the odd-scale induction hypotheses to the next even scale. -/
theorem oddEven (h : Odd C l) (C' : Common F (3*p)) : Even C C' l := by
  refine ⟨h, radEven h, ?_, evenBeta h C', ?_, ?_, fun _ _ _ => extraG h C',
    fun _ _ _ => extraH h C'⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,rfl⟩ := radEven h y hy
    have q0 : Q F p a b₁ = 0 := (h.rad _ ha).2 _ hb
    rw [old_alpha C C' h.nd ha hb, old_beta C C' h.nd ha hb, q0, sub_zero, add_zero]
    exact ⟨rfl, rfl, old_supp C C' h.nd ha hb⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,rfl⟩ := radEven h y hy
    have q0 : Q F p a b₁ = 0 := (h.rad _ ha).2 _ hb
    rw [old_bigG C C' h.nd ha hb, q0, neg_zero]
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,c,hc,rfl⟩ := decomp C h.nd hy
    unfold bigH
    rw [map_add, map_add]
    change bigH C' (old a) (old b₁) + bigH C' (old a) (lift C c) = 0
    rw [old_bigH C C' h.nd ha hb, old_bigH_lift C C' h.nd ha hc, add_zero]
end Monsky.Assembly
end

-- Central
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem odd_of_delta (nd : ND C) {x y : V p}
    (hx : x ∈ N F p) (hy : y ∈ N F p) {v : K}
    (hq : Q F p x y = v) (hd : delta C' (old x) (old y) = 0) :
    OddPair C' (old x) (old y) v := by
  refine ⟨?_, ?_, hd, old_supp C C' nd hx hy, .inl (old_ell C C' nd hx)⟩
  · rw [old_beta C C' nd hx hy, hd, hq, zero_add]
  · rw [old_alpha C C' nd hx hy, hd, hq, zero_sub]

theorem oldNull (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {x y : V (3*p)} (hx : x ∈ A F (3*p)) (hy : y ∈ N F (3*p)) :
    OddPair C'' (old x) (old y) 0 ∧ OddPair C'' (old y) (old x) 0 := by
  obtain ⟨r,hr,hb,hd⟩ := old_r C' C'' he.nd hx.1
  have h0 := he.nd r hr (fun a ha => (hb a ha).trans (he.g0 x hx a ha))
  have hxy : delta C'' (old x) (old y) = 0 := by
    rw [hd y hy, he.h0 x hx y hy, h0,bigG,map_zero,map_zero,neg_zero,add_zero]
  have hyx : delta C'' (old y) (old x) = 0 := by
    unfold delta
    rw [← C''.ht _ (old_rad C' he.nd hx.1), ← adjD C'', C''.ht _ (old_rad C' he.nd hy), ps]
    exact hxy
  have hq : Q F (3*p) x y = 0 := hx.2 y hy
  exact ⟨odd_of_delta he.nd hx.1 hy hq hxy,
    odd_of_delta he.nd hy hx.1 ((C'.sym y hy x hx.1).trans hq) hyx⟩

theorem center (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C'' (old (lift C x)) (old (lift C y)) (atC x (deg l i)*atC y (deg l i.rev)) := by
  have ax := he.prev.rad x hx.1
  have ay := he.prev.rad y hy.1
  have kx := lift_mem C he.prev.nd ax
  have ky := lift_mem C he.prev.nd ay
  refine odd_of_delta he.nd kx ky ((Qlift C ax ay).trans (he.prev.gammaGood i x y hx hy)) ?_
  obtain ⟨r,hr,hb,hd⟩ := old_r C' C'' he.nd kx
  obtain ⟨z,hz,rfl⟩ := he.rad r hr
  have read : ∀ a, Flag F p l i.rev a →
      beta C' (old z) (old a) = -atC x (deg l i) * atC a (deg l i.rev) := by
    intro a ha
    rw [hb _ (old_rad C he.prev.nd ha.1), he.gg i x a hx ha, neg_mul]
  obtain ⟨fz,az⟩ := he.prev.detect _ he.pair hz _ read
  have hg := he.gg i.rev y z hy (by simpa only [Fin.rev_rev] using fz)
  rw [Fin.rev_rev, az] at hg
  have hh : bigH C' (lift C x) (lift C y) = atC x (deg l i)*atC y (deg l i.rev) :=
    he.hh i x y hx hy
  rw [hd _ ky, hh, hg, mul_neg, neg_neg, mul_comm (atC y _), neg_add_cancel]

end Monsky.Assembly
end

-- Outer
section
namespace MonskySchur

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (p : V →ₗ[R] V →ₗ[R] R) (B D E U W : V →ₗ[R] V)

/-- Even-to-odd. Here b,v denote b_k,b_l, X is X_l, C is C_l.
The two zero tests follow from orthogonality to both U K and W K. -/
theorem outer_rectangle
    (hs : ∀ x y, p x y = p y x)
    (hb : ∀ x y, p (B x) y = p x (E y))
    (hu : ∀ x y, p (U x) y = p x (W y))
    (t b v X C : V) (ht : B t = E b - U b) (hc : C = -E X - E v)
    (hx : p b (B X) = 0) (hv : p (E b) v = 0) :
    p t C - p b (U X) = -p (W b - U b) X + p (U b) v := by
  have he : p (E b) X = 0 := by rw [hs, ← hb, hs, hx]
  have hw : p b (U X) = p (W b) X := by rw [hs, hu, hs]
  rw [hc, map_sub, map_neg, ← hb, ← hb, ht, hw]
  simp only [map_sub, LinearMap.sub_apply, he, hv]
  ring

/-- Reversal pairing of the three components of Δ_ev(a,d,0) with (s,n,c),
and of U_ev(a,d,0) with (v,w,0). Use coefficients at the previous odd scale. -/
theorem outer_blocks
    (hs : ∀ x y, p x y = p y x)
    (hb : ∀ x y, p (B x) y = p x (E y))
    (hu : ∀ x y, p (U x) y = p x (W y))
    (a d v w s n c : V) (hd : B d = 0) :
    (p (W a) c + p (E a) n + p (-B d) s = p a (U c + B n)) ∧
    (p (D a + (B d + W d)) v + p (U a) w =
      p (D a + W d) v + p a (W w)) := by
  have hw : p (W a) c = p a (U c) := by rw [hs, ← hu, hs]
  have he : p (E a) n = p a (B n) := by rw [hs, ← hb, hs]
  constructor
  · simp only [hd, hw, he, neg_zero, map_zero, LinearMap.zero_apply, add_zero, map_add]
  · rw [hd, zero_add, hu]

/-- An entry of the weak anti-triangle. Here μ is 0 before the anti-diagonal
and 1 on it (the cancellation in fact holds for any μ). The hypotheses
are Gram tests on elementary sources and the two supplementary vanishings.
No value for either of the two outer-block pairings is assumed. -/
theorem outer_entry
    (a v d w c n k l : V) (μ : R)
    (hn : D n = U l - W c)
    (ha : B a = -W k - U d)
    (hsn : p a (B n + D n) = 0)
    (hsa : p (B a + D a) v = 0)
    (huc : p a (U c) = μ)
    (hul : p a (U l) = -μ)
    (hwc : p a (W c) = -μ)
    (hwk : p (W k) v = μ)
    (hud : p (U d) v = 0) (hwd : p (W d) v = 0) (hww : p a (W w) = 0) :
    p a (U c + B n) = μ ∧
    p (D a + W d) v + p a (W w) = μ ∧
    -p a (U c + B n) + (p (D a + W d) v + p a (W w)) = 0 := by
  have hleft : p a (U c + B n) = μ := by
    rw [hn, map_add, map_sub, hul, hwc, sub_self, add_zero] at hsn
    rw [map_add, huc, hsn, add_zero]
  have hright : p (D a + W d) v + p a (W w) = μ := by
    rw [ha] at hsa
    simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, hwk, hud, sub_zero] at hsa
    simp only [map_add, LinearMap.add_apply, hwd, hww, add_zero]
    linear_combination hsa
  exact ⟨hleft, hright, by rw [hleft, hright, neg_add_cancel]⟩

end MonskySchur
end

-- Correction
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} (h : Odd C l)
  {i : Idx l} {x y t a : V p}


include h in
private theorem paired_back (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C y x (atC x (deg l i) * atC y (deg l i.rev)) := by
  simpa only [Fin.rev_rev, mul_comm] using
    h.pair i.rev y x hy (by rwa [Fin.rev_rev])

include h in
private theorem preZ_tests (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    (ha : b F p a = w F p x) :
    P p a (u F p y) = (atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (w F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (d F p (C.X y)) = P p a (w F p y) := by
  have hr := h.rad y hy.1
  have hp := paired_back h hx hy
  have hpa : Pre F p x a := .inr (.inl ha)
  have ht := (hp.2.2.2.1 (C.T y) a (.inr (.inr (.inl (C.ht y hr)))) hpa).1
  have hw := (hp.2.2.2.1 (C.Y y) a (.inr (.inr (.inr (C.hy y hr)))) hpa).1
  have hd := ((h.pair i x y hx hy).2.2.2.1 a (C.X y) hpa (.inl (C.hx y hr))).1
  rw [map_add, ha, ← adjD C, C.ht y hr, ps (u F p y)] at ht
  rw [map_add, ha, ← adjD C, C.hy y hr, ps (w F p y)] at hw
  rw [map_add, C.hx y hr] at hd
  have ha' := hp.2.1
  have hb' := hp.1
  unfold alpha at ha'
  unfold beta at hb'
  rw [ha'] at ht
  rw [hb'] at hw
  exact ⟨by linear_combination ht, by linear_combination hw,
    by linear_combination hd - ht - hw⟩

private def CRep (F : Arr) (p l : ℕ) (i : Idx l) (a x t : V p) :=
  Flag F p l i x ∧ Flag F p l i t ∧ atC t (deg l i) = 0 ∧
  b F p a = -w F p x - u F p t

include h in
private theorem crep_pre (hr : CRep F p l i a x t) :
    b F p (-a - C.X t) = w F p x := by
  rw [map_sub, map_neg, C.hx _ (h.rad _ hr.2.1.1), hr.2.2.2]
  abel

include h in
private theorem crep_supp (hr : CRep F p l i a x t) (hy : Flag F p l i.rev y)
    {z : V p} (hz : Pre F p y z) :
    P p a (b F p z + d F p z) = 0 ∧ P p z (b F p a + d F p a) = 0 := by
  have hZ : Pre F p x (-a - C.X t) := .inr (.inl (crep_pre h hr))
  have hX : Pre F p t (C.X t) := .inl (C.hx _ (h.rad _ hr.2.1.1))
  have h₁ := ((h.pair i _ _ hr.1 hy).2.2.2.1 _ _ hZ hz).1
  have h₂ := ((h.pair i _ _ hr.2.1 hy).2.2.2.1 _ _ hX hz).1
  have h₃ := ((paired_back h hr.1 hy).2.2.2.1 _ _ hz hZ).1
  have h₄ := ((paired_back h hr.2.1 hy).2.2.2.1 _ _ hz hX).1
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h₂, sub_zero] at h₁
  simp only [map_add, map_sub, map_neg] at h₃ h₄
  exact ⟨neg_eq_zero.mp h₁, by rw [map_add]; linear_combination -h₃ - h₄⟩

include h in
private theorem crep_tests (hr : CRep F p l i a x t) (hy : Flag F p l i.rev y) :
    P p a (u F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (w F p y) = atC x (deg l i) * atC y (deg l i.rev) := by
  have hr' := h.rad y hy.1
  have ht := (crep_supp h hr hy (.inr (.inr (.inl (C.ht y hr'))))).2
  have hw := (crep_supp h hr hy (.inr (.inr (.inr (C.hy y hr'))))).2
  have hp := paired_back h hr.1 hy
  have h₁ := hp.2.1
  have h₂ := hp.1
  have h₃ := (paired_back h hr.2.1 hy).2.2.1
  have h₄ := (h.pair i _ _ hr.2.1 hy).2.1
  unfold alpha at h₁ h₄
  unfold beta at h₂
  unfold delta at h₃
  rw [hr.2.2.1, zero_mul, neg_zero, ← C.hy y hr', ← adjD C, C.ht _ (h.rad _ hr.2.1.1), ps] at h₄
  rw [map_add, hr.2.2.2, map_sub, map_neg, ← adjD C, C.ht y hr', ps (u F p y), h₁, h₃] at ht
  rw [map_add, hr.2.2.2, map_sub, map_neg, ← adjD C, C.hy y hr', ps (w F p y), h₂, h₄] at hw
  exact ⟨by linear_combination ht, by linear_combination hw⟩

include h in
private theorem correction_scalar {v s c n : V p}
    (hr : CRep F p l i a x t) (hl : CRep F p l i.rev v y s)
    (hc : Flag F p l i.rev c) (hc' : atC c (deg l i.rev) = -atC y (deg l i.rev))
    (hn : d F p n = u F p y - w F p c) :
    let μ := atC x (deg l i) * atC y (deg l i.rev)
    P p a (u F p c + b F p n) = μ ∧
    P p (d F p a + w F p t) v + P p a (w F p s) = μ := by
  have hcY := C.hy c (h.rad c hc.1)
  have hyT : d F p (n + C.Y c) = u F p y := by rw [map_add, hn, hcY, sub_add_cancel]
  have h₁ := (crep_supp h hr hl.1 (.inr (.inr (.inl hyT)))).1
  have h₂ := (crep_supp h hr hc (.inr (.inr (.inr hcY)))).1
  have hsn : P p a (b F p n + d F p n) = 0 := by
    simp only [map_add] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  have h₃ := (crep_supp h hr hl.1 (.inr (.inl (crep_pre h hl)))).2
  have h₄ := (crep_supp h hr hl.2.1 (.inl (C.hx s (h.rad s hl.2.1.1)))).2
  have hsa : P p (b F p a + d F p a) v = 0 := by
    rw [ps]
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h₄, sub_zero] at h₃
    exact neg_eq_zero.mp h₃
  have huc := crep_tests h hr hc
  rw [hc', mul_neg, neg_neg] at huc
  have hwk := (crep_tests h hl (y := x) (by rw [Fin.rev_rev]; exact hr.1)).2
  rw [Fin.rev_rev, ps, mul_comm] at hwk
  have hwd := crep_tests h hl (y := t) (by rw [Fin.rev_rev]; exact hr.2.1)
  rw [Fin.rev_rev, hr.2.2.1, mul_zero, neg_zero] at hwd
  have hww := (crep_tests h hr hl.2.1).2
  rw [hl.2.2.1, mul_zero] at hww
  have eqs := MonskySchur.outer_entry (P p) (b F p) (d F p) (u F p) (w F p)
    a v t s c n x y _ hn hr.2.2.2 hsn hsa huc.1 (crep_tests h hr hl.1).1 huc.2 hwk
    ((ps _ _).trans hwd.1) ((ps _ _).trans hwd.2) hww
  exact ⟨eqs.1,eqs.2.1⟩


include h in
private theorem correction_base (C' : Common F (3*p)) (nd : ND C)
    (hx : Flag F p l i x) {bk : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0) :
    let a := vectorBlock bk 0
    let t := vectorBlock bk 1
    vectorBlock bk 2 = 0 ∧ t ∈ N F p ∧ b F p a = -w F p x - u F p t ∧
    ∀ y, Flag F p l i.rev y → gamma C t y = 0 := by
  have hz := C.hz x (h.rad x hx.1)
  have hk : bk + old (C.Z x) ∈ N F (3*p) := by
    rw [← C'.kd, LinearMap.mem_ker, map_add, dk]
    apply blocks_ext <;>
      simp only [diff,LinearMap.sub_apply,vb_sub,vb_add,vb_zero,d0 C,d1 C,d2 C,u0 C,u1 C,u2 C,
        w0 C,w1 C,w2 C,old,pack0,pack1,pack2,map_zero,ke C hx.1,hz] <;> abel
  obtain ⟨h2,ht,ha⟩ := (step C nd _).mp hk
  simp only [old, vb_add, pack0,pack1,pack2,add_zero] at h2 ht ha
  have ha' := kb ha
  rw [map_add, map_add, hz, C.hx _ ht] at ha'
  have he : b F p (vectorBlock bk 0) = -w F p x - u F p (vectorBlock bk 1) := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
    rw [add_right_comm]
    exact ha'
  refine ⟨h2,ht.1,he,?_⟩
  intro y hy
  have hpre : b F p (-vectorBlock bk 0 - C.X (vectorBlock bk 1)) = w F p x := by
    rw [map_sub, map_neg, he, C.hx _ ht]
    abel
  have hval := (preZ_tests h hx hy hpre).2.2
  have hq := qk _ (lift_mem C nd (h.rad _ hy.1))
  unfold Q at hq
  rw [pb,u0 C,u1 C,u2 C] at hq
  simp only [lift,pack0,pack1,pack2,kb ht.1,h2,map_zero,add_zero,zero_add,
    map_neg,map_add,LinearMap.add_apply,adjU,adjD C] at hq
  simp only [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply] at hval
  unfold gamma
  linear_combination hq - hval

include h in
private theorem correction_X (C' : Common F (3*p)) (nd : ND C)
    (hx : Flag F p l i x) :
    let X := C'.X (old x)
    let c := vectorBlock X 2
    c ∈ N F p ∧ d F p (vectorBlock X 1) = u F p x - w F p c ∧
    ∀ y, Flag F p l i.rev y → beta C c y = -atC x (deg l i) * atC y (deg l i.rev) := by
  let X := C'.X (old x)
  have hpre : b F (3*p) X = u F (3*p) (old x) := C'.hx _ (old_rad C nd hx.1)
  have hc : vectorBlock X 2 ∈ N F p := by
    rw [← C.ke, LinearMap.mem_ker, ← b2 C, hpre, u2 C]
    simp only [old,pack0,pack1,pack2,map_zero,kd C hx.1,add_zero]
  have hn : d F p (vectorBlock X 1) = u F p x - w F p (vectorBlock X 2) := by
    have hh := b1 C X
    rw [hpre,u1 C,old,pack0,kb hc,zero_add] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  refine ⟨hc, hn, ?_⟩
  intro y hy
  have hh := b0 C X
  rw [hpre,u0 C] at hh
  have hr := congrArg (fun z : V p => P p z y) hh
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, adjB,ke C hy.1,
    adjU,zero_add] at hr
  rw [← C.hy y (h.rad _ hy.1), ← adjD C, hn, ← C.hy _ (h.rad _ hc),
    ← C.ht _ (h.rad _ hx.1),map_sub,LinearMap.sub_apply,adjD C,adjD C,C.hy y (h.rad _ hy.1)] at hr
  change 0 = alpha C x y - beta C (vectorBlock X 2) y at hr
  rw [(h.pair i x y hx hy).2.1, ← neg_mul] at hr
  exact (sub_eq_zero.mp hr.symm).symm

include h in
private theorem correction_rep (C' : Common F (3*p))
    (hx : Flag F p l i x) {bk : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0) :
    vectorBlock bk 2 = 0 ∧ CRep F p l i (vectorBlock bk 0) x (vectorBlock bk 1) := by
  obtain ⟨h2,ht,ha,read⟩ := correction_base h C' h.nd hx dk qk
  obtain ⟨hc,hv⟩ := h.detect (gamma C) h.gammaGood (i := i) ht 0
    (fun z hz => by rw [read z hz,zero_mul])
  exact ⟨h2,hx,hc,hv,ha⟩

/-- Both outer corrections have the same leading coefficient. This holds for
every orthogonal solution of the two difference equations. -/
theorem correction_values (h : Odd C l) (C' : Common F (3*p))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    {bk bl : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0)
    (dl : d F (3*p) bl = diff F (3*p) (old y))
    (ql : ∀ z ∈ N F (3*p), Q F (3*p) bl z = 0) :
    let μ := atC x (deg l i) * atC y (deg l i.rev)
    P (3*p) (diff F (3*p) bk) (C'.X (old y)) = μ ∧
    P (3*p) (u F (3*p) bk) bl = μ := by
  obtain ⟨h₂,hr⟩ := correction_rep h C' hx dk qk
  obtain ⟨_,hl⟩ := correction_rep h C' hy dl ql
  obtain ⟨hc,hn,read⟩ := correction_X h C' h.nd hy
  obtain ⟨hc₁,hc₂⟩ := h.detect (beta C) h.betaGood hc _ read
  obtain ⟨hk,hj⟩ := correction_scalar h hr hl hc₁ hc₂ hn
  have hb := kb hr.2.1.1
  constructor
  · rw [pb]
    simp only [diff,LinearMap.sub_apply,vb_sub,u0 C,u1 C,u2 C,w0 C,w1 C,w2 C,h₂,hb,
      map_zero,zero_add,add_zero,sub_zero,sub_self,add_sub_cancel_right,LinearMap.zero_apply,
      adjW,adjE]
    rwa [map_add] at hk
  · rw [pb,u0 C,u1 C,u2 C,h₂,hb,adjU]
    simp only [map_zero,LinearMap.zero_apply,zero_add,add_zero]
    rwa [add_comm] at hj

theorem correction_equal (h : Odd C l) (C' : Common F (3*p))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    {bk bl : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0)
    (dl : d F (3*p) bl = diff F (3*p) (old y))
    (ql : ∀ z ∈ N F (3*p), Q F (3*p) bl z = 0) :
    P (3*p) (diff F (3*p) bk) (C'.X (old y)) = P (3*p) (u F (3*p) bk) bl := by
  obtain ⟨a,b⟩ := correction_values h C' hx hy dk qk dl ql
  exact a.trans b.symm
end Monsky.Assembly
end

-- Cross
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} (C : Common F p) (C' : Common F (3*p))

private theorem cross_forms {x y a : V p} {v : K}
    (hx : x ∈ A F p) (hy : y ∈ A F p)
    (ha : d F p a = diff F p x)
    (hd : delta C x y = 0)
    (ht : P p (C.T x) (diff F p y) = -v)
    (hu : P p a (u F p y) = -v)
    (hw : P p a (w F p y) = -v)
    (hs : Supp F p x y) (hs' : Supp F p y x)
    (he : ell F p (C.X x) = 0) :
    OddPair C x y v ∧ OddPair C y x v := by
  have flip (r s : V p) : P p r (d F p s) = P p s (d F p r) := by
    rw [← adjD C, ps]
  have hyx : d F p (C.Y x) = d F p (C.T x + a) := by
    rw [C.hy x hx, map_add, C.ht x hx, ha, diff, LinearMap.sub_apply]
    abel
  have haux (r : V p) : P p (C.Y x) (d F p r) =
      P p (C.T x) (d F p r) + P p a (d F p r) := by
    rw [← adjD C, hyx, adjD C, map_add, LinearMap.add_apply]
  have ha₁ : alpha C x y = -v := by
    unfold delta at hd
    rw [diff, LinearMap.sub_apply, map_sub, hd, sub_zero] at ht
    exact ht
  have hb₁ : beta C x y = v := by
    unfold beta
    rw [← C.hy y hy, haux, C.hy y hy, hw]
    change alpha C x y + -v = v
    rw [ha₁]
    have hh : (3 : K) = 0 := by decide
    linear_combination -v * hh
  have ha₂ : alpha C y x = -v := by
    unfold alpha
    rw [← C.hy x hx, flip, haux, C.ht y hy, hu]
    change delta C x y + -v = -v
    rw [hd, zero_add]
  have hb₂ : beta C y x = v := by
    unfold beta
    rw [← C.hy x hx, flip, C.hy y hy]
    exact hb₁
  have hd₂ : delta C y x = 0 := by
    unfold delta
    rw [← C.ht x hx, flip, C.ht y hy]
    exact hd
  exact ⟨⟨hb₁, ha₁, hd, hs, Or.inl he⟩, ⟨hb₂, ha₂, hd₂, hs', Or.inr he⟩⟩

include C in
private theorem cross_test (a c : V (3*p)) (hn : vectorBlock a 2 ∈ N F p)
    (hm : P p (e F p (vectorBlock a 1)) (vectorBlock c 2) = 0) :
    P (3*p) a (b F (3*p) c + d F (3*p) c) = 0 ∧
    P (3*p) a (e F (3*p) c + d F (3*p) c) = 0 := by
  have h₁ : P p (vectorBlock a 2) (e F p (vectorBlock c 1)) = 0 := by
    rw [← adjB, kb hn, map_zero, LinearMap.zero_apply]
  have h₂ : P p (vectorBlock a 2) (d F p (vectorBlock c 2)) = 0 := by
    rw [← adjD C, kd C hn, map_zero, LinearMap.zero_apply]
  rw [adjE] at hm
  constructor <;>
    simp only [pb, b0 C, b1 C, b2 C, e0 C, e1 C, e2 C, d0 C, d1 C, d2 C,
      map_add, map_sub, map_neg, h₁, h₂, hm] <;> abel

include C in
private theorem cross_flip {x y : V p} (h : Supp F p x y) : Supp F p y x := by
  intro a c ha hc
  obtain ⟨hb, he⟩ := h c a hc ha
  rw [map_add] at hb he
  constructor
  · rw [map_add, ← adjE, ← adjD C, ps (e F p a), ps (d F p a)]
    exact he
  · rw [map_add, ← adjB, ← adjD C, ps (b F p a), ps (d F p a)]
    exact hb

include C' in
/-- Four explicit preimages suffice, since the common kernel fixes the last block
and the E-image of the middle block. -/
private theorem cross_pre (nd : ND C) {k t n : V p} (hk : k ∈ N F p)
    (hd : d F p n = diff F p k) (hb : b F p n = -diff F p k)
    (he : e F p n = -diff F p k) (ht : b F p t = e F p n - u F p n)
    (a : V (3*p)) (ha : Pre F (3*p) (old k) a) :
    vectorBlock a 2 ∈ N F p ∧
    (e F p (vectorBlock a 1) = diff F p k ∨ e F p (vectorBlock a 1) = -diff F p k) := by
  have eqs : b F (3*p) (pack (n-t) (-n) k) = u F (3*p) (old k) ∧
      b F (3*p) (pack (-t) (k-n) k) = w F (3*p) (old k) ∧
      d F (3*p) (pack t n (-k)) = u F (3*p) (old k) ∧
      d F (3*p) (pack (t+n) (n-k) (-k)) = w F (3*p) (old k) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply blocks_ext <;>
      simp only [b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,u0 C,u1 C,u2 C,w0 C,w1 C,w2 C,
        old,pack0,pack1,pack2,map_sub,map_add,map_zero,map_neg,
        kb hk,kd C hk,ke C hk,ht,hd,hb,he,diff,LinearMap.sub_apply] <;> abel
  have comp (f : Endo (3*p)) (hf : f.ker = N F (3*p)) {r s v : V p}
      (hv : v ∈ N F p) (hcomp : f a = f (pack r s v)) :
      vectorBlock a 2 ∈ N F p ∧ e F p (vectorBlock a 1) = e F p s := by
    have hn : a - pack r s v ∈ N F (3*p) := by
      rw [← hf, LinearMap.mem_ker, map_sub, hcomp, sub_self]
    obtain ⟨h2,h1,_⟩ := (step C nd _).mp hn
    rw [vb_sub, pack2, sub_eq_zero] at h2
    have h1' := ke C h1.1
    rw [vb_sub,pack1,map_sub,sub_eq_zero] at h1'
    exact ⟨h2.symm ▸ hv, h1'⟩
  rcases ha with ha | ha | ha | ha
  · obtain ⟨hz,hm⟩ := comp _ rfl hk (ha.trans eqs.1.symm)
    exact ⟨hz, Or.inl (by rw [hm,map_neg,he,neg_neg])⟩
  · obtain ⟨hz,hm⟩ := comp _ rfl hk (ha.trans eqs.2.1.symm)
    exact ⟨hz, Or.inl (by rw [hm,map_sub,ke C hk,he,zero_sub,neg_neg])⟩
  · obtain ⟨hz,hm⟩ := comp _ C'.kd ((N F p).neg_mem hk) (ha.trans eqs.2.2.1.symm)
    exact ⟨hz, Or.inr (hm.trans he)⟩
  · obtain ⟨hz,hm⟩ := comp _ C'.kd ((N F p).neg_mem hk) (ha.trans eqs.2.2.2.symm)
    exact ⟨hz, Or.inr (by rw [hm,map_sub,ke C hk,sub_zero,he])⟩

include C' in
private theorem cross_middle {x : V p} (hx : x ∈ A F p) {n : V (3*p)}
    (hd : d F (3*p) n = diff F (3*p) (old x)) :
    b F (3*p) n = -diff F (3*p) (old x) ∧
    e F (3*p) n = -diff F (3*p) (old x) ∧
    b F (3*p) (old (-C.Z x)) = -diff F (3*p) (old x) := by
  let s := old (-C.Z x)
  have hs : d F (3*p) s = diff F (3*p) (old x) ∧
      b F (3*p) s = -diff F (3*p) (old x) ∧
      e F (3*p) s = -diff F (3*p) (old x) := by
    rw [old_Diff C hx.1]
    refine ⟨?_,?_,?_⟩ <;> apply blocks_ext <;>
      simp only [s,old,vb_neg,pack0,pack1,pack2,map_neg,map_zero,C.hz x hx,
        b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,e0 C,e1 C,e2 C] <;> abel
  have hn : n - s ∈ N F (3*p) := by
    rw [← C'.kd,LinearMap.mem_ker,map_sub,hd,hs.1,sub_self]
  have hb := kb hn
  have he := ke C' hn
  rw [map_sub, sub_eq_zero] at hb he
  exact ⟨hb.trans hs.2.1, he.trans hs.2.2,hs.2.1⟩

private def liftSourceTop (k : V p) := -d F p (C.X k) + w F p k

private theorem cross_lift {k : V p} (hk : k ∈ A F p) :
    u F (3*p) (lift C k) = pack 0 (-u F p (C.X k)) (liftSourceTop C k) ∧
    w F (3*p) (lift C k) =
      pack (-w F p (C.X k)) (-e F p (C.X k) - u F p (C.X k)) (liftSourceTop C k) := by
  constructor <;> apply blocks_ext <;>
    simp only [liftSourceTop,lift,pack0,pack1,pack2,kb hk.1,map_zero,map_neg,
      u0 C,u1 C,u2 C,w0 C,w1 C,w2 C] <;> abel

include C in
private theorem cross_top {y : V p} (hy : y ∈ N F p)
    (hX : vectorBlock (C'.X (old y)) 2 ∈ N F p) :
    vectorBlock (liftSourceTop C' (old y)) 2 = 0 := by
  rw [liftSourceTop,vb_add,vb_neg,d2 C,w2 C,ke C hX]
  simp only [old,pack0,pack1,kd C hy,map_zero,add_zero,neg_zero]

include C in
private theorem cross_top_pre {y : V (3*p)} (hy : y ∈ A F (3*p))
    (h2 : vectorBlock (liftSourceTop C' y) 2 = 0)
    {c : V (3*(3*p))} (hc : Pre F (3*(3*p)) (lift C' y) c) :
    vectorBlock (vectorBlock c 2) 2 ∈ N F p := by
  obtain ⟨hu,hw⟩ := cross_lift C' hy
  rw [← C.ke, LinearMap.mem_ker]
  rcases hc with hc | hc | hc | hc <;>
    have hm := congrArg (fun z => vectorBlock (vectorBlock z 2) 2) hc <;>
    simpa only [b2 C',d2 C',vb_neg,e2 C,hu,hw,pack2,h2,neg_eq_zero] using hm

private theorem cross_values {k y t n s : V p} (hk : k ∈ N F p) (hy : y ∈ A F p)
    (hb : b F p n = -diff F p k) (hs : P p s (liftSourceTop C y) = 0) :
    P (3*p) (pack t n (-k)) (diff F (3*p) (lift C y)) = P p (C.X y) (w F p k) ∧
    P (3*p) (pack s (-k) 0) (u F (3*p) (lift C y)) = P p (C.X y) (w F p k) ∧
    P (3*p) (pack s (-k) 0) (w F (3*p) (lift C y)) = P p (C.X y) (w F p k) := by
  obtain ⟨hu,hw⟩ := cross_lift C hy
  have hn : P p n (e F p (C.X y)) = -(P p (C.X y) (w F p k) - P p (C.X y) (u F p k)) := by
    rw [← adjB,hb,ps,diff,LinearMap.sub_apply,map_neg,map_sub]
  have hk₁ : P p k (e F p (C.X y)) = 0 := by rw [← adjB,kb hk,map_zero,LinearMap.zero_apply]
  have hk₂ : P p k (u F p (C.X y)) = P p (C.X y) (w F p k) := by rw [ps,adjU]
  have hk₃ : P p k (w F p (C.X y)) = P p (C.X y) (u F p k) := by rw [ps,adjW]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [diff,LinearMap.sub_apply,map_sub,hu,hw,pb,pack0,pack1,pack2,map_neg,
      map_zero,LinearMap.zero_apply,LinearMap.neg_apply,hs,hn,hk₁,hk₂,hk₃] <;> abel

private theorem cross_orth {k n z : V p} (hk : k ∈ N F p) (hz : z ∈ N F p)
    (hd : d F p n = diff F p k) (hh : bigH C k z = 0) :
    P p n (diff F p z) = 0 := by
  rw [← C.hj z hz, ← adjD C, hd, ← C.hj k hk, adjD C, C.hj z hz]
  exact hh

private theorem cross_delta {k y t n m : V p} (hy : y ∈ A F p)
    (hT : C'.T (old k) = pack t n (-k)) (ht : b F p t = e F p n - u F p n)
    (he : e F p m = -diff F p y) (hle : ell F p (C.X y) = 0)
    (hu : P p n (u F p y) = 0) (hm : P p (e F p n) m = 0)
    (hcor : P p (diff F p n) (C.X y) = P p (u F p n) m) :
    delta C' (old k) (lift C y) = 0 := by
  have hc : liftSourceTop C y = -e F p (C.X y) - e F p m := by
    rw [ell,LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero,C.hx y hy] at hle
    rw [liftSourceTop,he,diff,LinearMap.sub_apply,← hle]
    abel
  have hx : P p n (b F p (C.X y)) = 0 := by rw [C.hx y hy,hu]
  have hr := MonskySchur.outer_rectangle (P p) (b F p) (e F p) (u F p) (w F p)
    ps (adjB F) (adjU F) t n m (C.X y) (liftSourceTop C y) ht hc hx hm
  unfold delta
  rw [hT,(cross_lift C hy).1,pb]
  simp only [pack0,pack1,pack2,map_zero,map_neg,add_zero,← sub_eq_add_neg]
  rw [hr]
  change -P p (diff F p n) (C.X y) + P p (u F p n) m = 0
  rw [hcor,neg_add_cancel]

include C in
private theorem cross_supp (C'' : Common F (3*(3*p))) (nd : ND C')
    {x y : V p} {t n : V (3*p)} (hx : x ∈ A F p) (hk : old x ∈ N F (3*p))
    (hy : old y ∈ A F (3*p)) (h2 : vectorBlock (liftSourceTop C' (old y)) 2 = 0)
    (hd : d F (3*p) n = diff F (3*p) (old x))
    (ht : b F (3*p) t = e F (3*p) n - u F (3*p) n) :
    Supp F (3*(3*p)) (old (old x)) (lift C' (old y)) := by
  intro a c ha hc
  obtain ⟨hb,he,_⟩ := cross_middle C C' hx hd
  obtain ⟨hn,hm⟩ := cross_pre C' C'' nd hk hd hb he ht a ha
  have hz := cross_top_pre C C' hy h2 hc
  have hq : P p (w F p x) (vectorBlock (vectorBlock c 2) 2) = 0 := by
    rw [adjW,ps]
    exact (C.sym _ hz _ hx.1).trans (hx.2 _ hz)
  have hv : P (3*p) (diff F (3*p) (old x)) (vectorBlock c 2) = 0 := by
    rw [old_Diff C hx.1,pb]
    simp only [old,pack0,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero,hq]
  apply cross_test C' a c hn
  rcases hm with hm|hm
  · rw [hm,hv]
  · rw [hm,map_neg,LinearMap.neg_apply,hv,neg_zero]

variable {C C'}

/-- The outer two rectangles in the even-to-odd induction step. -/
theorem cross_pair (h : Odd C l) (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C'' (old (old x)) (lift C' (old y)) (atC x (deg l i) * atC y (deg l i.rev)) ∧
    OddPair C'' (lift C' (old y)) (old (old x)) (atC x (deg l i) * atC y (deg l i.rev)) := by
  have ax := old_rad C h.nd hx.1
  have ay := old_rad C h.nd hy.1
  obtain ⟨t,n,hT,hn,hw,ht⟩ := old_T_zero C' C'' he.nd ax.1 (he.g0 _ ax)
  obtain ⟨_,m,_,hm,hw',_⟩ := old_T_zero C' C'' he.nd ay.1 (he.g0 _ ay)
  obtain ⟨hb,hen,hbs⟩ := cross_middle C C' (h.rad _ hx.1) hn
  have hem := (cross_middle C C' (h.rad _ hy.1) hm).2.1
  have hcor := correction_equal h C' hx hy hn
    (fun z hz => (adjU F n z).trans (hw z hz)) hm
    (fun z hz => (adjU F m z).trans (hw' z hz))
  have hu : P (3*p) n (u F (3*p) (old y)) = 0 := by
    have hv := cross_orth C' ax.1 ay.1 hn (he.h0 _ ax _ ay.1)
    rwa [diff,LinearMap.sub_apply,map_sub,hw _ ay.1,zero_sub,neg_eq_zero] at hv
  have hn' : P (3*p) (e F (3*p) n) m = 0 := by
    rw [hen,ps,map_neg,cross_orth C' ay.1 ax.1 hm (he.h0 _ ay _ ax.1),neg_zero]
  have hd := cross_delta C' C'' ay hT ht hem (old_ell C C' h.nd hy.1) hu hn' hcor
  have h2 := cross_top C C' hy.1 (old_top C hy.1 (.inl (C'.hx _ ay)))
  have hs : P (3*p) (old (-C.Z x)) (liftSourceTop C' (old y)) = 0 := by
    rw [pb,h2]
    simp only [old,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero]
  obtain ⟨ha,hv,hwv⟩ := cross_values C' (t := t) ax.1 ay hb hs
  have hp := (he.same _ ay _ ax)
  have hsign := (signRules C' ay ax hp.2.2).2.1
  have boundary : beta C' (old x) (old y) = atC x (deg l i) * atC y (deg l i.rev) :=
    he.pair _ _ _ hx hy
  rw [hp.1,betaSym C' ay ax,boundary] at hsign
  rw [← hT] at ha
  have sup := cross_supp C C' C'' he.nd (h.rad _ hx.1) ax.1 ay h2 hn ht
  exact cross_forms C'' (old_rad C' he.nd ax.1) (he.radNext _ (lift_mem C' he.nd ay))
    (old_J_aux C' ax.1 hbs) hd (ha.trans hsign) (hv.trans hsign) (hwv.trans hsign)
    sup (cross_flip C'' sup) (old_ell C' C'' he.nd ax.1)

end Monsky.Assembly
end

-- AddPairs
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ} {C : Common F p} {x x' y y' : V p} {v v' : K}

/-- Subtract the chosen preimage on the radical summand, preserving the
operator and source used by the arbitrary preimage of the sum. -/
private theorem pre_split (C : Common F p) (hx : x ∈ A F p) {a : V p}
    (ha : Pre F p (x+x') a) :
    ∃ z z', Pre F p x z ∧ Pre F p x' z' ∧ a = z + z' := by
  rcases ha with ha | ha | ha | ha
  · refine ⟨C.X x,a-C.X x,.inl (C.hx x hx),.inl ?_,by abel⟩
    rw [map_sub,ha,C.hx x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.Z x,a-C.Z x,.inr (.inl (C.hz x hx)),.inr (.inl ?_),by abel⟩
    rw [map_sub,ha,C.hz x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.T x,a-C.T x,.inr (.inr (.inl (C.ht x hx))),.inr (.inr (.inl ?_)),by abel⟩
    rw [map_sub,ha,C.ht x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.Y x,a-C.Y x,.inr (.inr (.inr (C.hy x hx))),.inr (.inr (.inr ?_)),by abel⟩
    rw [map_sub,ha,C.hy x hx,map_add,add_sub_cancel_left]

theorem pair_add_left (hx : x ∈ A F p) (h : OddPair C x y v)
    (h' : OddPair C x' y v') : OddPair C (x+x') y (v+v') := by
  obtain ⟨hb,ha,hd,hs,he⟩ := h
  obtain ⟨hb',ha',hd',hs',he'⟩ := h'
  unfold beta at hb hb'
  unfold alpha at ha ha'
  unfold delta at hd hd'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [beta,map_add,LinearMap.add_apply,hb,hb']
  · simp only [alpha,map_add,LinearMap.add_apply,ha,ha',neg_add]
  · simp only [delta,map_add,LinearMap.add_apply,hd,hd',add_zero]
  · intro a c h₁ h₂
    obtain ⟨z,z',hz,hz',rfl⟩ := pre_split C hx h₁
    obtain ⟨hb,he⟩ := hs z c hz h₂
    obtain ⟨hb',he'⟩ := hs' z' c hz' h₂
    constructor <;> rw [map_add (P p),LinearMap.add_apply] <;>
      simp only [hb,he,hb',he',add_zero]
  · rcases he with he | he
    · rcases he' with he' | he'
      · left; rw [map_add,map_add,he,he',add_zero]
      · exact .inr he'
    · exact .inr he

theorem pair_add_right (hy : y ∈ A F p) (h : OddPair C x y v)
    (h' : OddPair C x y' v') : OddPair C x (y+y') (v+v') := by
  obtain ⟨hb,ha,hd,hs,he⟩ := h
  obtain ⟨hb',ha',hd',hs',he'⟩ := h'
  unfold beta at hb hb'
  unfold alpha at ha ha'
  unfold delta at hd hd'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [beta,map_add,hb,hb']
  · simp only [alpha,map_add,ha,ha',neg_add]
  · simp only [delta,map_add,hd,hd',add_zero]
  · intro a c h₁ h₂
    obtain ⟨z,z',hz,hz',rfl⟩ := pre_split C hy h₂
    obtain ⟨hb,he⟩ := hs a z h₁ hz
    obtain ⟨hb',he'⟩ := hs' a z' h₁ hz'
    constructor
    · rw [map_add (b F p),map_add (d F p),add_add_add_comm,map_add,hb,hb',add_zero]
    · rw [map_add (e F p),map_add (d F p),add_add_add_comm,map_add,he,he',add_zero]
  · rcases he with he | he
    · exact .inl he
    · rcases he' with he' | he'
      · exact .inl he'
      · right; rw [map_add,map_add,he,he',add_zero]

end Monsky.Assembly
end

-- PairNext
section
namespace Monsky.Assembly
open Ternary DigitOrder
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
private theorem expandOld (x y : V p) : old (x+y) = old x + old y := by
  apply blocks_ext <;> simp [old]
private theorem part0 (nd : ND C) {x : V (3*p)} (hx : x ∈ N F (3*p))
    {m : ℕ} (hm : m<p) (hc : cut x m) :
    ∃ a ∈ N F p, cut a m ∧ atC x m = atC a m ∧ x = old a := by
  obtain ⟨_,_,ha⟩ := (step C nd x).mp hx
  obtain ⟨hh,h1,h2⟩ := (cut0 x hm).mp hc
  rw [h1,map_zero,add_zero] at ha
  refine ⟨_,ha,hh,atC0 x hm,?_⟩
  apply blocks_ext <;> simp [old,h1,h2]
private theorem part1 (nd : ND C) {x : V (3*p)} (hx : x ∈ N F (3*p))
    {m : ℕ} (hm : m<p) (hc : cut x (p+m)) :
    ∃ a ∈ N F p, ∃ z ∈ A F p, cut z m ∧ atC x (p+m) = atC z m ∧ x = old a + lift C z := by
  obtain ⟨h2,hz,ha⟩ := (step C nd x).mp hx
  refine ⟨_,ha,_,hz,((cut1 x hm).mp hc).1,atC1 x hm,?_⟩
  apply blocks_ext <;> simp [old,lift,h2]

variable (he : Even C C' l) (C'' : Common F (3*(3*p)))
include he
private theorem smallDeg (i : Idx l) : deg l i < p := he.prev.size.symm ▸ degree_bound l i
private theorem outerNext (i : Idx l) (x y : V (3*(3*p)))
    (hx : x ∈ N F (3*(3*p))) (hy : y ∈ N F (3*(3*p)))
    (cx : cut x (deg l i)) (cy : cut y (3*p + deg l i.rev)) :
    OddPair C'' x y (atC x (deg l i)*atC y (3*p + deg l i.rev)) ∧
    OddPair C'' y x (atC y (3*p + deg l i.rev)*atC x (deg l i)) := by
  have hi := smallDeg he i
  have hj := smallDeg he i.rev
  obtain ⟨a,ha,ca,ea,xa⟩ := part0 he.nd hx (by omega) cx
  obtain ⟨f,hf,cf,ef,af⟩ := part0 he.prev.nd ha hi ca
  obtain ⟨t,ht,z,hz,cz,ez,yz⟩ := part1 he.nd hy (by omega) cy
  obtain ⟨g,hg,cg,eg,zg⟩ := part0 he.prev.nd hz.1 hj cz
  rw [ea,ef,ez,eg,xa,af,yz,zg]
  obtain ⟨h1,h2⟩ := cross_pair he.prev he C'' (i := i) ⟨hf,cf⟩ ⟨hg,cg⟩
  obtain ⟨s,t'⟩ := oldNull he C'' (old_rad C he.prev.nd hf) ht
  have r := old_rad C' he.nd ht
  constructor
  · simpa only [zero_add] using pair_add_right r s h1
  · rw [mul_comm (atC g _) (atC f _)]
    simpa only [zero_add] using pair_add_left r t' h2
private theorem middleNext (i : Idx l) (x y : V (3*(3*p)))
    (hx : x ∈ N F (3*(3*p))) (hy : y ∈ N F (3*(3*p)))
    (cx : cut x (p+deg l i)) (cy : cut y (p + deg l i.rev)) :
    OddPair C'' x y (atC x (p+deg l i)*atC y (p + deg l i.rev)) := by
  have hi := smallDeg he i
  have hj := smallDeg he i.rev
  obtain ⟨a,ha,ca,ea,xa⟩ := part0 he.nd hx (by omega) cx
  obtain ⟨r,hr,f,hf,cf,ef,af⟩ := part1 he.prev.nd ha hi ca
  obtain ⟨t,ht,ct,et,yt⟩ := part0 he.nd hy (by omega) cy
  obtain ⟨s,hs,g,hg,cg,eg,tg⟩ := part1 he.prev.nd ht hj ct
  rw [ea,ef,et,eg,xa,af,yt,expandOld]
  have h1 := (oldNull he C'' (old_rad C he.prev.nd hr) ht).1
  have h2 := (oldNull he C'' (old_rad C he.prev.nd hs) (lift_mem C he.prev.nd hf)).2
  have h3 := center he C'' (i := i) ⟨hf.1,cf⟩ ⟨hg.1,cg⟩
  have rr := old_rad C' he.nd (old_mem C he.prev.nd hr)
  have ss := old_rad C' he.nd (old_mem C he.prev.nd hs)
  have h4 := pair_add_right ss h2 h3
  rw [zero_add,← expandOld,← tg] at h4
  simpa only [zero_add] using pair_add_left rr h1 h4

theorem pairNext (i : Idx (l+1)) (x y : V (3*(3*p)))
    (hx : Flag F (3*(3*p)) (l+1) i x) (hy : Flag F (3*(3*p)) (l+1) i.rev y) :
    OddPair C'' x y (atC x (deg (l+1) i)*atC y (deg (l+1) i.rev)) := by
  obtain ⟨hx,cx⟩ := hx
  obtain ⟨hy,cy⟩ := hy
  have hp := he.prev.size
  have h9 : 9*9^l = 3*p := by omega
  have id (j : Idx (l+1)) : deg (l+1) j = offset (top l j)*9^l+deg l (low l j) := rfl
  rw [id] at cx cy
  rw [id i,id i.rev,top_rev,low_rev]
  rw [top_rev,low_rev] at cy
  generalize top l i = z at cx cy ⊢
  fin_cases z
  · simp [offset,h9] at cx cy ⊢
    exact (outerNext he C'' _ x y hx hy cx cy).1
  · simp [offset,←hp] at cx cy ⊢
    exact middleNext he C'' _ x y hx hy cx cy
  · simp [offset,h9] at cx cy ⊢
    simpa only [Fin.rev_rev] using
      (outerNext he C'' (low l i).rev y x hy hx cy (by simpa only [Fin.rev_rev] using cx)).2
end Monsky.Assembly
end

-- DegreeNext
section
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem degreeNext (he : Even C C' l) (n : ℕ) :
    (∃ i, deg (l+1) i = n) ↔ ∃ i, n = deg l i ∨ n = p+deg l i ∨ n = 3*p+deg l i := by
  have h : 3*p = 9 * 9^l := by rw [he.prev.size]; omega
  rw [h, he.prev.size]
  exact DigitOrder.degree_succ_iff l n

private theorem bound (he : Even C C' l) (i : Idx l) : deg l i < p :=
  lt_of_lt_of_eq (DigitOrder.degree_bound l i) he.prev.size.symm

private theorem monic_old {x : V p} {i : ℕ} (hi : i < p) (hm : monic x i) :
    monic (old x) i := by
  rw [monic0 _ hi]
  simp [old, hm]

private theorem monic_lift (C : Common F p) {x : V p} {i : ℕ} (hi : i < p) (hm : monic x i) :
    monic (lift C x) (p+i) := by
  rw [monic1 _ hi]
  simp [lift, hm]

theorem hitNext (he : Even C C' l) (i : Idx (l+1)) :
    ∃ x ∈ N F (3*(3*p)), monic x (deg (l+1) i) := by
  obtain ⟨j,hj⟩ := (degreeNext he _).mp ⟨i,rfl⟩
  obtain ⟨x,hx,hm⟩ := he.prev.hit j
  have hi := bound he j
  have hj' : deg l j < 3*p := by omega
  have hk : p+deg l j < 3*p := by omega
  have ha := old_rad C he.prev.nd hx
  rcases hj with h | h | h <;> rw [h]
  · exact ⟨old (old x),old_mem C' he.nd ha.1,monic_old hj' (monic_old hi hm)⟩
  · exact ⟨old (lift C x),old_mem C' he.nd (lift_mem C he.prev.nd (he.prev.rad x hx)),
      monic_old hk (monic_lift C hi hm)⟩
  · exact ⟨lift C' (old x),lift_mem C' he.nd ha,monic_lift C' hj' (monic_old hi hm)⟩

theorem coverNext (he : Even C C' l) (x : V (3*(3*p))) (hx : x ∈ N F (3*(3*p))) (hn : x ≠ 0) :
    ∃ i : Idx (l+1), cut x (deg (l+1) i) ∧ atC x (deg (l+1) i) ≠ 0 := by
  obtain ⟨h2,h1,h0⟩ := (step C' he.nd x).mp hx
  by_cases hm : vectorBlock x 1 = 0
  · rw [hm,map_zero,add_zero] at h0
    let y := vectorBlock x 0
    have hy : y ≠ 0 := by
      intro h
      exact hn (blocks_ext h hm h2)
    obtain ⟨g2,g1,g0⟩ := (step C he.prev.nd y).mp h0
    by_cases gm : vectorBlock y 1 = 0
    · rw [gm,map_zero,add_zero] at g0
      have gn : vectorBlock y 0 ≠ 0 := fun h => hy (blocks_ext h gm g2)
      obtain ⟨j,hc,ha⟩ := he.prev.cover _ g0 gn
      obtain ⟨i,hi⟩ := (degreeNext he (deg l j)).mpr ⟨j, .inl rfl⟩
      have hj := bound he j
      have hk : deg l j < 3*p := by omega
      refine ⟨i,?_⟩
      rw [hi,cut0 x hk,atC0 x hk]
      change (cut y _ ∧ _ ∧ _) ∧ atC y _ ≠ 0
      rw [cut0 y hj,atC0 y hj]
      exact ⟨⟨⟨hc,gm,g2⟩,hm,h2⟩,ha⟩
    · obtain ⟨j,hc,ha⟩ := he.prev.cover _ g1.1 gm
      obtain ⟨i,hi⟩ := (degreeNext he (p + deg l j)).mpr ⟨j, .inr (.inl rfl)⟩
      have hj := bound he j
      have hk : p + deg l j < 3*p := by omega
      refine ⟨i,?_⟩
      rw [hi,cut0 x hk,atC0 x hk]
      change (cut y _ ∧ _ ∧ _) ∧ atC y _ ≠ 0
      rw [cut1 y hj,atC1 y hj]
      exact ⟨⟨⟨hc,g2⟩,hm,h2⟩,ha⟩
  · obtain ⟨y,hy,heq⟩ := he.rad _ h1
    have hny : y ≠ 0 := by
      intro h
      rw [h,old_zero] at heq
      exact hm heq
    obtain ⟨j,hc,ha⟩ := he.prev.cover y hy hny
    obtain ⟨i,hi⟩ := (degreeNext he (3*p + deg l j)).mpr ⟨j,.inr (.inr rfl)⟩
    have hj := bound he j
    have hk : deg l j < 3*p := by omega
    refine ⟨i,?_⟩
    rw [hi,cut1 x hk,atC1 x hk,heq,cut0 _ hj,atC0 _ hj]
    simp [old,hc,ha,h2]
end Monsky.Assembly
end

-- EvenOdd
section
namespace Monsky.Assembly
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
theorem evenOdd (he : Even C C' l) (C'' : Common F (3*(3*p))) : Odd C'' (l+1) where
  size := by rw [he.prev.size,pow_succ]; omega
  rad := he.radNext
  hit := hitNext he
  cover := coverNext he
  pair := pairNext he C''
end Monsky.Assembly
end

-- AllStates
section
namespace Monsky.Assembly
open Ternary

/-- Carry the exponent witnessing the power of three along both transitions.
The odd state's size then identifies the windows in the base-nine indexing. -/
theorem allStates {F : Arr}
    (tri : ∀ i j, j ≤ i → F i j = 0)
    (recu : ∀ k : ℕ, recurrenceAt F (3^k))
    (phase : ∀ k : ℕ, Phase F (3^k)) (hU : F 0 1 = 1) :
    ∀ l, ∃ (C : Common F (3*9^l)) (C' : Common F (3*(3*9^l))), Even C C' l := by
  have next {p k : ℕ} (hp : p = 3^k) : 3*p = 3^(k+1) := by
    rw [hp, pow_succ']
  have advance {p k : ℕ} (hp : p = 3^k) (C : Common F p) (h : ND C) :
      Nonempty (Common F (3*p)) := by
    apply nextCommon C h
    · rw [next hp]; exact recu _
    · rw [next hp]; exact phase _
  have odd : ∀ l, ∃ (p k : ℕ) (C : Common F p), p = 3^k ∧ Odd C l := by
    intro l
    induction l with
    | zero =>
      obtain ⟨C,h⟩ := baseOdd tri (recu 0) (phase 0) (recu 1) (phase 1) hU
      exact ⟨3,1,C,rfl,h⟩
    | succ l ih =>
      obtain ⟨p,k,C,hp,h⟩ := ih
      obtain ⟨C'⟩ := advance hp C h.nd
      have he := oddEven h C'
      obtain ⟨C''⟩ := advance (next hp) C' he.nd
      exact ⟨3*(3*p),k+1+1,C'',next (next hp),evenOdd he C''⟩
  intro l
  obtain ⟨p,k,C,hp,h⟩ := odd l
  obtain ⟨C'⟩ := advance hp C h.nd
  rw [← h.size]
  exact ⟨C,C',oddEven h C'⟩

end Monsky.Assembly
end

-- Solution
section
namespace Monsky.Assembly
open Ternary
theorem officialSharp : AllSharp Ternary.coeff := by
  apply allSharp
  apply allStates coeff_zero_of_le coeff_recurrenceAt coeff_phase
  simp [Ternary.coeff, OMA.S_mo_317288.Abasis, Polynomial.coeff_X_pow]

theorem h2 : OMA.R_mo_317288_R1_rootcopy.H2 := Monsky.Bridge.h2 officialSharp
theorem h1 : OMA.R_mo_317288_R1_rootcopy.H1 := Monsky.Bridge.h1 officialSharp
end Monsky.Assembly
theorem oma_root_main_mo_317288 : type_of% @OMA.S_mo_317288.main := by
  exact OMA.R_mo_317288_R1_rootcopy.main Monsky.Assembly.h1 Monsky.Assembly.h2
end

theorem OMA.solution : OMA.R_mo_317288_R1.H2 := by
  intro n d hd
  exact (oma_root_main_mo_317288 n d hd).2.1
