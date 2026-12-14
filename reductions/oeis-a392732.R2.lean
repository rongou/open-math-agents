import OMAStatements.S_oeis_a392732

-- Reduction oeis-a392732.R2 of OEIS A392732.
-- Credit: @balacccpbule-ux
namespace OMA.R_oeis_a392732_R2
open OMA.S_oeis_a392732

theorem order_signed_three (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) (r : ℕ) :
    orderOf (c : ZMod (2 ^ (r+4))) = 2 ^ (r+2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = 8*k+3 ∨ -c = 8*k+3 := by
    rcases hc with h | h
    · exact ⟨c/8, Or.inl (by omega)⟩
    · exact ⟨(-c)/8, Or.inr (by omega)⟩
  let a : ℤ := 8*k^2+6*k+1
  have ha : ¬ (2:ℤ) ∣ a := by dsimp [a]; omega
  have hs : c^2 = 1+8*a := by
    rcases hk with h | h
    · rw [h]; dsimp [a]; ring
    · rw [show c = -(8*k+3) by omega]; dsimp [a]; ring
  have hsq : (c : ZMod (2 ^ (r+4))) ^ 2 = 1+(2:ℕ)^3*(a:ZMod (2^(r+4))) := by
    have he := congrArg (fun z : ℤ => (z : ZMod (2^(r+4)))) hs
    push_cast at he ⊢
    norm_num at he ⊢
    exact he
  have H := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by decide) (by decide) a ha (r+1)
  rw [← hsq, orderOf_pow' _ (by decide : 2 ≠ 0)] at H
  let d := orderOf (c : ZMod (2 ^ (r+4)))
  change d / d.gcd 2 = 2^(r+1) at H
  change d = 2^(r+2)
  by_cases hd : 2 ∣ d
  · rw [Nat.gcd_eq_right hd] at H
    have hh := Nat.div_mul_cancel hd
    rw [H] at hh
    exact (by simpa [pow_succ] using hh.symm)
  · have hg : d.gcd 2 = 1 := (Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)).gcd_eq_one
    rw [hg, Nat.div_one] at H
    rw [H, pow_succ] at hd
    omega

theorem tri_no_collision (s i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j ≤ 2^s) :
    ¬ i*(i-1)/2 ≡ j*(j-1)/2 [MOD 2^s] := by
  intro he
  have he' := he.mul_right' 2
  rw [Nat.div_mul_cancel (Nat.even_mul_pred_self i).two_dvd,
      Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd] at he'
  have hprod : j*(j-1) = i*(i-1)+(j-i)*(j+i-1) := by
    zify [show 1 ≤ j by omega, show 1 ≤ i by omega, show i ≤ j by omega,
      show 1 ≤ j+i by omega]
    ring
  rw [hprod, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left] at he'
  have hpow : 2^(s+1) ∣ (j-i)*(j+i-1) := by simpa [pow_succ, Nat.mul_comm] using he'
  have hpos : 0 < j+i-1 := by omega
  have hlt : j+i-1 < 2^(s+1) := by rw [pow_succ]; omega
  have hlt' : j-i < 2^(s+1) := by rw [pow_succ]; omega
  by_cases ho : Odd (j-i)
  · have hcp := (Nat.coprime_two_left.mpr ho).pow_left (s+1)
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) (hcp.dvd_of_dvd_mul_left hpow)
  · have ho' : Odd (j+i-1) := by rw [Nat.odd_iff] at *; omega
    have hcp := (Nat.coprime_two_left.mpr ho').pow_left (s+1)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hlt') (hcp.dvd_of_dvd_mul_right hpow)

theorem separates_at_four (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) (r : ℕ) :
    Separates c (2^(r+2)) (2^(r+4)) := by
  intro i hi j hj hij he
  obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj, hj'⟩ := Finset.mem_Icc.mp hj
  have ho := order_signed_three c hc r
  have hf : IsOfFinOrder (c : ZMod (2^(r+4))) :=
    orderOf_pos_iff.mp (ho ▸ (by positivity : 0 < (2:ℕ)^(r+2)))
  have he' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr he
  push_cast at he'
  have h := hf.pow_eq_pow_iff_modEq.mp he'
  rw [ho] at h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact tri_no_collision _ _ _ hi hlt hj' h
  · exact tri_no_collision _ _ _ hj hgt hi' h.symm

/-- An exponent gap divisible by the unit-group exponent and a sufficiently
    large starting exponent give a collision for *every* integer base. -/
theorem tail_period (c : ℤ) (a b m : ℕ) (hm : 0 < m)
    (hab : a ≤ b) (hsize : m < 2^a) (hperiod : ArithmeticFunction.carmichael m ∣ b-a) :
    c^a ≡ c^b [ZMOD (m:ℤ)] := by
  rw [Int.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpm
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have he : e ≤ a := by
    have hle : 2^e ≤ p^e := Nat.pow_le_pow_left hp.two_le _
    have hle' := Nat.le_of_dvd hm hpm
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    omega
  by_cases hpc : (p:ℤ) ∣ c
  · have hpa : (p:ℤ)^e ∣ c^a := (pow_dvd_pow_of_dvd hpc e).trans (pow_dvd_pow c he)
    have hpb := hpa.trans (pow_dvd_pow c hab)
    exact_mod_cast dvd_sub hpb hpa
  · have hcop := ((Nat.prime_iff_prime_int.mp hp).irreducible.isCoprime_or_dvd c).resolve_right hpc
    have hunit : IsUnit (c : ZMod (p^e)) :=
      (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr (by exact_mod_cast (hcop.pow_left : IsCoprime ((p:ℤ)^e) c))
    obtain ⟨u, hu⟩ := hunit
    have hg := (ArithmeticFunction.carmichael_dvd hpm).trans hperiod
    obtain ⟨k, hk⟩ := hg
    have heq : (c : ZMod (p^e))^a = (c : ZMod (p^e))^b := by
      rw [← hu]
      change (↑(u^a) : ZMod (p^e)) = ↑(u^b)
      congr 1
      have hb : b = a + ArithmeticFunction.carmichael (p^e)*k := by omega
      rw [hb, pow_add, pow_mul, ArithmeticFunction.pow_carmichael, one_pow, mul_one]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    push_cast
    exact heq

def H1 : Prop := ∀ c : ℤ, 1 < |c| →
    Filter.Tendsto (fun n : ℕ => (D c n : ℝ) / n) Filter.atTop (nhds 4)

def H2 : Prop := ∀ c : ℤ, 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
    ∀ n : ℕ, c.natAbs + 1 < n → (D c n).Prime

/-- An arithmetic condition on the Carmichael function alone, independent
    of the base. The indices use the card's one-based convention. -/
def H3 : Prop := ∀ t m : ℕ, 0 < t → 0 < m → m < 2^(12*t+3) →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 2^(12*t+1) ∧
      m < 2^(i*(i-1)/2) ∧ ArithmeticFunction.carmichael m ∣ j*(j-1)/2-i*(i-1)/2

theorem exact_progression (h : H3) (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3)
    (t : ℕ) (ht : 0 < t) : D c (2^(12*t+1)) = 2^(12*t+3) := by
  have hs := separates_at_four c hc (12*t-1)
  rw [show 12*t-1+2 = 12*t+1 by omega, show 12*t-1+4 = 12*t+3 by omega] at hs
  have hmem : 2^(12*t+3) ∈ {m : ℕ | 0 < m ∧ Separates c (2^(12*t+1)) m} :=
    ⟨by positivity, hs⟩
  unfold D
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro m ⟨hm, hsep⟩
  by_contra! hlt
  obtain ⟨i,j,hi,hij,hj,hsize,hper⟩ := h t m ht hm hlt
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  exact (hsep i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
    j (Finset.mem_Icc.mpr ⟨by omega, hj⟩) hij.ne) (tail_period _ _ _ _ hm hle hsize hper)

theorem infinite_values (h : H3) (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) :
    Set.Infinite {d : ℕ | (∃ j : ℕ, d = 2^j) ∧ ∃ n : ℕ, 0 < n ∧ D c n = d} := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  refine ⟨2^(12*(k+1)+3), ⟨⟨_, rfl⟩, ⟨_, by positivity, exact_progression h c hc _ (by omega)⟩⟩, ?_⟩
  exact lt_of_le_of_lt (by omega : k ≤ 12*(k+1)+3) (Nat.lt_two_pow_self)

-- The finite exceptional-set verification below is adapted from @survexman,
-- upstream PR 162963, under the project Apache-2.0 licence.
theorem D_eq_of {c : ℤ} {n m0 : ℕ} (h0 : 0 < m0) (hs : Separates c n m0)
    (hlt : ∀ m < m0, 0 < m → ¬ Separates c n m) : D c n = m0 := by
  have hmem : m0 ∈ {m : ℕ | 0 < m ∧ Separates c n m} := ⟨h0, hs⟩
  unfold D
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨m0, hmem⟩
  rintro k ⟨hk, hsk⟩
  by_contra hcon
  exact hlt k (by omega) hk hsk

theorem good_iff {c : ℤ} {S : Finset ℕ} {n : ℕ}
    (h : ∃ m0 < 48, 0 < m0 ∧ Separates c n m0 ∧ (∀ m < m0, 0 < m → ¬ Separates c n m) ∧
      (n ∈ S ↔ ¬ m0.Prime)) :
    (n ∈ S ↔ ¬ (D c n).Prime) := by
  obtain ⟨m0, -, h0, hs, hlt, hiff⟩ := h
  rw [D_eq_of h0 hs hlt]
  exact hiff

theorem E_set (c : ℤ) (S : Finset ℕ)
    (h2 : ∀ c : ℤ, 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
      ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime)
    (hc : 1 < |c|) (h8 : ¬ c % 8 = 3)
    (h8' : ¬ (-c) % 8 = 3) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ c.natAbs + 1)
    (hchk : ∀ n ∈ Finset.Icc 1 (c.natAbs + 1), ∃ m0 < 48, 0 < m0 ∧ Separates c n m0 ∧
      (∀ m < m0, 0 < m → ¬ Separates c n m) ∧ (n ∈ S ↔ ¬ m0.Prime)) :
    E c = (S : Set ℕ) := by
  ext n
  rw [Finset.mem_coe]
  show (0 < n ∧ ¬ (D c n).Prime) ↔ n ∈ S
  constructor
  · rintro ⟨hn, hnp⟩
    by_cases hle : n ≤ c.natAbs + 1
    · exact (good_iff (hchk n (Finset.mem_Icc.mpr ⟨hn, hle⟩))).mpr hnp
    · exact absurd (h2 c hc h8 h8' n (by omega)) hnp
  · intro hn
    obtain ⟨h1, hle⟩ := hS n hn
    exact ⟨h1, (good_iff (hchk n (Finset.mem_Icc.mpr ⟨h1, hle⟩))).mp hn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a392732.main := by
  intro h1 h2 h3
  refine ⟨h1, h2, infinite_values h3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using E_set 2 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-2) {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 4 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 6 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-6) {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-4) {1, 5} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 7 {1, 2} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-7) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 8 {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-8) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 9 {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-9) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 10 {1, 3, 4, 5} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-10) {1, 3, 4} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)

end OMA.R_oeis_a392732_R2
