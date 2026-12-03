import OMAStatements.S_oeis_a282322

namespace OMA.R_oeis_a282322_R1
open OMA.S_oeis_a282322

private def continuant (u v : ℤ) : ℕ → ℕ → ℤ × ℤ
  | _, 0 => (u,v)
  | i, k+1 =>
      let a := continuant u v (i+1) k
      ((i : ℤ)*a.1 - ((i : ℤ)+1)*a.2, a.1)

private theorem invariant (u v : ℤ) (i k : ℕ) :
    ((i : ℤ)-1)*(continuant u v i k).1 -
      (i : ℤ)*((i : ℤ)-2)*(continuant u v i k).2 =
    ((i : ℤ)+k-1)*u - ((i : ℤ)+k)*((i : ℤ)+k-2)*v := by
  induction k generalizing i with
  | zero => simp [continuant]
  | succ k ih =>
    simp only [continuant, Nat.cast_succ]
    have h := ih (i+1)
    push_cast at h
    linear_combination h

private theorem first_negative (i k : ℕ) (hi : 2 ≤ i) :
    (continuant (-1) 1 i k).1 < 0 := by
  induction k generalizing i with
  | zero => simp [continuant]
  | succ k ih =>
    have hnext := ih (i+1) (by omega)
    have h := invariant (-1) 1 i (k+1)
    have hi' : (2 : ℤ) ≤ i := by exact_mod_cast hi
    have hk : (0 : ℤ) ≤ k := by positivity
    simp only [continuant, Nat.cast_succ, mul_one] at h ⊢
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi') (le_of_lt hnext),
      mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ i by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi') (le_of_lt hnext))]

private theorem fraction_real (i k : ℕ) (hi : 2 ≤ i) :
    (List.range k).foldr
      (fun (j : ℕ) (r : ℚ) => ((i : ℚ)+(j : ℚ)) - ((i : ℚ)+(j : ℚ)+1) / r) (-1 : ℚ) =
    Rat.divInt (continuant (-1) 1 i k).1 (continuant (-1) 1 i k).2 := by
  induction k generalizing i with
  | zero => simp [continuant]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [Nat.cast_zero, add_zero]
    have hshift :
        (fun (j : ℕ) (r : ℚ) => ((i : ℚ) + (j.succ : ℚ)) -
          ((i : ℚ) + (j.succ : ℚ) + 1) / r) =
        (fun (j : ℕ) (r : ℚ) => (((i+1 : ℕ) : ℚ)+(j : ℚ)) -
          (((i+1 : ℕ) : ℚ)+(j : ℚ)+1) / r) := by
      funext j r
      push_cast
      ring
    rw [hshift, ih (i+1) (by omega)]
    simp only [continuant, Rat.divInt_eq_div]
    push_cast
    have ha : ((continuant (-1) 1 (i+1) k).1 : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_lt (first_negative (i+1) k (by omega)))
    have hb : ((continuant (-1) 1 (i+1) k).2 : ℚ) ≠ 0 := by
      cases k with
      | zero => simp [continuant]
      | succ k =>
        exact_mod_cast (ne_of_lt (first_negative (i+2) k (by omega)))
    field_simp

private theorem continuant_det (i k : ℕ) :
    (i.factorial : ℤ) *
      ((continuant (-1) 1 i k).1 * (continuant 1 0 i k).2 -
        (continuant 1 0 i k).1 * (continuant (-1) 1 i k).2) =
    -((i+k).factorial : ℤ) := by
  induction k generalizing i with
  | zero => simp [continuant]
  | succ k ih =>
    have h := ih (i+1)
    rw [Nat.factorial_succ, Nat.cast_mul] at h
    simp only [continuant]
    rw [show i+(k+1) = i+1+k by omega]
    push_cast at h
    linear_combination h

private def polynomial (n : ℕ) : ℕ := n * (n-1) - 1

private theorem polynomial_cast {n : ℕ} (hn : 2 ≤ n) :
    (polynomial n : ℤ) = (n : ℤ)*((n : ℤ)-1)-1 := by
  have h : 1 ≤ n * (n-1) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  simp [polynomial, Nat.cast_sub h, Nat.cast_sub (show 1 ≤ n by omega)]

private theorem polynomial_odd {n : ℕ} (hn : 2 ≤ n) :
    (polynomial n : ℤ) % 2 = 1 := by
  rw [polynomial_cast hn, Int.sub_emod, Int.mul_emod, Int.sub_emod (n : ℤ)]
  have h := Int.emod_nonneg (n : ℤ) (by decide : (2 : ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos (n : ℤ) (by decide : (0 : ℤ) < 2)
  have hm : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  rcases hm with h₀ | h₁
  · simp [h₀]
  · simp [h₁]

private theorem raw_fraction (k : ℕ) :
    a356247 k =
      (Rat.divInt (continuant (-1) 1 2 k).2 (-(polynomial (k+2) : ℤ))).den := by
  have h := fraction_real 2 k (by decide)
  have hP : (continuant (-1) 1 2 k).1 = -(polynomial (k+2) : ℤ) := by
    have hh := invariant (-1) 1 2 k
    rw [polynomial_cast (by omega), Nat.cast_add]
    push_cast at hh ⊢
    linear_combination hh
  unfold a356247
  have hh :
      (fun (j : ℕ) (r : ℚ) => (j : ℚ) + 2 - ((j : ℚ) + 3) / r) =
      (fun (j : ℕ) (r : ℚ) => ((2 : ℕ) : ℚ) + (j : ℚ) -
        (((2 : ℕ) : ℚ) + (j : ℚ) + 1) / r) := by
    funext j r
    push_cast
    ring
  change ((((List.range k).flatMap (fun j : ℕ => [(j : ℚ)])).foldr
    (fun j r : ℚ => j+2-(j+3)/r) (-1))⁻¹).den = _
  rw [← List.map_eq_flatMap, List.foldr_map, hh, h, hP, Rat.inv_divInt]

private theorem raw_mul (k : ℕ) :
    2 * ((polynomial (k+2) : ℤ) * (continuant 1 0 2 k).2 +
      ((k : ℤ)+1) * (continuant (-1) 1 2 k).2) = ((k+2).factorial : ℤ) := by
  have h := continuant_det 2 k
  have hP := invariant (-1) 1 2 k
  have hU := invariant 1 0 2 k
  rw [polynomial_cast (by omega), Nat.cast_add]
  rw [Nat.add_comm 2 k] at h
  norm_num at h hP hU
  rw [hP, hU] at h
  linear_combination -h

private theorem polynomial_pos {n : ℕ} (hn : 2 ≤ n) : 0 < polynomial n := by
  have h : 1 ≤ n-1 := by omega
  have hh := Nat.mul_le_mul_left n h
  unfold polynomial
  omega

private theorem denominator (k : ℕ) :
    a356247 k = polynomial (k+2) / (polynomial (k+2)).gcd (k+2).factorial := by
  let P : ℕ := polynomial (k+2)
  let Q : ℤ := (continuant (-1) 1 2 k).2
  let V : ℤ := (continuant 1 0 2 k).2
  let a : ℤ := (k : ℤ)+1
  let F : ℕ := (k+2).factorial
  have hv : 2*((P:ℤ)*V+a*Q) = (F:ℤ) := raw_mul k
  have hP : (P:ℤ) = ((k:ℤ)+2)*a-1 := by
    dsimp [P, a]
    rw [polynomial_cast (by omega), Nat.cast_add]
    push_cast
    ring
  have hco : IsCoprime (P:ℤ) (2*a) :=
    (show IsCoprime (P:ℤ) (2:ℤ) from by
      refine ⟨1, -(P:ℤ)/2+1, ?_⟩
      have hodd : (P:ℤ) % 2 = 1 := polynomial_odd (by omega : 2 ≤ k+2)
      omega).mul_right ⟨-1, (k:ℤ)+2, by rw [hP]; ring⟩
  have heq : Int.gcd (-(P:ℤ)) Q = Int.gcd (P:ℤ) (F:ℤ) := by
    have common (d : ℕ) (h₁ : (d:ℤ) ∣ (P:ℤ)) :
        (d:ℤ) ∣ Q ↔ (d:ℤ) ∣ (F:ℤ) := by
      have hd : (d:ℤ) ∣ 2*((P:ℤ)*V) := (h₁.mul_right V).mul_left 2
      constructor
      · intro h₂
        rw [← hv, mul_add]
        exact dvd_add hd ((h₂.mul_left a).mul_left 2)
      · intro h₂
        have h₃ := dvd_sub h₂ hd
        rw [← hv, mul_add, add_sub_cancel_left, ← mul_assoc] at h₃
        exact (hco.of_isCoprime_of_dvd_left h₁).dvd_of_dvd_mul_left h₃
    apply Nat.dvd_antisymm
    · have h₁ : (↑(Int.gcd (-(P:ℤ)) Q) : ℤ) ∣ (P:ℤ) := by
        simpa only [dvd_neg] using Int.gcd_dvd_left (-(P:ℤ)) Q
      exact Int.dvd_gcd h₁ ((common _ h₁).mp (Int.gcd_dvd_right _ _))
    · have h₁ := Int.gcd_dvd_left (P:ℤ) (F:ℤ)
      exact Int.dvd_gcd (dvd_neg.mpr h₁)
        ((common _ h₁).mpr (Int.gcd_dvd_right _ _))
  have hnz : -(P:ℤ) ≠ 0 := by
    have hp : 0 < P := polynomial_pos (by omega : 2 ≤ k+2)
    exact neg_ne_zero.mpr (by exact_mod_cast hp.ne')
  rw [raw_fraction, Rat.den_divInt]
  change (if -(P:ℤ) = 0 then _ else _) = _
  rw [if_neg hnz, heq]
  rfl

private theorem root_cast (p n : ℕ) (hn : 2 ≤ n) :
    ((polynomial n : ℕ) : ZMod p) = (n : ZMod p)*((n : ZMod p)-1)-1 := by
  have h := congrArg (fun t : ℤ => (t : ZMod p)) (polynomial_cast hn)
  push_cast at h
  exact h

private theorem prime_range_iff_root {p : ℕ} (hp : p.Prime) :
    p ∈ Set.range a356247 ↔ ∃ t : ZMod p, t*(t-1)=1 := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨k, hk⟩
    have hd : p ∣ polynomial (k+2) := by
      rw [← hk, denominator]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    refine ⟨((k+2 : ℕ) : ZMod p), ?_⟩
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [root_cast p (k+2) (by omega), sub_eq_zero] at h
    exact h
  · rintro ⟨t, ht⟩
    let n := t.val
    have hn : (n : ZMod p) = t := ZMod.natCast_zmod_val t
    have hlt : n < p := ZMod.val_lt t
    have htwo : 2 ≤ n := by
      by_contra! hh
      have ho : n = 0 ∨ n = 1 := by omega
      rcases ho with ho | ho
      · rw [← hn, ho] at ht
        simp at ht
      · rw [← hn, ho] at ht
        simp at ht
    have hd : p ∣ polynomial n := by
      rw [← ZMod.natCast_eq_zero_iff (polynomial n) p, root_cast p n htwo, hn, ht, sub_self]
    obtain ⟨d, hd⟩ := hd
    have hpos : 0 < polynomial n := polynomial_pos htwo
    have hdpos : 0 < d := by
      by_contra! h
      simp [show d = 0 by omega] at hd
      omega
    have hle : d ≤ n := by
      have hP : polynomial n < n*n := by
        unfold polynomial
        exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) (by decide))
          (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      by_contra! h
      have := Nat.mul_le_mul (le_of_lt hlt) (le_of_lt h)
      omega
    let k := n-2
    have hnk : k+2 = n := by dsimp [k]; omega
    refine ⟨k, ?_⟩
    have hg := Nat.gcd_mul_of_coprime_of_dvd
      (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlt) (hp.dvd_factorial.mp h)))
      (Nat.dvd_factorial hdpos hle)
    rw [denominator, hnk, hd, hg, Nat.mul_div_cancel _ hdpos]

private theorem root_iff_mod_five {p : ℕ} (hp : p.Prime) :
    (∃ t : ZMod p, t*(t-1)=1) ↔ p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  rcases eq_or_ne p 2 with rfl | hp₂
  · decide
  rcases eq_or_ne p 5 with rfl | hp₅
  · decide
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp₂ (by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega)
  have hfive : ((5:ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 5 := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp hz)
    exact hp₅ ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left hp.ne_one)
  have hsquare : (∃ t : ZMod p, t*(t-1)=1) ↔ IsSquare ((5:ℤ) : ZMod p) := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨2*t-1, ?_⟩
      push_cast
      linear_combination -4*ht
    · rintro ⟨s, hs⟩
      refine ⟨(s+1)/2, ?_⟩
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4:ZMod p) = 2*2 by ring]
        exact mul_ne_zero htwo htwo
      apply (mul_right_inj' h4).mp
      push_cast at hs
      field_simp [htwo]
      linear_combination -hs
  have hrec : legendreSym p 5 = legendreSym 5 (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp₂
  rw [hsquare, ← legendreSym.eq_one_iff p hfive, hrec,
    legendreSym.mod 5 (p : ℤ), ← Int.natCast_mod, or_iff_right hp₅]
  have hlt := Nat.mod_lt p (by decide : 0 < 5)
  interval_cases p % 5 <;> decide

/-- Exact prime range of the original continued fraction. -/
theorem cf_prime_range {p : ℕ} (hp : p.Prime) :
    p ∈ Set.range a356247 ↔ p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4 :=
  (prime_range_iff_root hp).trans (root_iff_mod_five hp)

private theorem stock_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [x]; omega

private theorem stock_factor (n : ℕ) :
    x (n+1) = x n * (2 + (n+2) / Nat.gcd (x n) (n+2)) := by
  rw [x, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

private theorem value_eq (n : ℕ) :
    a135508 n = (n+2) / Nat.gcd (x n) (n+2) := by
  rw [a135508, stock_factor]
  simp [stock_pos]

private theorem stock_next (n : ℕ) : x (n+1) = x n * (a135508 n + 2) := by
  rw [stock_factor, value_eq, Nat.add_comm 2]

private theorem value_dvd (n : ℕ) : a135508 n ∣ n+2 := by
  rw [value_eq]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

private theorem stock_three (n : ℕ) (hn : 3 ≤ n) : 3 ∣ x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 3 ≤ n
    · rw [stock_next]
      exact (ih hn').mul_right _
    · have he : n = 2 := by omega
      subst n
      decide

private theorem prime_not_in_early_stock {p : ℕ} (hp : p.Prime) (n : ℕ)
    (h : n+3 < p) : ¬ p ∣ x n := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [stock_next,hp.dvd_mul]
    push Not
    refine ⟨ih (by omega), ?_⟩
    have hn : a135508 n ≤ n+2 := by rw [value_eq]; exact Nat.div_le_self _ _
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem prime_two_mod_three_occurs {p : ℕ} (hp : p.Prime)
    (hm : p % 3 = 2) (hp₅ : p ≠ 5) : p ∈ Set.range a135508 := by
  by_cases hsmall : p < 7
  · have hp₆ : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    have hp₂ : p = 2 := by have := hp.two_le; omega
    subst p
    exact ⟨0, by decide⟩
  · let k := p-4
    have hk : k+4 = p := by dsimp [k]; omega
    have hpre : ¬ p ∣ x k := prime_not_in_early_stock hp k (by omega)
    have ha : a135508 k < k+2 := by
      let g := Nat.gcd (x k) (k+2)
      have hthree : 3 ∣ g := Nat.dvd_gcd (stock_three k (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega))
      have hg : 3 ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hthree
      rw [value_eq]
      exact Nat.div_lt_self (by omega) (by change 1 < g; omega)
    have hnext : ¬ p ∣ x (k+1) := by
      rw [stock_next, hp.dvd_mul]
      push Not
      exact ⟨hpre, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hlast : ¬ p ∣ x (k+2) := by
      rw [show k+2 = (k+1)+1 by omega, stock_next, hp.dvd_mul]
      push Not
      refine ⟨hnext, ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (by omega : 0 < a135508 (k+1)+2) hd
      have hg := value_dvd (k+1)
      have hn : a135508 (k+1) ≤ k+3 := Nat.le_of_dvd (by omega) hg
      have hone : a135508 (k+1)+2 = p := by
        obtain ⟨q, e⟩ := hd
        have hq : 0 < q := by by_contra! hh; simp [show q=0 by omega] at e
        have hq' : q = 1 := by nlinarith
        simpa [hq'] using e
      have hg' : k+2 ∣ (k+2)+1 := by
        convert hg using 1 <;> omega
      have hbad := Nat.dvd_add_iff_right (dvd_refl (k+2)) |>.mpr hg'
      have := Nat.le_of_dvd (by decide : 0 < 1) hbad
      omega
    refine ⟨k+2, ?_⟩
    rw [value_eq, show k+2+2 = p by omega,
      ((hp.coprime_iff_not_dvd.mpr hlast).symm).gcd_eq_one, Nat.div_one]

/-- An upper twin prime in the surviving class is absent from A135508. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p-2).Prime → p % 30 = 13 → p ∉ Set.range a135508

/-- Other primes outside the continued-fraction prime range occur in A135508. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p % 3 = 1 → (p % 5 = 2 ∨ p % 5 = 3) →
    ¬ (p-2).Prime → p ∈ Set.range a135508

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282322.main := by
  intro h₁ h₂ p
  constructor
  · rintro ⟨hp, ht, hm⟩
    have hmod : p % 5 = 3 := by omega
    refine ⟨hp, h₁ p hp ht hm, ?_⟩
    rw [cf_prime_range hp]
    omega
  · rintro ⟨hp, hx, hy⟩
    rw [cf_prime_range hp] at hy
    have hm₀ : p % 5 ≠ 0 := by
      intro hm
      have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hm
      exact hy (Or.inl ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm)
    have hmod : p % 5 = 2 ∨ p % 5 = 3 := by omega
    refine ⟨hp, ?_⟩
    by_contra h
    apply hx
    by_cases hsmall : p ≤ 7
    · have hp' : p = 2 ∨ p = 3 ∨ p = 7 := by omega
      rcases hp' with rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨5, by decide⟩
    · have hp₃ : p % 3 ≠ 0 := by
        intro hm
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hm
        have := (Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)
        omega
      by_cases hm₃ : p % 3 = 2
      · exact prime_two_mod_three_occurs hp hm₃ (by omega)
      · have hm₁ : p % 3 = 1 := by omega
        apply h₂ p hp (by omega) hm₁ hmod
        intro ht
        have hpodd := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
        have hm : p % 30 = 7 ∨ p % 30 = 13 := by omega
        rcases hm with hm | hm
        · have hd : 5 ∣ p-2 := Nat.dvd_of_mod_eq_zero (by omega)
          have := (Nat.dvd_prime ht).mp hd |>.resolve_left (by decide)
          omega
        · exact h ⟨ht, hm⟩

end OMA.R_oeis_a282322_R1
