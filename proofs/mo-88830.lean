import OMAStatements.S_mo_88830

open OMA.S_mo_88830

namespace OMA.P_mo_88830

open Finset Polynomial

theorem trace_phi {F : Type} [Field F] [Fintype F] (p r : ℕ) [CharP F p] (hp : p.Prime)
    (hq : Fintype.card F = p ^ r) (y : F) : absoluteTrace p r (y ^ p - y) = 0 := by
  have := Fact.mk hp
  unfold absoluteTrace
  have h1 : ∀ i ∈ range r, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := by
    intro i _
    rw [sub_pow_char_pow, ← pow_mul, ← pow_succ']
  rw [sum_congr rfl h1]
  have := Finset.sum_range_sub (fun i => y ^ (p ^ i)) r
  rw [this, pow_zero, pow_one, ← hq, FiniteField.pow_card, sub_self]

theorem fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (p r : ℕ) [CharP F p]
    (hp : p.Prime) (hq : Fintype.card F = p ^ r) (a : F) :
    (univ.filter (fun y : F => y ^ p - y = a)).card =
      if absoluteTrace p r a = 0 then p else 0 := by
  have := Fact.mk hp
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · have := Fintype.one_lt_card (α := F)
      rw [hq, h] at this
      simp at this
    · exact h
  let φ : F →+ F :=
    { toFun := fun y => y ^ p - y
      map_zero' := by simp [zero_pow hp.ne_zero]
      map_add' := fun a b => by simp only [add_pow_char]; ring }
  have hKle : (univ.filter (fun y : F => y ^ p - y = 0)).card ≤ p := by
    have := Polynomial.card_le_degree_of_subset_roots (p := (X ^ p - X : F[X]))
      (Z := univ.filter (fun y : F => y ^ p - y = 0)) ?_
    · rwa [FiniteField.X_pow_card_sub_X_natDegree_eq F hp.one_lt] at this
    · intro y hy
      rw [Finset.mem_val, Finset.mem_filter] at hy
      rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F hp.one_lt)]
      show (X ^ p - X : F[X]).eval y = 0
      simpa using hy.2
  let T : F[X] := ∑ i ∈ range r, X ^ (p ^ i)
  have hTeval : ∀ x, T.eval x = absoluteTrace p r x := by
    intro x
    simp [T, absoluteTrace, eval_finsetSum]
  have hTdeg : T.natDegree ≤ p ^ (r - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right hp.pos (by simp at hi; omega)
  have hT0 : T ≠ 0 := by
    intro h
    have := congrArg (fun P => P.coeff (p ^ (r - 1))) h
    simp only [T, finsetSum_coeff, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single (r - 1)] at this
    · simp at this
    · intro b _ hne
      rw [if_neg]
      intro heq
      exact hne ((Nat.pow_right_injective hp.two_le heq).symm)
    · intro h
      simp at h
      omega
  have hKT : (univ.filter (fun x : F => absoluteTrace p r x = 0)).card ≤ p ^ (r - 1) := by
    refine le_trans (card_le_degree_of_subset_roots ?_) hTdeg
    intro y hy
    rw [Finset.mem_val, Finset.mem_filter] at hy
    rw [mem_roots hT0]
    show T.eval y = 0
    rw [hTeval]
    exact hy.2
  set K := (univ.filter (fun y : F => y ^ p - y = 0)).card with hK
  set R := univ.image (fun y : F => y ^ p - y) with hR
  have hRT : R ⊆ univ.filter (fun x : F => absoluteTrace p r x = 0) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simp [trace_phi p r hp hq y]
  have hfib : ∀ a ∈ R, (univ.filter (fun y : F => y ^ p - y = a)).card = K := by
    intro a ha
    rw [mem_image] at ha
    obtain ⟨y, _, rfl⟩ := ha
    exact AddMonoidHom.card_fiber_eq_of_mem_range φ (x := y ^ p - y) (y := 0) ⟨y, rfl⟩
      ⟨0, map_zero φ⟩
  have hsum : Fintype.card F = R.card * K := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun y : F => y ^ p - y) (t := univ) (by simp)]
    beta_reduce
    rw [← Finset.sum_subset (subset_univ R)]
    · rw [Finset.sum_congr rfl hfib, sum_const, smul_eq_mul]
    · intro a _ ha
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ hy
      exact ha (by rw [mem_image]; exact ⟨y, mem_univ _, hy⟩)
  have hpr : p ^ r = p ^ (r - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hq, hpr] at hsum
  have hRle := card_le_card hRT
  have hRpos : 0 < R.card := by
    rcases Nat.eq_zero_or_pos R.card with h | h
    · rw [h, zero_mul] at hsum
      exact absurd hsum (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero)
    · exact h
  have h1 : R.card * K ≤ R.card * p := Nat.mul_le_mul_left _ hKle
  have h2 : R.card * p ≤ p ^ (r - 1) * p := Nat.mul_le_mul_right _ (hRle.trans hKT)
  have hKp : K = p :=
    Nat.eq_of_mul_eq_mul_left hRpos (le_antisymm h1 (h2.trans hsum.le))
  have hRc : R.card = p ^ (r - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    have := hsum.symm
    rwa [hKp] at this
  have hReq : R = univ.filter (fun x : F => absoluteTrace p r x = 0) :=
    Finset.eq_of_subset_of_card_le hRT (by rw [hRc]; exact hKT)
  split_ifs with h
  · have ha : a ∈ R := by rw [hReq]; simp [h]
    rw [hfib a ha, hKp]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    apply h
    have ha : a ∈ R := mem_image.2 ⟨y, mem_univ _, hy⟩
    have := hRT ha
    simpa using this

theorem part1 (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p] (hp : p.Prime)
    (hq : Fintype.card F = p ^ r) (f : Polynomial F) (S : Set F) :
    pointCount p f S = p * Nat.card {x : F // x ∈ S ∧ absoluteTrace p r (f.eval x) = 0} := by
  classical
  unfold pointCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, card_filter, card_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp only [hx, true_and]
    have := (card_filter _ _).symm.trans (fiber p r hp hq (f.eval x))
    convert this using 1
    split_ifs <;> simp
  · simp [hx]

theorem part2 (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p] (hp : p.Prime)
    (hp2 : p ≠ 2) (hq : Fintype.card F = p ^ r) :
    pointCount p (0 : Polynomial F) (Set.range fun x : F => x ^ 2) = p * ((p ^ r + 1) / 2) := by
  classical
  rw [part1 p r F hp hq]
  congr 1
  have h0 : absoluteTrace p r (0 : F) = 0 := by
    unfold absoluteTrace
    exact sum_eq_zero fun i _ => zero_pow (pow_ne_zero _ hp.ne_zero)
  simp only [eval_zero, h0, and_true]
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  have key : ∀ a : F, (((if IsSquare a then 1 else 0 : ℕ)) : ℤ) * 2 =
      quadraticChar F a + 1 + (if a = 0 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hs : IsSquare a
      · simp [hs, ha, (quadraticChar_one_iff_isSquare ha).2 hs]
      · simp [hs, ha, quadraticChar_neg_one_iff_not_isSquare.2 hs]
  have hs : (((univ.filter (fun a : F => IsSquare a)).card : ℕ) : ℤ) * 2 =
      Fintype.card F + 1 := by
    rw [card_filter, Nat.cast_sum, sum_mul, sum_congr rfl (fun a _ => key a), sum_add_distrib,
      sum_add_distrib, quadraticChar_sum_zero hF]
    simp
  have hc : Nat.card {x : F // x ∈ Set.range fun x : F => x ^ 2} =
      (univ.filter (fun a : F => IsSquare a)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Set.mem_range, isSquare_iff_exists_sq]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  rw [hc]
  rw [hq] at hs
  have h2 : (univ.filter (fun a : F => IsSquare a)).card * 2 = p ^ r + 1 := by
    exact_mod_cast hs
  generalize p ^ r = q at h2 ⊢
  omega

theorem zeta_unique (N : ℕ → ℕ) (Z1 Z2 : PowerSeries ℚ) (h1 : IsZeta N Z1)
    (h2 : IsZeta N Z2) : Z1 = Z2 := by
  obtain ⟨a0, ad⟩ := h1
  obtain ⟨b0, bd⟩ := h2
  have hinv : Z2 * Z2⁻¹ = 1 := PowerSeries.mul_inv_cancel Z2 (by rw [b0]; exact one_ne_zero)
  have hV : Z1 * Z2⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, PowerSeries.derivative_inv', ad, bd, PowerSeries.derivative_one]
      simp only [smul_eq_mul]
      linear_combination (-(PowerSeries.mk (fun j => (N j : ℚ)) * Z1 * Z2⁻¹)) * hinv
    · simp [a0, b0]
  linear_combination Z2 * hV - Z1 * hinv

def zc (N : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), (N k : ℚ) * zc N (n - k)) / (n + 1)
decreasing_by all_goals omega

theorem zc_isZeta (N : ℕ → ℕ) : IsZeta N (PowerSeries.mk (zc N)) := by
  constructor
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [zc]
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    rw [zc, Fin.sum_univ_eq_sum_range (fun k => (N k : ℚ) * zc N (n - k)),
      div_mul_cancel₀ _ (by positivity)]

theorem part4 (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Z : PowerSeries ℚ)
    (hZ : IsZeta (fun n => p * (((p ^ r) ^ (n + 1) + 1) / 2)) Z) :
    ((1 - PowerSeries.X) *
      (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ p * Z ^ 2 = 1 := by
  obtain ⟨h0, hd⟩ := hZ
  beta_reduce at hd
  have hodd : Odd (p ^ r) := (hp.eq_two_or_odd'.resolve_left hp2).pow
  have hN : ∀ n : ℕ, ((p * (((p ^ r) ^ (n + 1) + 1) / 2) : ℕ) : ℚ) * 2 =
      p * (((p ^ r : ℕ) : ℚ) ^ (n + 1) + 1) := by
    intro n
    have hev : Even ((p ^ r) ^ (n + 1) + 1) := (hodd.pow).add_one
    have h2 : (p * (((p ^ r) ^ (n + 1) + 1) / 2)) * 2 = p * ((p ^ r) ^ (n + 1) + 1) := by
      rw [mul_assoc, Nat.div_two_mul_two_of_even hev]
    have := congrArg (Nat.cast : ℕ → ℚ) h2
    push_cast at this ⊢
    linear_combination this
  have geom : ∀ c : ℚ,
      (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by
    intro c
    ext n
    rcases n with _ | n
    · simp
    · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ]; ring
  have geom1 : (1 - PowerSeries.X) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
    have := geom 1
    simp only [map_one, one_mul, one_pow] at this
    exact this
  have hG2 : 2 * PowerSeries.mk (fun j => ((p * (((p ^ r) ^ (j + 1) + 1) / 2) : ℕ) : ℚ)) =
      (p : PowerSeries ℚ) * (PowerSeries.C ((p ^ r : ℕ) : ℚ) *
        PowerSeries.mk (fun n => ((p ^ r : ℕ) : ℚ) ^ n) + PowerSeries.mk (fun _ => (1 : ℚ))) := by
    ext n
    rw [← map_ofNat PowerSeries.C 2, ← map_natCast PowerSeries.C p]
    simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_mk]
    have := hN n
    push_cast at this ⊢
    linear_combination this
  have hAp : ((1 - PowerSeries.X) *
      (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ p =
      ((1 - PowerSeries.X) *
      (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ (p - 1) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  apply PowerSeries.derivative.ext
  · rw [sq Z, PowerSeries.derivative_one]
    simp only [Derivation.leibniz, PowerSeries.derivative_pow, hd, map_sub,
      Derivation.map_one_eq_zero, PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul]
    linear_combination
      (2 * Z ^ 2 * PowerSeries.mk (fun j => ((p * (((p ^ r) ^ (j + 1) + 1) / 2) : ℕ) : ℚ))) * hAp +
      (((1 - PowerSeries.X) *
        (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ (p - 1) * Z ^ 2 *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X))) * hG2 +
      (((1 - PowerSeries.X) *
        (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ (p - 1) * Z ^ 2 *
        (p : PowerSeries ℚ) * (1 - PowerSeries.X) * PowerSeries.C ((p ^ r : ℕ) : ℚ)) *
        geom ((p ^ r : ℕ) : ℚ) +
      (((1 - PowerSeries.X) *
        (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ (p - 1) * Z ^ 2 *
        (p : PowerSeries ℚ) * (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) * geom1
  · simp [h0]

end OMA.P_mo_88830

open OMA.P_mo_88830 in
theorem OMA.solution : type_of% @OMA.S_mo_88830.main := by
  refine ⟨fun p r F _ _ _ hp hq f S => part1 p r F hp hq f S,
    fun p r F _ _ _ hp hp2 hq => part2 p r F hp hp2 hq,
    fun N => ⟨PowerSeries.mk (zc N), zc_isZeta N,
      fun Y hY => zeta_unique N _ _ hY (zc_isZeta N)⟩,
    fun p r hp hp2 Z hZ => part4 p r hp hp2 Z hZ⟩
