import OMAStatements.S_mo_388758
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_388758_R1

open OMA.S_mo_388758 (IsUniformRegular probL2Norm adjOp bilinearEdgeForm)
open scoped BigOperators ComplexConjugate

/-- Finite bilinear Cauchy–Schwarz, with its conjugate equality case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 0 < Fintype.card V → ∀ g : V → ℂ,
    probL2Norm (fun v => conj (g v)) = probL2Norm g ∧
    (∑ v, conj (g v) * g v) =
      (( (Fintype.card V : ℝ) * probL2Norm g ^ 2 : ℝ) : ℂ) ∧
    ∀ f : V → ℂ, ‖∑ v, f v * g v‖ ≤ (Fintype.card V : ℝ) * probL2Norm f * probL2Norm g

/-- A function concentrated on one edge retains a large edge sum after centering. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k d : ℕ),
    3 ≤ k → 1 ≤ d → 6 * k ^ 2 * d < Fintype.card V →
    ∀ (E : Finset (Finset V)), IsUniformRegular E k d → ∀ s ∈ E,
    let f : V → ℂ := fun v => (if v ∈ s then 1 else 0) - (k : ℂ) / Fintype.card V
    (∑ v, f v) = 0 ∧ probL2Norm f ≤ Real.sqrt ((k : ℝ) / Fintype.card V) ∧
      1 / 2 < ‖∑ e ∈ E, ∏ v ∈ e, f v‖

/-- Local AM–GM for the absolute values on a single edge. -/
def H3 : Prop :=
  ∀ (V : Type) (s : Finset V) (f : V → ℂ),
    (s.card : ℝ) * ‖∏ v ∈ s, f v‖ ≤ ∑ v ∈ s, ‖f v‖ ^ s.card

/-- Centering indicators gives the pair-count discrepancy and the indicator variance. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 0 < Fintype.card V →
    ∀ (k d : ℕ) (E : Finset (Finset V)), IsUniformRegular E k d →
    ∀ S T : Finset V,
    let n : ℝ := Fintype.card V
    let r : ℝ := ((k - 1 : ℕ) : ℝ) * d
    let f : V → ℂ := fun v => (if v ∈ S then 1 else 0) - ((S.card : ℝ) / n : ℝ)
    let g : V → ℂ := fun v => (if v ∈ T then 1 else 0) - ((T.card : ℝ) / n : ℝ)
    (∑ v, g v) = 0 ∧
    n * probL2Norm f * probL2Norm g =
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ) * (1 - S.card / n) * (1 - T.card / n)) ∧
    (∑ v, f v * adjOp E g v) =
      ((((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
        r / n * S.card * T.card : ℝ) : ℂ)

section

private theorem incidence {V A : Type} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (E : Finset (Finset V)) (w : Finset V → V → A) :
    (∑ v, ∑ e ∈ E.filter (fun e => v ∈ e), w e v) = ∑ e ∈ E, ∑ v ∈ e, w e v := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem pair_swap {V : Type} [DecidableEq V] (s : Finset V) (w : V → V → ℂ) :
    (∑ u ∈ s, ∑ v ∈ s.erase u, w u v) = ∑ v ∈ s, ∑ u ∈ s.erase v, w u v := by
  simp_rw [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u = v
  · subst u; simp
  · simp [h, Ne.symm h]

private theorem pairing {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (f g : V → ℂ) :
    (∑ u, f u * adjOp E g u) = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f u * g v := by
  simp only [adjOp, Finset.mul_sum]
  exact incidence E _

private theorem row {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k d : ℕ} (h : IsUniformRegular E k d) (a : ℂ) (u : V) :
    adjOp E (fun _ => a) u = ((k - 1 : ℕ) : ℂ) * (d : ℂ) * a := by
  unfold adjOp
  calc
    _ = ∑ _e ∈ E.filter (fun e => u ∈ e), ((k - 1 : ℕ) : ℂ) * a := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
        h.1 e (Finset.mem_filter.mp he).1, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, h.2, nsmul_eq_mul]; ring

private theorem col {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k d : ℕ} (h : IsUniformRegular E k d) (f : V → ℂ) :
    (∑ u, adjOp E f u) = ((k - 1 : ℕ) : ℂ) * (d : ℂ) * ∑ u, f u := by
  calc
    _ = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f v := by unfold adjOp; exact incidence E _
    _ = ∑ e ∈ E, ∑ v ∈ e, ∑ _u ∈ e.erase v, f v := by
      exact Finset.sum_congr rfl (fun e _ => pair_swap e (fun _ v => f v))
    _ = ∑ u, f u * adjOp E (fun _ => 1) u := by
      rw [pairing]; simp
    _ = _ := by simp_rw [row h]; simp only [mul_one, mul_comm (_ : ℂ) (((k - 1 : ℕ) : ℂ) * d), ← Finset.mul_sum]

private theorem incidence_regular {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (h : IsUniformRegular E k d) (w : V → ℝ) :
    (∑ e ∈ E, ∑ v ∈ e, w v) = (d : ℝ) * ∑ v, w v := by
  rw [← incidence E (fun _ v => w v)]
  simp_rw [Finset.sum_const, h.2, nsmul_eq_mul, ← Finset.mul_sum]

private theorem card_edges {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (h : IsUniformRegular E k d) :
    (E.card : ℝ) * k = (d : ℝ) * Fintype.card V := by
  have he := incidence_regular h (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at he
  rw [← he]
  calc
    _ = ∑ _e ∈ E, (k : ℝ) := by simp [nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl (fun e he => by rw [h.1 e he])

private theorem prob_sq {V : Type} [Fintype V] {f : V → ℂ} :
    probL2Norm f ^ 2 = (∑ v, ‖f v‖ ^ 2) / (Fintype.card V : ℝ) := by
  unfold probL2Norm
  rw [Real.sq_sqrt (by positivity)]

private theorem prob_nonneg {V : Type} [Fintype V] (f : V → ℂ) : 0 ≤ probL2Norm f :=
  Real.sqrt_nonneg _

private theorem prob_scale {V : Type} [Fintype V] (a : ℂ) (f : V → ℂ) :
    probL2Norm (fun v => a * f v) = ‖a‖ * probL2Norm f := by
  unfold probL2Norm
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem prob_pos {V : Type} [Fintype V] {f : V → ℂ} (hn : 0 < Fintype.card V)
    (hf : ∃ v, f v ≠ 0) : 0 < probL2Norm f := by
  obtain ⟨v, hv⟩ := hf
  have he : 0 < ∑ w, ‖f w‖ ^ 2 :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hv) _) <|
      Finset.single_le_sum (f := fun w => ‖f w‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  exact Real.sqrt_pos.2 (div_pos he (by exact_mod_cast hn))

private theorem half_form {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (f g : V → ℂ) :
    ‖bilinearEdgeForm E f g‖ = ‖∑ u, f u * adjOp E g u‖ / 2 := by
  rw [bilinearEdgeForm, ← pairing, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  ring

private theorem graph {V : Type} [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V)
    {d : ℕ} {E : Finset (Finset V)} (h : IsUniformRegular E 2 d) (ε : ℝ) (cs : H1) :
        ((∀ f₁ f₂ : V → ℂ, (∑ v : V, f₁ v = 0) → (∑ v : V, f₂ v = 0) →
            ‖bilinearEdgeForm E f₁ f₂‖ ≤
              (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
                probL2Norm f₁ * probL2Norm f₂) ↔
          (∀ f : V → ℂ, (∑ v : V, f v = 0) →
            probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f)) ∧
        ((∀ f : V → ℂ, (∑ v : V, f v = 0) →
            probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f) →
          ∀ (lam : ℂ) (f : V → ℂ), (∃ v : V, f v ≠ 0) → (∑ v : V, f v = 0) →
            (∀ u : V, adjOp E f u = lam * f u) → ‖lam‖ ≤ (1 - ε) * (d : ℝ)) := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  constructor
  · constructor
    · intro hb f hf
      let g := adjOp E f
      have hg : ∑ v, g v = 0 := by dsimp [g]; rw [col h, hf, mul_zero]
      have hcg : ∑ v, conj (g v) = 0 := by rw [← map_sum, hg, map_zero]
      obtain ⟨hc, he, _⟩ := cs V hn g
      have hb' := hb (fun v => conj (g v)) f hcg hf
      rw [half_form, hc] at hb'
      change ‖∑ u, conj (g u) * g u‖ / 2 ≤ _ at hb'
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb'
      by_cases hp : 0 < probL2Norm g
      · apply le_of_mul_le_mul_left _ (mul_pos hn' hp)
        convert (mul_le_mul_of_nonneg_left hb' (show (0 : ℝ) ≤ 2 by norm_num)) using 1 <;> ring
      · have hg0 : g = 0 := by
          ext u
          by_contra hu
          exact hp (prob_pos hn ⟨u, hu⟩)
        have hf0 := hb f f hf hf
        rw [half_form] at hf0
        change ‖∑ u, f u * g u‖ / 2 ≤ _ at hf0
        rw [hg0] at hf0
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, norm_zero, zero_div] at hf0
        have hgz : probL2Norm g = 0 := le_antisymm (not_lt.mp hp) (prob_nonneg _)
        change probL2Norm g ≤ _
        rw [hgz]
        by_cases hpf : 0 < probL2Norm f
        · apply nonneg_of_mul_nonneg_left _ (mul_pos hn' hpf)
          convert (mul_le_mul_of_nonneg_left hf0 (show (0 : ℝ) ≤ 2 by norm_num)) using 1 <;> ring
        · rw [le_antisymm (not_lt.mp hpf) (prob_nonneg _), mul_zero]
    · intro hs f g hf hg
      rw [half_form, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine ((cs V hn (adjOp E g)).2.2 f).trans ?_
      calc
        _ ≤ ((Fintype.card V : ℝ) * probL2Norm f) * ((1 - ε) * d * probL2Norm g) :=
          mul_le_mul_of_nonneg_left (hs g hg) (mul_nonneg hn'.le (prob_nonneg _))
        _ = _ := by ring
  · intro hs a f hne hf ha
    have he : adjOp E f = fun u => a * f u := funext ha
    have hh := hs f hf
    rw [he, prob_scale] at hh
    exact le_of_mul_le_mul_right hh (prob_pos hn hne)

private theorem small_power {k d n : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d)
    (hn : 4 * d ^ 2 * k ^ (k - 2) < n) :
    ((d : ℝ) / k) * n * Real.sqrt ((k : ℝ) / n) ^ k < 1 / 2 := by
  have hn' : (4 * (d : ℝ) ^ 2 * (k : ℝ) ^ (k - 2)) < (n : ℝ) := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ (k : ℝ) ^ (k - 2) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hdn : (k : ℝ) ≤ n := by
    have hq : (k : ℝ) ≤ (k : ℝ) ^ (k - 2) := by
      simpa using (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega) : (1 : ℝ) ≤ k) (show 1 ≤ k - 2 by omega))
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) ^ 2 - 1 by nlinarith) (sub_nonneg.mpr hp)]
  have hs : Real.sqrt ((k : ℝ) / n) ^ 2 = (k : ℝ) / n := Real.sq_sqrt (by positivity)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hk' hdn
  have hsplit (x : ℝ) : x ^ k = x ^ (k - 2) * x ^ 2 := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  have he : ((d : ℝ) / k) * n * Real.sqrt ((k : ℝ) / n) ^ k =
      (d : ℝ) * Real.sqrt ((k : ℝ) / n) ^ (k - 2) := by
    rw [hsplit, hs]
    field_simp
  rw [he]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [mul_pow, ← pow_mul, mul_comm (k - 2) 2, pow_mul, hs, div_pow]
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hnp : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      (show 1 ≤ k - 2 by omega)
  have hlast := hn'.trans_le hnp
  have hnpp : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hn0 _
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hnpp]
  linarith

private theorem complement_count {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (S : Finset V) :
    ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ Sᶜ).card : ℕ) : ℝ) =
      ∑ e ∈ E, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ _u ∈ e ∩ S, ((e \ S).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 2
      ext v
      have huS := (Finset.mem_inter.mp hu).2
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff]
      aesop
    _ = _ := by simp [nsmul_eq_mul]

end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_388758.main := by
  intro hcs hsp ham hcent
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ hn d E h ε
    exact graph hn h ε hcs
  · intro V _ _ k d hk hd hn hn' E h
    have hn0 : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn0
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (E.filter (fun e => v ∈ e)).card by rw [h.2]; omega)
    obtain ⟨hzero, hnorm, hlarge⟩ := hsp V k d hk hd hn E h s (Finset.mem_filter.mp hs).1
    refine ⟨_, hzero, ?_⟩
    apply lt_trans _ hlarge
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (prob_nonneg _) hnorm _) (by positivity)) (small_power hk hd hn')
  · intro V _ _ hn k d hk E h
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    constructor
    · intro f
      calc
        _ ≤ ∑ e ∈ E, ‖∏ v ∈ e, f v‖ := norm_sum_le _ _
        _ ≤ ∑ e ∈ E, (∑ v ∈ e, ‖f v‖ ^ k) / (k : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          apply (le_div_iff₀ hk0).2
          simpa [h.1 e he, mul_comm] using ham V e f
        _ = _ := by
          rw [← Finset.sum_div, incidence_regular h]
          field_simp
    · simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hk0.ne').2 (card_edges h)
  · intro V _ _ hn k d hk E h ε hs
    let n : ℝ := Fintype.card V
    let r : ℝ := ((k - 1 : ℕ) : ℝ) * d
    have hn0 : 0 < n := by dsimp [n]; exact_mod_cast hn
    have mix (S T : Finset V) :
        |((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
          r / n * S.card * T.card| ≤
          (1 - ε) * r * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - S.card / n) * (1 - T.card / n)) := by
      let f : V → ℂ := fun v => (if v ∈ S then 1 else 0) - ((S.card : ℝ) / n : ℝ)
      let g : V → ℂ := fun v => (if v ∈ T then 1 else 0) - ((T.card : ℝ) / n : ℝ)
      obtain ⟨hgz, hp, hb⟩ := hcent V hn k d E h S T
      change (∑ v, g v) = 0 at hgz
      change n * probL2Norm f * probL2Norm g = _ at hp
      change (∑ v, f v * adjOp E g v) = _ at hb
      calc
        _ = ‖∑ v, f v * adjOp E g v‖ := by rw [hb, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ n * probL2Norm f * probL2Norm (adjOp E g) := (hcs V hn _).2.2 f
        _ ≤ n * probL2Norm f * ((1 - ε) * r * probL2Norm g) :=
          mul_le_mul_of_nonneg_left (by simpa [r, mul_assoc] using hs g hgz)
            (mul_nonneg hn0.le (prob_nonneg _))
        _ = _ := by rw [← hp]; ring
    constructor
    · intro S T
      simpa [r, n, mul_assoc] using mix S T
    · intro S
      have hmix := mix S Sᶜ
      rw [complement_count] at hmix
      have hc : ((Sᶜ : Finset V).card : ℝ) = n - S.card := by
        dsimp [n]; rw [Finset.card_compl, Nat.cast_sub S.card_le_univ]
      rw [hc] at hmix
      have hS : (S.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast S.card_le_univ
      have hx : 0 ≤ (S.card : ℝ) * (1 - S.card / n) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one₀ hn0).2 hS))
      have he : (S.card : ℝ) * (n - S.card) * (1 - S.card / n) *
          (1 - (n - S.card) / n) = ((S.card : ℝ) * (1 - S.card / n)) ^ 2 := by
        field_simp
        <;> ring
      rw [he, Real.sqrt_sq hx] at hmix
      have he' : r / n * S.card * (n - S.card) = r * (S.card * (1 - S.card / n)) := by
        field_simp
        <;> ring
      rw [he'] at hmix
      have hh := (abs_le.mp hmix).1
      dsimp [r] at hh
      linarith only [hh]

end OMA.R_mo_388758_R1
