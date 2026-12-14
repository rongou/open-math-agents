import OMAStatements.S_mo_154562
import Mathlib

-- Credit: @ultrongr

open scoped BigOperators InnerProductSpace
open Finset Set

namespace OMA.R_mo_154562_R1

/- The uniform maximizer is unique for Rényi orders sufficiently close to one.
   A Walsh projection gives a uniform local estimate. Relative entropy and an
   exponential tilt give a strict Shannon bound off the uniform output. A finite
   simplex is compact, and the power sums approximate Shannon entropy uniformly.
   Reference: https://mathoverflow.net/questions/154562 -/

set_option maxHeartbeats 8000000 in
private theorem nearOne (n : ℕ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧
      ∀ α, α₀ < α → α < 1 → ∀ p q : (Fin n → Fin 2) → ℝ,
        ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) →
        ((∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1) →
        let lhs := ∑ z : Fin n → Fin 3,
          (∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin 2) × (Fin n → Fin 2) =>
            ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2) ^ α
        let rhs := (((1 / 4 : ℝ) ^ α) + ((1 / 2 : ℝ) ^ α) + ((1 / 4 : ℝ) ^ α)) ^ n
        lhs ≤ rhs ∧ (lhs = rhs ↔ p = (fun _ => (2 : ℝ)⁻¹ ^ n) ∧ q = (fun _ => (2 : ℝ)⁻¹ ^ n)) := by
  have sum_at {A : Type} [inst : Fintype A] [dec : DecidableEq A] (a : A) (f : A → ℝ) :
      (∑ b, if b = a then f b else 0) = f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg hb
    · intro hn
      exact (hn (Finset.mem_univ a)).elim

  have sum_at_rev {A : Type} [inst : Fintype A] [dec : DecidableEq A] (a : A) (f : A → ℝ) :
      (∑ b, if a = b then f b else 0) = f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · intro hn
      exact (hn (Finset.mem_univ a)).elim

  let Bits (n : ℕ) := Fin n → Fin 2

  let Output (n : ℕ) := Fin n → Fin 3

  let addBit (x y : Fin 2) : Fin 3 :=
    ⟨x.val + y.val, by have := x.isLt; have := y.isLt; omega⟩

  let addBits {n : ℕ} (x y : Bits n) : Output n := fun i => addBit (x i) (y i)

  let IsMass {A : Type} [inst : Fintype A] (p : A → ℝ) : Prop :=
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

  let mass {n : ℕ} (p q : Bits n → ℝ) (z : Output n) : ℝ :=
    ∑ ab ∈ (univ : Finset (Bits n × Bits n)).filter (fun ab =>
      ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2

  have mass_eq_sum {n : ℕ} (p q : Bits n → ℝ) (z : Output n) :
      mass p q z = ∑ x, ∑ y, if addBits x y = z then p x * q y else 0 := by
    classical
    simp only [mass]
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    congr 1
    exact propext ⟨fun h => funext fun i => Fin.ext (h i),
      fun h i => congrArg Fin.val (congrFun h i)⟩

  have mass_nonneg {n : ℕ} {p q : Bits n → ℝ} (hp : ∀ x, 0 ≤ p x)
      (hq : ∀ x, 0 ≤ q x) (z : Output n) : 0 ≤ mass p q z := by
    exact sum_nonneg (fun ab _ => mul_nonneg (hp ab.1) (hq ab.2))

  have sum_mass {n : ℕ} (p q : Bits n → ℝ) :
      ∑ z, mass p q z = (∑ x, p x) * (∑ y, q y) := by
    classical
    simp_rw [mass_eq_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Output n)))]
    calc
      _ = ∑ x, ∑ y, p x * q y := sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        sum_at_rev (addBits x y) (fun _ => p x * q y)
      _ = _ := by rw [sum_mul]; simp only [mul_sum]

  have isMass_mass {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q) :
      IsMass (mass p q) :=
    ⟨mass_nonneg hp.1 hq.1, by rw [sum_mass, hp.2, hq.2, one_mul]⟩

  have mass_le_one {A : Type} [inst : Fintype A] {p : A → ℝ} (hp : IsMass p) (x : A) :
      p x ≤ 1 := hp.2 ▸ single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)

  have mass_diag {n : ℕ} (p q : Bits n → ℝ) (x : Bits n) :
      mass p q (addBits x x) = p x * q x := by
    classical
    have diag (a b : Bits n) : addBits a b = addBits x x ↔ a = x ∧ b = x := by
      constructor
      · intro h
        have hxy (i : Fin n) : (a i).val = (x i).val ∧ (b i).val = (x i).val := by
          have he := congrArg Fin.val (congrFun h i)
          change (a i).val + (b i).val = (x i).val + (x i).val at he
          have := (a i).isLt
          have := (b i).isLt
          have := (x i).isLt
          omega
        exact ⟨funext fun i => Fin.ext (hxy i).1, funext fun i => Fin.ext (hxy i).2⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [mass_eq_sum]
    have hy (a : Bits n) :
        (∑ b, if addBits a b = addBits x x then p a * q b else 0) =
          if a = x then p a * q x else 0 := by
      by_cases ha : a = x
      · subst a
        simp only [diag, true_and, if_true]
        exact sum_at x (fun b => p x * q b)
      · simp [diag, ha]
    calc
      _ = ∑ a, if a = x then p a * q x else 0 := sum_congr rfl fun a _ => hy a
      _ = _ := sum_at x (fun a => p a * q x)

  let μ₁ (z : Fin 3) : ℝ := if z = 1 then 1 / 2 else 1 / 4

  let μ (n : ℕ) (z : Output n) : ℝ := ∏ i, μ₁ (z i)

  let uniform {n : ℕ} (_ : Bits n) : ℝ := (2 : ℝ)⁻¹ ^ n

  have sum_μ₁ : ∑ z, μ₁ z = 1 := by
    norm_num [Fin.sum_univ_three, μ₁, Fin.ext_iff]

  have μ₁_pos (z : Fin 3) : 0 < μ₁ z := by unfold μ₁; split <;> norm_num

  have μ_pos {n : ℕ} (z : Output n) : 0 < μ n z :=
    prod_pos (fun _ _ => μ₁_pos _)

  have sum_μ (n : ℕ) : ∑ z, μ n z = 1 := by
    unfold μ
    rw [← Fintype.prod_sum]
    simp [sum_μ₁]

  have uniform_isMass (n : ℕ) : IsMass (uniform (n := n)) := by
    constructor
    · intro; unfold uniform; positivity
    · simp [uniform, Bits]

  have mass_uniform (n : ℕ) (z : Output n) :
      mass (uniform (n := n)) uniform z = μ n z := by
    classical
    let w (i : Fin n) (a b : Fin 2) : ℝ := if addBit a b = z i then 1 / 4 else 0
    have oneCoord (i : Fin n) : ∑ a, ∑ b, w i a b = μ₁ (z i) := by
      dsimp only [w]
      have h1 (a b : Fin 2) : (addBit a b = z i) ↔ a.val + b.val = (z i).val := Fin.ext_iff
      simp only [h1, Fin.sum_univ_two, μ₁, Fin.ext_iff]
      have hi := (z i).isLt
      have hc : (z i).val = 0 ∨ (z i).val = 1 ∨ (z i).val = 2 := by omega
      rcases hc with h | h | h <;> norm_num [h]
    rw [mass_eq_sum]
    have convert_sum (x y : Bits n) :
        (if addBits x y = z then uniform x * uniform y else 0) = ∏ i, w i (x i) (y i) := by
      by_cases h : addBits x y = z
      · have hc (i : Fin n) : addBit (x i) (y i) = z i := congrFun h i
        simp [h, w, hc, uniform]
        rw [← mul_inv, ← mul_pow]
        norm_num
      · obtain ⟨i, hi⟩ : ∃ i, addBit (x i) (y i) ≠ z i := by
          by_contra! hh
          exact h (funext hh)
        simp only [h, if_false]
        symm
        exact prod_eq_zero (Finset.mem_univ i) (by simp [w, hi])
    simp_rw [convert_sum]
    have hh (x : Bits n) :
        (∑ y : Bits n, ∏ i, w i (x i) (y i)) = ∏ i, ∑ b, w i (x i) b :=
      (Fintype.prod_sum (fun i b => w i (x i) b)).symm
    simp_rw [hh]
    rw [← Fintype.prod_sum (fun i a => ∑ b, w i a b)]
    unfold μ
    exact prod_congr rfl fun i _ => oneCoord i

  let powerSum {A : Type} [inst : Fintype A] (α : ℝ) (p : A → ℝ) : ℝ :=
    ∑ x, (p x) ^ α

  have powerSum_μ (n : ℕ) (α : ℝ) :
      powerSum α (μ n) =
        (((1 / 4 : ℝ) ^ α) + ((1 / 2 : ℝ) ^ α) + ((1 / 4 : ℝ) ^ α)) ^ n := by
    unfold powerSum μ
    have hp (z : Output n) : (∏ i, μ₁ (z i)) ^ α = ∏ i, (μ₁ (z i)) ^ α := by
      exact (Real.finsetProd_rpow univ _ (fun _ _ => (μ₁_pos _).le) α).symm
    simp_rw [hp]
    rw [← Fintype.prod_sum (fun (_ : Fin n) t => μ₁ t ^ α)]
    simp [Fin.sum_univ_three, μ₁]

  have continuous_mass {n : ℕ} (z : Output n) :
      Continuous fun pq : (Bits n → ℝ) × (Bits n → ℝ) => mass pq.1 pq.2 z := by
    unfold mass
    fun_prop

  have rpow_tangent {α x : ℝ} (hα : 0 < α) (hα' : α < 1) (hx : 0 ≤ x) :
      x ^ α ≤ 1 + α * (x - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hα.le hα'.le
    rwa [show 1 + (x - 1) = x by ring] at h

  have rpow_tangent_strict {α x : ℝ} (hα : 0 < α) (hα' : α < 1) (hx : 0 ≤ x)
      (hne : x ≠ 1) : x ^ α < 1 + α * (x - 1) := by
    have h := rpow_one_add_lt_one_add_mul_self (s := x - 1) (by linarith)
      (sub_ne_zero.mpr hne) hα hα'
    rwa [show 1 + (x - 1) = x by ring] at h

  have rpow_quadratic {α x M : ℝ} (hα : 0 < α) (hα' : α < 1) (hM : 1 ≤ M)
      (hx : 0 < x) (hxM : x ≤ M) :
      x ^ α ≤ 1 + α * (x - 1) - α * (1 - α) / (2 * M ^ 2) * (x - 1) ^ 2 := by
    let c := α * (1 - α) / (2 * M ^ 2)
    let f (t : ℝ) := t ^ α + c * (t - 1) ^ 2
    let f' (t : ℝ) := α * t ^ (α - 1) + 2 * c * (t - 1)
    let f'' (t : ℝ) := α * (α - 1) * t ^ (α - 2) + 2 * c
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (f' t) t := by
      have hp := Real.hasDerivAt_rpow_const (x := t) (p := α) (.inl ht.ne')
      have hq := (((hasDerivAt_id t).sub_const 1).pow 2).const_mul c
      have he : c * ((2 : ℕ) * (id t - 1) ^ ((2 : ℕ) - 1) * 1) =
          2 * c * (t - 1) := by simp; ring
      rw [he] at hq
      exact hp.add hq
    have hdd (t : ℝ) (ht : 0 < t) : HasDerivAt f' (f'' t) t := by
      have hp := (Real.hasDerivAt_rpow_const (x := t) (p := α - 1) (.inl ht.ne')).const_mul α
      have hq := ((hasDerivAt_id t).sub_const 1).const_mul (2 * c)
      convert hp.add hq using 1 <;> (try simp only [f', f'', id_eq]) <;> try rfl
      rw [show α - 1 - 1 = α - 2 by ring]
      ring
    have hsecond (t : ℝ) (ht : 0 < t) (htM : t ≤ M) : f'' t ≤ 0 := by
      have hM' : 0 < M := by linarith
      have hb : (M ^ 2)⁻¹ ≤ t ^ (α - 2) := calc
        (M ^ 2)⁻¹ = M ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hM'.le, Real.rpow_two]
        _ ≤ M ^ (α - 2) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
        _ ≤ t ^ (α - 2) := Real.rpow_le_rpow_of_nonpos ht htM (by linarith)
      have hfactor := mul_le_mul_of_nonneg_left hb (show 0 ≤ α * (1 - α) from by positivity)
      have hc : 2 * c = α * (1 - α) * (M ^ 2)⁻¹ := by
        dsimp [c]
        ring
      dsimp [f'']
      rw [hc]
      linarith only [hfactor, show α * (α - 1) * t ^ (α - 2) =
        -(α * (1 - α) * t ^ (α - 2)) by ring]
    have hcon : ConcaveOn ℝ (Ioc 0 M) f := by
      apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ioc 0 M)
      · have hp : Continuous fun t : ℝ => t ^ α := Real.continuous_rpow_const hα.le
        exact (hp.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
      · exact fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt
      · exact fun t ht => (hdd t (interior_subset ht).1).hasDerivWithinAt
      · exact fun t ht => hsecond t (interior_subset ht).1 (interior_subset ht).2
    have h1 : (1 : ℝ) ∈ Ioc 0 M := ⟨zero_lt_one, hM⟩
    have hx' : x ∈ Ioc 0 M := ⟨hx, hxM⟩
    have hd1 : HasDerivAt f α 1 := by simpa [f'] using hd 1 zero_lt_one
    have hf1 : f 1 = 1 := by simp [f]
    have hs : f x ≤ 1 + α * (x - 1) := by
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have h := hcon.le_slope_of_hasDerivAt hx' h1 hlt hd1
        rw [slope_def_field, hf1, le_div_iff₀ (sub_pos.mpr hlt)] at h
        linarith
      · simp [hf1]
      · have h := hcon.slope_le_of_hasDerivAt h1 hx' hgt hd1
        rw [slope_def_field, hf1, div_le_iff₀ (sub_pos.mpr hgt)] at h
        linarith
    dsimp [f, c] at hs
    linarith

  let tilt {n : ℕ} (α : ℝ) (z : Output n) : ℝ :=
    μ n z ^ α / powerSum α (μ n)

  let ratio {n : ℕ} (r : Output n → ℝ) (z : Output n) : ℝ :=
    r z / μ n z

  let expect {A : Type} [inst : Fintype A] (w f : A → ℝ) : ℝ :=
    ∑ z, w z * f z

  have powerSum_μ_pos (n : ℕ) (α : ℝ) : 0 < powerSum α (μ n) := by
    unfold powerSum
    exact sum_pos (fun z _ => Real.rpow_pos_of_pos (μ_pos z) α) univ_nonempty

  have tilt_pos {n : ℕ} (α : ℝ) (z : Output n) : 0 < tilt α z :=
    div_pos (Real.rpow_pos_of_pos (μ_pos z) α) (powerSum_μ_pos n α)

  have tilt_isMass (n : ℕ) (α : ℝ) : IsMass (tilt (n := n) α) := by
    refine ⟨fun z => (tilt_pos α z).le, ?_⟩
    simp only [tilt, ← sum_div]
    exact div_self (powerSum_μ_pos n α).ne'

  have expect_ratio_rpow {n : ℕ} (α : ℝ) {r : Output n → ℝ} (hr : ∀ z, 0 ≤ r z) :
      expect (tilt α) (fun z => ratio r z ^ α) = powerSum α r / powerSum α (μ n) := by
    unfold expect
    simp only [powerSum]
    rw [sum_div]
    refine sum_congr rfl fun z _ => ?_
    simp only [tilt, ratio]
    rw [Real.div_rpow (hr z) (μ_pos z).le]
    field_simp [(Real.rpow_pos_of_pos (μ_pos z) α).ne']
    rfl

  have diagonal_uniform {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q)
      (hm : mass p q = μ n) : p = uniform ∧ q = uniform := by
    have product (x : Bits n) : p x * q x = uniform x * uniform x := by
      rw [← mass_diag, hm, ← mass_uniform, mass_diag]
    have lower (x : Bits n) : uniform x + uniform x ≤ p x + q x := by
      have h₁ : 0 ≤ uniform x + uniform x := by positivity [((uniform_isMass n).1 x)]
      have h₂ := add_nonneg (hp.1 x) (hq.1 x)
      apply (sq_le_sq₀ h₁ h₂).mp
      nlinarith only [product x, sq_nonneg (p x - q x)]
    have hs : ∑ x, (p x + q x - (uniform x + uniform x)) = 0 := by
      simp only [sum_sub_distrib, sum_add_distrib, hp.2, hq.2, (uniform_isMass n).2, sub_self]
    have hs' (x : Bits n) : p x + q x = uniform x + uniform x := by
      have h := (sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (lower y))).mp hs x
        (Finset.mem_univ x)
      exact sub_eq_zero.mp h
    have he (x : Bits n) : p x = q x := by
      have h := congrArg (fun y : ℝ => y ^ 2) (hs' x)
      have hz : (p x - q x) ^ 2 ≤ 0 := by nlinarith only [product x, h]
      exact sub_eq_zero.mp (by nlinarith [sq_nonneg (p x - q x)])
    exact ⟨funext fun x => by linarith [hs' x, he x], funext fun x => by linarith [hs' x, he x]⟩

  have powerSum_le_of_expect_ratio_le {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
      {r : Output n → ℝ} (hr : ∀ z, 0 ≤ r z)
      (hmean : expect (tilt α) (ratio r) ≤ 1) :
      powerSum α r ≤ powerSum α (μ n) := by
    have ht := (tilt_isMass n α).2
    have h : expect (tilt α) (fun z => ratio r z ^ α) ≤
        ∑ z, tilt α z * (1 + α * (ratio r z - 1)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (rpow_tangent hα hα' (div_nonneg (hr z) (μ_pos z).le)) (tilt_pos α z).le
    have he : (∑ z, tilt α z * (1 + α * (ratio r z - 1))) =
        1 + α * (expect (tilt α) (ratio r) - 1) := by
      simp only [expect, mul_add, mul_one, sum_add_distrib, mul_left_comm (tilt α _),
        ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, ht, one_mul]
    rw [he, expect_ratio_rpow α hr] at h
    apply (div_le_one (powerSum_μ_pos n α)).mp
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hmean)]

  let parity (a b : Fin 2) : Fin 2 := if a = b then 0 else 1

  let xor {n : ℕ} (a b : Bits n) : Bits n := fun i => parity (a i) (b i)

  let empty {n : ℕ} : Bits n := fun _ => 0

  have parity_comm (a b : Fin 2) : parity a b = parity b a := by
    unfold parity
    by_cases h : a = b <;> simp [h, eq_comm]

  have parity_cancel (a b : Fin 2) : parity a (parity a b) = b := by
    fin_cases a <;> fin_cases b <;> decide

  have xor_cancel {n : ℕ} (a b : Bits n) : xor a (xor a b) = b :=
    funext fun i => parity_cancel (a i) (b i)

  let xorEquiv {n : ℕ} (a : Bits n) : Bits n ≃ Bits n :=
      {
    toFun := xor a
    invFun := xor a
    left_inv := xor_cancel a
    right_inv := xor_cancel a }

  let sign (a b : Fin 2) : ℝ := if a = 1 ∧ b = 1 then -1 else 1

  let walsh {n : ℕ} (a x : Bits n) : ℝ :=
    ∏ i, sign (a i) (x i)

  have sign_comm (a b : Fin 2) : sign a b = sign b a := by
    simp only [sign, and_comm]

  have walsh_comm {n : ℕ} (a x : Bits n) : walsh a x = walsh x a := by
    exact prod_congr rfl fun i _ => sign_comm (a i) (x i)

  have walsh_empty {n : ℕ} (x : Bits n) : walsh empty x = 1 := by
    simp [walsh, empty, sign]

  have abs_walsh {n : ℕ} (a x : Bits n) : |walsh a x| = 1 := by
    simp only [walsh]
    rw [abs_prod]
    apply prod_eq_one
    intro i _
    unfold sign
    split <;> norm_num

  have sign_orthogonal (a b : Fin 2) :
      ∑ t, (1 / 2 : ℝ) * sign a t * sign b t = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, sign, Fin.ext_iff]

  have walsh_orthogonal {n : ℕ} (a b : Bits n) :
      ∑ x, uniform x * walsh a x * walsh b x = if a = b then 1 else 0 := by
    classical
    have fac (x : Bits n) : uniform x * walsh a x * walsh b x =
        ∏ i, ((1 / 2 : ℝ) * sign (a i) (x i) * sign (b i) (x i)) := by
      simp [prod_mul_distrib, uniform, walsh, one_div]
    simp_rw [fac]
    rw [← Fintype.prod_sum (fun i t => (1 / 2 : ℝ) * sign (a i) t * sign (b i) t)]
    simp_rw [sign_orthogonal]
    by_cases h : a = b
    · subst b
      simp
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra! h'
        exact h (funext h')
      simpa only [if_neg h] using
        (prod_eq_zero (Finset.mem_univ i) (if_neg hi) :
          (∏ j, if a j = b j then (1 : ℝ) else 0) = 0)

  let coeff {n : ℕ} (f : Bits n → ℝ) (a : Bits n) : ℝ :=
    ∑ x, uniform x * f x * walsh a x

  have walsh_expand {n : ℕ} (f : Bits n → ℝ) (x : Bits n) :
      ∑ a, coeff f a * walsh a x = f x := by
    classical
    unfold coeff
    simp only [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ y, f y * ∑ a, uniform a * walsh x a * walsh y a := by
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [walsh_comm a x, walsh_comm a y]
        unfold uniform
        ring
      _ = f x := by
        simp only [walsh_orthogonal, mul_ite, mul_one, mul_zero]
        exact sum_at_rev x f

  have coeff_empty {n : ℕ} (f : Bits n → ℝ) :
      coeff f empty = ∑ x, uniform x * f x := by simp [coeff, walsh_empty]

  have coeff_abs_le {n : ℕ} (f : Bits n → ℝ) (a : Bits n) {e : ℝ}
      (h : ∀ x, |f x| ≤ e) : |coeff f a| ≤ e := by
    unfold coeff
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ = ∑ x, uniform x * |f x| := by
        refine sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_mul, abs_walsh, mul_one, abs_of_nonneg ((uniform_isMass n).1 x)]
      _ ≤ ∑ x, uniform x * e := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (h x) ((uniform_isMass n).1 x)
      _ = e := by rw [← sum_mul, (uniform_isMass n).2, one_mul]

  let coordWeight (β : ℝ) (z : Fin 3) : ℝ :=
    if z.val = 1 then 1 - β else β / 2

  let score (s : Fin 2) (z : Fin 3) : ℝ :=
    if s.val = 0 then 1 else if z.val = 0 then 1 else if z.val = 2 then -1 else 0

  let kernel (a b : Fin 2) (z : Fin 3) : ℝ :=
    if (addBit a b).val = z.val then (1 / 4) / μ₁ z else 0

  let productWeight {n : ℕ} (β : ℝ) (z : Output n) : ℝ :=
    ∏ i, coordWeight β (z i)

  let mode {n : ℕ} (s : Bits n) (z : Output n) : ℝ :=
    ∏ i, score (s i) (z i)

  let basis {n : ℕ} (a b : Bits n) (z : Output n) : ℝ :=
    ∑ x : Bits n, ∑ y : Bits n,
      ∏ i, kernel (x i) (y i) (z i) * sign (a i) (x i) * sign (b i) (y i)

  have finTwo_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
    fin_cases a <;> decide

  have coord_projection (β : ℝ) (a b s : Fin 2) :
      (∑ z, ∑ x, ∑ y, coordWeight β z * score s z *
        (kernel x y z * sign a x * sign b y)) =
        if s = parity a b then
          (if s.val = 0 then 1 else β) *
          (if a.val = 0 ∨ b.val = 0 then 1 else 2 * β - 1)
        else 0 := by
    rcases finTwo_cases a with rfl | rfl <;> rcases finTwo_cases b with rfl | rfl <;>
      rcases finTwo_cases s with rfl | rfl <;>
      norm_num [show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Fin.sum_univ_three, Fin.sum_univ_two, coordWeight, score, kernel,
        sign, parity, μ₁, addBit] <;> ring

  have coord_orthogonal (β : ℝ) (s t : Fin 2) :
      (∑ z, coordWeight β z * score s z * score t z) =
        if s = t then (if s.val = 0 then 1 else β) else 0 := by
    rcases finTwo_cases s with rfl | rfl <;> rcases finTwo_cases t with rfl | rfl <;>
      norm_num [show (2 : Fin 3) ≠ 0 by decide, Fin.sum_univ_three, coordWeight, score]
    ring

  have mode_empty {n : ℕ} (z : Output n) : mode empty z = 1 := by
    simp [mode, score, empty]

  have productWeight_isMass {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
      IsMass (productWeight (n := n) β) := by
    constructor
    · intro z
      apply prod_nonneg
      intro i _
      unfold coordWeight
      split <;> linarith
    · unfold productWeight
      rw [← Fintype.prod_sum (fun (_ : Fin n) z => coordWeight β z)]
      have h : ∑ z, coordWeight β z = 1 := by
        norm_num [Fin.sum_univ_three, coordWeight]; ring
      simp [h]

  have mode_orthogonal {n : ℕ} (β : ℝ) (s t : Bits n) :
      (∑ z, productWeight β z * mode s z * mode t z) =
        if s = t then ∏ i, (if (s i).val = 0 then 1 else β) else 0 := by
    classical
    simp only [productWeight, mode, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z => coordWeight β z * score (s i) z * score (t i) z)]
    simp_rw [coord_orthogonal]
    by_cases h : s = t
    · subst t
      simp
    · obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
        by_contra! he
        exact h (funext he)
      rw [if_neg h]
      exact prod_eq_zero (Finset.mem_univ i) (if_neg hi)

  have basis_projection {n : ℕ} (β : ℝ) (a b s : Bits n) :
      (∑ z, productWeight β z * mode s z * basis a b z) =
        if s = xor a b then
          (∏ i, if (s i).val = 0 then 1 else β) *
          (∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else 2 * β - 1)
        else 0 := by
    classical
    let u (i : Fin n) (z : Fin 3) (x y : Fin 2) : ℝ :=
      coordWeight β z * score (s i) z * (kernel x y z * sign (a i) x * sign (b i) y)
    have h (z : Output n) (x y : Bits n) :
        productWeight β z * mode s z *
            (∏ i, kernel (x i) (y i) (z i) * sign (a i) (x i) * sign (b i) (y i)) =
          ∏ i, u i (z i) (x i) (y i) := by
      simp only [productWeight, mode, u, prod_mul_distrib]
    simp only [basis, mul_sum, h]
    have hx (z : Output n) (x : Bits n) :
        (∑ y : Bits n, ∏ i, u i (z i) (x i) (y i)) = ∏ i, ∑ y, u i (z i) (x i) y :=
      (Fintype.prod_sum (fun i y => u i (z i) (x i) y)).symm
    have hz (z : Output n) :
        (∑ x : Bits n, ∏ i, ∑ y, u i (z i) (x i) y) = ∏ i, ∑ x, ∑ y, u i (z i) x y :=
      (Fintype.prod_sum (fun i x => ∑ y, u i (z i) x y)).symm
    simp_rw [hx, hz]
    rw [← Fintype.prod_sum (fun i z => ∑ x, ∑ y, u i z x y)]
    simp_rw [u, coord_projection]
    by_cases he : s = xor a b
    · subst s
      simp only [xor, if_true, ← prod_mul_distrib]
    · rw [if_neg he]
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ parity (a i) (b i) := by
        by_contra! he'
        exact he (funext he')
      exact prod_eq_zero (Finset.mem_univ i) (if_neg hi)

  let l2 {A : Type} [inst : Fintype A] (f : A → ℝ) : ℝ :=
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ A)‖

  have l2_nonneg {A : Type} [inst : Fintype A] (f : A → ℝ) : 0 ≤ l2 f := norm_nonneg _

  have l2_sq {A : Type} [inst : Fintype A] (f : A → ℝ) : l2 f ^ 2 = ∑ a, f a ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _

  let convolution {n : ℕ} (f g : Bits n → ℝ) (s : Bits n) : ℝ :=
    ∑ a, f a * g (xor a s)

  have convolution_bound {n : ℕ} (f g : Bits n → ℝ) :
      l2 (convolution f g) ≤ (∑ a, |f a|) * l2 g := by
    let v (a : Bits n) : EuclideanSpace ℝ (Bits n) := WithLp.toLp 2 (fun s => g (xor a s))
    have hnorm (a : Bits n) : ‖v a‖ = l2 g := by
      change l2 (fun s => g (xor a s)) = l2 g
      apply (sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
      rw [l2_sq, l2_sq]
      exact Equiv.sum_comp (xorEquiv a) (fun s => g s ^ 2)
    have he : (WithLp.toLp 2 (convolution f g) : EuclideanSpace ℝ (Bits n)) =
        ∑ a, f a • v a := by
      ext s
      simp [v, convolution]
    unfold l2 at *
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, hnorm, sum_mul, le_refl]

  have l2_zeroAt_le {A : Type} [inst : Fintype A] [dec : DecidableEq A] (o : A) (f : A → ℝ) :
      l2 (fun s => if s = o then 0 else f s) ≤ l2 f := by
    apply (sq_le_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
    rw [l2_sq, l2_sq]
    apply sum_le_sum
    intro s _
    by_cases h : s = o <;> simp [h, sq_nonneg]

  have convolution_perturbation {n : ℕ} (f g : Bits n → ℝ) (hf : f empty = 0)
      (hg : g empty = 0) (hc : 0 ≤ ∑ s, f s * g s) (hsmall : ∑ s, |f s| ≤ 1 / 20) :
      (19 / 20 : ℝ) * l2 (fun s => f s + g s) ≤
        l2 (fun s => if s = empty then 0 else f s + g s + convolution f g s) := by
    classical
    let u := fun s => f s + g s
    let v := fun s => if s = empty then 0 else convolution f g s
    let k := fun s => if s = empty then 0 else f s + g s + convolution f g s
    have hv : l2 v ≤ (1 / 20 : ℝ) * l2 g :=
      (l2_zeroAt_le _ _).trans ((convolution_bound f g).trans
        (mul_le_mul_of_nonneg_right hsmall (l2_nonneg _)))
    have hsq : l2 u ^ 2 = l2 f ^ 2 + l2 g ^ 2 + 2 * ∑ s, f s * g s := by
      simp only [l2_sq, u]
      simp_rw [show ∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) from
        fun x y => by ring, sum_add_distrib, mul_sum]
    have hg' : l2 g ≤ l2 u := by
      apply (sq_le_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
      nlinarith only [hc, hsq, sq_nonneg (l2 f)]
    have he : u = fun s => k s - v s := by
      funext s
      by_cases h : s = empty
      · subst s; simp [u, k, v, hf, hg]
      · simp [u, k, v, h]
    have ht : l2 u ≤ l2 k + l2 v := by
      conv_lhs => rw [he]
      exact norm_sub_le (WithLp.toLp 2 k : EuclideanSpace ℝ (Bits n)) (WithLp.toLp 2 v)
    change _ ≤ l2 k
    linarith only [ht, hv, hg']

  have dot_bound {A : Type} [inst : Fintype A] (f g : A → ℝ) :
      (∑ s, f s * g s) ≤ l2 (fun s => f s + g s) ^ 2 / 4 := by
    rw [l2_sq]
    have h := sum_le_sum (s := (univ : Finset A)) (fun s _ =>
      show 4 * (f s * g s) ≤ (f s + g s) ^ 2 by nlinarith only [sq_nonneg (f s - g s)])
    rw [← mul_sum] at h
    linarith

  let entropy {A : Type} [inst : Fintype A] (p : A → ℝ) : ℝ :=
    ∑ z, Real.negMulLog (p z)

  let cross {A : Type} [inst : Fintype A] (p q : A → ℝ) : ℝ :=
    ∑ z, p z * Real.log (q z)

  have gibbs_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
      a - b ≤ -Real.negMulLog a - a * Real.log b := by
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp [hb.le]
    · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at h
      have hh := mul_le_mul_of_nonneg_left h ha.le
      rw [Real.negMulLog]
      have he : a * (b / a - 1) = b - a := by field_simp
      rw [he] at hh
      linarith only [hh, show a * (Real.log b - Real.log a) =
        a * Real.log b - a * Real.log a by ring]

  have gibbs_term_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
      a - b < -Real.negMulLog a - a * Real.log b := by
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp [hb]
    · have hn : b / a ≠ 1 := by
        intro he
        exact hne (by simpa using ((div_eq_iff ha.ne').mp he).symm)
      have h := Real.log_lt_sub_one_of_pos (div_pos hb ha) hn
      rw [Real.log_div hb.ne' ha.ne'] at h
      have hh := mul_lt_mul_of_pos_left h ha
      rw [Real.negMulLog]
      have he : a * (b / a - 1) = b - a := by field_simp
      rw [he] at hh
      linarith only [hh, show a * (Real.log b - Real.log a) =
        a * Real.log b - a * Real.log a by ring]

  have entropy_le_cross {A : Type} [inst : Fintype A] {p q : A → ℝ}
      (hp : IsMass p) (hq : IsMass q) (hqpos : ∀ z, 0 < q z) :
      entropy p ≤ -cross p q := by
    have h := sum_le_sum (s := (univ : Finset A))
      (fun z _ => gibbs_term (hp.1 z) (hqpos z))
    simp only [sum_sub_distrib, sum_neg_distrib, hp.2, hq.2, sub_self] at h
    unfold entropy cross
    linarith

  have entropy_lt_cross {A : Type} [inst : Fintype A] {p q : A → ℝ}
      (hp : IsMass p) (hq : IsMass q) (hqpos : ∀ z, 0 < q z) (hne : p ≠ q) :
      entropy p < -cross p q := by
    classical
    obtain ⟨z, hz⟩ : ∃ z, p z ≠ q z := by
      by_contra! he
      exact hne (funext he)
    have h := sum_lt_sum (s := (univ : Finset A))
      (fun z _ => gibbs_term (hp.1 z) (hqpos z))
      ⟨z, Finset.mem_univ z, gibbs_term_strict (hp.1 z) (hqpos z) hz⟩
    simp only [sum_sub_distrib, sum_neg_distrib, hp.2, hq.2, sub_self] at h
    unfold entropy cross
    linarith

  have continuous_entropy {A : Type} [inst : Fintype A] :
      Continuous (entropy : (A → ℝ) → ℝ) := by
    unfold entropy
    exact continuous_finsetSum _ fun z _ => Real.continuous_negMulLog.comp (continuous_apply z)

  have rpow_entropy_error {x α : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
      (hα : 1 / 2 ≤ α) (hα' : α < 1) :
      |(x ^ α - x) / (1 - α) - Real.negMulLog x| ≤ 8 * (1 - α) := by
    rcases eq_or_lt_of_le hx with rfl | hx
    · simp [Real.zero_rpow (show α ≠ 0 by linarith), show 0 ≤ 1 - α by linarith]
    let f (t : ℝ) := Real.exp (Real.log x * t)
    let f' (t : ℝ) := Real.log x * f t
    let f'' (t : ℝ) := Real.log x ^ 2 * f t
    have hd (t : ℝ) : HasDerivAt f (f' t) t := by
      have hh := (((hasDerivAt_id t).const_mul (Real.log x)).exp)
      simpa only [f, f', id_eq, mul_one, one_mul, mul_comm] using hh
    have hdd (t : ℝ) : HasDerivAt f' (f'' t) t := by
      have hh := (hd t).const_mul (Real.log x)
      simpa only [f', f'', pow_two, mul_assoc] using hh
    have f1 : f 1 = x := by change Real.exp (Real.log x * 1) = x; rw [mul_one, Real.exp_log hx]
    have fα : f α = x ^ α := (Real.rpow_def_of_pos hx _).symm
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hα'
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hbound (t : ℝ) (ht : t ∈ Ioo c 1) : |f'' t| ≤ 8 := by
      have hl : Real.log x ≤ 0 := Real.log_nonpos hx.le hx'
      have hy : 0 ≤ -(Real.log x) / 2 := by linarith
      have hq := Real.quadratic_le_exp_of_nonneg hy
      have hq' : Real.log x ^ 2 ≤ 8 * Real.exp (-(Real.log x) / 2) := by nlinarith
      have hf : f t ≤ Real.exp (Real.log x / 2) := by
        unfold f
        apply Real.exp_le_exp.mpr
        have ht' : 1 / 2 ≤ t := hα.trans (hc.1.trans ht.1).le
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.mpr ht')]
      unfold f''
      rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ Real.log x ^ 2 * Real.exp (Real.log x / 2) :=
          mul_le_mul_of_nonneg_left hf (sq_nonneg _)
        _ ≤ (8 * Real.exp (-(Real.log x) / 2)) * Real.exp (Real.log x / 2) :=
          mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le
        _ = 8 := by
          rw [mul_assoc, ← Real.exp_add, show -(Real.log x) / 2 + Real.log x / 2 = 0 by ring,
            Real.exp_zero, mul_one]
    obtain ⟨d, hd', hde⟩ := exists_hasDerivAt_eq_slope f' f'' hc.2
      (fun t _ => (hdd t).continuousAt.continuousWithinAt) (fun t _ => hdd t)
    have herr : |f' 1 - f' c| ≤ 8 * (1 - c) := by
      rw [eq_div_iff (sub_ne_zero.mpr hc.2.ne')] at hde
      rw [← hde, abs_mul, abs_of_pos (sub_pos.mpr hc.2)]
      exact mul_le_mul_of_nonneg_right (hbound d hd') (sub_nonneg.mpr hc.2.le)
    have hneg : (x ^ α - x) / (1 - α) = -f' c := by rw [he, f1, fα, ← neg_div]; ring
    have hneg1 : Real.negMulLog x = -f' 1 := by
      change -x * Real.log x = -(Real.log x * f 1)
      rw [f1]
      ring
    rw [hneg, hneg1, show -f' c - -f' 1 = f' 1 - f' c by ring]
    exact herr.trans (by linarith [hc.1])

  have powerSum_entropy_error {A : Type} [inst : Fintype A] {p : A → ℝ} (hp : IsMass p)
      {α : ℝ} (hα : 1 / 2 ≤ α) (hα' : α < 1) :
      |(powerSum α p - 1) / (1 - α) - entropy p| ≤ (Fintype.card A : ℝ) * (8 * (1 - α)) := by
    unfold entropy powerSum
    have hsum : (∑ z, p z ^ α) - 1 = ∑ z, (p z ^ α - p z) := by rw [sum_sub_distrib, hp.2]
    rw [hsum, sum_div, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := (univ : Finset A)) (fun z _ => rpow_entropy_error (hp.1 z) (mass_le_one hp z) hα hα')

  have expect_mass {n : ℕ} (p q : Bits n → ℝ) (f : Output n → ℝ) :
      expect (mass p q) f = ∑ x, ∑ y, p x * q y * f (addBits x y) := by
    classical
    simp only [expect, mass_eq_sum, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Output n)))]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_at_rev (addBits x y) (fun z => p x * q y * f z)

  let bias {n : ℕ} (p : Bits n → ℝ) (i : Fin n) : ℝ :=
    (∑ x, p x * ((x i).val : ℝ)) - 1 / 2

  have centered_mean {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q) (i : Fin n) :
      expect (mass p q) (fun z => ((z i).val : ℝ) - 1) = bias p i + bias q i := by
    have h (x y : Bits n) :
        p x * q y * (((addBits x y i).val : ℝ) - 1) =
          p x * ((x i).val : ℝ) * q y + p x * (q y * ((y i).val : ℝ)) - p x * q y := by
      simp only [addBits, addBit, Nat.cast_add]
      ring
    rw [expect_mass]
    simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hq.2, mul_one]
    rw [← sum_mul, hp.2, one_mul]
    unfold bias
    linarith

  let middle (z : Fin 3) : ℝ := if z.val = 1 then 1 else 0

  have middle_mean {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q) (i : Fin n) :
      expect (mass p q) (fun z => middle (z i)) = 1 / 2 - 2 * bias p i * bias q i := by
    have h₀ (a b : Fin 2) :
        middle (addBit a b) = (a.val : ℝ) + (b.val : ℝ) - 2 * (a.val : ℝ) * (b.val : ℝ) := by
      fin_cases a <;> fin_cases b <;> norm_num [middle, addBit]
    have h (x y : Bits n) :
        p x * q y * middle (addBits x y i) =
          p x * ((x i).val : ℝ) * q y + p x * (q y * ((y i).val : ℝ)) -
            2 * (p x * ((x i).val : ℝ)) * (q y * ((y i).val : ℝ)) := by
      simp only [addBits]
      rw [h₀]
      ring
    rw [expect_mass]
    simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hq.2, mul_one]
    rw [← sum_mul, hp.2, one_mul, ← sum_mul]
    unfold bias
    rw [← mul_sum]
    ring

  have log_μ₁ (z : Fin 3) : Real.log (μ₁ z) = -2 * Real.log 2 + Real.log 2 * middle z := by
    have h : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    fin_cases z <;> norm_num [μ₁, middle, Fin.ext_iff, Real.log_div, h]
    ring

  have cross_μ {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q) :
      cross (mass p q) (μ n) = -(n : ℝ) * (3 / 2 * Real.log 2) -
        2 * Real.log 2 * ∑ i, bias p i * bias q i := by
    have hlog (z : Output n) : Real.log (μ n z) = ∑ i, Real.log (μ₁ (z i)) :=
      Real.log_prod (fun i _ => (μ₁_pos (z i)).ne')
    unfold cross
    simp only [hlog, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i, (-2 * Real.log 2 + Real.log 2 * expect (mass p q) (fun z => middle (z i))) := by
        apply sum_congr rfl
        intro i _
        simp_rw [log_μ₁, mul_add, sum_add_distrib, ← sum_mul]
        rw [(isMass_mass hp hq).2, one_mul]
        unfold expect
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun z _ => by ring
      _ = _ := by
        simp_rw [middle_mean hp hq]
        simp_rw [show ∀ a b : ℝ, -2 * Real.log 2 + Real.log 2 * (1 / 2 - 2 * a * b) =
          -(3 / 2 * Real.log 2) - (2 * Real.log 2) * (a * b) from fun a b => by ring]
        simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
        ring

  have bias_uniform {n : ℕ} (i : Fin n) : bias (uniform (n := n)) i = 0 := by
    unfold bias
    let f (j : Fin n) (a : Fin 2) : ℝ := (1 / 2) * if j = i then (a.val : ℝ) else 1
    have hf (x : Bits n) : uniform x * ((x i).val : ℝ) = ∏ j, f j (x j) := by
      simp only [f, prod_mul_distrib]
      rw [prod_ite_eq', if_pos (Finset.mem_univ _)]
      simp [uniform, one_div]
    simp_rw [hf]
    rw [← Fintype.prod_sum f]
    have hi (j : Fin n) : (∑ a, f j a) = if j = i then 1 / 2 else 1 := by
      by_cases h : j = i <;> norm_num [Fin.sum_univ_two, f, h]
    simp_rw [hi]
    rw [prod_ite_eq', if_pos (Finset.mem_univ _), sub_self]

  let normalizer (t : ℝ) : ℝ :=
    ∑ z, μ₁ z * Real.exp (t * ((z.val : ℝ) - 1))

  have normalizer_pos (t : ℝ) : 0 < normalizer t := by
    apply sum_pos (s := (univ : Finset (Fin 3))) _ univ_nonempty
    intro z _
    exact mul_pos (μ₁_pos z) (Real.exp_pos _)

  have log_normalizer_le (t : ℝ) : Real.log (normalizer t) ≤ t ^ 2 / 4 := by
    have he : normalizer t = Real.cosh (t / 2) ^ 2 := by
      unfold normalizer
      norm_num [Fin.sum_univ_three, μ₁, Fin.ext_iff, Real.cosh_eq]
      have h₁ : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
        rw [pow_two, ← Real.exp_add, show -(t / 2) + -(t / 2) = -t by ring]
      have h₂ : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [pow_two, ← Real.exp_add, add_halves]
      have h₃ : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith only [h₁, h₂, h₃]
    rw [he, Real.log_pow]
    have hc := Real.cosh_le_exp_half_sq (t / 2)
    have hl := Real.strictMonoOn_log.monotoneOn
      (show Real.cosh (t / 2) ∈ Set.Ioi 0 from Real.cosh_pos _)
      (show Real.exp ((t / 2) ^ 2 / 2) ∈ Set.Ioi 0 from Real.exp_pos _) hc
    rw [Real.log_exp] at hl
    nlinarith

  let expTilt {n : ℕ} (t : Fin n → ℝ) (z : Output n) : ℝ :=
    ∏ i, (μ₁ (z i) * Real.exp (t i * (((z i).val : ℝ) - 1))) / normalizer (t i)

  have expTilt_pos {n : ℕ} (t : Fin n → ℝ) (z : Output n) :
      0 < expTilt t z := by
    apply prod_pos
    intro i _
    exact div_pos (mul_pos (μ₁_pos _) (Real.exp_pos _)) (normalizer_pos _)

  have expTilt_isMass {n : ℕ} (t : Fin n → ℝ) : IsMass (expTilt t) := by
    refine ⟨fun z => (expTilt_pos t z).le, ?_⟩
    unfold expTilt
    rw [← Fintype.prod_sum (fun i (z : Fin 3) =>
      μ₁ z * Real.exp (t i * ((z.val : ℝ) - 1)) / normalizer (t i))]
    simp_rw [← sum_div]
    change (∏ i, normalizer (t i) / normalizer (t i)) = 1
    simp [div_self (normalizer_pos _).ne']

  have log_expTilt {n : ℕ} (t : Fin n → ℝ) (z : Output n) :
      Real.log (expTilt t z) = Real.log (μ n z) +
        ∑ i, (t i * (((z i).val : ℝ) - 1) - Real.log (normalizer (t i))) := by
    simp only [expTilt, μ]
    rw [Real.log_prod (fun i _ => (div_pos (mul_pos (μ₁_pos _) (Real.exp_pos _))
      (normalizer_pos (t i))).ne'), Real.log_prod (fun i _ => (μ₁_pos (z i)).ne')]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Real.log_div (mul_ne_zero (μ₁_pos _).ne' (Real.exp_pos _).ne') (normalizer_pos _).ne',
      Real.log_mul (μ₁_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

  have cross_expTilt {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q) (t : Fin n → ℝ) :
      cross (mass p q) (expTilt t) = cross (mass p q) (μ n) +
        ∑ i, (t i * (bias p i + bias q i) - Real.log (normalizer (t i))) := by
    unfold cross
    simp only [log_expTilt, mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h (z : Output n) :
        mass p q z * (t i * (((z i).val : ℝ) - 1) - Real.log (normalizer (t i))) =
          t i * (mass p q z * (((z i).val : ℝ) - 1)) -
            mass p q z * Real.log (normalizer (t i)) := by ring
    simp_rw [h, sum_sub_distrib, ← sum_mul, ← mul_sum, (isMass_mass hp hq).2, one_mul]
    have hc := centered_mean hp hq i
    unfold expect at hc
    rw [hc]
    ring

  have entropy_μ (n : ℕ) : entropy (μ n) = (n : ℝ) * (3 / 2 * Real.log 2) := by
    have h : entropy (μ n) = -cross (μ n) (μ n) := by
      simp only [entropy, cross, Real.negMulLog, ← sum_neg_distrib, neg_mul]
    rw [h]
    nth_rw 1 [← funext (mass_uniform n)]
    rw [cross_μ (uniform_isMass n) (uniform_isMass n)]
    simp [bias_uniform]

  have entropy_lt_uniform {n : ℕ} {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q)
      (hne : mass p q ≠ μ n) : entropy (mass p q) < entropy (μ n) := by
    let w (i : Fin n) := bias p i + bias q i
    let t (i : Fin n) := 2 * w i
    have hn (i : Fin n) : t i * (bias p i + bias q i) - Real.log (normalizer (t i)) ≥ w i ^ 2 := by
      have h := log_normalizer_le (t i)
      dsimp [t] at h ⊢
      change (2 * w i) * w i - _ ≥ _
      nlinarith only [h]
    have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hn i)
    have hG := entropy_le_cross (isMass_mass hp hq) (expTilt_isMass t) (expTilt_pos t)
    rw [cross_expTilt hp hq, cross_μ hp hq] at hG
    rw [entropy_μ]
    by_cases hxy : (∑ i, bias p i * bias q i) ≤ 0
    · have h := entropy_lt_cross (isMass_mass hp hq)
        ⟨fun z => (μ_pos z).le, sum_μ n⟩ μ_pos hne
      rw [cross_μ hp hq] at h
      have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * Real.log 2 by positivity) hxy]
    · have hxy' : 0 < ∑ i, bias p i * bias q i := lt_of_not_ge hxy
      have hs : (4 : ℝ) * (∑ i, bias p i * bias q i) ≤ ∑ i, w i ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        dsimp [w]
        nlinarith only [sq_nonneg (bias p i - bias q i)]
      have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      have hmul := mul_lt_mul_of_pos_right (show 2 * Real.log 2 < 4 by linarith) hxy'
      nlinarith only [hs, hsum, hG, hmul]

  let density {n : ℕ} (p : Bits n → ℝ) (x : Bits n) : ℝ :=
    p x / uniform x

  have uniform_pos {n : ℕ} (x : Bits n) : 0 < uniform x := by
    unfold uniform
    positivity

  have density_coeff_empty {n : ℕ} {p : Bits n → ℝ} (hp : IsMass p) :
      coeff (density p) empty = 1 := by
    rw [coeff_empty]
    have he (x : Bits n) : uniform x * density p x = p x := by
      unfold density
      field_simp [(uniform_pos x).ne']
    simpa only [he] using hp.2

  have density_coeff_bound {n : ℕ} {p : Bits n → ℝ} {e : ℝ} (a : Bits n)
      (ha : a ≠ empty) (h : ∀ x, |density p x - 1| ≤ e) :
      |coeff (density p) a| ≤ e := by
    have h0 : ∑ x, uniform x * walsh a x = 0 := by
      simpa only [walsh_empty, mul_one, if_neg ha] using walsh_orthogonal a empty
    have he : coeff (density p) a = coeff (fun x => density p x - 1) a := by
      unfold coeff
      simp_rw [mul_sub, mul_one, sub_mul, sum_sub_distrib, h0, sub_zero]
    rw [he]
    exact coeff_abs_le _ _ h

  have kernel_product {n : ℕ} (z : Output n) (x y : Bits n) :
      (∏ i, kernel (x i) (y i) (z i)) =
        if addBits x y = z then uniform x * uniform y / μ n z else 0 := by
    classical
    by_cases h : addBits x y = z
    · have hi (i : Fin n) : (addBit (x i) (y i)).val = (z i).val := congrArg Fin.val (congrFun h i)
      simp only [kernel, hi, if_true, if_pos h, prod_div_distrib, prod_const, card_univ,
        Fintype.card_fin, μ, uniform]
      congr 1
      rw [← mul_pow]
      norm_num
      rw [one_div, inv_pow]
    · obtain ⟨i, hi⟩ : ∃ i, (addBit (x i) (y i)).val ≠ (z i).val := by
        by_contra! he
        exact h (funext fun i => Fin.ext (he i))
      rw [if_neg h]
      exact prod_eq_zero (Finset.mem_univ i) (by simp [kernel, hi])

  have kernel_expect_density {n : ℕ} (p q : Bits n → ℝ) (z : Output n) :
      ratio (mass p q) z =
        ∑ x : Bits n, ∑ y : Bits n,
          (∏ i, kernel (x i) (y i) (z i)) * (density p x * density q y) := by
    classical
    simp only [ratio]
    rw [mass_eq_sum, sum_div]
    simp_rw [sum_div, kernel_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : addBits x y = z
    · simp only [h, if_true, density]
      field_simp [(uniform_pos x).ne', (uniform_pos y).ne', (μ_pos z).ne']
    · simp [h]

  have kernel_sum {n : ℕ} (z : Output n) :
      (∑ x : Bits n, ∑ y : Bits n, ∏ i, kernel (x i) (y i) (z i)) = 1 := by
    have h (x : Bits n) : density uniform x = 1 := div_self (uniform_pos x).ne'
    have he := kernel_expect_density uniform uniform z
    have hm : mass (uniform (n := n)) uniform = μ n := funext (mass_uniform n)
    rw [hm, show ratio (μ n) z = 1 from div_self (μ_pos z).ne'] at he
    simpa only [h, mul_one] using he.symm

  have ratio_bounds {n : ℕ} {p q : Bits n → ℝ} (z : Output n)
      (hp : ∀ x, |density p x - 1| ≤ 1 / 20) (hq : ∀ x, |density q x - 1| ≤ 1 / 20) :
      0 < ratio (mass p q) z ∧ ratio (mass p q) z ≤ 9 / 8 := by
    have hn (x y : Bits n) : 0 ≤ ∏ i, kernel (x i) (y i) (z i) := by
      apply prod_nonneg
      intro i _
      unfold kernel
      split
      · exact div_nonneg (by norm_num) (μ₁_pos _).le
      · exact le_rfl
    have he (x y : Bits n) : (19 / 20 : ℝ) ^ 2 ≤ density p x * density q y ∧
        density p x * density q y ≤ 9 / 8 := by
      have hxp := abs_le.mp (hp x)
      have hxq := abs_le.mp (hq y)
      have hlo := mul_le_mul (show 19 / 20 ≤ density p x by linarith [hxp.1])
        (show 19 / 20 ≤ density q y by linarith [hxq.1])
        (by norm_num) (show 0 ≤ density p x by linarith [hxp.1])
      have hhi := mul_le_mul (show density p x ≤ 21 / 20 by linarith [hxp.2])
        (show density q y ≤ 21 / 20 by linarith [hxq.2])
        (show 0 ≤ density q y by linarith [hxq.1]) (by norm_num)
      exact ⟨by simpa [pow_two] using hlo, hhi.trans (by norm_num)⟩
    have hsum (c : ℝ) :
        ∑ x : Bits n, ∑ y : Bits n, (∏ i, kernel (x i) (y i) (z i)) * c = c := by
      simp_rw [← sum_mul, kernel_sum, one_mul]
    rw [kernel_expect_density]
    refine ⟨(by norm_num : 0 < (19 / 20 : ℝ) ^ 2).trans_le ?_, ?_⟩
    · rw [← hsum ((19 / 20 : ℝ) ^ 2)]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (he x y).1 (hn x y)
    · rw [← hsum (9 / 8)]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (he x y).2 (hn x y)

  have ratio_expand {n : ℕ} (p q : Bits n → ℝ) (z : Output n) :
      ratio (mass p q) z = ∑ a, ∑ b,
        coeff (density p) a * coeff (density q) b * basis a b z := by
    let c := coeff (density p)
    let d := coeff (density q)
    let K := fun (x y : Bits n) => ∏ i, kernel (x i) (y i) (z i)
    change _ = ∑ a, ∑ b, c a * d b * basis a b z
    rw [kernel_expect_density]
    have h (x y : Bits n) : K x y * (density p x * density q y) =
        ∑ a, ∑ b, c a * d b * (K x y * walsh a x * walsh b y) := by
      have hp : density p x = ∑ a, c a * walsh a x := (walsh_expand _ _).symm
      have hq : density q y = ∑ b, d b * walsh b y := (walsh_expand _ _).symm
      rw [hp, hq]
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring
    change (∑ x, ∑ y, K x y * (density p x * density q y)) = _
    simp only [h]
    have hb (a b : Bits n) : basis a b z = ∑ x, ∑ y, K x y * walsh a x * walsh b y := by
      simp [basis, K, walsh, prod_mul_distrib]
    simp only [hb, mul_sum]
    let L (x y a b : Bits n) := c a * d b * (K x y * walsh a x * walsh b y)
    change (∑ x, ∑ y, ∑ a, ∑ b, L x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, L x y a b
    calc
      _ = ∑ x, ∑ a, ∑ y, ∑ b, L x y a b := sum_congr rfl fun x _ => sum_comm
      _ = ∑ a, ∑ x, ∑ y, ∑ b, L x y a b := sum_comm
      _ = ∑ a, ∑ x, ∑ b, ∑ y, L x y a b :=
        sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_comm

  let normMode {n : ℕ} (β : ℝ) (s : Bits n) : ℝ :=
    ∏ i, if (s i).val = 0 then 1 else β

  let scale {n : ℕ} (γ : ℝ) (s : Bits n) : ℝ :=
    ∏ i, if (s i).val = 0 then 1 else Real.sqrt γ

  have normMode_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) (s : Bits n) :
      0 < normMode β s := by
    apply prod_pos
    intro i _
    split <;> positivity

  have normMode_empty {n : ℕ} (β : ℝ) : normMode (n := n) β empty = 1 := by
    simp [normMode, empty]

  have scale_sq {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (s : Bits n) :
      scale γ s ^ 2 = normMode γ s := by
    simp only [scale, normMode]
    rw [← Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    split <;> simp [Real.sq_sqrt hγ]

  have scale_nonneg {n : ℕ} (γ : ℝ) (s : Bits n) : 0 ≤ scale γ s := by
    apply prod_nonneg
    intro i _
    split <;> positivity

  have scale_le_one {n : ℕ} {γ : ℝ} (hγ : γ ≤ 1) (s : Bits n) :
      scale γ s ≤ 1 := by
    unfold scale
    conv_rhs => rw [← prod_const_one (s := (univ : Finset (Fin n)))]
    apply Finset.prod_le_prod
    · intro i _
      split <;> positivity
    · intro i _
      split
      · rfl
      · exact Real.sqrt_le_one.mpr hγ

  have scale_empty {n : ℕ} (γ : ℝ) : scale (n := n) γ empty = 1 := by
    simp [scale, empty]

  have scale_mul {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (a b : Bits n) :
      scale γ a * scale γ b = scale γ (xor a b) *
        ∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else γ := by
    simp only [scale, ← prod_mul_distrib, xor]
    refine prod_congr rfl fun i _ => ?_
    have h (x y : Fin 2) :
        (if x.val = 0 then 1 else Real.sqrt γ) * (if y.val = 0 then 1 else Real.sqrt γ) =
          (if (parity x y).val = 0 then 1 else Real.sqrt γ) *
            (if x.val = 0 ∨ y.val = 0 then 1 else γ) := by
      have hx (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;>
        norm_num [parity, ← sq, Real.sq_sqrt hγ]
    exact h (a i) (b i)

  have xor_empty {n : ℕ} (a : Bits n) : xor a empty = a := by
    funext i
    change parity (a i) 0 = a i
    generalize a i = v
    fin_cases v <;> decide

  have empty_xor {n : ℕ} (a : Bits n) : xor empty a = a := by
    funext i
    change parity 0 (a i) = a i
    rw [parity_comm]
    exact congrFun (xor_empty a) i

  have xor_eq_iff {n : ℕ} (a b s : Bits n) : s = xor a b ↔ b = xor a s := by
    constructor
    · rintro rfl
      exact (xor_cancel a b).symm
    · rintro rfl
      exact (xor_cancel a s).symm

  have normMode_ratio {n : ℕ} {β γ : ℝ} (hγ : 0 < γ) (hβ : γ ≤ β)
      (s : Bits n) (hs : s ≠ empty) :
      β / γ * normMode γ s ≤ normMode β s := by
    obtain ⟨i, hi⟩ : ∃ i, (s i).val ≠ 0 := by
      by_contra! h
      exact hs (funext fun i => Fin.ext (h i))
    classical
    unfold normMode
    rw [← prod_erase_mul _ _ (Finset.mem_univ i), ← prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [if_neg hi]
    have h : (∏ j ∈ univ.erase i, if (s j).val = 0 then 1 else γ) ≤
        ∏ j ∈ univ.erase i, if (s j).val = 0 then 1 else β := by
      apply Finset.prod_le_prod
      · intro j _
        split <;> positivity
      · intro j _
        split
        · exact le_rfl
        · exact hβ
    have he :
        β / γ * ((∏ j ∈ univ.erase i, if (s j).val = 0 then 1 else γ) * γ) =
          (∏ j ∈ univ.erase i, if (s j).val = 0 then 1 else γ) * β := by
      field_simp [hγ.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right h (hγ.le.trans hβ)

  have scaled_projection {n : ℕ} (β : ℝ) (p q : Bits n → ℝ) (s : Bits n)
      (hγ : 0 ≤ 2 * β - 1) :
      scale (2 * β - 1) s *
        ((∑ z, productWeight β z * mode s z * ratio (mass p q) z) / normMode β s) =
      convolution (fun a => scale (2 * β - 1) a * coeff (density p) a)
        (fun b => scale (2 * β - 1) b * coeff (density q) b) s := by
    classical
    let γ := 2 * β - 1
    let A := coeff (density p)
    let B := coeff (density q)
    have proj (a b : Bits n) :
        (∑ z, productWeight β z * mode s z * (A a * B b * basis a b z)) =
          A a * B b * (if s = xor a b then normMode β s *
            ∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else γ else 0) := by
      have h := basis_projection β a b s
      change (∑ z, productWeight β z * mode s z * basis a b z) =
        if s = xor a b then normMode β s *
          ∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else γ else 0 at h
      rw [← h, mul_sum _ _ (A a * B b)]
      exact sum_congr rfl fun z _ => by ring
    have he : (∑ z, productWeight β z * mode s z * ratio (mass p q) z) =
        ∑ a, ∑ b, A a * B b * (if s = xor a b then normMode β s *
          ∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else γ else 0) := by
      simp_rw [ratio_expand, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      exact sum_congr rfl fun b _ => proj a b
    rw [he]
    simp only [convolution, sum_div, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hh (b : Bits n) :
        scale γ s * (A a * B b * (if s = xor a b then normMode β s *
          ∏ i, if (a i).val = 0 ∨ (b i).val = 0 then 1 else γ else 0) / normMode β s) =
          if b = xor a s then (scale γ a * A a) * (scale γ b * B b) else 0 := by
      by_cases h : b = xor a s
      · have hs := (xor_eq_iff a b s).mpr h
        simp only [if_pos hs, if_pos h]
        have hz := (normMode_pos (show 0 < β by linarith) s).ne'
        have hm := scale_mul hγ a b
        rw [← hs] at hm
        field_simp [hz]
        linear_combination -(A a * B b) * hm
      · have hs : ¬ s = xor a b := fun he => h ((xor_eq_iff a b s).mp he)
        simp [h, hs]
    calc
      _ = ∑ b, if b = xor a s then (scale γ a * A a) * (scale γ b * B b) else 0 :=
        sum_congr rfl fun b _ => hh b
      _ = _ := sum_at (xor a s) _

  let weightedCoeff {n : ℕ} (β : ℝ) (f : Output n → ℝ) (s : Bits n) : ℝ :=
    (∑ z, productWeight β z * mode s z * f z) / normMode β s

  have weightedCoeff_const {n : ℕ} {β : ℝ} (hβ : 0 < β) (s : Bits n) :
      weightedCoeff β (fun _ => 1) s = if s = empty then 1 else 0 := by
    have h := mode_orthogonal β s empty
    simp only [mode_empty, mul_one] at h
    change (∑ z, productWeight β z * mode s z) = if s = empty then normMode β s else 0 at h
    simp only [weightedCoeff, mul_one, h]
    split <;> simp [(normMode_pos hβ s).ne']

  have weightedCoeff_sub {n : ℕ} (β : ℝ) (f g : Output n → ℝ) (s : Bits n) :
      weightedCoeff β (fun z => f z - g z) s = weightedCoeff β f s - weightedCoeff β g s := by
    simp only [weightedCoeff, mul_sub, sum_sub_distrib, sub_div]

  have bessel_modes {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (f : Output n → ℝ) :
      (∑ s, normMode β s * weightedCoeff β f s ^ 2) ≤
        expect (productWeight β) (fun z => f z ^ 2) := by
    classical
    let P := productWeight (n := n) β
    have hP (z : Output n) : 0 ≤ P z := (productWeight_isMass hβ.le hβ').1 z
    let v (s : Bits n) : EuclideanSpace ℝ (Output n) :=
      WithLp.toLp 2 fun z => Real.sqrt (P z) * mode s z / Real.sqrt (normMode β s)
    let u : EuclideanSpace ℝ (Output n) := WithLp.toLp 2 fun z => Real.sqrt (P z) * f z
    have hinner (s t : Bits n) :
        ⟪v s, v t⟫_ℝ = (∑ z, P z * mode s z * mode t z) /
          (Real.sqrt (normMode β s) * Real.sqrt (normMode β t)) := by
      rw [PiLp.inner_apply, sum_div]
      simp only [Real.inner_apply]
      refine sum_congr rfl fun z _ => ?_
      change (Real.sqrt (P z) * mode s z / Real.sqrt (normMode β s)) *
        (Real.sqrt (P z) * mode t z / Real.sqrt (normMode β t)) = _
      rw [div_mul_div_comm]
      congr 1
      rw [show Real.sqrt (P z) * mode s z * (Real.sqrt (P z) * mode t z) =
        (Real.sqrt (P z)) ^ 2 * mode s z * mode t z by ring, Real.sq_sqrt (hP z)]
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro s t
      rw [hinner]
      change (∑ z, productWeight β z * mode s z * mode t z) / _ = _
      rw [mode_orthogonal]
      by_cases he : s = t
      · subst t
        simp only [if_true]
        rw [← sq, Real.sq_sqrt (normMode_pos hβ s).le]
        exact div_self (normMode_pos hβ s).ne'
      · simp [he]
    have hcoeff (s : Bits n) : ⟪v s, u⟫_ℝ = Real.sqrt (normMode β s) * weightedCoeff β f s := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      unfold weightedCoeff
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      change (Real.sqrt (P z) * mode s z / Real.sqrt (normMode β s)) *
        (Real.sqrt (P z) * f z) = _
      have hh := Real.sq_sqrt (normMode_pos hβ s).le
      have hz := Real.sq_sqrt (hP z)
      have hs := (Real.sqrt_pos.2 (normMode_pos hβ s)).ne'
      field_simp [hs, (normMode_pos hβ s).ne']
      linear_combination (normMode β s * mode s z * f z) * hz -
        (P z * mode s z * f z) * hh
    have hb := hv.sum_inner_products_le (s := (univ : Finset (Bits n))) u
    simp only [hcoeff, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (normMode_pos hβ _).le, EuclideanSpace.real_norm_sq_eq] at hb
    simp only [expect]
    refine hb.trans_eq ?_
    refine sum_congr rfl fun z _ => ?_
    change (Real.sqrt (P z) * f z) ^ 2 = P z * f z ^ 2
    rw [mul_pow, Real.sq_sqrt (hP z)]

  have scaled_bessel {n : ℕ} {β γ : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) (hβ : β ≤ 1)
      (f : Output n → ℝ) :
      β / γ * l2 (fun s => if s = empty then 0 else scale γ s * weightedCoeff β f s) ^ 2 ≤
        expect (productWeight β) (fun z => f z ^ 2) := by
    classical
    have hβ' : 0 < β := hγ.trans_le hβγ
    rw [l2_sq, mul_sum]
    apply le_trans _ (bessel_modes hβ' hβ f)
    refine sum_le_sum fun s _ => ?_
    by_cases hs : s = empty
    · simp only [hs, if_true, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (normMode_pos hβ' _).le (sq_nonneg _)
    · rw [if_neg hs, mul_pow, scale_sq hγ.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (normMode_ratio hγ hβγ s hs) (sq_nonneg _)

  let epsilon (n : ℕ) : ℝ := 1 / (20 * (Fintype.card (Bits n) : ℝ))

  have epsilon_pos (n : ℕ) : 0 < epsilon n := by
    unfold epsilon
    have h : 0 < Fintype.card (Bits n) := Fintype.card_pos
    positivity

  have epsilon_le (n : ℕ) : epsilon n ≤ 1 / 20 := by
    unfold epsilon
    have h : 1 ≤ (Fintype.card (Bits n) : ℝ) := by exact_mod_cast Fintype.card_pos (α := Bits n)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

  have nearOne_of_local (n : ℕ)
      (local_bound : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ {p q : Bits n → ℝ}, IsMass p → IsMass q →
        (∀ x, |density p x - 1| ≤ epsilon n) → (∀ x, |density q x - 1| ≤ epsilon n) →
        mass p q ≠ μ n → powerSum α (mass p q) < powerSum α (μ n)) :
      ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧
        ∀ α, α₀ < α → α < 1 → ∀ p q : Bits n → ℝ, IsMass p → IsMass q →
          mass p q ≠ μ n → powerSum α (mass p q) < powerSum α (μ n) := by
    classical
    let E := (Bits n → ℝ) × (Bits n → ℝ)
    let J : E → ℝ := fun pq => entropy (mass pq.1 pq.2)
    let K : Set E := (stdSimplex ℝ (Bits n)).prod (stdSimplex ℝ (Bits n)) ∩
      {pq | (∃ x, epsilon n ≤ |density pq.1 x - 1|) ∨
        (∃ x, epsilon n ≤ |density pq.2 x - 1|)}
    have hJ : Continuous J := continuous_entropy.comp (continuous_pi fun z => continuous_mass z)
    have hK : IsCompact K := by
      apply ((isCompact_stdSimplex ℝ (Bits n)).prod (isCompact_stdSimplex ℝ (Bits n))).inter_right
      apply IsClosed.union
      · change IsClosed ({pq : E | ∃ x, epsilon n ≤ |density pq.1 x - 1|} : Set E)
        rw [show {pq : E | ∃ x, epsilon n ≤ |density pq.1 x - 1|} =
          ⋃ x : Bits n, {pq : E | epsilon n ≤ |density pq.1 x - 1|} by ext pq; simp]
        exact isClosed_iUnion_of_finite fun x => isClosed_le continuous_const
          ((((continuous_apply x).comp continuous_fst).div_const _).sub continuous_const).abs
      · change IsClosed ({pq : E | ∃ x, epsilon n ≤ |density pq.2 x - 1|} : Set E)
        rw [show {pq : E | ∃ x, epsilon n ≤ |density pq.2 x - 1|} =
          ⋃ x : Bits n, {pq : E | epsilon n ≤ |density pq.2 x - 1|} by ext pq; simp]
        exact isClosed_iUnion_of_finite fun x => isClosed_le continuous_const
          ((((continuous_apply x).comp continuous_snd).div_const _).sub continuous_const).abs
    have outside (p q : Bits n → ℝ) (hp : IsMass p) (hq : IsMass q)
        (h : ¬ ((∀ x, |density p x - 1| ≤ epsilon n) ∧ (∀ x, |density q x - 1| ≤ epsilon n))) :
        (p, q) ∈ K := by
      refine ⟨⟨hp, hq⟩, ?_⟩
      rw [not_and_or] at h
      rcases h with h | h <;> push Not at h
      · obtain ⟨x, hx⟩ := h
        exact Or.inl ⟨x, hx.le⟩
      · obtain ⟨x, hx⟩ := h
        exact Or.inr ⟨x, hx.le⟩
    by_cases hKn : K.Nonempty
    · obtain ⟨pq, hpq, hmax⟩ := hK.exists_isMaxOn hKn hJ.continuousOn
      have hne : mass pq.1 pq.2 ≠ μ n := by
        intro he
        obtain ⟨he₁, he₂⟩ := diagonal_uniform hpq.1.1 hpq.1.2 he
        have hu (x : Bits n) : density uniform x = 1 := div_self (uniform_pos x).ne'
        have h := hpq.2
        change (∃ x, epsilon n ≤ |density pq.1 x - 1|) ∨
          (∃ x, epsilon n ≤ |density pq.2 x - 1|) at h
        simp only [he₁, he₂, hu, sub_self, abs_zero] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (not_le_of_gt (epsilon_pos n)) h
      let gap := entropy (μ n) - J pq
      have hgap : 0 < gap := sub_pos.mpr (entropy_lt_uniform hpq.1.1 hpq.1.2 hne)
      let C : ℝ := Fintype.card (Output n)
      have hC : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos (α := Output n)
      let d := min (1 / 2 : ℝ) (gap / (32 * C))
      have hd : 0 < d := lt_min (by norm_num) (div_pos hgap (by positivity))
      have hd' : d ≤ 1 / 2 := min_le_left _ _
      refine ⟨1 - d, by linarith, by linarith, ?_⟩
      intro α hα hα' p q hp hq hne'
      have ha : 1 / 2 ≤ α := by linarith
      by_cases h : (∀ x, |density p x - 1| ≤ epsilon n) ∧ (∀ x, |density q x - 1| ≤ epsilon n)
      · exact local_bound (by linarith) hα' hp hq h.1 h.2 hne'
      · have hKmem := outside p q hp hq h
        have hH : entropy (mass p q) ≤ J pq := hmax hKmem
        have err₁ := (abs_le.mp (powerSum_entropy_error (isMass_mass hp hq) ha hα')).2
        have err₂ := (abs_le.mp (powerSum_entropy_error
          (show IsMass (μ n) from ⟨fun z => (μ_pos z).le, sum_μ n⟩) ha hα')).1
        change _ ≤ C * (8 * (1 - α)) at err₁
        change -(C * (8 * (1 - α))) ≤ _ at err₂
        have hb : d ≤ gap / (32 * C) := min_le_right _ _
        have hb' := (le_div_iff₀ (show 0 < 32 * C by positivity)).mp hb
        have hc := mul_lt_mul_of_pos_left (show 1 - α < d by linarith) (show 0 < 32 * C by positivity)
        have hc' : 2 * (C * (8 * (1 - α))) < gap := by nlinarith
        apply (sub_lt_sub_iff_right (1 : ℝ)).mp
        apply (div_lt_div_iff_of_pos_right (sub_pos.mpr hα')).mp
        dsimp [gap] at hc'
        linarith only [hH, err₁, err₂, hc']
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro α hα hα' p q hp hq hne'
      have hh : (∀ x, |density p x - 1| ≤ epsilon n) ∧ (∀ x, |density q x - 1| ≤ epsilon n) := by
        by_contra h
        exact hKn ⟨(p, q), outside p q hp hq h⟩
      exact local_bound (by linarith) hα' hp hq hh.1 hh.2 hne'

  let rho (α : ℝ) : ℝ := (2 : ℝ) ^ (α - 1)

  let beta (α : ℝ) : ℝ := 1 / (1 + rho α)

  have rho_pos (α : ℝ) : 0 < rho α := Real.rpow_pos_of_pos (by norm_num) _

  have rho_lt_one {α : ℝ} (hα : α < 1) : rho α < 1 := by
    unfold rho
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show α - 1 < 0 by linarith)

  have beta_pos (α : ℝ) : 0 < beta α := one_div_pos.mpr (by linarith [rho_pos α])

  have beta_le_one (α : ℝ) : beta α ≤ 1 := by
    unfold beta
    exact (div_le_one (by linarith [rho_pos α])).mpr (by linarith [rho_pos α])

  have gamma_pos {α : ℝ} (hα : α < 1) : 0 < 2 * beta α - 1 := by
    have h : (1 / 2 : ℝ) < beta α := by
      unfold beta
      apply (lt_div_iff₀ (show 0 < 1 + rho α by linarith [rho_pos α])).mpr
      linarith [rho_lt_one hα]
    linarith

  have gamma_lt {α : ℝ} (hα : α < 1) :
      (2 * beta α - 1) / beta α < 1 - α := by
    have hβ := beta_pos α
    have he : (2 * beta α - 1) / beta α = 1 - rho α := by
      unfold beta
      have h : 1 + rho α ≠ 0 := by linarith [rho_pos α]
      field_simp
      ring
    rw [he]
    unfold rho
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := Real.add_one_le_exp (Real.log 2 * (α - 1))
    have hl : Real.log 2 < 1 := by
      have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hm := mul_lt_mul_of_neg_right hl (show α - 1 < 0 by linarith)
    nlinarith only [h, hm]

  have tilt_eq_productWeight (n : ℕ) (α : ℝ) : tilt (n := n) α = productWeight (beta α) := by
    let a : ℝ := (1 / 4 : ℝ) ^ α
    let b : ℝ := (1 / 2 : ℝ) ^ α
    let c : ℝ := a + b + a
    have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have h : b = 2 * a * rho α := by
      change (1 / 2 : ℝ) ^ α = 2 * (1 / 4 : ℝ) ^ α * 2 ^ (α - 1)
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have he := Real.mul_rpow (x := (1 / 4 : ℝ)) (y := 2) (z := α) (by norm_num) (by norm_num)
      norm_num at he
      rw [he]
      ring
    funext z
    unfold tilt productWeight
    rw [powerSum_μ]
    change μ n z ^ α / c ^ n = _
    have he : c ^ n = ∏ _ : Fin n, c := by simp
    rw [he]
    simp only [μ]
    rw [← Real.finsetProd_rpow univ _ (fun i _ => (μ₁_pos (z i)).le) α,
      ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hz : z i = 1 ↔ (z i).val = 1 := Fin.ext_iff
    unfold μ₁ coordWeight beta
    simp only [hz]
    have hp : 0 < 1 + rho α := by linarith [rho_pos α]
    have hc : c = 2 * a * (1 + rho α) := by unfold c; rw [h]; ring
    by_cases hzi : (z i).val = 1
    · simp only [hzi, if_true]
      change b / c = _
      rw [h, hc]
      field_simp [ha.ne', hp.ne']
      ring
    · simp only [hzi, if_false]
      change a / c = _
      rw [hc]
      field_simp [ha.ne', hp.ne']

  have expect_ratio_sub_one {n : ℕ} (α : ℝ) (r : Output n → ℝ) :
      expect (tilt α) (fun z => ratio r z - 1) = expect (tilt α) (ratio r) - 1 := by
    unfold expect
    simp_rw [mul_sub, mul_one, sum_sub_distrib, (tilt_isMass n α).2]

  have powerSum_strict_of_expect_ratio_le {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
      {r : Output n → ℝ} (hr : ∀ z, 0 ≤ r z) (hne : r ≠ μ n)
      (hmean : expect (tilt α) (ratio r) ≤ 1) :
      powerSum α r < powerSum α (μ n) := by
    classical
    obtain ⟨z, hz⟩ : ∃ z, r z ≠ μ n z := by
      by_contra! h
      exact hne (funext h)
    have hnez : ratio r z ≠ 1 := by
      intro h
      apply hz
      simpa only [one_mul] using (div_eq_iff (μ_pos z).ne').mp h
    have h : expect (tilt α) (fun z => ratio r z ^ α) <
        ∑ z, tilt α z * (1 + α * (ratio r z - 1)) :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
        (rpow_tangent hα hα' (div_nonneg (hr i) (μ_pos i).le)) (tilt_pos α i).le)
        ⟨z, Finset.mem_univ z, mul_lt_mul_of_pos_left
          (rpow_tangent_strict hα hα' (div_nonneg (hr z) (μ_pos z).le) hnez) (tilt_pos α z)⟩
    have he : (∑ z, tilt α z * (1 + α * (ratio r z - 1))) =
        1 + α * (expect (tilt α) (ratio r) - 1) := by
      simp only [expect, mul_add, mul_one, sum_add_distrib, mul_left_comm (tilt α _),
        ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, (tilt_isMass n α).2, one_mul]
    rw [he, expect_ratio_rpow α hr] at h
    apply (div_lt_one (powerSum_μ_pos n α)).mp
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hmean)]

  have powerSum_quadratic {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
      {r : Output n → ℝ} (hr : ∀ z, 0 ≤ r z)
      (hR : ∀ z, 0 < ratio r z ∧ ratio r z ≤ 9 / 8) :
      powerSum α r / powerSum α (μ n) ≤
        1 + α * expect (tilt α) (fun z => ratio r z - 1) -
          (α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2)) * expect (tilt α) (fun z => (ratio r z - 1) ^ 2) := by
    let c := α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2)
    have hb : expect (tilt α) (fun z => ratio r z ^ α) ≤
        ∑ z, tilt α z * (1 + α * (ratio r z - 1) - c * (ratio r z - 1) ^ 2) := by
      unfold expect
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (rpow_quadratic hα hα' (by norm_num) (hR z).1 (hR z).2) (tilt_pos α z).le
    rw [← expect_ratio_rpow α hr]
    refine hb.trans_eq ?_
    change _ = 1 + α * expect (tilt α) (fun z => ratio r z - 1) -
      c * expect (tilt α) (fun z => (ratio r z - 1) ^ 2)
    simp only [expect, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,
      mul_left_comm (tilt α _), ← mul_sum, ← sum_mul, (tilt_isMass n α).2, one_mul]

  let unitCoeff (n : ℕ) (s : Bits n) : ℝ := if s = empty then 1 else 0

  have convolution_with_unit {n : ℕ} (f : Bits n → ℝ) (s : Bits n) :
      convolution f (unitCoeff n) s = f s := by
    classical
    have h (a : Bits n) : xor a s = empty ↔ a = s := by
      constructor
      · intro he
        simpa only [he, xor_empty] using (xor_cancel a s)
      · rintro rfl
        have he := xor_cancel a (empty (n := n))
        rwa [xor_empty] at he
    simp only [convolution, unitCoeff, h, mul_ite, mul_one, mul_zero]
    exact sum_at s f

  have unit_convolution {n : ℕ} (f : Bits n → ℝ) (s : Bits n) :
      convolution (unitCoeff n) f s = f s := by
    classical
    simp only [convolution, unitCoeff, ite_mul, one_mul, zero_mul]
    exact (sum_at empty (fun x => f (xor x s))).trans (congrArg f (empty_xor s))

  have convolution_units_expand {n : ℕ} (f g : Bits n → ℝ) (s : Bits n) :
      convolution (fun a => f a + unitCoeff n a) (fun a => g a + unitCoeff n a) s =
        convolution f g s + f s + g s + unitCoeff n s := by
    calc
      _ = convolution f g s + convolution f (unitCoeff n) s +
          convolution (unitCoeff n) g s + convolution (unitCoeff n) (unitCoeff n) s := by
        simp only [convolution, add_mul, mul_add, sum_add_distrib]
        ring
      _ = _ := by rw [convolution_with_unit, unit_convolution, unit_convolution]

  have small_scale_sum {n : ℕ} {p : Bits n → ℝ} {γ : ℝ} (hγ : γ ≤ 1)
      (hp : ∀ x, |density p x - 1| ≤ epsilon n) :
      (∑ s, |if s = empty then 0 else scale γ s * coeff (density p) s|) ≤ 1 / 20 := by
    classical
    have h (s : Bits n) : |if s = empty then 0 else scale γ s * coeff (density p) s| ≤ epsilon n := by
      by_cases hs : s = empty
      · simpa only [hs, if_true, abs_zero] using (epsilon_pos n).le
      · rw [if_neg hs, abs_mul, abs_of_nonneg (scale_nonneg γ s)]
        exact (mul_le_mul_of_nonneg_right (scale_le_one hγ s) (abs_nonneg _)).trans
          (by simpa only [one_mul] using density_coeff_bound s hs hp)
    have he := sum_le_sum (s := (univ : Finset (Bits n))) (fun s _ => h s)
    have hc : (Fintype.card (Bits n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hs : (∑ _ : Bits n, epsilon n) = 1 / 20 := by
      simp only [sum_const, card_univ, nsmul_eq_mul, epsilon]
      field_simp
    exact he.trans_eq hs

  have local_strict {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
      {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q)
      (hp' : ∀ x, |density p x - 1| ≤ epsilon n) (hq' : ∀ x, |density q x - 1| ≤ epsilon n)
      (hne : mass p q ≠ μ n) :
      powerSum α (mass p q) < powerSum α (μ n) := by
    classical
    let β := beta α
    let γ := 2 * β - 1
    let d := fun z => ratio (mass p q) z - 1
    let a := fun s => if s = empty then 0 else scale γ s * coeff (density p) s
    let b := fun s => if s = empty then 0 else scale γ s * coeff (density q) s
    have hβ : 0 < β := beta_pos α
    have hβ' : β ≤ 1 := beta_le_one α
    have hγ : 0 < γ := gamma_pos hα'
    have hγβ : γ ≤ β := by dsimp [γ]; linarith
    have hr := (isMass_mass hp hq).1
    have unit (m : Bits n → ℝ) (hm : IsMass m) (s : Bits n) :
        scale γ s * coeff (density m) s =
          (if s = empty then 0 else scale γ s * coeff (density m) s) + unitCoeff n s := by
      by_cases h : s = empty
      · simp [h, unitCoeff, scale_empty, density_coeff_empty hm]
      · simp [h, unitCoeff]
    have hab (s : Bits n) :
        scale γ s * weightedCoeff β d s = convolution a b s + a s + b s := by
      have h := scaled_projection β p q s hγ.le
      change scale γ s * weightedCoeff β (ratio (mass p q)) s = _ at h
      have h₁ : (fun s => scale (2 * β - 1) s * coeff (density p) s) =
          fun s => a s + unitCoeff n s := funext (unit p hp)
      have h₂ : (fun s => scale (2 * β - 1) s * coeff (density q) s) =
          fun s => b s + unitCoeff n s := funext (unit q hq)
      rw [h₁, h₂] at h
      rw [convolution_units_expand] at h
      change scale γ s * weightedCoeff β (fun z => ratio (mass p q) z - (fun _ => 1) z) s = _
      rw [weightedCoeff_sub, mul_sub, h, weightedCoeff_const hβ]
      by_cases hs : s = empty
      · simp [hs, unitCoeff, scale_empty, a, b]
      · simp [hs, unitCoeff]
    have hdot : expect (tilt α) d = ∑ s, a s * b s := by
      have h := hab empty
      have ha : a empty = 0 := if_pos rfl
      have hb : b empty = 0 := if_pos rfl
      simp only [scale_empty, one_mul, ha, hb, add_zero] at h
      rw [tilt_eq_productWeight]
      have he : expect (productWeight β) d = weightedCoeff β d empty := by
        simp only [expect, weightedCoeff, normMode_empty, mode_empty, mul_one, div_one]
      rw [he, h]
      simp only [convolution]
      simp only [xor_empty]
    by_cases hle : expect (tilt α) (ratio (mass p q)) ≤ 1
    · exact powerSum_strict_of_expect_ratio_le hα hα' hr hne hle
    have hdotpos : 0 < ∑ s, a s * b s := by
      rw [← hdot, expect_ratio_sub_one]
      exact sub_pos.mpr (lt_of_not_ge hle)
    let U := l2 (fun s => a s + b s)
    have hδ : (∑ s, a s * b s) ≤ U ^ 2 / 4 := dot_bound a b
    have hU : 0 < U := by
      have hn := l2_nonneg (fun s => a s + b s)
      change 0 ≤ U at hn
      change _ ≤ U ^ 2 / 4 at hδ
      by_contra! hnon
      have he : U = 0 := le_antisymm hnon hn
      rw [he] at hδ
      nlinarith only [hdotpos, hδ]
    have hsmall := small_scale_sum (hγβ.trans hβ') hp'
    have hpert := convolution_perturbation a b
      (if_pos rfl) (if_pos rfl) hdotpos.le hsmall
    have hmode (s : Bits n) :
        (if s = empty then 0 else scale γ s * weightedCoeff β d s) =
          if s = empty then 0 else a s + b s + convolution a b s := by
      rw [hab]
      split <;> ring
    have hbes := scaled_bessel hγ hγβ hβ' d
    simp only [hmode] at hbes
    have hpert2 : ((19 / 20 : ℝ) * U) ^ 2 ≤
        l2 (fun s => if s = empty then 0 else a s + b s + convolution a b s) ^ 2 :=
      (sq_le_sq₀ (by positivity) (l2_nonneg _)).mpr hpert
    have hvar := (mul_le_mul_of_nonneg_left hpert2 (div_pos hβ hγ).le).trans hbes
    have hscale : (1 - α) * (β / γ) > 1 := by
      have h := (div_lt_iff₀ hβ).mp (gamma_lt hα')
      have hh : (1 - α) * (β / γ) = ((1 - α) * β) / γ := by ring
      rw [hh]
      exact (lt_div_iff₀ hγ).mpr (by linarith)
    have hquad := powerSum_quadratic hα hα' hr (fun z => ratio_bounds z
      (fun x => (hp' x).trans (epsilon_le n)) (fun x => (hq' x).trans (epsilon_le n)))
    change _ ≤ 1 + α * expect (tilt α) d - _ * expect (tilt α) (fun z => d z ^ 2) at hquad
    rw [hdot, tilt_eq_productWeight] at hquad
    have hmul := mul_le_mul_of_nonneg_left hvar
      (show 0 ≤ α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2) by positivity)
    have hmulδ := mul_le_mul_of_nonneg_left hδ hα.le
    have hcoef := mul_lt_mul_of_pos_right hscale (show 0 < α * U ^ 2 by positivity)
    have hcalc : (α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2)) *
        (β / γ * ((19 / 20 : ℝ) * U) ^ 2) > α * (U ^ 2 / 4) := by
      let k : ℝ := (19 / 20 : ℝ) ^ 2 / (2 * (9 / 8 : ℝ) ^ 2)
      have hpos : 0 < α * U ^ 2 := by positivity
      have hk : (1 / 4 : ℝ) < k := by norm_num [k]
      have hleft : α * (U ^ 2 / 4) = (1 / 4 : ℝ) * (α * U ^ 2) := by ring
      have hright : (α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2)) *
          (β / γ * ((19 / 20 : ℝ) * U) ^ 2) =
          k * ((1 - α) * (β / γ) * (α * U ^ 2)) := by unfold k; ring
      rw [hleft, hright]
      exact (mul_lt_mul_of_pos_right hk hpos).trans
        (by simpa only [one_mul] using mul_lt_mul_of_pos_left hcoef (by positivity : 0 < k))
    change _ ≤ 1 + α * (∑ s, a s * b s) -
      (α * (1 - α) / (2 * (9 / 8 : ℝ) ^ 2)) *
        expect (productWeight β) (fun z => d z ^ 2) at hquad
    apply (div_lt_one (powerSum_μ_pos n α)).mp
    linarith only [hquad, hmul, hmulδ, hcalc]

  have local_bound {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α < 1)
      {p q : Bits n → ℝ} (hp : IsMass p) (hq : IsMass q)
      (hp' : ∀ x, |density p x - 1| ≤ epsilon n) (hq' : ∀ x, |density q x - 1| ≤ epsilon n) :
      powerSum α (mass p q) ≤ powerSum α (μ n) := by
    by_cases h : mass p q = μ n
    · rw [h]
    · exact (local_strict hα hα' hp hq hp' hq' h).le

  have nearOne_internal (n : ℕ) :
      ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧
        ∀ α, α₀ < α → α < 1 → ∀ p q : Bits n → ℝ, IsMass p → IsMass q →
          powerSum α (mass p q) ≤ powerSum α (μ n) ∧
            (powerSum α (mass p q) = powerSum α (μ n) ↔ p = uniform ∧ q = uniform) := by
    obtain ⟨a₀, ha₀, ha₁, h⟩ := nearOne_of_local n local_strict
    refine ⟨a₀, ha₀, ha₁, ?_⟩
    intro α hα hα' p q hp hq
    by_cases he : mass p q = μ n
    · exact ⟨he ▸ le_rfl, ⟨fun _ => diagonal_uniform hp hq he, fun _ => congrArg (powerSum α) he⟩⟩
    · have ht := h α hα hα' p q hp hq he
      refine ⟨ht.le, ⟨fun hbad => (ht.ne hbad).elim, ?_⟩⟩
      rintro ⟨rfl, rfl⟩
      exact (he (funext (mass_uniform n))).elim

  obtain ⟨cutoff, hp, hu, ht⟩ := nearOne_internal n
  refine ⟨cutoff, hp, hu, ?_⟩
  intro α hα hα' p q hp' hq'
  have h := ht α hα hα' p q hp' hq'
  rw [powerSum_μ] at h
  exact h

/-- Orders above the cutoff supplied by the near-one theorem. -/
def H1 : Prop :=
  ∀ n α, Classical.choose (nearOne n) < α → α < 1 →
    ∀ p q : (Fin n → Fin 2) → ℝ,
      ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) →
      ((∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1) →
      (∑ z : Fin n → Fin 3,
        (∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2) ^ α) ≤
        (((1 / 4 : ℝ) ^ α) + ((1 / 2 : ℝ) ^ α) + ((1 / 4 : ℝ) ^ α)) ^ n

/-- The remaining positive orders at or below the cutoff. -/
def H2 : Prop :=
  ∀ n α, 0 < α → α ≤ Classical.choose (nearOne n) →
    ∀ p q : (Fin n → Fin 2) → ℝ,
      ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) →
      ((∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1) →
      (∑ z : Fin n → Fin 3,
        (∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2) ^ α) ≤
        (((1 / 4 : ℝ) ^ α) + ((1 / 2 : ℝ) ^ α) + ((1 / 4 : ℝ) ^ α)) ^ n

theorem aboveCutoff : H1 := by
  intro n α hα hα' p q hp hq
  exact ((Classical.choose_spec (nearOne n)).2.2 α hα hα' p q hp hq).1

theorem main : H1 → H2 → type_of% @OMA.S_mo_154562.main := by
  intro above below n α hα hα' p q hp hq
  rcases lt_or_ge (Classical.choose (nearOne n)) α with h | h
  · exact above n α h hα' p q hp hq
  · exact below n α hα h p q hp hq

end OMA.R_mo_154562_R1
