import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1
import Mathlib

/-!
# A `5`-AP-free set in `ZMod p` has a large `U^4` cube sum (step `H1`)

For `E ⊆ ZMod p` without nontrivial five-term progressions, `α = |E| / p`, `f = 1_E - α` and `α^4 p ≥ 2`:
`p^5 (α^5 / 10)^16 ≤ ∑_{h₁, h₂, h₃, h₄, x} ∏_{ω ∈ {0,1}^4} f(x + ω · h)`.

Proof. `gvn`: for functions bounded by one and pairwise different coefficients, the count along the forms
`x + c d`, `x + a_i d` is bounded by the `U^n` cube sum of the function at `x + c d` (Cauchy-Schwarz
induction on the number `n` of other forms). `telescope` writes `∏ 1_E - ∏ α` as five such counts `T_j`, each
with `f` in one position. The count for `1_E` has only the trivial progressions, so it is `|E| = α p ≤
α^5 p^2 / 2`, and the count for `α` is `α^5 p^2`. Hence some `|T_j| ≥ α^5 p^2 / 10`, and `gvn` with four other
forms gives `(α^5 / 10)^16 ≤ cube 4 f / p^5`. (`α^4 p ≥ 2` forces `p ≥ 5`, so `0, ..., 4` are different
residues.)

`consEquiv`, `cube`, `Lam`, `lam_sq_le`, `gvn` and `telescope` are the ones of my merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H1`.
-/

namespace E142U4Lower

/-- `G × G^n ≃ G^(n+1)` by `Fin.cons`. -/
def consEquiv (n : ℕ) (β : Type*) : (β × (Fin n → β)) ≃ (Fin (n + 1) → β) where
  toFun q := Fin.cons q.1 q.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv q := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

section General

variable {p : ℕ} [Fact p.Prime]

/-- The (unnormalized) `U^n` cube sum. -/
noncomputable def cube (n : ℕ) (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h : Fin n → ZMod p, ∏ ω : Fin n → Bool,
    g (x + ∑ j : Fin n, if ω j = true then h j else 0)

lemma cube_zero (g : ZMod p → ℝ) : cube 0 g = ∑ x : ZMod p, g x := by
  simp [cube]

lemma cube_succ (n : ℕ) (g : ZMod p → ℝ) :
    cube (n + 1) g = ∑ t : ZMod p, cube n (fun y => g y * g (y + t)) := by
  unfold cube
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : ∀ (t : ZMod p) (h : Fin n → ZMod p),
      ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ j : Fin (n + 1),
          if ω j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
      ∏ ω : Fin n → Bool,
        (g (x + ∑ j : Fin n, if ω j = true then h j else 0) *
          g (x + (∑ j : Fin n, if ω j = true then h j else 0) + t)) := by
    intro t h
    rw [← Equiv.prod_comp (consEquiv n Bool), Fintype.prod_prod_type, Fintype.prod_bool,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have e1 : ∀ b : Bool, ∑ j : Fin (n + 1),
        (if (consEquiv n Bool (b, ω)) j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
        (if b = true then t else 0) + ∑ j : Fin n, if ω j = true then h j else 0 := by
      intro b
      rw [Fin.sum_univ_succ]
      simp [consEquiv]
    rw [e1 true, e1 false]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add]
    rw [mul_comm]
    congr 2
    abel
  rw [← Equiv.sum_comp (consEquiv n (ZMod p)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
  exact key t h

/-- The count along the forms `x + c d` (weight `g`) and `x + a i d` (weights `f i`, `i ∈ s`). -/
noncomputable def Lam {ι : Type*} (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d)

/-- One Cauchy-Schwarz step: remove the form `i0` and differentiate all the others. -/
lemma lam_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (hf : ∀ y, |f i0 y| ≤ 1) :
    (Lam s a c g f) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod p → ZMod p → ℝ, ∀ x d, G x d =
      g (x + (c - a i0) * d) * ∏ i ∈ s.erase i0, f i (x + (a i - a i0) * d) :=
    ⟨_, fun _ _ => rfl⟩
  have h1 : Lam s a c g f = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
    calc Lam s a c g f
        = ∑ d : ZMod p, ∑ x : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d) := by
          unfold Lam
          exact Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, f i0 x * G x d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i0 * d))]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, hG]
          rw [← Finset.mul_prod_erase s _ hi0]
          have e1 : x - a i0 * d + c * d = x + (c - a i0) * d := by ring
          have e2 : x - a i0 * d + a i0 * d = x := by ring
          have e3 : ∀ i, x - a i0 * d + a i * d = x + (a i - a i0) * d := fun i => by ring
          simp only [e1, e2, e3]
          ring
      _ = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
  have h2 : (Lam s a c g f) ^ 2 ≤
      (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := by
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x : ZMod p, (f i0 x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (f i0 x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have h := abs_le.mp (hf x)
            nlinarith [h.1, h.2]
      _ = (p : ℝ) := by simp [ZMod.card]
  have h4 : ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 = ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
    unfold Lam
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, hG]
    rw [Finset.prod_mul_distrib]
    have e1 : x + (c - a i0) * (d + h) = x + (c - a i0) * d + (c - a i0) * h := by ring
    have e3 : ∀ i, x + (a i - a i0) * (d + h) = x + (a i - a i0) * d + (a i - a i0) * h :=
      fun i => by ring
    simp only [e1, e3]
    ring
  have h5 : (0 : ℝ) ≤ ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  calc (Lam s a c g f) ^ 2
      ≤ (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := mul_le_mul_of_nonneg_right h3 h5
    _ = _ := by rw [h4]

/-- Generalized von Neumann: `n + 1` bounded weights on forms different from the form of `g`. -/
theorem gvn {ι : Type*} [DecidableEq ι] : ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
    ∀ (a : ι → ZMod p) (c : ZMod p) (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ),
      (∀ i ∈ s, ∀ y, |f i y| ≤ 1) → (∀ i ∈ s, a i ≠ c) →
      (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) g / (p : ℝ) ^ (n + 1 + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro n
  induction n with
  | zero =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    have hempty : s.erase i0 = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi0]; omega)
    have hL : ∀ h : ZMod p, Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) =
        (p : ℝ) * ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      intro h
      unfold Lam
      rw [hempty, Finset.sum_comm]
      simp only [Finset.prod_empty, mul_one]
      have hd : ∀ d : ZMod p,
          ∑ x : ZMod p, g (x + (c - a i0) * d) * g (x + (c - a i0) * d + (c - a i0) * h) =
            ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := fun d =>
        Equiv.sum_comp (Equiv.addRight ((c - a i0) * d)) (fun y => g y * g (y + (c - a i0) * h))
      simp only [hd, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcube : cube 1 g = ∑ h : ZMod p, ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      rw [cube_succ]
      simp only [cube_zero]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => ∑ y : ZMod p, g y * g (y + t))).symm
    simp only [hL] at hcs
    rw [← Finset.mul_sum, ← hcube] at hcs
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [e2, div_pow, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Lam s a c g f ^ 2 * (p : ℝ) ^ (0 + 1 + 1)
        ≤ ((p : ℝ) * ((p : ℝ) * cube 1 g)) * (p : ℝ) ^ (0 + 1 + 1) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = cube (0 + 1) g * ((p : ℝ) ^ 2) ^ 2 := by ring
  | succ n ih =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    obtain ⟨L, hLdef⟩ : ∃ L : ZMod p → ℝ, ∀ h, L h =
        Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
          (fun y => g y * g (y + (c - a i0) * h))
          (fun i y => f i y * f i (y + (a i - a i0) * h)) := ⟨_, fun _ => rfl⟩
    simp only [← hLdef] at hcs
    have hih : ∀ h : ZMod p, (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1) := by
      intro h
      rw [hLdef]
      refine ih (s.erase i0) (by rw [Finset.card_erase_of_mem hi0]; omega) _ _ _ _ ?_ ?_
      · intro i hi y
        have hi' := Finset.mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i hi' y) (abs_nonneg _) (hf i hi' _)
      · intro i hi heq
        exact hne i (Finset.mem_of_mem_erase hi) (sub_left_injective heq)
    have hcube : cube (n + 1 + 1) g =
        ∑ h : ZMod p, cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) := by
      rw [cube_succ]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => cube (n + 1) (fun y => g y * g (y + t)))).symm
    have hw : ∑ _h : ZMod p, (1 / (p : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    have hJ := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (ZMod p))
      (fun _ => 1 / (p : ℝ)) (fun h => |L h| / (p : ℝ) ^ 2) (fun _ _ => by positivity) hw
      (fun _ _ => by positivity) (2 ^ (n + 1))
    have hbase : (|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2 ≤
        ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) := by
      rw [div_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_div]
      have h5 : ∑ h : ZMod p, L h ≤ ∑ h : ZMod p, |L h| :=
        Finset.sum_le_sum fun h _ => le_abs_self _
      rw [div_le_iff₀ (by positivity)]
      calc Lam s a c g f ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, L h := hcs
        _ ≤ (p : ℝ) * ∑ h : ZMod p, |L h| := mul_le_mul_of_nonneg_left h5 hp0.le
        _ = 1 / (p : ℝ) * ((∑ h : ZMod p, |L h|) / (p : ℝ) ^ 2) * ((p : ℝ) ^ 2) ^ 2 := by
          field_simp
    calc (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1 + 1))
        = ((|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2)) ^ (2 ^ (n + 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) := hJ
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) *
            (cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1)) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hih h) (by positivity)
      _ = cube (n + 1 + 1) g / (p : ℝ) ^ (n + 1 + 1 + 1) := by
          rw [hcube, Finset.sum_div]
          refine Finset.sum_congr rfl fun h _ => ?_
          field_simp
          ring

end General

/-- Telescoping a difference of two products over `range k`. -/
lemma telescope (k : ℕ) (A B : ℕ → ℝ) :
    ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i =
      ∑ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : ∀ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i)) * B k := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hset : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hnot : k ∉ (Finset.range k).erase j := by simp
      rw [hset, Finset.prod_insert hnot, if_neg (by omega)]
      ring
    have h2 : ∏ i ∈ (Finset.range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ Finset.range k, A i := by
      have hset : (Finset.range (k + 1)).erase k = Finset.range k := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [hset]
      exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← ih, h2]
    ring


lemma sum_rot {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := by
  calc ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ x, ∑ h₁, ∑ h₃, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm))
    _ = ∑ x, ∑ h₃, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := Finset.sum_comm

lemma small_prime_aux (p c : ℕ) (hp : 2 ≤ p) (hc : c < p) (h : 2 * p ^ 3 ≤ c ^ 4) : 5 ≤ p := by
  by_contra hlt
  have hpl : p ≤ 4 := by omega
  interval_cases p <;> interval_cases c <;> norm_num at h

section Main

variable {p : ℕ} [Fact p.Prime]

/-- The `U^4` cube sum written out. -/
lemma cube_four (g : ZMod p → ℝ) :
    cube (3 + 1) g = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
      (g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)) *
      (g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) *
      ((g (x + h₄) * g (x + h₁ + h₄) * g (x + h₂ + h₄) * g (x + h₁ + h₂ + h₄)) *
      (g (x + h₃ + h₄) * g (x + h₁ + h₃ + h₄) * g (x + h₂ + h₃ + h₄) *
        g (x + h₁ + h₂ + h₃ + h₄))) := by
  have e4 : cube (3 + 1) g = ∑ t : ZMod p, cube 3 (fun y => g y * g (y + t)) := cube_succ 3 g
  have e3 : ∀ G : ZMod p → ℝ, cube 3 G = ∑ t : ZMod p, cube 2 (fun y => G y * G (y + t)) :=
    fun G => cube_succ 2 G
  have e2 : ∀ G : ZMod p → ℝ, cube 2 G = ∑ t : ZMod p, cube 1 (fun y => G y * G (y + t)) :=
    fun G => cube_succ 1 G
  have e1 : ∀ G : ZMod p → ℝ, cube 1 G = ∑ t : ZMod p, cube 0 (fun y => G y * G (y + t)) :=
    fun G => cube_succ 0 G
  rw [e4]
  simp only [e3, e2, e1, cube_zero]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
    Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rw [show x + h₄ + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ + h₄ by ring,
    show x + h₄ + h₃ + h₂ = x + h₂ + h₃ + h₄ by ring,
    show x + h₄ + h₃ + h₁ = x + h₁ + h₃ + h₄ by ring,
    show x + h₄ + h₂ + h₁ = x + h₁ + h₂ + h₄ by ring,
    show x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ by ring,
    show x + h₄ + h₃ = x + h₃ + h₄ by ring, show x + h₄ + h₂ = x + h₂ + h₄ by ring,
    show x + h₄ + h₁ = x + h₁ + h₄ by ring, show x + h₃ + h₂ = x + h₂ + h₃ by ring,
    show x + h₃ + h₁ = x + h₁ + h₃ by ring, show x + h₂ + h₁ = x + h₁ + h₂ by ring]
  ring

theorem h1_main : ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  intro p _ E hfree α f hα
  have hpP : p.Prime := Fact.out
  have hppos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  have hcardle : E.card ≤ p := by
    have h := Finset.card_le_univ E
    simpa [ZMod.card] using h
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hppos.le
  have hα1 : α ≤ 1 := (div_le_one hppos).mpr (by exact_mod_cast hcardle)
  have hEα : (E.card : ℝ) = α * p := by
    show (E.card : ℝ) = (E.card : ℝ) / (p : ℝ) * p
    field_simp
  have hp4 : 5 ≤ p := by
    have hne : E ≠ Finset.univ := by
      intro h
      apply hfree
      refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [h]
      exact Finset.mem_univ _
    have hclt : E.card < p := by
      have h1 : E.card < (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      simpa [ZMod.card] using h1
    have h3 : 2 * (p : ℝ) ^ 3 ≤ (E.card : ℝ) ^ 4 := by
      rw [hEα]
      have h := mul_le_mul_of_nonneg_right hα (pow_nonneg hppos.le 3)
      have e : (α * p) ^ 4 = α ^ 4 * p * (p : ℝ) ^ 3 := by ring
      rw [e]
      exact h
    have h3' : 2 * p ^ 3 ≤ E.card ^ 4 := by exact_mod_cast h3
    exact small_prime_aux p E.card hpP.two_le hclt h3'
  obtain ⟨A, hA⟩ : ∃ A : ZMod p → ℝ, ∀ y, A y = if y ∈ E then (1 : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ y, f y = A y - α := fun y => by rw [hA]
  have hA1 : ∀ y, |A y| ≤ 1 := fun y => by
    rw [hA]
    split_ifs <;> simp
  have hB1 : |α| ≤ 1 := by
    rw [abs_of_nonneg hα0]
    exact hα1
  obtain ⟨TA, hTA⟩ : ∃ TA : ℝ, TA =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range 5, A (x + (i : ZMod p) * d) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ j, T j =
      Lam ((Finset.range 5).erase j) (fun i : ℕ => (i : ZMod p)) (j : ZMod p) f
        (fun i => if i < j then A else fun _ => α) := ⟨_, fun _ => rfl⟩
  have htel : TA - α ^ 5 * (p : ℝ) ^ 2 = ∑ j ∈ Finset.range 5, T j := by
    have hB : α ^ 5 * (p : ℝ) ^ 2 = ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range 5, α := by
      simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      ring
    rw [hB, hTA, ← Finset.sum_sub_distrib]
    have hx : ∀ x : ZMod p,
        (∑ d : ZMod p, ∏ i ∈ Finset.range 5, A (x + (i : ZMod p) * d)) -
          (∑ d : ZMod p, ∏ i ∈ Finset.range 5, α) =
        ∑ j ∈ Finset.range 5, ∑ d : ZMod p, f (x + (j : ZMod p) * d) *
          ∏ i ∈ (Finset.range 5).erase j,
            (if i < j then A else fun _ => α) (x + (i : ZMod p) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [telescope 5 (fun i => A (x + (i : ZMod p) * d)) (fun _ => α)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i < j
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    rfl
  have hTA_le : TA ≤ E.card := by
    rw [hTA]
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range 5, A (x + (i : ZMod p) * d)
        ≤ ∑ x : ZMod p, A x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod p)]
          · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range]
            rw [hA]
            split_ifs <;> simp
          · intro d _ hd
            have hex : ∃ i : ℕ, i < 5 ∧ x + (i : ZMod p) * d ∉ E := by
              by_contra hcon
              push Not at hcon
              exact hfree ⟨x, d, hd, hcon⟩
            obtain ⟨i, hi, hiE⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [hA, if_neg hiE])
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = (E.card : ℝ) := by
          have hfil : Finset.univ.filter (fun x : ZMod p => x ∈ E) = E := by
            ext y
            simp
          simp only [hA]
          rw [Finset.sum_boole, hfil]
  have hX : α ^ 5 * (p : ℝ) ^ 2 / 2 ≤ ∑ j ∈ Finset.range 5, |T j| := by
    have h1 : -(∑ j ∈ Finset.range 5, T j) ≤ ∑ j ∈ Finset.range 5, |T j| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_le_abs _
    have h2 : 2 * (α * p) ≤ α ^ 5 * (p : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hα (mul_nonneg hα0 hppos.le)
      have e : α ^ 4 * p * (α * p) = α ^ 5 * (p : ℝ) ^ 2 := by ring
      rw [e] at h
      exact h
    rw [hEα] at hTA_le
    linarith
  obtain ⟨j, hj, hjle⟩ : ∃ j ∈ Finset.range 5, α ^ 5 * (p : ℝ) ^ 2 / 2 / 5 ≤ |T j| := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by norm_num))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((5 : ℕ) : ℝ) * (α ^ 5 * (p : ℝ) ^ 2 / 2 / 5) = α ^ 5 * (p : ℝ) ^ 2 / 2 := by
          push_cast
          ring
      _ ≤ _ := hX
  have hbig : α ^ 5 / 10 ≤ |T j| / (p : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hj4 : j < 5 := Finset.mem_range.mp hj
  have hgv := gvn (p := p) (ι := ℕ) 3 ((Finset.range 5).erase j)
    (by rw [Finset.card_erase_of_mem hj, Finset.card_range])
    (fun i : ℕ => (i : ZMod p)) (j : ZMod p) f
    (fun i => if i < j then A else fun _ => α)
    (by
      intro i _ y
      by_cases h : i < j
      · rw [if_pos h]
        exact hA1 y
      · rw [if_neg h]
        exact hB1)
    (by
      intro i hi heq
      have hi' := Finset.mem_erase.mp hi
      have hik : i < 5 := Finset.mem_range.mp hi'.2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at heq
      exact hi'.1 heq)
  rw [← hT j] at hgv
  have h8 : (α ^ 5 / 10) ^ (2 ^ (3 + 1)) ≤ cube (3 + 1) f / (p : ℝ) ^ (3 + 1 + 1) :=
    (pow_le_pow_left₀ (div_nonneg (pow_nonneg hα0 5) (by norm_num)) hbig _).trans hgv
  have h8' : (α ^ 5 / 10) ^ 16 ≤ cube (3 + 1) f / (p : ℝ) ^ 5 := h8
  rw [le_div_iff₀ (pow_pos hppos 5)] at h8'
  rw [← cube_four]
  linarith

end Main

end E142U4Lower

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1.H1 :=
  E142U4Lower.h1_main
