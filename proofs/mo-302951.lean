import OMAStatements.S_mo_302951
import Mathlib

-- Problem: mo-302951
-- Upstream: https://mathoverflow.net/questions/302951
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302951
open Finset OMA.S_mo_302951
abbrev Cube (n : ℕ) := Fin n → ZMod 2

def weight {n : ℕ} (a : Cube n) : ℕ := (univ.filter fun i => a i ≠ 0).card

noncomputable def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h a

lemma sign_mul_add (a b c : ZMod 2) :
    sign (a * (b - c)) = sign (a*b) * sign (a*c) := by
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    norm_num [sign, show (-(1:ZMod 2)) = 1 by decide]

noncomputable def walsh {n : ℕ} (a x : Cube n) : ℝ :=
  ∏ i, sign (a i * x i)

lemma walsh_symm {n : ℕ} (a x : Cube n) : walsh a x = walsh x a := by
  simp [walsh, mul_comm]

lemma walsh_sub {n : ℕ} (a x y : Cube n) :
    walsh a (x-y) = walsh a x * walsh a y := by
  simp only [walsh, Pi.sub_apply, sign_mul_add, Finset.prod_mul_distrib]

lemma sign_sum (a b : ZMod 2) :
    ∑ z : ZMod 2, sign (a*z) * sign (b*z) = if a = b then 2 else 0 := by
  change (∑ z : Fin 2, sign (a*(show ZMod 2 from z)) * sign (b*(show ZMod 2 from z))) = _
  rw [Fin.sum_univ_two]
  have h0 : (show ZMod 2 from (0 : Fin 2)) = 0 := rfl
  have h1 : (show ZMod 2 from (1 : Fin 2)) = 1 := rfl
  rw [h0, h1]
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;> norm_num [sign]

lemma walsh_orth {n : ℕ} (a b : Cube n) :
    ∑ x : Cube n, walsh a x * walsh b x = if a = b then (2:ℝ)^n else 0 := by
  rw [show (∑ x : Cube n, walsh a x * walsh b x) =
      ∑ x : Cube n, ∏ i, (sign (a i * x i) * sign (b i * x i)) by
        simp [walsh, Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun (i : Fin n) (z : ZMod 2) => sign (a i * z) * sign (b i * z))]
  simp only [sign_sum]
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hh
      push Not at hh
      exact h (funext hh)
    rw [if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

noncomputable def coeff {n : ℕ} (f : Cube n → ℝ) (a : Cube n) : ℝ :=
  ∑ x, f x * walsh a x

lemma inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = (2:ℝ)⁻¹ ^ n * ∑ a : Cube n, coeff f a * walsh a x := by
  have h : (∑ a : Cube n, coeff f a * walsh a x) = (2:ℝ)^n * f x := by
    simp_rw [coeff, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    -- use the symmetry in a sum, then orthogonality
    calc
      _ = ∑ y : Cube n, f y * ∑ a : Cube n, walsh y a * walsh x a := by
        apply sum_congr rfl
        intro y hy
        congr 1
        apply sum_congr rfl
        intro a ha
        rw [walsh_symm a y, walsh_symm a x]
      _ = _ := by
        simp_rw [walsh_orth, mul_ite, mul_zero]
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro b hb hbx
          simp [hbx]
        · simp
  rw [h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2:ℝ)^n ≠ 0), one_mul]

lemma synthesis_energy {n : ℕ} (c : Cube n → ℝ) :
    (∑ x : Cube n, ((∑ a : Cube n, c a * walsh a x)) ^ 2) =
      (2:ℝ)^n * ∑ a : Cube n, c a ^ 2 := by
  calc
    _ = ∑ a : Cube n, ∑ b : Cube n, (c a * c b) *
          ∑ x : Cube n, walsh a x * walsh b x := by
      simp only [pow_two]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      simp_rw [walsh_orth, mul_ite, mul_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b hb hba
        simp [Ne.symm hba]
      · simp



def supp {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

def ind {n : ℕ} (s : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ s then 1 else 0

lemma supp_ind {n : ℕ} (s : Finset (Fin n)) : supp (ind s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [supp, ind, hi]

lemma ind_supp {n : ℕ} (x : Cube n) : ind (supp x) = x := by
  funext i
  rcases zmod2_cases (x i) with h | h <;> simp [ind, supp, h]

lemma weight_le {n : ℕ} (a : Cube n) : weight a ≤ n := by
  simpa [weight] using card_filter_le (s := (univ : Finset (Fin n))) (fun i => a i ≠ 0)

lemma sphere_sum {n k : ℕ} (f : Cube n → ℝ) :
    ∑ y ∈ hammingSphere n k, f y =
      ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, f (ind t) := by
  apply sum_bij' (fun y _ => supp y) (fun t _ => ind t)
  · intro y hy
    simpa [hammingSphere, supp] using hy
  · intro t ht
    have hh : (supp (ind t)).card = k := by rw [supp_ind]; exact (mem_powersetCard.mp ht).2
    simpa [supp, hammingSphere] using hh
  · intro y hy
    exact ind_supp y
  · intro t ht
    exact supp_ind t
  · intro y hy
    rw [ind_supp]

lemma sphere_card {n k : ℕ} : (hammingSphere n k).card = n.choose k := by
  have h := sphere_sum (n := n) (k := k) (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

noncomputable def raw {α : Type*} (s : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i

open Polynomial in
lemma raw_coeff {α : Type*} (s : Finset α) (w : α → ℝ) (k : ℕ) :
    raw s w k = (∏ i ∈ s, (C (w i) * X + 1)).coeff k := by
  classical
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_const, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [raw, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hh : t.card = k
  · simp [hh]
  · simp [hh, Ne.symm hh]

open Polynomial in
noncomputable def Kraw (p q k : ℕ) : ℝ :=
  (((1 + X : ℝ[X]) ^ p) * (1 - X) ^ q).coeff k

noncomputable def K (p q k : ℕ) : ℝ := Kraw p q k / ((p+q).choose k : ℝ)

lemma raw_counts {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ s, w i = 1 ∨ w i = -1) (k : ℕ) :
    raw s w k =
      Kraw ((s.filter fun i => w i = 1).card)
        ((s.filter fun i => w i ≠ 1).card) k := by
  classical
  rw [raw_coeff, Kraw, ← Finset.prod_filter_mul_prod_filter_not s (fun i => w i = 1)]
  congr 1
  congr 1
  · apply Finset.prod_eq_pow_card
    intro i hi
    simp [(mem_filter.mp hi).2, add_comm]
  · apply Finset.prod_eq_pow_card
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    have h := (hw i hi₁).resolve_left hi₂
    simp [h, sub_eq_add_neg, add_comm]

lemma raw_abs_le {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ s, |w i| = 1) (k : ℕ) :
    |raw s w k| ≤ (s.card.choose k : ℝ) := by
  unfold raw
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [Finset.abs_prod]
  rw [← Finset.card_powersetCard]
  have h : ∀ t ∈ s.powersetCard k, (∏ i ∈ t, |w i|) = 1 := fun t ht =>
    Finset.prod_eq_one fun i hi => hw i ((mem_powersetCard.mp ht).1 hi)
  rw [Finset.sum_congr rfl h]
  simp

lemma raw_sign {α : Type*} [DecidableEq α] (s : Finset α) (t : Finset α)
    (ht : t ⊆ s) (k : ℕ) :
    raw s (fun i => if i ∈ t then (-1:ℝ) else 1) k =
      Kraw (s.card - t.card) t.card k := by
  have h : s.filter (fun i => (if i ∈ t then (-1:ℝ) else 1) = 1) = s \ t := by
    ext i
    by_cases hi : i ∈ t <;> norm_num [hi]
  have h' : s.filter (fun i => (if i ∈ t then (-1:ℝ) else 1) ≠ 1) = t := by
    ext i
    by_cases hi : i ∈ t
    · norm_num [hi, ht hi]
    · simp [hi]
  rw [raw_counts, h, h', card_sdiff_of_subset ht]
  intro i hi
  split_ifs <;> simp

lemma Kraw_abs_le (p q k : ℕ) : |Kraw p q k| ≤ ((p+q).choose k : ℝ) := by
  let s : Finset (Fin (p+q)) := univ
  have hs : s.card = p+q := by simp [s]
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := s) (by omega : q ≤ s.card)
  have h := raw_abs_le s (fun i => if i ∈ t then (-1:ℝ) else 1)
    (by intro i hi; split_ifs <;> simp) k
  rw [raw_sign s t ht, hs, htc, show p+q-q=p by omega] at h
  exact h

lemma K_abs_le (p q k : ℕ) : |K p q k| ≤ 1 := by
  rw [K, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((p+q).choose k : ℝ))]
  by_cases h : k ≤ p+q
  · exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos h)).mpr (by simpa using Kraw_abs_le p q k)
  · simp [Nat.choose_eq_zero_of_lt (by omega : p+q<k)]

lemma walsh_ind {n : ℕ} (a : Cube n) (t : Finset (Fin n)) :
    walsh a (ind t) = ∏ i ∈ t, (if i ∈ supp a then (-1:ℝ) else 1) := by
  unfold walsh
  rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin n)) (fun i => i ∈ t)]
  have h1 : (univ.filter fun i => i ∈ t) = t := by ext; simp
  rw [h1]
  have h2 : (∏ i ∈ univ.filter (fun i => i ∉ t), sign (a i * ind t i)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [ind, (mem_filter.mp hi).2, sign]
  rw [h2, mul_one]
  apply Finset.prod_congr rfl
  intro i hi
  simp [ind, hi, sign, supp]

lemma walsh_sphere {n k : ℕ} (a : Cube n) :
    (∑ y ∈ hammingSphere n k, walsh a y) =
      Kraw (n-weight a) (weight a) k := by
  rw [sphere_sum]
  simp_rw [walsh_ind]
  rw [← raw, raw_sign (univ : Finset (Fin n)) (supp a) (subset_univ _)]
  simp [supp, weight]

lemma K_symm {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) :
    K (n-r) r k = K (n-k) k r := by
  have h : ∑ a ∈ hammingSphere n r, ∑ y ∈ hammingSphere n k, walsh a y =
      ∑ y ∈ hammingSphere n k, ∑ a ∈ hammingSphere n r, walsh y a := by
    rw [Finset.sum_comm]
    simp_rw [walsh_symm]
  simp_rw [walsh_sphere] at h
  have hconstant (j l : ℕ) :
      ∑ a ∈ hammingSphere n j, Kraw (n-weight a) (weight a) l =
        (n.choose j : ℝ) * Kraw (n-j) j l := by
    rw [← sphere_card (n := n) (k := j), ← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_congr rfl
    intro a ha
    have ha' : weight a = j := by simpa [hammingSphere, weight] using ha
    rw [ha']
  rw [hconstant r k, hconstant k r] at h
  unfold K
  rw [Nat.sub_add_cancel hr, Nat.sub_add_cancel hk]
  apply (div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero hk) (by exact_mod_cast Nat.choose_ne_zero hr)).mpr
  linarith only [h]



lemma raw_compl {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ s, |w i| = 1) {k : ℕ} (hk : k ≤ s.card) :
    raw s w (s.card-k) = (∏ i ∈ s, w i) * raw s w k := by
  unfold raw
  rw [Finset.mul_sum]
  apply sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · intro t ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub,hcard]; omega⟩
  · intro t ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub,hcard]⟩
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro t ht
    have hsub := (mem_powersetCard.mp ht).1
    have hsub' : s \ t ⊆ s := sdiff_subset
    have hprod : (∏ i ∈ s, w i) = (∏ i ∈ t, w i) * ∏ i ∈ s \ t, w i := by
      rw [mul_comm, Finset.prod_sdiff hsub]
    have hsq : (∏ i ∈ s \ t, w i) * (∏ i ∈ s \ t, w i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i hi
      have h := hw i (hsub' hi)
      rw [← pow_two, ← sq_abs, h, one_pow]
    rw [hprod, mul_assoc, hsq, mul_one]

lemma K_compl {p q k : ℕ} (hk : k ≤ p+q) :
    |K p q (p+q-k)| = |K p q k| := by
  classical
  let s : Finset (Fin (p+q)) := univ
  have hs : s.card = p+q := by simp [s]
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := s) (by omega : q ≤ s.card)
  let w : Fin (p+q) → ℝ := fun i => if i ∈ t then -1 else 1
  have hw : ∀ i ∈ s, |w i| = 1 := by intro i hi; simp [w]; split_ifs <;> simp
  have hraw : ∀ j, raw s w j = Kraw p q j := by
    intro j
    simp only [w, raw_sign s t ht, hs, htc, show p+q-q=p by omega]
  have h := raw_compl s w hw (k := k) (by omega)
  rw [hs, hraw, hraw] at h
  unfold K
  rw [Nat.choose_symm hk, h, abs_div, abs_div, abs_mul, Finset.abs_prod,
    Finset.prod_eq_one hw, one_mul]

lemma K_reflect {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) :
    |K (n-r) r k| = |K r (n-r) k| := by
  calc
    _ = |K (n-k) k r| := by rw [K_symm hk hr]
    _ = |K (n-k) k (n-r)| := by
      have h := K_compl (p := n-k) (q := k) (k := r) (by omega)
      rw [Nat.sub_add_cancel hk] at h
      exact h.symm
    _ = _ := by
      rw [← K_symm hk (by omega : n-r ≤ n), show n-(n-r)=r by omega]

open Polynomial in
lemma Kraw_pair (p q k : ℕ) :
    Kraw (p+1) (q+1) (k+2) = Kraw p q (k+2) - Kraw p q k := by
  unfold Kraw
  rw [show ((1 + X : ℝ[X]) ^ (p+1) * (1-X)^(q+1)) =
      (1+X)^p * (1-X)^q - (((1+X)^p * (1-X)^q) * X^2) by
      rw [pow_succ, pow_succ]; ring]
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]

open Polynomial in
lemma Kraw_pair_one (p q : ℕ) :
    Kraw (p+1) (q+1) 1 = Kraw p q 1 := by
  unfold Kraw
  rw [show ((1 + X : ℝ[X]) ^ (p+1) * (1-X)^(q+1)) =
      (1+X)^p * (1-X)^q - (((1+X)^p * (1-X)^q) * X^2) by
      rw [pow_succ, pow_succ]; ring]
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  simp

open Polynomial in
lemma Kraw_zero (p q : ℕ) : Kraw p q 0 = 1 := by
  simp [Kraw, ← Polynomial.constantCoeff_apply, show Polynomial.constantCoeff (Polynomial.X : ℝ[X]) = 0 from Polynomial.coeff_X_zero]

lemma K_zero (p q : ℕ) : K p q 0 = 1 := by simp [K, Kraw_zero]

open Polynomial in
lemma Kraw_one (p q : ℕ) : Kraw p q 1 = (p:ℝ) - q := by
  induction p with
  | zero =>
    induction q with
    | zero => simp [Kraw, Polynomial.coeff_one]
    | succ q ih =>
      rw [show Kraw 0 (q+1) 1 = Kraw 0 q 1 - Kraw 0 q 0 by
        unfold Kraw
        simp only [pow_zero, one_mul, pow_succ]
        rw [show (1-X : ℝ[X])^q * (1-X) = (1-X)^q - (1-X)^q * X by ring,
          Polynomial.coeff_sub, Polynomial.coeff_mul_X]]
      rw [ih, Kraw_zero]
      push_cast
      ring
  | succ p ih =>
    rw [show Kraw (p+1) q 1 = Kraw p q 1 + Kraw p q 0 by
      unfold Kraw
      rw [pow_succ, show ((1+X : ℝ[X])^p*(1+X))*(1-X)^q =
        (1+X)^p*(1-X)^q + ((1+X)^p*(1-X)^q)*X by ring,
        Polynomial.coeff_add, Polynomial.coeff_mul_X]]
    rw [ih, Kraw_zero]
    push_cast
    ring

lemma K_one (p q : ℕ) : K p q 1 = ((p:ℝ)-q)/(p+q) := by simp [K, Kraw_one, Nat.choose_one_right]



lemma choose_ratio_a (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) / ((m+2).choose k : ℝ) =
    ((m+2:ℝ)-k)*((m+1:ℝ)-k)/((m+2:ℝ)*(m+1:ℝ)) := by
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq m k)
  have h2 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (m+1) k)
  push_cast [Nat.cast_sub (by omega : k ≤ m+1), Nat.cast_sub (by omega : k ≤ m+1+1)] at h1 h2
  have hn : ((m+2).choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : k ≤ m+2)
  field_simp
  linear_combination (m+2:ℝ) * h1 + ((m+1:ℝ)-k)*h2

lemma choose_ratio_b (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) / ((m+2).choose (k+2) : ℝ) =
    ((k+2:ℝ)*(k+1:ℝ))/((m+2:ℝ)*(m+1:ℝ)) := by
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq m k)
  have h2 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (m+1) (k+1))
  push_cast at h1 h2
  have hn : ((m+2).choose (k+2) : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : k+2 ≤ m+2)
  field_simp
  linear_combination (m+2:ℝ) * h1 + (k+1:ℝ)*h2

lemma Kraw_eq (p q k : ℕ) : (Kraw p q k) = ((p+q).choose k : ℝ) * K p q k := by
  by_cases hk : k ≤ p+q
  · unfold K
    field_simp [show ((p+q).choose k : ℝ) ≠ 0 by exact_mod_cast Nat.choose_ne_zero hk]
  · have hz := Kraw_abs_le p q k
    rw [Nat.choose_eq_zero_of_lt (by omega : p+q < k), Nat.cast_zero] at hz
    have hzero : Kraw p q k = 0 := by simpa using hz
    simp [K, hzero]

lemma K_pair_bound (p q k : ℕ) (hk : k+2 ≤ p+q) :
    |K (p+1) (q+1) (k+2)| ≤
    (((p+q+2:ℕ):ℝ)-(k+2:ℕ))*(((p+q+1:ℕ):ℝ)-(k+2:ℕ)) /
      (((p+q+2:ℕ):ℝ)*((p+q+1:ℕ):ℝ)) * |K p q (k+2)| +
      ((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)/(((p+q+2:ℕ):ℝ)*((p+q+1:ℕ):ℝ)) * |K p q k| := by
  have he : p+1+(q+1)=p+q+2 := by omega
  rw [K, he, Kraw_pair]
  -- normalize the two terms using the binomial identities
  have hpos : 0 < ((p+q+2).choose (k+2):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k+2 ≤ p+q+2)
  rw [abs_div, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) hpos.le).trans_eq ?_
  rw [add_div]
  have hA := choose_ratio_a (p+q) (k+2) hk
  have hB := choose_ratio_b (p+q) k (by omega)
  push_cast at *
  rw [Kraw_eq p q (k+2), Kraw_eq p q k, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((p+q).choose (k+2):ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ ((p+q).choose k:ℝ))]
  rw [mul_div_right_comm, mul_div_right_comm, hA, hB]

lemma small_cube (d : ℝ) (hd : 0 ≤ d) (hD : d ≤ 3) :
    (1+d/100)^3 ≤ 1+d/10 := by
  have h2 : d*d ≤ 3*d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hD)]
  have h3 : d*d*d ≤ 9*d := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hd]
  nlinarith

noncomputable def envelope (u : ℝ) : ℝ := 1/(1+u/100)^3

lemma envelope_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ envelope u := by
  unfold envelope
  positivity

lemma envelope_shift {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hD : d ≤ 3) (h : u ≤ v+d) :
    envelope v ≤ (1+d/10)*envelope u := by
  unfold envelope
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  calc
    (1+u/100)^3 ≤ ((1+v/100)*(1+d/100))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg hv hd]
    _ = (1+v/100)^3 * (1+d/100)^3 := by ring
    _ ≤ (1+d/10)*(1+v/100)^3 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (small_cube d hd hD) (by positivity)

lemma K_decay_one (p q : ℕ) (hp : q ≤ p) (hn : 0 < p+q) :
    |K p q 1| ≤ envelope ((q:ℝ)/(p+q)) := by
  let u : ℝ := (q:ℝ)/(p+q)
  have hn' : 0 < (p:ℝ)+q := by exact_mod_cast hn
  have hp' : (q:ℝ) ≤ p := by exact_mod_cast hp
  have hu : 0 ≤ u := by unfold u; positivity
  have huv : u ≤ 1/2 := by
    dsimp [u]
    apply (div_le_iff₀ hn').mpr
    linarith
  rw [K_one, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp') hn'.le)]
  have he : ((p:ℝ)-q)/(p+q) = 1-2*u := by
    dsimp [u]
    field_simp
    ring
  rw [he]
  unfold envelope
  have hbase : 0 < (1+u/100)^3 := by positivity
  apply (le_div_iff₀ hbase).mpr
  calc
    _ ≤ (1-2*u)*(1+u/10) := mul_le_mul_of_nonneg_left (small_cube u hu (by linarith)) (by linarith)
    _ ≤ 1 := by nlinarith



lemma pair_envelope (m k q j : ℝ)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hk' : 2*k ≤ m+2)
    (hq : 0 ≤ q) (hq' : 2*q ≤ m)
    (hj : 0 ≤ j) (hj' : j ≤ k) (hj'' : k-j ≤ 2)
    (hjcase : j = k ∨ m < 2*k) :
    ((m+2-k)*(m+1-k)/((m+2)*(m+1))) * envelope (j*q/m) +
    (k*(k-1)/((m+2)*(m+1))) * envelope ((k-2)*q/m) ≤
    envelope (k*(q+1)/(m+2)) := by
  let t := k/(m+2)
  let u := k*(q+1)/(m+2)
  let a := (m+2-k)*(m+1-k)/((m+2)*(m+1))
  let b := k*(k-1)/((m+2)*(m+1))
  have hm0 : 0 < m := by linarith
  have hN : 0 < m+2 := by linarith
  have hP : 0 < m+1 := by linarith
  have hden : 0 < (m+2)*(m+1) := mul_pos hN hP
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htt : t ≤ 1/2 := by
    dsimp [t]
    apply (div_le_iff₀ hN).mpr
    linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have hb : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have hab : a+b ≤ 1-t := by
    dsimp [a,b,t]
    rw [← add_div, show 1 - k/(m+2) = ((m+2-k)*(m+1))/((m+2)*(m+1)) by
      field_simp]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ m+3-2*k by linarith)]
  have ha1 : a ≤ 1 := by linarith
  have hbt : b ≤ t := by
    dsimp [b,t]
    rw [show k/(m+2) = k*(m+1)/((m+2)*(m+1)) by field_simp]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ m+2-k by linarith)]
  have hsmall : u ≤ k*q/m+t := by
    dsimp [u,t]
    rw [show k*(q+1)/(m+2) = k*q/(m+2)+k/(m+2) by ring]
    have hh : k*q/(m+2) ≤ k*q/m :=
      div_le_div_of_nonneg_left (by positivity) hm0 (by linarith)
    linarith
  have hqm : q/m ≤ 1/2 := by
    apply (div_le_iff₀ hm0).mpr
    linarith
  have hshift : ∀ l : ℝ, 0 ≤ l → l ≤ k → k-l ≤ 2 → k*q/m ≤ l*q/m+1 := by
    intro l hl hlk hkl
    have hh := mul_le_mul hkl hqm (by positivity : 0 ≤ q/m) (by norm_num : (0:ℝ) ≤ 2)
    calc
      k*q/m = l*q/m + (k-l)*(q/m) := by ring
      _ ≤ l*q/m+1 := by linarith
  have hv : u ≤ j*q/m+5*t := by
    rcases hjcase with hh | hh
    · rw [hh]
      linarith
    · have ht4 : 1/4 ≤ t := by
        dsimp [t]
        apply (le_div_iff₀ hN).mpr
        linarith
      linarith [hshift j hj hj' hj'']
  have hw : u ≤ (k-2)*q/m+2 := by
    have H := hshift (k-2) (by linarith) (by linarith) (by linarith)
    linarith
  have h1 := envelope_shift hu (show 0 ≤ j*q/m by positivity)
    (show 0 ≤ 5*t by positivity) (show 5*t ≤ 3 by linarith) hv
  have h2 := envelope_shift hu (show 0 ≤ (k-2)*q/m by positivity)
    (show (0:ℝ) ≤ 2 by norm_num) (show (2:ℝ) ≤ 3 by norm_num) hw
  change a*envelope (j*q/m)+b*envelope ((k-2)*q/m) ≤ envelope u
  calc
    _ ≤ a*((1+5*t/10)*envelope u) + b*((1+2/10)*envelope u) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a+b+a*t/2+b/5)*envelope u := by ring
    _ ≤ 1*envelope u := by
      apply mul_le_mul_of_nonneg_right _ (envelope_nonneg hu)
      have hat : a*t ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) ht]
      linarith
    _ = _ := one_mul _

lemma K_decay (p q k : ℕ) (hp : q ≤ p) (hk : 2*k ≤ p+q) :
    |K p q k| ≤ envelope ((k:ℝ)*q/(p+q)) := by
  induction q generalizing p k with
  | zero => simpa [envelope] using K_abs_le p 0 k
  | succ q ih =>
    rcases p with _ | p
    · omega
    have hpq : q ≤ p := by omega
    rcases k with _ | k
    · simp [K_zero, envelope]
    rcases k with _ | k
    · simpa using K_decay_one (p+1) (q+1) hp (by omega)
    let m := p+q
    let j := min (k+2) (m-(k+2))
    have hm : 2 ≤ m := by omega
    have hkm : k+2 ≤ m := by omega
    have hj : 2*j ≤ m := by dsimp [j]; omega
    have hK1 : |K p q (k+2)| ≤ envelope ((j:ℝ)*q/(p+q)) := by
      by_cases h : k+2 ≤ m-(k+2)
      · simpa [j, min_eq_left h] using ih p (k+2) hpq (by omega)
      · have hcomp := K_compl (p := p) (q := q) (k := k+2) (by omega)
        rw [← hcomp]
        simpa [j, min_eq_right (by omega : m-(k+2) ≤ k+2), m] using
          ih p (m-(k+2)) hpq (by omega)
    have hK2 := ih p k hpq (by omega)
    have hpair := K_pair_bound p q k hkm
    have hcomp1 : (j:ℝ) ≤ (k:ℝ)+2 := by
      exact_mod_cast (show j ≤ k+2 from min_le_left _ _)
    have hcomp2 : (k:ℝ)+2-(j:ℝ) ≤ 2 := by
      have hh : k ≤ j := by dsimp [j]; omega
      have hhh : (k:ℝ) ≤ j := by exact_mod_cast hh
      linarith
    have hjcase : (j:ℝ) = k+2 ∨ (m:ℝ) < 2*((k:ℝ)+2) := by
      by_cases hh : k+2 ≤ m-(k+2)
      · left
        exact_mod_cast (show j=k+2 from min_eq_left hh)
      · right
        exact_mod_cast (show m < 2*(k+2) by omega)
    have henv := pair_envelope (m:ℝ) ((k:ℝ)+2) (q:ℝ) (j:ℝ)
      (by exact_mod_cast hm) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by exact_mod_cast (show 2*(k+2) ≤ m+2 by omega))
      (by positivity) (by exact_mod_cast (show 2*q ≤ m by omega)) (by positivity) hcomp1 hcomp2 hjcase
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, m] at hpair henv hK1 hK2 ⊢
    have ha : 0 ≤ ((p:ℝ)+q+2-(k+2))*((p:ℝ)+q+1-(k+2))/(((p:ℝ)+q+2)*((p:ℝ)+q+1)) := by
      have hh : (k:ℝ)+2 ≤ p+q := by exact_mod_cast hkm
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hb : 0 ≤ ((k:ℝ)+2)*(k+1)/(((p:ℝ)+q+2)*((p:ℝ)+q+1)) := by positivity
    have h := hpair.trans (add_le_add (mul_le_mul_of_nonneg_left hK1 ha) (mul_le_mul_of_nonneg_left hK2 hb))
    rw [show (k:ℝ)+2-1=k+1 by ring, show (k:ℝ)+2-2=k by ring] at henv
    convert h.trans henv using 1 <;> first | rfl | ring



lemma choose_ratio_mid (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) / ((m+2).choose (k+1) : ℝ) =
    ((k+1:ℝ)*((m+1:ℝ)-k))/((m+2:ℝ)*(m+1:ℝ)) := by
  have h1 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq m k)
  have h2 := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (m+1) (k+1))
  push_cast [Nat.cast_sub (by omega : k ≤ m+1), Nat.cast_sub (by omega : k+1 ≤ m+1+1)] at h1 h2
  have hn : ((m+2).choose (k+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : k+1 ≤ m+2)
  field_simp
  linear_combination (m+2:ℝ)*h1 + (k+1:ℝ)*h2

open Polynomial in
lemma Kraw_diff (a b k : ℕ) :
    Kraw a (b+2) (k+1) - Kraw (a+2) b (k+1) = -4 * Kraw a b k := by
  unfold Kraw
  rw [← Polynomial.coeff_sub, show ((1+X:ℝ[X])^a*(1-X)^(b+2) -
        (1+X)^(a+2)*(1-X)^b) = Polynomial.C (-4) * ((1+X)^a*(1-X)^b*X) by
    rw [pow_add, pow_add]
    norm_num [map_ofNat]
    ring, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]

lemma K_diff (p q j : ℕ) (hj : j ≤ p+q) :
    K (p+1) (q+1) (j+2) - K (p+1) (q+1) j =
      -4 * ((p+1:ℝ)*(q+1:ℝ)/((p+q+2:ℝ)*(p+q+1:ℝ))) * K p q j := by
  let m := p+q
  have h1 := K_symm (n := m+2) (k := j+2) (r := q+1) (by omega) (by omega)
  have h2 := K_symm (n := m+2) (k := j) (r := q+1) (by omega) (by omega)
  have h3 := K_symm (n := m) (k := q) (r := j) (by omega) (by omega)
  rw [show m+2-(q+1)=p+1 by omega, show m+2-(j+2)=m-j by omega] at h1
  rw [show m+2-(q+1)=p+1 by omega, show m+2-j=m-j+2 by omega] at h2
  rw [show m-q=p by omega] at h3
  rw [h1,h2,← h3]
  have hA : (m-j)+(j+2)=m+2 := by omega
  have hB : (m-j+2)+j=m+2 := by omega
  have hC : (m-j)+j=m := by omega
  rw [K, K, hA, hB, ← sub_div, Kraw_diff, Kraw_eq, hC]
  have hR := choose_ratio_mid m q (by omega)
  calc
    -4 * ((m.choose q:ℝ) * K (m-j) j q) / ((m+2).choose (q+1):ℝ) =
        -4 * ((m.choose q:ℝ) / ((m+2).choose (q+1):ℝ)) * K (m-j) j q := by ring
    _ = _ := by rw [hR]; push_cast [m]; ring

lemma K_all_pos (p k : ℕ) (hk : k ≤ p) : K p 0 k = 1 := by
  simp [K, Kraw, Polynomial.coeff_one_add_X_pow, show (p.choose k:ℝ) ≠ 0 by exact_mod_cast Nat.choose_ne_zero hk]

lemma K_all_neg (q k : ℕ) (hk : k ≤ q) : K 0 q k = (-1:ℝ)^k := by
  classical
  let s : Finset (Fin q) := univ
  have hs : s.card = q := by simp [s]
  have h := raw_sign s s (Subset.rfl) k
  rw [Nat.sub_self, hs] at h
  have hraw : raw s (fun i => if i ∈ s then (-1:ℝ) else 1) k =
      (q.choose k:ℝ) * (-1:ℝ)^k := by
    unfold raw
    have he : ∀ t ∈ s.powersetCard k, (∏ i ∈ t, (if i ∈ s then (-1:ℝ) else 1)) = (-1:ℝ)^k := by
      intro t ht
      rw [← (mem_powersetCard.mp ht).2]
      apply Finset.prod_eq_pow_card
      intro i hi
      rw [if_pos ((mem_powersetCard.mp ht).1 hi)]
    rw [Finset.sum_congr rfl he, sum_const, card_powersetCard, hs, nsmul_eq_mul]
  unfold K
  rw [zero_add, ← h, hraw]
  field_simp [show (q.choose k:ℝ) ≠ 0 by exact_mod_cast Nat.choose_ne_zero hk]



lemma K_decay_all (p q j : ℕ) (hj : 2*j ≤ p+q) :
    |K p q j| ≤ envelope ((j:ℝ)*(min p q : ℕ)/(p+q)) := by
  by_cases h : q ≤ p
  · simpa [min_eq_right h] using K_decay p q j h hj
  · have hp : p ≤ q := by omega
    have hr := K_reflect (n := p+q) (k := j) (r := q) (by omega) (by omega)
    rw [show p+q-q=p by omega] at hr
    rw [hr]
    simpa [min_eq_left hp, add_comm (p:ℝ) q] using K_decay q p j hp (by omega)

lemma telescoping_bound (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (L : ℕ) :
    (∑ j ∈ range L, b/(1+(j:ℝ)*b)^2) ≤ 2*(1-1/(1+(L:ℝ)*b)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    let u := 1+(L:ℝ)*b
    have hu : 1 ≤ u := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hb]
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < u+b := by linarith
    have h : b/u^2 ≤ 2*(1/u-1/(u+b)) := by
      rw [show 2*(1/u-1/(u+b))=2*b/(u*(u+b)) by field_simp; ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (mul_nonneg hb hu0.le) (show 0 ≤ u-b by linarith)]
    rw [sum_range_succ, Nat.cast_succ]
    have h' := add_le_add ih h
    dsimp [u] at h'
    rw [show 1+((L:ℝ)+1)*b = 1+(L:ℝ)*b+b by ring]
    linarith only [h']

lemma decay_point_bound (a z : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : 0 ≤ z) :
    (z+1)*a^2*(envelope (z*a))^2 ≤ 10000*(a/100)/(1+z*(a/100))^2 := by
  let u := 1+z*a/100
  have hu : 1 ≤ u := by dsimp [u]; linarith [mul_nonneg hz ha]
  have hu0 : 0 < u := by linarith
  have h : (z+1)*a ≤ 100*u := by dsimp [u]; linarith
  have hh : u^3 ≤ u^6 := pow_le_pow_right₀ hu (by decide)
  unfold envelope
  change (z+1)*a^2*(1/u^3)^2 ≤ _
  rw [show 1+z*(a/100)=u by dsimp [u]; ring]
  calc
    _ = ((z+1)*a)*a/(u^6) := by ring
    _ ≤ (100*u)*a/(u^6) := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) (by positivity)
    _ ≤ (100*u)*a/(u^3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
    _ = _ := by field_simp; ring

lemma decay_sum_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (L : ℕ) :
    (∑ j ∈ range L, ((j:ℝ)+1)*a^2*(envelope ((j:ℝ)*a))^2) ≤ 20000 := by
  calc
    _ ≤ ∑ j ∈ range L, 10000*(a/100)/(1+(j:ℝ)*(a/100))^2 := by
      apply sum_le_sum
      intro j hj
      exact decay_point_bound a j ha ha1 (by positivity)
    _ = 10000 * ∑ j ∈ range L, (a/100)/(1+(j:ℝ)*(a/100))^2 := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ 10000 * (2*(1-1/(1+(L:ℝ)*(a/100)))) := by
      apply mul_le_mul_of_nonneg_left (telescoping_bound (a/100) (by positivity) (by linarith) L) (by norm_num)
    _ ≤ _ := by
      have h : 0 ≤ 1/(1+(L:ℝ)*(a/100)) := by positivity
      linarith

lemma K_diff_energy (p q : ℕ) :
    (∑ j ∈ range ((p+q)/2-1), ((j:ℝ)+1)*(K p q (j+2)-K p q j)^2) ≤ 6000000 := by
  cases p with
  | zero =>
    apply (Finset.sum_le_sum (g := fun _ => (0:ℝ)) ?_).trans
    · simp
    · intro j hj
      have hj' := mem_range.mp hj
      rw [K_all_neg q (j+2) (by omega), K_all_neg q j (by omega), pow_add]
      norm_num
  | succ p =>
    cases q with
    | zero =>
      apply (Finset.sum_le_sum (g := fun _ => (0:ℝ)) ?_).trans
      · simp
      · intro j hj
        have hj' := mem_range.mp hj
        rw [K_all_pos (p+1) (j+2) (by omega), K_all_pos (p+1) j (by omega)]
        simp
    | succ q =>
      let n := p+q+2
      let L := n/2-1
      let d : ℝ := 4*((p+1:ℝ)*(q+1:ℝ)/((p+q+2:ℝ)*(p+q+1:ℝ)))
      have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have hL : (p+1+(q+1))/2-1=L := by dsimp [L,n]; omega
      rw [hL]
      have hsum : (∑ j ∈ range L, ((j:ℝ)+1)*(K (p+1) (q+1) (j+2)-K (p+1) (q+1) j)^2) =
          ∑ j ∈ range L, ((j:ℝ)+1)*d^2*(K p q j)^2 := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [K_diff p q j (by dsimp [L,n] at hj'; omega)]
        dsimp [d]
        ring
      rw [hsum]
      by_cases hzero : p=0 ∨ q=0
      · have hd' : d = 4/(n:ℝ) := by
          dsimp [d,n]
          rcases hzero with h | h <;> rw [h] <;> push_cast <;> norm_num <;> field_simp
        calc
          _ ≤ ∑ j ∈ range L, 16/(n:ℝ) := by
            apply sum_le_sum
            intro j hj
            have hj' : (j:ℝ)+1 ≤ n := by
              have hjn : j+1 ≤ n := by have hh := mem_range.mp hj; dsimp [L] at hh; omega
              exact_mod_cast hjn
            have hK : (K p q j)^2 ≤ 1 := by
              have H := K_abs_le p q j
              rw [← sq_abs]
              simpa using pow_le_pow_left₀ (abs_nonneg _) H 2
            calc
              _ ≤ ((j:ℝ)+1)*d^2*1 := mul_le_mul_of_nonneg_left hK (by positivity)
              _ ≤ (n:ℝ)*d^2 := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right hj' (sq_nonneg _)
              _ = _ := by rw [hd']; field_simp; ring
          _ ≤ _ := by
            rw [sum_const, card_range, nsmul_eq_mul]
            have hLn : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by dsimp [L]; omega)
            have H := mul_le_mul_of_nonneg_right hLn (show 0 ≤ 16/(n:ℝ) by positivity)
            have he : (n:ℝ)*(16/(n:ℝ)) = 16 := by field_simp
            linarith
      · push Not at hzero
        let a : ℝ := (min p q : ℕ)/(p+q:ℝ)
        have hm : 0 < (p+q:ℝ) := by exact_mod_cast (show 0 < p+q by omega)
        have ha : 0 ≤ a := by dsimp [a]; positivity
        have ha1 : a ≤ 1 := by
          dsimp [a]
          apply (div_le_iff₀ hm).mpr
          have hh : min p q ≤ p+q := by omega
          rw [one_mul]
          exact_mod_cast hh
        have hdA : d ≤ 16*a := by
          have hm1 : 0 < (p+q+1:ℝ) := by positivity
          have hm2 : 0 < (p+q+2:ℝ) := by positivity
          have hbound : d ≤ 4*((min p q:ℕ)+1)/(p+q+1:ℝ) := by
            dsimp [d]
            by_cases h : p ≤ q
            · simp only [min_eq_left h]
              have he : (q:ℝ)+1 ≤ p+q+2 := by linarith [Nat.cast_nonneg (α:=ℝ) p]
              have H := mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℝ)+1 by positivity)
              rw [← mul_div_assoc]
              apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
              nlinarith [mul_le_mul_of_nonneg_right H hm1.le]
            · simp only [min_eq_right (by omega : q ≤ p)]
              have he : (p:ℝ)+1 ≤ p+q+2 := by linarith [Nat.cast_nonneg (α:=ℝ) q]
              have H := mul_le_mul_of_nonneg_left he (show 0 ≤ (q:ℝ)+1 by positivity)
              rw [← mul_div_assoc]
              apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
              nlinarith [mul_le_mul_of_nonneg_right H hm1.le]
          have hmin : (1:ℝ) ≤ (min p q:ℕ) := by exact_mod_cast (show 1 ≤ min p q by omega)
          calc
            d ≤ _ := hbound
            _ ≤ 4*((min p q:ℕ)+1)/(p+q:ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hm (by linarith)
            _ ≤ 16*a := by
              dsimp [a]
              rw [← mul_div_assoc]
              apply div_le_div_of_nonneg_right _ hm.le
              linarith
        calc
          _ ≤ ∑ j ∈ range L, 256*(((j:ℝ)+1)*a^2*(envelope ((j:ℝ)*a))^2) := by
            apply sum_le_sum
            intro j hj
            have hj' := mem_range.mp hj
            have hK := K_decay_all p q j (by dsimp [L,n] at hj'; omega)
            have hK' : (K p q j)^2 ≤ (envelope ((j:ℝ)*a))^2 := by
              rw [← sq_abs]
              apply pow_le_pow_left₀ (abs_nonneg _)
              · convert hK using 1 <;> first | rfl | (dsimp [a]; ring)
            have hd2 : d^2 ≤ (16*a)^2 := pow_le_pow_left₀ hd hdA 2
            calc
              _ ≤ ((j:ℝ)+1)*(16*a)^2*(envelope ((j:ℝ)*a))^2 := by
                gcongr
              _ = _ := by ring
          _ = 256*(∑ j ∈ range L, ((j:ℝ)+1)*a^2*(envelope ((j:ℝ)*a))^2) := by rw [Finset.mul_sum]
          _ ≤ _ := by nlinarith [decay_sum_bound a ha ha1 L]



def subCube {n : ℕ} (s : Finset (Fin n)) : Finset (Cube n) :=
  univ.filter fun y => supp y ⊆ s

lemma subCube_sum {n : ℕ} (s : Finset (Fin n)) (f : Cube n → ℝ) :
    ∑ y ∈ subCube s, f y = ∑ t ∈ s.powerset, f (ind t) := by
  apply sum_bij' (fun y _ => supp y) (fun t _ => ind t)
  · intro y hy
    simpa [subCube] using hy
  · intro t ht
    simpa [subCube, supp_ind] using ht
  · intro y hy
    exact ind_supp y
  · intro t ht
    exact supp_ind t
  · intro y hy
    rw [ind_supp]

lemma subCube_card {n : ℕ} (s : Finset (Fin n)) : (subCube s).card = 2^s.card := by
  have h := subCube_sum s (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset] at h
  exact_mod_cast h

noncomputable def subAvg {n : ℕ} (s : Finset (Fin n)) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ((subCube s).card : ℝ)⁻¹ * ∑ y ∈ subCube s, f (x-y)

lemma subAvg_nonneg {n : ℕ} (s : Finset (Fin n)) (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : Cube n) : 0 ≤ subAvg s f x :=
  mul_nonneg (by positivity) (sum_nonneg fun y hy => hf _)

lemma supp_sub_subset {n : ℕ} {s : Finset (Fin n)} {x y : Cube n}
    (hx : supp x ⊆ s) (hy : supp y ⊆ s) : supp (x-y) ⊆ s := by
  intro i hi
  by_contra hh
  have hx' : x i=0 := by
    by_contra h
    exact hh (hx (by simpa [supp] using h))
  have hy' : y i=0 := by
    by_contra h
    exact hh (hy (by simpa [supp] using h))
  simp [supp, hx', hy'] at hi

lemma supp_add_subset {n : ℕ} {s : Finset (Fin n)} {x y : Cube n}
    (hx : supp x ⊆ s) (hy : supp y ⊆ s) : supp (x+y) ⊆ s := by
  intro i hi
  by_contra hh
  have hx' : x i=0 := by
    by_contra h
    exact hh (hx (by simpa [supp] using h))
  have hy' : y i=0 := by
    by_contra h
    exact hh (hy (by simpa [supp] using h))
  simp [supp, hx', hy'] at hi

lemma subAvg_invariant {n : ℕ} (s : Finset (Fin n)) (f : Cube n → ℝ)
    (x z : Cube n) (hz : supp z ⊆ s) :
    subAvg s f (x-z) = subAvg s f x := by
  unfold subAvg
  congr 1
  apply sum_bij' (fun y _ => z+y) (fun y _ => y-z)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, supp_add_subset hz (mem_filter.mp hy).2⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, supp_sub_subset (mem_filter.mp hy).2 hz⟩
  · intro y hy
    abel
  · intro y hy
    abel
  · intro y hy
    congr 1
    abel

lemma subAvg_test {n : ℕ} (s : Finset (Fin n)) (f g : Cube n → ℝ)
    (hg : ∀ x z, supp z ⊆ s → g (x-z) = g x) :
    ∑ x, subAvg s f x * g x = ∑ x, f x * g x := by
  have hsum : ∀ y ∈ subCube s, ∑ x : Cube n, f (x-y) * g x = ∑ x, f x*g x := by
    intro y hy
    have h : supp y ⊆ s := (mem_filter.mp hy).2
    calc
      _ = ∑ x : Cube n, f (x-y)*g (x-y) := by
        apply sum_congr rfl
        intro x hx
        rw [hg x y h]
      _ = _ := Equiv.sum_comp (Equiv.subRight y) (fun x => f x*g x)
  simp only [subAvg, mul_assoc, ← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, sum_congr rfl hsum, sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by rw [subCube_card]; positivity), one_mul]

noncomputable def runMax {n : ℕ} (S : ℕ → Finset (Fin n)) (f : Cube n → ℝ) :
    ℕ → Cube n → ℝ
  | 0 => subAvg (S 0) f
  | i+1 => fun x => max (runMax S f i x) (subAvg (S (i+1)) f x)

lemma runMax_inv {n : ℕ} (S : ℕ → Finset (Fin n)) (hS : Antitone S)
    (f : Cube n → ℝ) (m : ℕ) (x z : Cube n) (hz : supp z ⊆ S m) :
    runMax S f m (x-z) = runMax S f m x := by
  induction m with
  | zero => exact subAvg_invariant _ _ _ _ hz
  | succ m ih =>
    simp only [runMax, ih (hz.trans (hS (Nat.le_succ _))), subAvg_invariant _ _ _ _ hz]

lemma subAvg_le_runMax {n : ℕ} (S : ℕ → Finset (Fin n)) (f : Cube n → ℝ)
    (i m : ℕ) (hi : i ≤ m) (x : Cube n) :
    subAvg (S i) f x ≤ runMax S f m x := by
  induction m with
  | zero =>
    have h : i=0 := by omega
    subst i
    exact le_rfl
  | succ m ih =>
    simp only [runMax]
    by_cases hh : i=m+1
    · rw [hh]; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

lemma runMax_nonneg {n : ℕ} (S : ℕ → Finset (Fin n)) (f : Cube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (m : ℕ) (x : Cube n) : 0 ≤ runMax S f m x :=
  (subAvg_nonneg _ _ hf _).trans (subAvg_le_runMax S f 0 m (Nat.zero_le _) x)

lemma runMax_l2 {n : ℕ} (S : ℕ → Finset (Fin n)) (hS : Antitone S)
    (f : Cube n → ℝ) (m : ℕ) :
    ∑ x : Cube n, (runMax S f m x)^2 ≤ 4*∑ x : Cube n, (f x)^2 := by
  have h : ∀ j, ∑ x : Cube n, (runMax S f j x)^2 ≤
      2*∑ x : Cube n, f x * runMax S f j x := by
    intro j
    induction j with
    | zero =>
      have H := subAvg_test (S 0) f (subAvg (S 0) f) (fun x z hz => subAvg_invariant _ _ _ _ hz)
      simp only [runMax]
      simp only [← pow_two] at H
      linarith [Finset.sum_nonneg (s := (univ : Finset (Cube n))) (fun x hx => sq_nonneg (subAvg (S 0) f x))]
    | succ j ih =>
      let g : Cube n → ℝ := fun x => runMax S f (j+1) x - runMax S f j x
      have hg : ∀ x z, supp z ⊆ S (j+1) → g (x-z)=g x := by
        intro x z hz
        dsimp [g]
        rw [runMax_inv S hS f (j+1) x z hz,
          runMax_inv S hS f j x z (hz.trans (hS (Nat.le_succ _)))]
      have H := subAvg_test (S (j+1)) f g hg
      have hp : ∀ x : Cube n, (runMax S f (j+1) x)^2 - (runMax S f j x)^2 ≤
          2*(subAvg (S (j+1)) f x * g x) := by
        intro x
        dsimp [g]
        simp only [runMax]
        rcases le_total (runMax S f j x) (subAvg (S (j+1)) f x) with hh | hh
        · rw [max_eq_right hh]
          nlinarith [sq_nonneg (subAvg (S (j+1)) f x - runMax S f j x)]
        · rw [max_eq_left hh]; ring_nf; norm_num
      have hh := Finset.sum_le_sum (s := (univ : Finset (Cube n))) (fun x hx => hp x)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, H] at hh
      dsimp [g] at hh
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hh
      linarith
  have hy : ∀ x, 2*(f x*runMax S f m x) ≤ 2*(f x)^2 + (runMax S f m x)^2/2 := by
    intro x
    nlinarith [sq_nonneg (2*f x - runMax S f m x)]
  have H := Finset.sum_le_sum (s := (univ : Finset (Cube n))) (fun x hx => hy x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at H
  linarith [h m]



def prefixSet (n j : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < j

lemma prefix_card {n j : ℕ} (hj : j ≤ n) : (prefixSet n j).card = j := by
  by_cases h : j=n
  · subst j
    have he : prefixSet n n = univ := by ext i; simp [prefixSet]
    simp [he]
  · have hl : j<n := by omega
    have he : prefixSet n j = Iio (⟨j,hl⟩ : Fin n) := by ext i; simp [prefixSet, Fin.lt_def]
    rw [he, Fin.card_Iio]

lemma prefix_mono {n j k : ℕ} (h : j ≤ k) : prefixSet n j ⊆ prefixSet n k := by
  intro i hi
  simp only [prefixSet, mem_filter, mem_univ, true_and] at hi ⊢
  omega

def chain {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  (prefixSet n (n-j)).map σ.toEmbedding

lemma chain_anti {n : ℕ} (σ : Equiv.Perm (Fin n)) : Antitone (chain σ) := by
  intro i j hij
  exact Finset.map_subset_map.mpr (prefix_mono (by omega))

def permCount (n : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin n))

lemma permCount_pos (n : ℕ) : 0 < permCount n := by
  unfold permCount
  exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))

lemma map_perm_symm {α : Type*} (s : Finset α) (σ : Equiv.Perm α) :
    (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
  ext i
  simp

lemma perm_sum_uniform {n : ℕ} (s : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (s.map σ.toEmbedding) =
    (n.choose s.card:ℝ)⁻¹ * ∑ t ∈ (univ : Finset (Fin n)).powersetCard s.card, g t := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard s.card
  have hTc : T.card = n.choose s.card := by simp [T, card_powersetCard]
  have hc : 0 < (T.card : ℝ) := by
    rw [hTc]
    exact_mod_cast Nat.choose_pos (show s.card ≤ n by simpa using card_le_univ s)
  have h1 : ∀ t ∈ T, ∑ σ : Equiv.Perm (Fin n), g (t.map σ.toEmbedding) =
      ∑ σ : Equiv.Perm (Fin n), g (s.map σ.toEmbedding) := by
    intro t ht
    have hct : t.card = s.card := (mem_powersetCard.mp ht).2
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq s t hct.symm
    rw [← hτ]
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), g (s.map (σ*τ).toEmbedding) := by
        apply sum_congr rfl
        intro σ hσ
        rw [Finset.map_map]
        rfl
      _ = _ := Equiv.sum_comp (Equiv.mulRight τ) (fun σ => g (s.map σ.toEmbedding))
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ t ∈ T, g (t.map σ.toEmbedding) =
      ∑ t ∈ T, g t := by
    intro σ
    refine sum_bij' (fun t _ => t.map σ.toEmbedding) (fun t _ => t.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp [T, (mem_powersetCard.mp ht).2]
    · intro t ht
      simp [T, (mem_powersetCard.mp ht).2]
    · intro t ht
      exact map_perm_symm t σ
    · intro t ht
      simpa using map_perm_symm t σ.symm
    · simp
  have hh : (T.card:ℝ) * (∑ σ : Equiv.Perm (Fin n), g (s.map σ.toEmbedding)) =
      permCount n * (∑ t ∈ T, g t) := by
    calc
      _ = ∑ t ∈ T, ∑ σ : Equiv.Perm (Fin n), g (t.map σ.toEmbedding) := by
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ t ∈ T, g (t.map σ.toEmbedding) := Finset.sum_comm
      _ = _ := by simp only [h2, sum_const, card_univ, nsmul_eq_mul, permCount]
  change (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (s.map σ.toEmbedding) =
    (n.choose s.card:ℝ)⁻¹ * ∑ t ∈ T, g t
  rw [← hTc]
  field_simp [(permCount_pos n).ne', hc.ne']
  linarith

noncomputable def globalMax {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
    (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), runMax (chain σ) f n x

noncomputable def symAvg {n : ℕ} (j : ℕ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
    (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), subAvg ((prefixSet n j).map σ.toEmbedding) f x

lemma symAvg_le_global {n j : ℕ} (hj : j ≤ n) (f : Cube n → ℝ) (x : Cube n) :
    symAvg j f x ≤ globalMax f x := by
  unfold symAvg globalMax
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (permCount_pos n).le)
  apply sum_le_sum
  intro σ hσ
  have h := subAvg_le_runMax (chain σ) f (n-j) n (by omega) x
  simpa [chain, show n-(n-j)=j by omega] using h

lemma globalMax_nonneg {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube n) :
    0 ≤ globalMax f x :=
    mul_nonneg (inv_nonneg.mpr (permCount_pos n).le)
      (sum_nonneg fun σ _ => runMax_nonneg (chain σ) f hf n x)

lemma globalMax_l2 {n : ℕ} (f : Cube n → ℝ) :
    ∑ x : Cube n, (globalMax f x)^2 ≤ 4*∑ x : Cube n, (f x)^2 := by
  have hJ : ∀ x : Cube n, (globalMax f x)^2 ≤
      (permCount n)⁻¹*∑ σ : Equiv.Perm (Fin n), (runMax (chain σ) f n x)^2 := by
    intro x
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin n)))
      (fun _ => (1:ℝ)) (fun σ => runMax (chain σ) f n x)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    change _ ≤ permCount n * _ at h
    unfold globalMax
    rw [mul_pow]
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (permCount n)⁻¹)
    refine h'.trans_eq ?_
    field_simp [(permCount_pos n).ne']
  calc
    _ ≤ ∑ x : Cube n, (permCount n)⁻¹*∑ σ : Equiv.Perm (Fin n), (runMax (chain σ) f n x)^2 :=
      sum_le_sum fun x hx => hJ x
    _ = (permCount n)⁻¹*∑ σ : Equiv.Perm (Fin n), ∑ x : Cube n, (runMax (chain σ) f n x)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (permCount n)⁻¹*∑ _σ : Equiv.Perm (Fin n), 4*∑ x : Cube n, (f x)^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (permCount_pos n).le)
      apply sum_le_sum
      intro σ hσ
      exact runMax_l2 (chain σ) (chain_anti σ) f n
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← permCount, ← mul_assoc, inv_mul_cancel₀ (permCount_pos n).ne', one_mul]

lemma sum_powerset_perm {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (g : Finset (Fin n) → ℝ) :
    ∑ t ∈ (s.map σ.toEmbedding).powerset, g t =
      ∑ t ∈ s.powerset, g (t.map σ.toEmbedding) := by
  symm
  refine sum_bij' (fun t _ => t.map σ.toEmbedding) (fun t _ => t.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ht))
  · intro t ht
    apply mem_powerset.mpr
    have H : t.map σ.symm.toEmbedding ⊆ (s.map σ.toEmbedding).map σ.symm.toEmbedding :=
      map_subset_map.mpr (mem_powerset.mp ht)
    rwa [map_perm_symm s σ] at H
  · intro t ht
    exact map_perm_symm t σ
  · intro t ht
    simpa using map_perm_symm t σ.symm
  · simp

lemma symAvg_formula {n j : ℕ} (hj : j ≤ n) (f : Cube n → ℝ) (x : Cube n) :
    symAvg j f x = (2:ℝ)⁻¹^j * ∑ k ∈ range (j+1), (j.choose k:ℝ)*sphericalAverage k f x := by
  let s := prefixSet n j
  have hs : s.card=j := prefix_card hj
  have hQ : ∀ σ : Equiv.Perm (Fin n), subAvg (s.map σ.toEmbedding) f x =
      (2:ℝ)⁻¹^j * ∑ t ∈ s.powerset, f (x-ind (t.map σ.toEmbedding)) := by
    intro σ
    unfold subAvg
    rw [subCube_card, card_map, hs, Nat.cast_pow, Nat.cast_ofNat, inv_pow,
      subCube_sum, sum_powerset_perm]
  have hA : ∀ t : Finset (Fin n),
      (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f (x-ind (t.map σ.toEmbedding)) =
      sphericalAverage t.card f x := by
    intro t
    rw [perm_sum_uniform t (fun v => f (x-ind v))]
    unfold sphericalAverage
    rw [sphere_card, sphere_sum]
  unfold symAvg
  change (permCount n)⁻¹ * ∑ σ : Equiv.Perm (Fin n), subAvg (s.map σ.toEmbedding) f x = _
  simp_rw [hQ, ← Finset.mul_sum]
  rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
  simp_rw [hA]
  congr 1
  rw [Finset.sum_powerset, hs]
  apply sum_congr rfl
  intro k hk
  rw [Finset.sum_powersetCard k s (fun k => sphericalAverage k f x), hs, nsmul_eq_mul]



noncomputable def partialBinom (m k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (m.choose i:ℝ)

lemma partialBinom_zero (k : ℕ) : partialBinom 0 k = 1 := by
  induction k with
  | zero => simp [partialBinom]
  | succ k ih =>
    rw [partialBinom, sum_range_succ]
    change partialBinom 0 k + ((0:ℕ).choose (k+1):ℝ) = 1
    simp [ih]

lemma partialBinom_succ (m k : ℕ) :
    partialBinom (m+1) k = 2*partialBinom m k - (m.choose k:ℝ) := by
  induction k with
  | zero => norm_num [partialBinom]
  | succ k ih =>
    have he (l : ℕ) : partialBinom l (k+1) = partialBinom l k + (l.choose (k+1):ℝ) := by
      unfold partialBinom
      exact Finset.sum_range_succ _ _
    rw [he (m+1), he m, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

lemma binom_series (m k : ℕ) :
    (∑ j ∈ range (m+1), (j.choose k:ℝ)*(2:ℝ)⁻¹^j) =
      2-(2:ℝ)⁻¹^m*partialBinom (m+1) k := by
  induction m with
  | zero =>
    rw [partialBinom_succ, partialBinom_zero]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, partialBinom_succ (m+1) k, pow_succ]
    ring

lemma binom_mass_lower (m k : ℕ) (hk : k ≤ m) :
    1 ≤ ∑ j ∈ range (2*m+1), (j.choose k:ℝ)*(2:ℝ)⁻¹^j := by
  have hpartial : partialBinom (2*m+1) k ≤ (4:ℝ)^m := by
    calc
      _ ≤ partialBinom (2*m+1) m := by
        apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i hi hir
        positivity
      _ = _ := by
        unfold partialBinom
        exact_mod_cast Nat.sum_range_choose_halfway m
  rw [binom_series]
  have hh := mul_le_mul_of_nonneg_left hpartial (show 0 ≤ (2:ℝ)⁻¹^(2*m) by positivity)
  rw [pow_mul, ← mul_pow, show (2:ℝ)⁻¹^2*4=1 by norm_num, one_pow] at hh
  rw [← pow_mul] at hh
  linarith

lemma average_nonneg {n k : ℕ} (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube n) :
    0 ≤ sphericalAverage k f x := by
  unfold sphericalAverage
  exact mul_nonneg (by positivity) (sum_nonneg fun y hy => hf _)

lemma smooth_bound {n m : ℕ} (hm : 2*m ≤ n) (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube n) :
    ∑ k ∈ range (m+1), sphericalAverage k f x ≤ (2*(m:ℝ)+1)*globalMax f x := by
  have hsym : ∀ j ∈ range (2*m+1),
      symAvg j f x = ∑ k ∈ range (2*m+1), ((j.choose k:ℝ)*(2:ℝ)⁻¹^j)*sphericalAverage k f x := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [symAvg_formula (by omega : j ≤ n), Finset.mul_sum]
    calc
      _ = ∑ k ∈ range (j+1), ((j.choose k:ℝ)*(2:ℝ)⁻¹^j)*sphericalAverage k f x := by
        apply sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hkj
        have hk' : j<k := by
          simp only [mem_range] at hkj
          omega
        simp [Nat.choose_eq_zero_of_lt hk']
  calc
    _ ≤ ∑ k ∈ range (m+1), (∑ j ∈ range (2*m+1), (j.choose k:ℝ)*(2:ℝ)⁻¹^j)*sphericalAverage k f x := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (binom_mass_lower m k (by omega)) (average_nonneg f hf x)
    _ ≤ ∑ k ∈ range (2*m+1), (∑ j ∈ range (2*m+1), (j.choose k:ℝ)*(2:ℝ)⁻¹^j)*sphericalAverage k f x := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro k hk hkm
      exact mul_nonneg (sum_nonneg fun j hj => by positivity) (average_nonneg f hf x)
    _ = ∑ j ∈ range (2*m+1), symAvg j f x := by
      rw [sum_congr rfl hsym]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ range (2*m+1), globalMax f x := by
      apply sum_le_sum
      intro j hj
      exact symAvg_le_global (by have H := mem_range.mp hj; omega) f x
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring



noncomputable def normCoeff {n : ℕ} (f : Cube n → ℝ) (a : Cube n) : ℝ :=
    (2:ℝ)⁻¹^n * coeff f a

lemma norm_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ a : Cube n, normCoeff f a * walsh a x := by
  rw [inversion f x]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  simp [normCoeff, mul_assoc]

lemma parseval {n : ℕ} (f : Cube n → ℝ) :
    ∑ x : Cube n, (f x)^2 = (2:ℝ)^n * ∑ a : Cube n, (normCoeff f a)^2 := by
  calc
    _ = ∑ x : Cube n, (∑ a : Cube n, normCoeff f a * walsh a x)^2 := by
      apply sum_congr rfl
      intro x hx
      rw [← norm_inversion]
    _ = _ := synthesis_energy _

noncomputable def mult {n : ℕ} (k : ℕ) (a : Cube n) : ℝ :=
  K (n-weight a) (weight a) k

lemma multiplier_eq {n k : ℕ} (a : Cube n) :
    ((hammingSphere n k).card:ℝ)⁻¹ * ∑ y ∈ hammingSphere n k, walsh a y =
      mult k a := by
  rw [sphere_card, walsh_sphere, mult, K, Nat.sub_add_cancel (weight_le a)]
  ring

lemma average_synthesis {n : ℕ} (k : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    sphericalAverage k f x =
      ∑ a : Cube n, (normCoeff f a * mult k a) * walsh a x := by
  unfold sphericalAverage
  have hh : ∑ y ∈ hammingSphere n k, f (x-y) =
      ∑ y ∈ hammingSphere n k, ∑ a : Cube n, normCoeff f a * (walsh a x * walsh a y) := by
    apply sum_congr rfl
    intro y hy
    rw [norm_inversion f (x-y)]
    simp_rw [walsh_sub]
  rw [hh, Finset.sum_comm, Finset.mul_sum]
  simp_rw [← mul_assoc (normCoeff f _) (walsh _ x), ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← multiplier_eq]
  ring

noncomputable def diffEnergy {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
    ∑ j ∈ range (n/2-1), ((j:ℝ)+1) *
      (sphericalAverage (j+2) f x - sphericalAverage j f x)^2

lemma diffEnergy_nonneg {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    0 ≤ diffEnergy f x :=
  sum_nonneg fun j hj => by positivity

lemma diffEnergy_l2 {n : ℕ} (f : Cube n → ℝ) :
    ∑ x : Cube n, diffEnergy f x ≤ 6000000*∑ x : Cube n, (f x)^2 := by
  have h : ∀ j, ∑ x : Cube n, (sphericalAverage (j+2) f x - sphericalAverage j f x)^2 =
      (2:ℝ)^n * ∑ a : Cube n, ((normCoeff f a)*(mult (j+2) a-mult j a))^2 := by
    intro j
    have h' : ∀ x : Cube n, sphericalAverage (j+2) f x - sphericalAverage j f x =
        ∑ a : Cube n, ((normCoeff f a)*(mult (j+2) a-mult j a))*walsh a x := by
      intro x
      rw [average_synthesis, average_synthesis, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      ring
    simp_rw [h']
    exact synthesis_energy _
  have hbound : ∀ a : Cube n, ∑ j ∈ range (n/2-1), ((j:ℝ)+1)*(mult (j+2) a-mult j a)^2 ≤ 6000000 := by
    intro a
    unfold mult
    have H := K_diff_energy (n-weight a) (weight a)
    rw [Nat.sub_add_cancel (weight_le a)] at H
    exact H
  unfold diffEnergy
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  calc
    _ = (2:ℝ)^n * ∑ a : Cube n, ((normCoeff f a)^2) *
        ∑ j ∈ range (n/2-1), ((j:ℝ)+1)*(mult (j+2) a-mult j a)^2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ (2:ℝ)^n * ∑ a : Cube n, ((normCoeff f a)^2)*6000000 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hbound a) (sq_nonneg _)
    _ = _ := by rw [parseval, ← Finset.sum_mul]; ring



lemma mean_identity (u : ℕ → ℝ) (m : ℕ) :
    ((m:ℝ)+1)*u m - (∑ i ∈ range (m+1), u i) =
      ∑ i ∈ range m, ((i:ℝ)+1)*(u (i+1)-u i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun i => ((i:ℝ)+1)*(u (i+1)-u i)), ← ih,
      Finset.sum_range_succ (f := u)]
    push_cast
    ring

lemma mean_error_bound (u : ℕ → ℝ) (m : ℕ) :
    (u m - (((m:ℝ)+1)⁻¹ * ∑ i ∈ range (m+1), u i))^2 ≤
      ∑ i ∈ range m, ((i:ℝ)+1)*(u (i+1)-u i)^2 := by
  let d : ℕ → ℝ := fun i => u (i+1)-u i
  let w : ℕ → ℝ := fun i => (i:ℝ)+1
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range m)
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * d i)
  have hval : ∀ i : ℕ, Real.sqrt (w i)*(Real.sqrt (w i)*d i) = w i*d i := by
    intro i
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i)]
  simp_rw [hval, mul_pow, Real.sq_sqrt (hw _)] at hcs
  have hW : ∑ i ∈ range m, w i ≤ ((m:ℝ)+1)^2 := by
    calc
      _ ≤ ∑ _i ∈ range m, ((m:ℝ)+1) := by
        apply sum_le_sum
        intro i hi
        dsimp [w]
        have hh : (i:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
        linarith
      _ = (m:ℝ)*((m:ℝ)+1) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hD : 0 ≤ ∑ i ∈ range m, w i*d i^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i) (sq_nonneg _)
  have hh := hcs.trans (mul_le_mul_of_nonneg_right hW hD)
  have hv := mean_identity u m
  change ((m:ℝ)+1)*u m - (∑ i ∈ range (m+1), u i) = ∑ i ∈ range m, w i*d i at hv
  rw [← hv] at hh
  have hfac : ((m:ℝ)+1)*u m - (∑ i ∈ range (m+1), u i) =
      ((m:ℝ)+1)*(u m - (((m:ℝ)+1)⁻¹ * ∑ i ∈ range (m+1), u i)) := by
    field_simp
  rw [hfac, mul_pow] at hh
  exact le_of_mul_le_mul_left hh (by positivity : 0 < ((m:ℝ)+1)^2)

lemma sum_subseq_le (m L e : ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ range m, 2*i+e < L) (hg : ∀ j, 0 ≤ g j) :
    ∑ i ∈ range m, g (2*i+e) ≤ ∑ j ∈ range L, g j := by
  let T := (range m).image fun i => 2*i+e
  have hT : T ⊆ range L := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (h i hi)
  calc
    _ = ∑ j ∈ T, g j := by
      symm
      apply Finset.sum_image
      intro a ha b hb hab
      change 2*a+e=2*b+e at hab
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT (fun j hj hjT => hg j)

lemma local_square_bound {n k : ℕ} (hk : 2*k ≤ n) (f : Cube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : Cube n) :
    (sphericalAverage k f x)^2 ≤ 32*(globalMax f x)^2+2*diffEnergy f x := by
  let m := k/2
  let e := k%2
  have he : e ≤ 1 := by dsimp [e]; omega
  have hkme : 2*m+e=k := by dsimp [m,e]; omega
  let u : ℕ → ℝ := fun i => sphericalAverage (2*i+e) f x
  let v := ((m:ℝ)+1)⁻¹*∑ i ∈ range (m+1), u i
  have hU (i : ℕ) : 0 ≤ u i := average_nonneg f hf x
  have hv0 : 0 ≤ v := mul_nonneg (by positivity) (sum_nonneg fun i hi => hU i)
  have hG : 0 ≤ globalMax f x := globalMax_nonneg f hf x
  have hsum : ∑ i ∈ range (m+1), u i ≤ (2*(k:ℝ)+1)*globalMax f x := by
    have hseq := sum_subseq_le (m+1) (k+1) e (fun j => sphericalAverage j f x)
      (by intro i hi; have H := mem_range.mp hi; omega)
      (fun j => average_nonneg f hf x)
    exact hseq.trans (smooth_bound hk f hf x)
  have hv : v ≤ 4*globalMax f x := by
    have hkm : (k:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast (show k ≤ 2*m+1 by omega)
    dsimp [v]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    refine hsum.trans ?_
    have h := mul_le_mul_of_nonneg_right (show 2*(k:ℝ)+1 ≤ 4*((m:ℝ)+1) by linarith) hG
    linarith
  have herror := mean_error_bound u m
  change (u m-v)^2 ≤ ∑ i ∈ range m, ((i:ℝ)+1)*(u (i+1)-u i)^2 at herror
  have hE : (∑ i ∈ range m, ((i:ℝ)+1)*(u (i+1)-u i)^2) ≤ diffEnergy f x := by
    unfold diffEnergy
    let g : ℕ → ℝ := fun j => ((j:ℝ)+1) *
      (sphericalAverage (j+2) f x - sphericalAverage j f x)^2
    calc
      _ ≤ ∑ i ∈ range m, g (2*i+e) := by
        apply sum_le_sum
        intro i hi
        dsimp [u,g]
        rw [show 2*(i+1)+e=2*i+e+2 by omega]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hh : i ≤ 2*i+e := by omega
        exact_mod_cast (Nat.succ_le_succ hh)
      _ ≤ _ := sum_subseq_le m (n/2-1) e g
        (by intro i hi; have H := mem_range.mp hi; omega) (fun j => by dsimp [g]; positivity)
  have hA : u m = sphericalAverage k f x := by dsimp [u]; rw [hkme]
  rw [← hA]
  calc
    (u m)^2 ≤ 2*v^2+2*(u m-v)^2 := by nlinarith [sq_nonneg (u m-2*v)]
    _ ≤ _ := by
      have H := pow_le_pow_left₀ hv0 hv 2
      linarith only [herror.trans hE, show v^2 ≤ 16*(globalMax f x)^2 by norm_num [mul_pow] at H ⊢; exact H]

lemma neg_cube {n : ℕ} (x : Cube n) : -x = x := by
  funext i
  change -(x i) = x i
  rcases zmod2_cases (x i) with h | h
  · rw [h, neg_zero]
  · rw [h]
    decide

lemma ind_compl {n : ℕ} (t : Finset (Fin n)) :
    ind (univ \ t) = ind (univ : Finset (Fin n)) - ind t := by
  funext i
  by_cases h : i ∈ t <;> simp [ind, h]

lemma average_compl {n k : ℕ} (hk : k ≤ n) (f : Cube n → ℝ) (x : Cube n) :
    sphericalAverage k f x =
      sphericalAverage (n-k) f (x+ind (univ : Finset (Fin n))) := by
  unfold sphericalAverage
  rw [sphere_card, sphere_card, Nat.choose_symm hk, sphere_sum, sphere_sum]
  congr 1
  refine sum_bij' (fun t _ => univ \ t) (fun t _ => univ \ t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    simp [card_sdiff_of_subset (subset_univ t), h]
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    simp [card_sdiff_of_subset (subset_univ t), h, show n-(n-k)=k by omega]
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (subset_univ t)
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (subset_univ t)
  · intro t ht
    rw [ind_compl]
    congr 1
    rw [sub_eq_add_neg x (ind t), neg_cube (ind t)]
    abel

lemma maximal_point_bound {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube n) :
    (sphericalMaximal f x)^2 ≤ 32*(globalMax f x)^2+2*diffEnergy f x +
      (32*(globalMax f (x+ind (univ : Finset (Fin n))))^2+
        2*diffEnergy f (x+ind (univ : Finset (Fin n)))) := by
  unfold sphericalMaximal
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' (s := range (n+1)) (by simp)
    (fun k => |sphericalAverage k f x|)
  rw [he, abs_of_nonneg (average_nonneg f hf x)]
  have hk' : k ≤ n := by have H := mem_range.mp hk; omega
  by_cases h : 2*k ≤ n
  · have H := local_square_bound h f hf x
    linarith [sq_nonneg (globalMax f (x+ind (univ : Finset (Fin n)))),
      diffEnergy_nonneg f (x+ind (univ : Finset (Fin n)))]
  · rw [average_compl hk']
    have H := local_square_bound (show 2*(n-k) ≤ n by omega) f hf (x+ind (univ : Finset (Fin n)))
    linarith [sq_nonneg (globalMax f x), diffEnergy_nonneg f x]

lemma maximal_nonneg {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : Cube n, (sphericalMaximal f x)^2 ≤ 25000000*∑ x : Cube n, (f x)^2 := by
  let g : Cube n → ℝ := fun x => 32*(globalMax f x)^2+2*diffEnergy f x
  have h := Finset.sum_le_sum (s := (univ : Finset (Cube n))) (fun x hx => maximal_point_bound f hf x)
  change ∑ x : Cube n, (sphericalMaximal f x)^2 ≤ ∑ x : Cube n,
      (g x+g (x+ind (univ : Finset (Fin n)))) at h
  have htrans : (∑ x : Cube n, g (x+ind (univ : Finset (Fin n)))) = ∑ x : Cube n, g x :=
    Equiv.sum_comp (Equiv.addRight (ind (univ : Finset (Fin n)))) g
  rw [Finset.sum_add_distrib, htrans] at h
  dsimp [g] at h
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have h1 := globalMax_l2 f
  have h2 := diffEnergy_l2 f
  have h0 : 0 ≤ ∑ x : Cube n, (f x)^2 := sum_nonneg fun x hx => sq_nonneg _
  linarith

lemma abs_average_le {n k : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    |sphericalAverage k f x| ≤ sphericalAverage k (fun x => |f x|) x := by
  unfold sphericalAverage
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((hammingSphere n k).card:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma abs_maximal_le {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    (sphericalMaximal f x)^2 ≤ (sphericalMaximal (fun x => |f x|) x)^2 := by
  unfold sphericalMaximal
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' (s := range (n+1)) (by simp)
    (fun k => |sphericalAverage k f x|)
  rw [he]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_average_le f x).trans ?_
  exact (le_abs_self _).trans (Finset.le_sup' (fun j => |sphericalAverage j (fun z => |f z|) x|) hk)

end OMA.Aux_mo_302951

open OMA.S_mo_302951 OMA.Aux_mo_302951 in
theorem OMA.solution : type_of% @OMA.S_mo_302951.main := by
  refine ⟨25000000, by norm_num, ?_⟩
  intro n f
  calc
    _ ≤ ∑ x : Cube n, (sphericalMaximal (fun x => |f x|) x)^2 :=
      Finset.sum_le_sum fun x hx => abs_maximal_le f x
    _ ≤ 25000000*∑ x : Cube n, |f x|^2 :=
      maximal_nonneg (fun x => |f x|) (fun x => abs_nonneg _)
    _ = _ := by simp [sq_abs]
