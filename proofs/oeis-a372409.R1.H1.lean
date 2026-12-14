import OMAReductions.R_oeis_a372409_R1
import Mathlib

namespace OMA.A372409
open Finset

section base
variable {p : ℕ} [Fact p.Prime]

noncomputable def E (a : ZMod p) : ℂ := ZMod.stdAddChar a
abbrev q (a : ZMod p) : ℤ := quadraticChar (ZMod p) a
noncomputable def c (a : ZMod p) : ℂ := ((q a : ℤ) : ℂ)

def E_add (a b : ZMod p) : E (a + b) = E a * E b := by
  simp [E, AddChar.map_add_eq_mul]
def E_zero : E (0 : ZMod p) = 1 := by simp [E]
def E_ne (a : ZMod p) : E a ≠ 0 := by
  intro h
  have := E_add a (-a)
  rw [h, add_neg_cancel, E_zero] at this; simp at this
def E_neg (a : ZMod p) : E (-a) = (E a)⁻¹ := by
  have := E_add a (-a)
  rw [add_neg_cancel, E_zero] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm
def E_inj {a b : ZMod p} (h : E a = E b) : a = b := ZMod.injective_stdAddChar h
def E_one_iff {a : ZMod p} : E a = 1 ↔ a = 0 :=
  ⟨fun h => E_inj (by rw [h, E_zero]), fun h => by rw [h, E_zero]⟩
def E_pow (a : ZMod p) (k : ℕ) : E a ^ k = E ((k : ZMod p) * a) := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih => rw [pow_succ, ih, ← E_add]; congr 1; push_cast; ring

def sum_E (k : ZMod p) : ∑ a : ZMod p, E (a * k) = if k = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) k
    (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at this
  unfold E
  rw [this]; split_ifs <;> simp

def c_zero : c (0 : ZMod p) = 0 := by simp [c, q]
def c_one : c (1 : ZMod p) = 1 := by simp [c, q]
def c_mul (a b : ZMod p) : c (a * b) = c a * c b := by
  simp only [c, q, map_mul, Int.cast_mul]
def q_mul (a b : ZMod p) : q (a * b) = q a * q b := by simp only [q, map_mul]
def q_cases {a : ZMod p} (h : a ≠ 0) : q a = 1 ∨ q a = -1 := quadraticChar_dichotomy h
def c_cases {a : ZMod p} (h : a ≠ 0) : c a = 1 ∨ c a = -1 := by
  rcases q_cases h with h | h <;> simp [c, h]
def c_sq {a : ZMod p} (h : a ≠ 0) : c a * c a = 1 := by
  rcases c_cases h with h | h <;> simp [h]
def q_sq {a : ZMod p} (h : a ≠ 0) : q a * q a = 1 := by
  rcases q_cases h with h | h <;> simp [h]
def q_ne {a : ZMod p} (h : q a ≠ 0) : a ≠ 0 := by rintro rfl; simp [q] at h
def c_ne {a : ZMod p} (h : a ≠ 0) : c a ≠ 0 := by
  rcases c_cases h with h | h <;> simp [h]
def c_inv {a : ZMod p} (h : a ≠ 0) : c a⁻¹ = c a := by
  have h1 : c (a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ h, c_one]
  rw [c_mul] at h1
  rcases c_cases h with h | h <;> rw [h] at h1 ⊢
  · simpa using h1
  · linear_combination -h1

def ringChar_ne (hp : 3 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

def sum_q (hp : 3 < p) : ∑ a : ZMod p, q a = 0 := quadraticChar_sum_zero (ringChar_ne hp)
def sum_c (hp : 3 < p) : ∑ a : ZMod p, c a = 0 := by
  have := sum_q hp
  have h : ((∑ a : ZMod p, q a : ℤ) : ℂ) = 0 := by rw [this]; simp
  rw [Int.cast_sum] at h; exact h

noncomputable def G (p : ℕ) [Fact p.Prime] : ℂ := ∑ a : ZMod p, c a * E a

def gauss (hp : 3 < p) (k : ZMod p) : ∑ a : ZMod p, c a * E (a * k) = c k * G p := by
  by_cases hk : k = 0
  · subst hk; simp [E_zero, c_zero, sum_c hp]
  · unfold G
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight₀ k hk) _ _ fun a => ?_
    rw [show (Equiv.mulRight₀ k hk) a = a * k from rfl, c_mul]
    have := c_sq hk
    linear_combination (-(c a * E (a*k))) * this

def G_sq (hp : 3 < p) : G p ^ 2 = c (-1 : ZMod p) * p := by
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  have h1 : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (ringChar_ne hp)
    intro h
    have : χ a = (1 : MulChar (ZMod p) ℂ) a := by rw [h]
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    rw [MulChar.one_apply (isUnit_iff_ne_zero.2 ha0)] at this
    rw [hχ, MulChar.ringHomComp_apply, ha] at this
    norm_num at this
  have h2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have := gaussSum_sq h1 h2 (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at this
  exact this

def c_neg_one_sq (p : ℕ) [Fact p.Prime] : c (-1 : ZMod p) * c (-1 : ZMod p) = 1 := c_sq (by simp)
def G_ne (hp : 3 < p) : G p ≠ 0 := by
  intro h
  have := G_sq (p := p) hp
  rw [h] at this
  have h1 : c (-1 : ZMod p) ≠ 0 := c_ne (by simp)
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have := mul_ne_zero h1 h2
  simp_all

/-- class of elements with given quadratic character -/
def cls (p : ℕ) [Fact p.Prime] (e : ℤ) : Finset (ZMod p) := univ.filter (fun a => q a = e)

def mem_cls {a : ZMod p} {e : ℤ} : a ∈ cls p e ↔ q a = e := by simp [cls]

def prod_cls {M : Type*} [CommMonoid M] {k : ZMod p} (hk : k ≠ 0) (e : ℤ) (f : ZMod p → M) :
    ∏ a ∈ cls p e, f (k * a) = ∏ a ∈ cls p (q k * e), f a := by
  refine Finset.prod_nbij' (fun a => k * a) (fun a => k⁻¹ * a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_cls] at *; rw [q_mul, ha]
  · intro a ha; rw [mem_cls] at *
    have h1 : q (k * k⁻¹) = 1 := by rw [mul_inv_cancel₀ hk]; simp [q]
    rw [q_mul] at h1
    rw [q_mul, ha]; linear_combination e * h1
  · intro a _; field_simp
  · intro a _; field_simp
  · intro a _; rfl

def prod_ne_zero_split {M : Type*} [CommMonoid M] (f : ZMod p → M) :
    ∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), f a
      = (∏ a ∈ cls p 1, f a) * ∏ a ∈ cls p (-1), f a := by
  rw [← Finset.prod_union]
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_cls]
    exact ⟨q_cases, fun h => q_ne (by rcases h with h | h <;> rw [h] <;> norm_num)⟩
  · rw [Finset.disjoint_left]; intro a h1 h2
    rw [mem_cls] at h1 h2; omega

noncomputable def al (p : ℕ) [Fact p.Prime] (e : ℤ) : ℂ := ∏ a ∈ cls p e, (1 - E a)

def al_ne {e : ℤ} (he : e ≠ 0) : al p e ≠ 0 := by
  rw [al, Finset.prod_ne_zero_iff]
  intro a ha h
  rw [mem_cls] at ha
  have : E a = 1 := by linear_combination -h
  rw [E_one_iff] at this
  subst this; simp [q] at ha; exact he ha.symm

def al_mul : al p 1 * al p (-1) = p := by
  unfold al
  rw [← prod_ne_zero_split]
  have hp := (Fact.out : p.Prime)
  have hpr : IsPrimitiveRoot (E (1 : ZMod p)) p := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · rw [E_pow]; simp [E_zero]
    · intro l hl
      rw [E_pow, E_one_iff] at hl
      simpa [ZMod.natCast_eq_zero_iff] using hl
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := m) (by rw [← hm]; exact hpr)
  have h' : (p : ℂ) = (m : ℂ) + 1 := by rw [hm]; push_cast; rfl
  rw [h', ← h]
  symm
  refine Finset.prod_bij (fun k _ => ((k + 1 : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_univ, true_and, ne_eq, mem_range] at *
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd; omega
  · intro a ha b hb hab
    simp only [mem_range] at ha hb
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
    omega
  · intro b hb
    simp only [mem_filter, mem_univ, true_and, ne_eq] at hb
    have hv : b.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hb
    have hl := ZMod.val_lt b
    refine ⟨b.val - 1, by simp only [mem_range]; omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_zmod_val b
  · intro k hk
    rw [E_pow]; simp

def al_mul' {e : ℤ} (he : e = 1 ∨ e = -1) : al p e * al p (-e) = p := by
  rcases he with rfl | rfl
  · exact al_mul
  · rw [neg_neg, mul_comm]; exact al_mul

def card_cls (hp : 3 < p) {e : ℤ} (he : e = 1 ∨ e = -1) : (cls p e).card * 2 + 1 = p := by
  have h0 : (cls p 1).card + (cls p (-1)).card + 1 = p := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p))) (fun a => a ≠ 0)
    rw [Finset.card_univ, ZMod.card] at h
    have h2 : (univ.filter (fun a : ZMod p => ¬ a ≠ 0)) = {0} := by ext; simp
    rw [h2, card_singleton] at h
    refine Eq.trans ?_ h; congr 1
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_cls]
      exact ⟨fun h => q_ne (by rcases h with h | h <;> rw [h] <;> norm_num), q_cases⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      rw [mem_cls] at h1 h2; omega
  have h1 : ((cls p 1).card : ℤ) - (cls p (-1)).card = 0 := by
    rw [← sum_q hp]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (ZMod p))) (fun a => q a = 1)]
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ.filter (fun a : ZMod p => ¬ q a = 1))
      (fun a => q a = -1)]
    have e1 : ∑ a ∈ univ.filter (fun a : ZMod p => q a = 1), q a = (cls p 1).card := by
      rw [Finset.sum_congr rfl (g := fun _ => 1) (by intro a ha; simpa using ha)]
      simp [cls]
    have e2 : ∑ a ∈ (univ.filter (fun a : ZMod p => ¬ q a = 1)).filter (fun a => q a = -1), q a
        = -(cls p (-1)).card := by
      rw [Finset.sum_congr rfl (g := fun _ => -1)
        (by intro a ha; simp only [mem_filter] at ha; exact ha.2)]
      have : (univ.filter (fun a : ZMod p => ¬ q a = 1)).filter (fun a => q a = -1) = cls p (-1) := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_cls]; omega
      rw [this]; simp
    have e3 : ∑ a ∈ (univ.filter (fun a : ZMod p => ¬ q a = 1)).filter (fun a => ¬ q a = -1), q a
        = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      by_contra h
      rcases q_cases (q_ne h) with h | h <;> tauto
    rw [e1, e2, e3]; ring
  rcases he with rfl | rfl <;> omega

end base
end OMA.A372409

namespace OMA.A372409
open Finset

section la

def det_two_rows {k : ℕ} (u v : Fin (k+2) → ℂ) :
    ((Matrix.updateRow (Matrix.updateRow (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) 0 u)
      (Fin.last (k+1)) v)).det = u 0 * v (Fin.last _) - u (Fin.last _) * v 0 := by
  have h0l : (0 : Fin (k+2)) ≠ Fin.last (k+1) := (Fin.last_pos).ne
  set U : Matrix (Fin (k+2)) (Fin 2) ℂ := Matrix.of fun i j =>
    if j = 0 then (if i = 0 then 1 else 0) else (if i = Fin.last (k+1) then 1 else 0) with hU
  set V : Matrix (Fin 2) (Fin (k+2)) ℂ := Matrix.of fun j i =>
    if j = 0 then u i - (if i = 0 then 1 else 0) else v i - (if i = Fin.last (k+1) then 1 else 0)
    with hV
  have h : Matrix.updateRow (Matrix.updateRow (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) 0 u)
      (Fin.last (k+1)) v = 1 + U * V := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hl : i = Fin.last (k+1)
    · subst hl
      simp [hU, hV, h0l.symm, Matrix.one_apply, eq_comm]
    · by_cases h0 : i = 0
      · subst h0
        rw [Matrix.updateRow_ne hl, Matrix.updateRow_self]
        simp [hU, hV, h0l, Matrix.one_apply, eq_comm]
      · rw [Matrix.updateRow_ne hl, Matrix.updateRow_ne h0]
        simp [hU, hV, h0, hl]
  rw [h, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, hU, hV, Matrix.of_apply]
  simp [h0l, h0l.symm]

def border {k : ℕ} (T : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) (u v : Fin (k+2) → ℂ) (C C' κ : ℂ)
    (hu : ∀ j, ∑ i, u i * T i j = C)
    (hv : ∀ j, ∑ i, v i * T i j = (if j = Fin.last (k+1) then κ else 0) + C') :
    T.det * (u 0 * v (Fin.last _) - u (Fin.last _) * v 0) = C * κ *
      (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else T i.castSucc j.castSucc).det := by
  have h0l : (0 : Fin (k+2)) ≠ Fin.last (k+1) := (Fin.last_pos).ne
  rw [← det_two_rows u v, mul_comm, ← Matrix.det_mul]
  set one : Fin (k+2) → ℂ := fun _ => 1 with hone
  set e : Fin (k+2) → ℂ := fun j => if j = Fin.last (k+1) then 1 else 0 with he
  have h1 : Matrix.updateRow (Matrix.updateRow (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) 0 u)
      (Fin.last (k+1)) v * T = Matrix.updateRow (Matrix.updateRow T 0 (C • one))
      (Fin.last (k+1)) (κ • e + C' • one) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hl : i = Fin.last (k+1)
    · subst hl
      simp only [Matrix.updateRow_self]
      rw [hv]; simp [he, hone]
    · by_cases h0 : i = 0
      · subst h0
        simp only [Matrix.updateRow_ne hl, Matrix.updateRow_self]
        rw [hu]; simp [hone]
      · simp only [Matrix.updateRow_ne hl, Matrix.updateRow_ne h0]
        simp [Matrix.one_apply]
  rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have h2 : (Matrix.updateRow (Matrix.updateRow T 0 (C • one)) (Fin.last (k+1)) one).det = 0 := by
    rw [Matrix.updateRow_comm _ h0l, Matrix.det_updateRow_smul]
    rw [Matrix.det_zero_of_row_eq h0l, mul_zero]
    rw [Matrix.updateRow_self, Matrix.updateRow_ne h0l.symm, Matrix.updateRow_self]
  rw [h2, Matrix.updateRow_comm _ h0l, Matrix.det_updateRow_smul, Matrix.det_succ_row _ (Fin.last _)]
  rw [Finset.sum_eq_single (Fin.last (k+1))]
  · rw [Matrix.updateRow_ne h0l.symm, Matrix.updateRow_self]
    have h3 : (Matrix.submatrix (Matrix.updateRow (Matrix.updateRow T (Fin.last (k+1)) e) 0 one)
      (Fin.last (k+1)).succAbove (Fin.last (k+1)).succAbove) = (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else T i.castSucc j.castSucc) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
      by_cases h0 : i = 0
      · subst h0
        simp [hone]
      · rw [if_neg h0, Matrix.updateRow_ne (by simpa using h0), Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
    rw [h3]
    have : ((-1 : ℂ)) ^ (((Fin.last (k+1) : Fin (k+2)) : ℕ) + ((Fin.last (k+1) : Fin (k+2)) : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [this]; simp only [he, if_true]; ring
  · intro b _ hb
    rw [Matrix.updateRow_ne h0l.symm, Matrix.updateRow_self]
    simp [he, hb]
  · simp

def det_shift {k : ℕ} (g : ℂ) (M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else g * M i j - 1).det
      = g ^ k * (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else M i j).det := by
  rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else g * M i j - 1)
    (B := Matrix.of fun i j : Fin (k+1) => (if i = 0 then (1:ℂ) else g) * (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else M i j) i j)
    (fun i => if i = 0 then 0 else -1) 0 (by simp)]
  · rw [Matrix.det_mul_column, Fin.prod_univ_succ]
    simp
  · intro i j
    by_cases h : i = 0 <;> simp [h]; ring

/-- the sign of reversing -/
noncomputable def sg (n : ℕ) : ℂ := (-1) ^ (n * (n - 1) / 2)

def prod_sg (n : ℕ) : ∏ j : Fin n, (-1 : ℂ) ^ (j : ℕ) = sg n := by
  rw [Finset.prod_pow_eq_pow_sum, sg, ← Finset.sum_range_id, Finset.sum_range]

def prod_sg' (n : ℕ) : ∏ j : Fin n, (-1 : ℂ) ^ (n - 1 - j : ℕ) = sg n := by
  rw [Finset.prod_pow_eq_pow_sum, sg, ← Finset.sum_range_id, ← Finset.sum_range_reflect,
    Finset.sum_range]

noncomputable def D {n : ℕ} (y : Fin n → ℂ) : ℂ := ∏ s, ∏ c ∈ univ.erase s, (y c - y s)

def vand_sq {n : ℕ} (y : Fin n → ℂ) : D y = sg n * (Matrix.vandermonde y).det ^ 2 := by
  have h1 : ∀ s : Fin n, ∏ c ∈ univ.erase s, (y c - y s)
      = (∏ c ∈ Ioi s, (y c - y s)) * ∏ c ∈ Iio s, (y c - y s) := by
    intro s
    rw [← Finset.prod_union]
    · apply Finset.prod_congr _ (fun _ _ => rfl)
      ext a; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
      constructor
      · intro h; exact (lt_or_gt_of_ne h).symm
      · rintro (h | h); exacts [h.ne', h.ne]
    · rw [Finset.disjoint_left]; intro a ha hb
      simp only [mem_Ioi, mem_Iio] at ha hb; exact absurd ha (not_lt.2 hb.le)
  have h2 : ∏ s : Fin n, ∏ c ∈ Iio s, (y c - y s) = ∏ c : Fin n, ∏ s ∈ Ioi c, (y c - y s) := by
    apply Finset.prod_comm'
    intro a b; simp
  have h3 : ∀ c : Fin n, ∏ s ∈ Ioi c, (y c - y s) = (-1) ^ (n - 1 - c : ℕ) * ∏ s ∈ Ioi c, (y s - y c) := by
    intro c
    rw [← Fin.card_Ioi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intros; ring
  unfold D
  rw [Finset.prod_congr rfl (fun s _ => h1 s), Finset.prod_mul_distrib, h2,
    Finset.prod_congr rfl (fun s _ => h3 s), Finset.prod_mul_distrib, prod_sg',
    Matrix.det_vandermonde]
  ring

open Polynomial in
def cauchy_aux {n : ℕ} (y : Fin n → ℂ) (hy : Function.Injective y) :
    (Matrix.of fun r s => ∏ c ∈ univ.erase s, (y r + y c)).det = sg n * D y := by
  set f : Fin n → ℂ[X] := fun s => ∏ c ∈ univ.erase s, (X + C (y c)) with hf
  set W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j s => (f s).coeff j with hW
  have hdeg : ∀ s, (f s).natDegree < n := by
    intro s
    have h1 : (f s).natDegree = n - 1 := by
      rw [hf]; simp only
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => monic_X_add_C _)]
      simp [Finset.card_erase_of_mem]
    have := s.pos
    omega
  have hev : ∀ z : Fin n → ℂ, Matrix.vandermonde z * W = Matrix.of fun r s => (f s).eval (z r) := by
    intro z; ext r s
    rw [Matrix.mul_apply, Matrix.of_apply, Polynomial.eval_eq_sum_range' (hdeg s), Finset.sum_range]
    simp only [Matrix.vandermonde_apply, hW, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e1 : (Matrix.of fun r s => ∏ c ∈ univ.erase s, (y r + y c)) = Matrix.vandermonde y * W := by
    rw [hev]; ext r s; simp [hf, Polynomial.eval_prod]
  have e2 : Matrix.vandermonde (fun i => - y i) * W
      = Matrix.diagonal fun s => ∏ c ∈ univ.erase s, (y c - y s) := by
    rw [hev]; ext r s
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    simp only [hf, Polynomial.eval_prod, eval_add, eval_X, eval_C]
    split_ifs with h
    · subst h; exact Finset.prod_congr rfl fun _ _ => by ring
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, mem_univ r⟩) (by ring)
  have e3 : Matrix.vandermonde (fun i => - y i)
      = Matrix.vandermonde y * Matrix.diagonal (fun j : Fin n => (-1 : ℂ) ^ (j : ℕ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.vandermonde_apply, Matrix.vandermonde_apply, neg_pow]; ring
  have e4 := congrArg Matrix.det e2
  rw [e3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, prod_sg] at e4
  rw [e1, Matrix.det_mul, D, ← e4]
  have : sg n * sg n = 1 := by
    rw [sg, ← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(Matrix.vandermonde y).det * W.det) * this

def sg_sq (n : ℕ) : sg n * sg n = 1 := by
  rw [sg, ← pow_add, ← two_mul, pow_mul]; simp

def cauchy_det {n : ℕ} (y : Fin n → ℂ) (hy : Function.Injective y)
    (h0 : ∀ r s, y r + y s ≠ 0) :
    (Matrix.of fun r s => (y r + y s)⁻¹).det * (∏ r, ∏ s, (y r + y s)) = sg n * D y := by
  rw [← cauchy_aux y hy, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext r s
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase univ _ (mem_univ s)]
  have := h0 r s
  field_simp

end la
end OMA.A372409

namespace OMA.A372409
open Finset

section prods
variable {p : ℕ} [Fact p.Prime]

def sum_split (f : ZMod p → ℂ) :
    ∑ a, f a = f 0 + ((∑ a ∈ cls p 1, f a) + ∑ a ∈ cls p (-1), f a) := by
  rw [← Finset.add_sum_erase univ f (mem_univ 0)]
  congr 1
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_cls]
    exact ⟨q_cases, fun h => q_ne (by rcases h with h | h <;> rw [h] <;> norm_num)⟩
  · rw [Finset.disjoint_left]; intro a h1 h2
    rw [mem_cls] at h1 h2; omega

def c_cls {a : ZMod p} {e : ℤ} (h : a ∈ cls p e) : c a = e := by
  rw [mem_cls] at h; simp [c, h]

def sum_c_split (f : ZMod p → ℂ) :
    ∑ a, c a * f a = (∑ a ∈ cls p 1, f a) - ∑ a ∈ cls p (-1), f a := by
  rw [sum_split, c_zero, zero_mul, zero_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a ha <;> rw [c_cls ha] <;> simp

def pow_sum (hp : 3 < p) (k : ZMod p) :
    2 * ∑ a ∈ cls p 1, E (a * k) = c k * G p + (if k = 0 then (p : ℂ) else 0) - 1 := by
  have h1 := sum_c_split (fun a : ZMod p => E (a * k))
  have h2 := sum_split (fun a : ZMod p => E (a * k))
  rw [gauss hp] at h1
  rw [sum_E] at h2
  simp only [zero_mul, E_zero] at h2
  linear_combination -h1 - h2

def q_four (hp : 3 < p) : q (4 : ZMod p) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this; omega
  rw [show (4 : ZMod p) = 2 * 2 by norm_num, q_mul, q_sq h2]

def nat_ne (k : ℕ) (h0 : 0 < k) (h : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd h0 hd; omega

def two_ne (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  have := nat_ne (p := p) 2 (by omega) (by omega); exact_mod_cast this
def three_ne (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  have := nat_ne (p := p) 3 (by omega) (by omega); exact_mod_cast this
def four_ne (hp : 3 < p) : (4 : ZMod p) ≠ 0 := by
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero (two_ne hp) (two_ne hp)

def E_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) : ∏ i ∈ s, E (f i) = E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, E_add, ih]

def prod_E (hp : 3 < p) (e : ℤ) : ∏ a ∈ cls p e, E a = 1 := by
  rw [E_sum, E_one_iff]
  have h : ∏ a ∈ cls p e, Multiplicative.ofAdd (4 * a) = ∏ a ∈ cls p e, Multiplicative.ofAdd a := by
    rw [prod_cls (four_ne hp) e (fun a => Multiplicative.ofAdd a), q_four hp, one_mul]
  rw [← ofAdd_sum, ← ofAdd_sum] at h
  have h := Multiplicative.ofAdd.injective h
  rw [← Finset.mul_sum] at h
  have : (3 : ZMod p) * ∑ a ∈ cls p e, a = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (three_ne hp)
  · exact h

noncomputable def be (p : ℕ) [Fact p.Prime] (e : ℤ) : ℂ := ∏ a ∈ cls p e, (1 + E a)

def be_al (hp : 3 < p) (e : ℤ) : be p e * al p e = al p (q (2 : ZMod p) * e) := by
  unfold be al
  rw [← prod_cls (two_ne hp) e (fun a => 1 - E a), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [two_mul, E_add]; ring

/-- product over the other residues -/
noncomputable def PP (p : ℕ) [Fact p.Prime] (e : ℤ) : ℂ :=
  ∏ t ∈ (cls p 1).erase 1, al p (q (t - 1) * e)

def one_mem : (1 : ZMod p) ∈ cls p 1 := by rw [mem_cls]; simp [q]

def prod_inner {M : Type*} [CommMonoid M] {e : ℤ} (he : e ≠ 0) {s : ZMod p} (hs : s ∈ cls p e)
    (hee : e * e = 1) (f : ZMod p → M) : ∏ b ∈ cls p e, f b = ∏ t ∈ cls p 1, f (s * t) := by
  rw [mem_cls] at hs
  have hs0 : s ≠ 0 := q_ne (by rw [hs]; exact he)
  rw [prod_cls hs0 1 f, hs, mul_one]

def prod_inner' {M : Type*} [CommMonoid M] {e : ℤ} (he : e ≠ 0) {s : ZMod p} (hs : s ∈ cls p e)
    (f : ZMod p → M) : ∏ b ∈ (cls p e).erase s, f b = ∏ t ∈ (cls p 1).erase 1, f (s * t) := by
  have hs' := hs
  rw [mem_cls] at hs'
  have hs0 : s ≠ 0 := q_ne (by rw [hs']; exact he)
  symm
  refine Finset.prod_nbij' (fun t => s * t) (fun b => s⁻¹ * b) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_erase, mem_cls] at *
    refine ⟨fun h => ht.1 ?_, by rw [q_mul, hs', ht.2, mul_one]⟩
    have : s * t = s * 1 := by rw [h, mul_one]
    exact mul_left_cancel₀ hs0 this
  · intro b hb
    rw [mem_erase, mem_cls] at *
    refine ⟨fun h => hb.1 ?_, ?_⟩
    · field_simp at h; exact h
    · have h1 : q (s * s⁻¹) = 1 := by rw [mul_inv_cancel₀ hs0]; simp [q]
      have h2 := q_sq hs0
      rw [q_mul] at h1
      have h3 : q s⁻¹ = q s := by linear_combination (q s) * h1 - (q s⁻¹) * h2
      rw [q_mul, hb.2, h3, ← hs', h2]
  · intro t _; field_simp
  · intro b _; field_simp
  · intro t _; rfl

def D_cls (hp : 3 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∏ s ∈ cls p e, ∏ b ∈ (cls p e).erase s, (E b - E s) = PP p e := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  rw [Finset.prod_congr rfl (fun s hs => prod_inner' he0 hs (fun b => E b - E s)), Finset.prod_comm]
  have h1 : ∀ t ∈ (cls p 1).erase (1 : ZMod p), ∏ s ∈ cls p e, (E (s * t) - E s)
      = (-1) ^ (cls p e).card * al p (q (t - 1) * e) := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase ht)
    have h3 : ∀ s : ZMod p, E (s * t) - E s = (-1) * (E s * (1 - E ((t - 1) * s))) := by
      intro s
      have : E (s * t) = E s * E ((t - 1) * s) := by rw [← E_add]; congr 1; ring
      rw [this]; ring
    rw [Finset.prod_congr rfl (fun s _ => h3 s), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_E hp, one_mul, Finset.prod_const, prod_cls ht1 e (fun a => 1 - E a)]
    rfl
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, PP,
    Finset.card_erase_of_mem one_mem, ← pow_mul]
  have c1 := card_cls hp he
  have c2 := card_cls hp (e := 1) (Or.inl rfl)
  have c3 : (cls p e).card = (cls p 1).card := by omega
  rw [c3, (Nat.even_mul_pred_self _).neg_one_pow, one_mul]

def S_cls (hp : 3 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∏ s ∈ cls p e, ∏ b ∈ cls p e, (E b + E s)
      = 2 ^ (cls p 1).card * ∏ t ∈ (cls p 1).erase 1, be p (q (t - 1) * e) := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have c1 := card_cls hp he
  have c2 := card_cls hp (e := 1) (Or.inl rfl)
  have c3 : (cls p e).card = (cls p 1).card := by omega
  rw [Finset.prod_congr rfl (fun s hs => prod_inner he0 hs hee (fun b => E b + E s)), Finset.prod_comm,
    ← Finset.mul_prod_erase _ _ one_mem]
  congr 1
  · rw [← c3]
    have : ∏ s ∈ cls p e, (E (s * 1) + E s) = ∏ s ∈ cls p e, (2 * E s) := by
      apply Finset.prod_congr rfl; intro s _; rw [mul_one]; ring
    rw [this, Finset.prod_mul_distrib, prod_E hp, Finset.prod_const, mul_one]
  · apply Finset.prod_congr rfl
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase ht)
    have h3 : ∀ s : ZMod p, E (s * t) + E s = E s * (1 + E ((t - 1) * s)) := by
      intro s
      have : E (s * t) = E s * E ((t - 1) * s) := by rw [← E_add]; congr 1; ring
      rw [this]; ring
    rw [Finset.prod_congr rfl (fun s _ => h3 s), Finset.prod_mul_distrib,
      prod_E hp, one_mul, prod_cls ht1 e (fun a => 1 + E a)]
    rfl

def PP_be (hp : 3 < p) (e : ℤ) :
    (∏ t ∈ (cls p 1).erase 1, be p (q (t - 1) * e)) * PP p e = PP p (q (2 : ZMod p) * e) := by
  unfold PP
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rw [be_al hp]; congr 1; ring

/-- number of pairs -/
def NN (p : ℕ) [Fact p.Prime] (e : ℤ) : ℕ := ((cls p 1).filter (fun t => q (t - 1) = e)).card

def PP_eq (e : ℤ) : PP p e = al p e ^ NN p 1 * al p (-e) ^ NN p (-1) := by
  unfold PP NN
  rw [← Finset.prod_filter_mul_prod_filter_not ((cls p 1).erase (1 : ZMod p)) (fun t => q (t-1) = 1)]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => al p e)
      (by intro t ht; rw [mem_filter] at ht; rw [ht.2, one_mul]), Finset.prod_const]
    congr 2
    ext t
    simp only [mem_filter, mem_erase, mem_cls]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; refine ⟨⟨?_, h⟩, h'⟩
      rintro rfl; simp [q] at h'
  · rw [Finset.prod_congr rfl (g := fun _ => al p (-e)), Finset.prod_const]
    · congr 2
      ext t
      simp only [mem_filter, mem_erase, mem_cls]
      constructor
      · rintro ⟨⟨h1, h⟩, h'⟩
        exact ⟨h, (q_cases (sub_ne_zero.2 h1)).resolve_left h'⟩
      · rintro ⟨h, h'⟩; refine ⟨⟨?_, h⟩, by rw [h']; norm_num⟩
        rintro rfl; simp [q] at h'
    · intro t ht
      simp only [mem_filter, mem_erase] at ht
      rw [(q_cases (sub_ne_zero.2 ht.1.1)).resolve_left ht.2, neg_one_mul]

def jac (hp : 3 < p) : ∑ t : ZMod p, q t * q (t - 1) = -1 := by
  have h := jacobiSum_nontrivial_inv (F := ZMod p) (R := ℤ) (quadraticChar_ne_one (ringChar_ne hp))
  rw [(quadraticChar_isQuadratic (ZMod p)).inv] at h
  unfold jacobiSum at h
  have h2 : ∀ t : ZMod p, q t * q (t - 1) = q (-1 : ZMod p) * (q t * q (1 - t)) := by
    intro t
    rw [show t - 1 = (-1) * (1 - t) by ring, q_mul]; ring
  rw [Finset.sum_congr rfl (fun t _ => h2 t), ← Finset.mul_sum]
  rw [show ∑ t : ZMod p, q t * q (1 - t) = -q (-1 : ZMod p) from h]
  have := q_sq (p := p) (a := -1) (by simp)
  linarith

def NN_count (hp : 3 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    4 * (NN p e : ℤ) = p - 3 - e * (1 + q (-1 : ZMod p)) := by
  have h1 : (4 * (NN p e : ℤ)) = ∑ t ∈ (univ.erase (0 : ZMod p)).erase 1, (1 + q t) * (1 + e * q (t - 1)) := by
    unfold NN
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (s₁ := (cls p 1).filter (fun t => q (t - 1) = e))]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [mem_filter, mem_cls] at ht
      rw [ht.1, ht.2]; rcases he with rfl | rfl <;> norm_num
    · intro t ht
      rw [mem_filter, mem_cls] at ht
      simp only [mem_erase, mem_univ, and_true]
      constructor
      · rintro rfl; have := ht.2; simp [q] at this; rcases he with rfl | rfl <;> simp at this
      · exact q_ne (by rw [ht.1]; norm_num)
    · intro t ht hn
      simp only [mem_erase, mem_univ, and_true] at ht
      rw [mem_filter, mem_cls] at hn
      rcases q_cases ht.2 with h | h
      · rcases q_cases (sub_ne_zero.2 ht.1) with h' | h'
        · rcases he with rfl | rfl
          · exact absurd ⟨h, h'⟩ hn
          · rw [h']; norm_num
        · rcases he with rfl | rfl
          · rw [h']; norm_num
          · exact absurd ⟨h, h'⟩ hn
      · rw [h]; norm_num
  have h2 : ∑ t : ZMod p, (1 + q t) * (1 + e * q (t - 1)) = p - e := by
    have : ∀ t : ZMod p, (1 + q t) * (1 + e * q (t - 1)) = 1 + q t + e * q (t - 1) + e * (q t * q (t - 1)) := by
      intro t; ring
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, jac hp, sum_q hp]
    have : ∑ t : ZMod p, q (t - 1) = ∑ t : ZMod p, q t :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)
    rw [this, sum_q hp]
    simp; ring
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase _ _ (show (1 : ZMod p) ∈ univ.erase 0 by simp)] at h2
  rw [h1]
  simp [q] at h2 ⊢
  linarith

end prods
end OMA.A372409

namespace OMA.A372409
open Finset

section part2
open Polynomial
variable {p : ℕ} [Fact p.Prime]

def enum {n : ℕ} (hp : 3 < p) (hn : p = 2 * n + 1) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ r : Fin n ↪ ZMod p, univ.map r = cls p e := by
  have hc : (cls p e).card = n := by have := card_cls hp he; omega
  refine ⟨((Finset.equivFinOfCardEq hc).symm.toEmbedding).trans ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩
  ext a
  simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩; exact ((Finset.equivFinOfCardEq hc).symm i).2
  · intro h; exact ⟨(Finset.equivFinOfCardEq hc) ⟨a, h⟩, by simp⟩

def D_enum {n : ℕ} (hp : 3 < p) {e : ℤ} (he : e = 1 ∨ e = -1) (r : Fin n ↪ ZMod p)
    (hr : univ.map r = cls p e) : D (fun i => E (r i)) = PP p e := by
  rw [← D_cls hp he, ← hr, Finset.prod_map]
  unfold D
  apply Finset.prod_congr rfl
  intro s _
  rw [← Finset.map_erase, Finset.prod_map]

def coef3 {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    (∏ i ∈ s, (1 - C (u i) * X) : ℂ[X]).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 - C (u i) * X) : ℂ[X]).coeff 1 = - ∑ i ∈ s, u i ∧
    2 * (∏ i ∈ s, (1 - C (u i) * X) : ℂ[X]).coeff 2 = (∑ i ∈ s, u i) ^ 2 - ∑ i ∈ s, u i ^ 2 ∧
    6 * (∏ i ∈ s, (1 - C (u i) * X) : ℂ[X]).coeff 3 = -(∑ i ∈ s, u i) ^ 3
      + 3 * (∑ i ∈ s, u i) * (∑ i ∈ s, u i ^ 2) - 2 * ∑ i ∈ s, u i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have key : ∀ P : ℂ[X], ((1 - C (u a) * X) * P).coeff 0 = P.coeff 0 ∧
      ∀ k, ((1 - C (u a) * X) * P).coeff (k+1) = P.coeff (k+1) - u a * P.coeff k := by
      intro P
      constructor
      · simp [sub_mul, mul_assoc]
      · intro k; rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]
    rw [prod_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    obtain ⟨k0, k1⟩ := key (∏ i ∈ s, (1 - C (u i) * X))
    refine ⟨by rw [k0, h0], ?_, ?_, ?_⟩
    · rw [k1 0, h1, h0]; ring
    · rw [k1 1, mul_sub, h2, h1]; ring
    · rw [k1 2]
      linear_combination h3 - 3 * u a * h2

noncomputable def A (p : ℕ) [Fact p.Prime] (e : ℤ) : ℂ[X] := ∏ a ∈ cls p e, (X - C (E a))

def A_natDegree (e : ℤ) : (A p e).natDegree = (cls p e).card := by
  unfold A; rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]; simp

def A_monic (e : ℤ) : (A p e).Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)

def A_eval_one (e : ℤ) : (A p e).eval 1 = al p e := by simp [A, al, eval_prod]

def A_eval {e : ℤ} {a : ZMod p} (ha : a ∈ cls p e) : (A p e).eval (E a) = 0 := by
  rw [A, eval_prod]; exact prod_eq_zero ha (by simp)

def A_eq (hp : 3 < p) (e : ℤ) :
    A p e = C ((-1) ^ (cls p e).card) * ∏ a ∈ cls p e, (1 - C (E (-a)) * X) := by
  have : ((-1 : ℂ)) ^ (cls p e).card = ∏ a ∈ cls p e, (- E a) := by
    rw [Finset.prod_neg, prod_E hp, mul_one]
  rw [this, map_prod, ← Finset.prod_mul_distrib, A]
  apply Finset.prod_congr rfl
  intro a _
  have h : C (E a) * C (E (-a)) = (1 : ℂ[X]) := by
    rw [← C_mul, E_neg, mul_inv_cancel₀ (E_ne a), C_1]
  rw [C_neg]; linear_combination (-X) * h

def A_coeff (hp : 3 < p) (e : ℤ) : (A p e).coeff 0 = (-1) ^ (cls p e).card ∧
    (A p e).coeff 1 = - (-1) ^ (cls p e).card * ∑ a ∈ cls p e, E (-a) := by
  obtain ⟨h0, h1, -, -⟩ := coef3 (cls p e) (fun a => E (-a))
  rw [A_eq hp, coeff_C_mul, coeff_C_mul, h0, h1]
  constructor <;> ring

def A_pred {e : ℤ} (h : 0 < (cls p e).card) :
    (A p e).coeff ((cls p e).card - 1) = - ∑ a ∈ cls p e, E a := by
  unfold A
  exact prod_X_sub_C_coeff_card_pred _ _ h

noncomputable def T2 (p n : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => G p * c ((i + j + 2 : ℕ) : ZMod p) - 1

def T2_det {n : ℕ} (hp : 3 < p) (hn : p = 2 * n + 1) :
    (T2 p n).det = 2 ^ n * sg n * PP p 1 := by
  obtain ⟨r, hr⟩ := enum hp hn (e := 1) (Or.inl rfl)
  have h1 : T2 p n = (Matrix.vandermonde (fun i => E (r i))).transpose *
      (Matrix.diagonal (fun i => 2 * E (r i) ^ 2) * Matrix.vandermonde (fun i => E (r i))) := by
    ext i j
    rw [Matrix.mul_apply, T2, Matrix.of_apply]
    have h2 := pow_sum hp ((i + j + 2 : ℕ) : ZMod p)
    rw [if_neg (nat_ne _ (by omega) (by omega))] at h2
    have h3 : ∑ a ∈ cls p 1, E (a * ((i + j + 2 : ℕ) : ZMod p))
        = ∑ x : Fin n, E (r x) ^ (i + j + 2 : ℕ) := by
      rw [← hr, Finset.sum_map]
      apply Finset.sum_congr rfl; intro x _
      rw [E_pow, mul_comm]
    rw [h3, Finset.mul_sum] at h2
    rw [mul_comm, show c ((i + j + 2 : ℕ) : ZMod p) * G p - 1
      = c ((i + j + 2 : ℕ) : ZMod p) * G p + 0 - 1 by ring, ← h2]
    apply Finset.sum_congr rfl; intro x _
    rw [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply,
      Matrix.vandermonde_apply, pow_add, pow_add]; ring
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Finset.prod_mul_distrib, ← D_enum hp (Or.inl rfl) r hr, vand_sq]
  have h4 : ∏ x : Fin n, E (r x) ^ 2 = 1 := by
    rw [Finset.prod_pow, ← prod_E hp 1, ← hr, Finset.prod_map]
    have := prod_E hp 1
    rw [← hr, Finset.prod_map] at this
    rw [this]; norm_num
  rw [h4]
  have := sg_sq n
  simp only [prod_const, card_univ, Fintype.card_fin]
  linear_combination (-(2 : ℂ) ^ n * (Matrix.vandermonde (fun i => E (r i))).det ^ 2) * this

/-- part two, before the sign analysis -/
def part2 {k : ℕ} (hn : p = 2 * (k + 2) + 1) :
    2 ^ k * sg (k + 2) * PP p 1 * (-1) ^ (k + 2) = - al p (-1) * G p ^ k *
      (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ)
        else c (((i : ℕ) + j + 2 : ℕ) : ZMod p)).det := by
  have hp : 3 < p := by omega
  have c1 : (cls p 1).card = k + 2 := by have := card_cls hp (e := 1) (Or.inl rfl); omega
  have c2 : (cls p (-1)).card = k + 2 := by have := card_cls hp (e := -1) (Or.inr rfl); omega
  set Z : ℂ[X] := A p (-1) - A p 1 with hZ
  set Y : ℂ[X] := A p (-1) + A p 1 with hY
  have hcZ : ∀ a : ZMod p, c a * Z.eval (E a) = if a = 0 then 0 else Y.eval (E a) := by
    intro a
    split_ifs with h
    · rw [h, c_zero, zero_mul]
    · rcases q_cases h with h' | h'
      · have := A_eval (mem_cls.2 h')
        rw [hZ, hY, eval_sub, eval_add, this, c_cls (mem_cls.2 h')]; simp
      · have := A_eval (mem_cls.2 h')
        rw [hZ, hY, eval_sub, eval_add, this, c_cls (mem_cls.2 h')]; simp
  have hYdeg : Y.natDegree < k + 3 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    rw [A_natDegree, A_natDegree, c1, c2]; simp
  have hYev : ∀ z, Y.eval z = ∑ i ∈ range (k+3), Y.coeff i * z ^ i := fun z =>
    eval_eq_sum_range' hYdeg z
  have hZn : Z.coeff (k+2) = 0 := by
    have h1 : (A p (-1)).coeff (k+2) = 1 := by
      have := (A_monic (p := p) (-1)).coeff_natDegree; rwa [A_natDegree, c2] at this
    have h2 : (A p 1).coeff (k+2) = 1 := by
      have := (A_monic (p := p) 1).coeff_natDegree; rwa [A_natDegree, c1] at this
    rw [hZ, coeff_sub, h1, h2, sub_self]
  have hYn : Y.coeff (k+2) = 2 := by
    have h1 : (A p (-1)).coeff (k+2) = 1 := by
      have := (A_monic (p := p) (-1)).coeff_natDegree; rwa [A_natDegree, c2] at this
    have h2 : (A p 1).coeff (k+2) = 1 := by
      have := (A_monic (p := p) 1).coeff_natDegree; rwa [A_natDegree, c1] at this
    rw [hY, coeff_add, h1, h2]; norm_num
  have hZdeg : Z.natDegree < k + 3 := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [A_natDegree, A_natDegree, c1, c2]; simp
  have hZ0 : Z.coeff 0 = 0 := by
    rw [hZ, coeff_sub, (A_coeff hp _).1, (A_coeff hp _).1, c1, c2, sub_self]
  have hsum := sum_c_split (fun a : ZMod p => E (a * (-1)))
  rw [gauss hp] at hsum
  simp only [mul_neg, mul_one] at hsum
  have hZ1 : Z.coeff 1 = (-1) ^ (k+2) * (c (-1 : ZMod p) * G p) := by
    rw [hZ, coeff_sub, (A_coeff hp _).2, (A_coeff hp _).2, c1, c2, hsum]; ring
  have hZl : Z.coeff (k+1) = G p := by
    have h1 := A_pred (p := p) (e := 1) (by omega)
    have h2 := A_pred (p := p) (e := -1) (by omega)
    rw [c1] at h1; rw [c2] at h2
    have h3 := sum_c_split (fun a : ZMod p => E a)
    rw [hZ, coeff_sub]
    simp only [show k + 2 - 1 = k + 1 by omega] at h1 h2
    rw [h1, h2, G, h3]; ring
  have hZev : ∀ z, Z.eval z = ∑ i : Fin (k+2), Z.coeff i * z ^ (i : ℕ) := by
    intro z
    rw [eval_eq_sum_range' hZdeg, Finset.sum_range_succ, hZn, zero_mul, add_zero, Finset.sum_range]
  have hZev' : ∀ z, Z.eval z = ∑ i : Fin (k+2), Z.coeff (i + 1) * z ^ (i + 1 : ℕ) := by
    intro z
    rw [eval_eq_sum_range' hZdeg, Finset.sum_range_succ', hZ0, zero_mul, add_zero, Finset.sum_range]
  have hB : Y.eval 1 + Z.eval 1 = 2 * al p (-1) := by
    rw [hY, hZ, eval_add, eval_sub, A_eval_one, A_eval_one]; ring
  -- the key evaluation
  have key : ∀ m : ℕ, ∑ a : ZMod p, c a * (E (a * (m : ZMod p)) * Z.eval (E a))
      = (∑ i ∈ range (k+3), Y.coeff i * (if ((m + i : ℕ) : ZMod p) = 0 then (p:ℂ) else 0)) - Y.eval 1 := by
    intro m
    have h1 : ∀ a : ZMod p, c a * (E (a * (m : ZMod p)) * Z.eval (E a))
        = E (a * (m : ZMod p)) * Y.eval (E a) - if a = 0 then Y.eval 1 else 0 := by
      intro a
      rw [mul_left_comm, hcZ]
      split_ifs with h
      · subst h; simp [E_zero]
      · ring
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_sub_distrib, Finset.sum_ite_eq' univ (0 : ZMod p)]
    simp only [mem_univ, if_true]
    congr 1
    simp_rw [hYev, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sum_E, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [E_pow, mul_left_comm, ← E_add]
    congr 2; push_cast; ring
  have expand : ∀ (w : Fin (k+2) → ℂ) (m : ℕ) (j : Fin (k+2)),
      ∑ i, w i * T2 p (k+2) i j = ∑ a : ZMod p, c a * (E (a * (((j : ℕ) + 2 : ℕ) : ZMod p)) * ∑ i, w i * E a ^ (i : ℕ)) - ∑ i, w i := by
    intro w m j
    simp only [T2, Matrix.of_apply, mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (G p), ← gauss hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have : E (a * (((i : ℕ) + j + 2 : ℕ) : ZMod p)) = E (a * (((j : ℕ) + 2 : ℕ) : ZMod p)) * E a ^ (i : ℕ) := by
      rw [E_pow, ← E_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hb := border (T2 p (k+2)) (fun i => Z.coeff (i + 1)) (fun i => Z.coeff i)
    (-2 * al p (-1)) (-2 * al p (-1)) (2 * p) (by
      intro j
      rw [expand _ 0]
      have h1 : ∀ a : ZMod p, E (a * (((j : ℕ) + 2 : ℕ) : ZMod p)) * ∑ i : Fin (k+2), Z.coeff (i + 1) * E a ^ (i : ℕ)
          = E (a * (((j : ℕ) + 1 : ℕ) : ZMod p)) * Z.eval (E a) := by
        intro a
        rw [hZev', Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [show (((j : ℕ) + 2 : ℕ) : ZMod p) = ((j : ℕ) + 1 : ℕ) + 1 by push_cast; ring, mul_add, E_add,
          mul_one, pow_succ]; ring
      simp_rw [h1]
      rw [key, Finset.sum_eq_zero]
      · have := hZev' 1
        simp only [one_pow, mul_one] at this
        rw [← this]; linear_combination -hB
      · intro i hi
        rw [mem_range] at hi
        rw [if_neg (nat_ne _ (by omega) (by have := j.2; omega)), mul_zero]) (by
      intro j
      rw [expand _ 0]
      simp_rw [← hZev]
      rw [key]
      have hz := hZev 1
      simp only [one_pow, mul_one] at hz
      rw [← hz]
      have : ∑ i ∈ range (k+3), Y.coeff i * (if ((((j : ℕ) + 2) + i : ℕ) : ZMod p) = 0 then (p:ℂ) else 0)
          = if j = Fin.last (k+1) then 2 * (p : ℂ) else 0 := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, hYn]
        · by_cases hj : j = Fin.last (k+1)
          · rw [if_pos hj, if_pos]
            rw [hj]; simp only [Fin.val_last]
            rw [show k + 1 + 2 + (k + 2) = p by omega]; simp
          · rw [if_neg hj, if_neg, mul_zero]
            apply nat_ne _ (by omega)
            have : (j : ℕ) < k + 1 := by
              have := j.2; have h3 : (j : ℕ) ≠ k + 1 := fun h => hj (Fin.ext (by simp [h]))
              omega
            omega
        · intro i hi
          rw [mem_range] at hi
          rw [if_neg (nat_ne _ (by omega) (by have := j.2; omega)), mul_zero]
      rw [this]; linear_combination -hB)
  simp only [Fin.val_zero, Fin.val_last, zero_add] at hb
  rw [hZ0, hZ1, hZl, T2_det hp hn] at hb
  have hd := det_shift (G p) (Matrix.of fun i j : Fin (k+1) => c (((i : ℕ) + j + 2 : ℕ) : ZMod p))
  simp only [Matrix.of_apply] at hd
  simp only [T2, Matrix.of_apply, Fin.val_castSucc] at hb
  rw [hd] at hb
  have hG := G_sq hp
  have hc := c_neg_one_sq p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have : (4 * (p : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  apply mul_left_cancel₀ this
  rw [pow_add 2 k 2] at hb
  linear_combination hb - (4 * 2^k * sg (k+2) * PP p 1 * (-1)^(k+2)) * (c (-1 : ZMod p) * hG + (p:ℂ) * hc)

end part2
end OMA.A372409

namespace OMA.A372409
open Finset

section part1
open Polynomial
variable {p : ℕ} [Fact p.Prime]

noncomputable def T1 (p n : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => G p * c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) - 1

def sum_cls {k : ZMod p} (hk : k ≠ 0) (e : ℤ) (f : ZMod p → ℂ) :
    ∑ a ∈ cls p e, f (k * a) = ∑ a ∈ cls p (q k * e), f a := by
  have h := prod_cls hk e (fun a => Multiplicative.ofAdd (f a))
  rw [← ofAdd_sum, ← ofAdd_sum] at h
  exact Multiplicative.ofAdd.injective h

def T1_det {n : ℕ} (hp : 3 < p) (hn : p = 2 * n + 1) :
    (T1 p n).det * PP p 1 = (-1) ^ n * sg n * PP p (q (2 : ZMod p)) ^ 2 := by
  have hq2 := q_cases (two_ne hp)
  have hq22 := q_sq (two_ne hp)
  obtain ⟨r, hr⟩ := enum hp hn hq2
  set y : Fin n → ℂ := fun i => E (r i) with hy
  have hyne : ∀ i, y i ≠ 0 := fun i => E_ne _
  have hyinj : Function.Injective y := fun a b h => r.injective (E_inj h)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcast : ∀ i j : Fin n, (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p) = 0) ↔ i = j := by
    intro i j
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    have := i.2; have := j.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  set V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i s => (y s ^ 2) ^ (i : ℕ) with hV
  set V' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s j => (-2 / p : ℂ) * ((y s ^ 2) ^ (j : ℕ))⁻¹ with hV'
  have h1 : T1 p n = (-p : ℂ) • (1 + V * V') := by
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, T1, Matrix.of_apply, Matrix.one_apply]
    have h2 := pow_sum hp (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p))
    have h3 : ∑ a ∈ cls p 1, E (a * (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))
        = ∑ s : Fin n, (y s ^ 2) ^ (i : ℕ) * ((y s ^ 2) ^ (j : ℕ))⁻¹ := by
      rw [← hq22, ← sum_cls (two_ne hp), ← hr, Finset.sum_map]
      apply Finset.sum_congr rfl; intro s _
      simp only [hy, E_pow, ← E_neg, ← E_add]
      congr 1; push_cast; ring
    rw [h3] at h2
    simp only [hV, hV', Matrix.of_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ (-2 / (p : ℂ)), ← Finset.mul_sum]
    simp only [hcast] at h2
    have h4 : (-2 / (p:ℂ)) * p = -2 := by field_simp
    split_ifs with hij
    · rw [if_pos hij] at h2
      linear_combination (-1 : ℂ) * h2 + (∑ s : Fin n, (y s ^ 2) ^ (i : ℕ) * ((y s ^ 2) ^ (j : ℕ))⁻¹) * h4
    · rw [if_neg hij] at h2
      linear_combination (-1 : ℂ) * h2 + (∑ s : Fin n, (y s ^ 2) ^ (i : ℕ) * ((y s ^ 2) ^ (j : ℕ))⁻¹) * h4
  have hsum0 : ∀ a b : Fin n, y a + y b ≠ 0 := by
    intro a b h
    have e1 : E (r a - r b) = -1 := by
      rw [sub_eq_add_neg, E_add, E_neg]
      have := hyne b
      simp only [hy] at h this
      field_simp
      linear_combination h
    have e2 : E (2 * (r a - r b)) = 1 := by rw [two_mul, E_add, e1]; norm_num
    rw [E_one_iff] at e2
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact two_ne hp h'
    · rw [h', E_zero] at e1; norm_num at e1
  have h5 : (-p : ℂ) • (1 + V' * V) = Matrix.of fun s t => (-2 * y s ^ 2) *
      (Matrix.of (fun s t : Fin n => (y t)⁻¹ * (Matrix.of (fun a b => (y a + y b)⁻¹)) s t)) s t := by
    ext s t
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [hV, hV', Matrix.of_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum]
    have hs : ∑ x : Fin n, ((y s ^ 2) ^ (x : ℕ))⁻¹ * (y t ^ 2) ^ (x : ℕ)
        = ∑ x ∈ range n, (y t ^ 2 / y s ^ 2) ^ x := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl; intro x _
      rw [div_pow, div_eq_mul_inv, mul_comm]
    rw [hs]
    have hys := hyne s; have hyt := hyne t; have hst := hsum0 s t
    have hnc : (p : ℂ) = 2 * n + 1 := by rw [hn]; push_cast; ring
    by_cases hst' : s = t
    · subst hst'
      rw [if_pos rfl, div_self (pow_ne_zero 2 hys)]
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      field_simp
      rw [hnc]; ring
    · rw [if_neg hst', zero_add]
      have hz1 : y t ^ 2 / y s ^ 2 ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq (pow_ne_zero 2 hys)] at h
        have : (y t - y s) * (y s + y t) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · exact hst' (hyinj (by linear_combination -h))
        · exact hst h
      have hg := geom_sum_mul (y t ^ 2 / y s ^ 2) n
      have hyp : ∀ i, y i ^ (2 * n) * y i = 1 := by
        intro i
        rw [← pow_succ, ← hn]; simp only [hy, E_pow]; simp [E_zero]
      have hpw : (y t ^ 2 / y s ^ 2) ^ n = y s / y t := by
        rw [div_pow, ← pow_mul, ← pow_mul, div_eq_div_iff (pow_ne_zero _ hys) hyt, hyp, mul_comm, hyp]
      rw [hpw] at hg
      have hd : y t ^ 2 / y s ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hz1
      have hts : y t - y s ≠ 0 := sub_ne_zero.2 fun h => hst' (hyinj h.symm)
      have hgs : ∑ x ∈ range n, (y t ^ 2 / y s ^ 2) ^ x = - (y s ^ 2 * ((y t)⁻¹ * (y s + y t)⁻¹)) := by
        apply mul_right_cancel₀ hd
        rw [hg]
        field_simp
        ring
      rw [hgs]; field_simp
  have hdet : (T1 p n).det = (-2) ^ n * (Matrix.of fun a b => (y a + y b)⁻¹).det := by
    rw [h1, Matrix.det_smul, Matrix.det_one_add_mul_comm, ← Matrix.det_smul, h5,
      Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pow]
    have h6 : ∏ i : Fin n, y i = 1 := by
      have := prod_E hp (q (2 : ZMod p))
      rw [← hr, Finset.prod_map] at this; exact this
    rw [h6]; simp
  have hS : ∏ a, ∏ b, (y a + y b) = 2 ^ n * ∏ t ∈ (cls p 1).erase 1, be p (q (t - 1) * q (2 : ZMod p)) := by
    have hc : (cls p 1).card = n := by have := card_cls hp (e := 1) (Or.inl rfl); omega
    rw [show (2 : ℂ) ^ n = 2 ^ (cls p 1).card by rw [hc], ← S_cls hp hq2, ← hr, Finset.prod_map]
    apply Finset.prod_congr rfl; intro a _
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl; intro b _
    simp only [hy]; ring
  have hC := cauchy_det y hyinj hsum0
  rw [D_enum hp hq2 r hr, hS] at hC
  have hb := PP_be hp (q (2 : ZMod p))
  rw [hq22] at hb
  rw [hdet, ← hb, show (-2 : ℂ) = (-1) * 2 by norm_num, mul_pow]
  linear_combination ((-1) ^ n * PP p (q (2 : ZMod p))) * hC

noncomputable def L (p : ℕ) [Fact p.Prime] : ℂ[X] :=
  ∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (1 - C (c a * E (-a)) * X)

def sum_ne (f : ZMod p → ℂ) (h : f 0 = 0) : ∑ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), f a = ∑ a, f a := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  simp only [mem_filter, mem_univ, true_and, not_not] at ha
  rw [ha, h]

def L_low (hp : 3 < p) : (L p).coeff 0 = 1 ∧ (L p).coeff 1 = - (c (-1 : ZMod p) * G p) ∧
    2 * (L p).coeff 2 = (c (-1 : ZMod p) * G p) ^ 2 + 1 ∧
    6 * (L p).coeff 3 = - (c (-1 : ZMod p) * G p) ^ 3 - 3 * (c (-1 : ZMod p) * G p)
      - 2 * (c (-3 : ZMod p) * G p) := by
  obtain ⟨h0, h1, h2, h3⟩ := coef3 (univ.filter (fun a : ZMod p => a ≠ 0)) (fun a => c a * E (-a))
  have s1 : ∑ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), c a * E (-a) = c (-1 : ZMod p) * G p := by
    rw [sum_ne _ (by simp [c_zero]), ← gauss hp]
    apply Finset.sum_congr rfl; intro a _; rw [mul_neg_one]
  have s2 : ∑ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (c a * E (-a)) ^ 2 = -1 := by
    have := sum_E (-2 : ZMod p)
    rw [if_neg (by simpa using two_ne hp), ← Finset.add_sum_erase univ _ (mem_univ (0 : ZMod p)),
      zero_mul, E_zero] at this
    rw [eq_neg_iff_add_eq_zero, add_comm, ← this]
    congr 1
    apply Finset.sum_congr (by ext; simp)
    intro a ha
    simp only [mem_erase, mem_univ, and_true] at ha
    rw [mul_pow, pow_two, c_sq ha, one_mul, E_pow]; congr 1; push_cast; ring
  have s3 : ∑ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (c a * E (-a)) ^ 3 = c (-3 : ZMod p) * G p := by
    rw [sum_ne _ (by simp [c_zero]), ← gauss hp]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a = 0
    · subst ha; simp [c_zero]
    · rw [mul_pow, pow_succ, pow_two, c_sq ha, one_mul, E_pow]; congr 2; push_cast; ring
  rw [s1] at h1 h2 h3
  rw [s2] at h2 h3
  rw [s3] at h3
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [L, h2]; ring
  · rw [L, h3]; ring

def card_ne {n : ℕ} (hn : p = 2 * n + 1) : (univ.filter (fun a : ZMod p => a ≠ 0)).card = 2 * n := by
  have : (univ.filter (fun a : ZMod p => a ≠ 0)) = univ.erase 0 := by ext; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega

def L_high {n : ℕ} (hp : 3 < p) (hn : p = 2 * n + 1) : (L p).natDegree < 2 * n + 1 ∧
    (L p).coeff (2 * n) = (-1) ^ n ∧ (L p).coeff (2 * n - 1) = -(-1) ^ n * G p := by
  have hcd := card_ne (p := p) hn
  have hcp : (cls p 1).card = n := by have := card_cls hp (e := 1) (Or.inl rfl); omega
  have hcn : (cls p (-1)).card = n := by have := card_cls hp (e := -1) (Or.inr rfl); omega
  have h1 : L p = C ((-1) ^ n) * ∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (X - C (c a * E a)) := by
    have h2 : ((-1 : ℂ)) ^ n = ∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (-(c a * E (-a))) := by
      rw [Finset.prod_neg, hcd, pow_mul, Finset.prod_mul_distrib]
      simp_rw [E_neg]
      rw [Finset.prod_inv_distrib, prod_ne_zero_split, prod_ne_zero_split, prod_E hp, prod_E hp,
        Finset.prod_congr rfl (fun a ha => c_cls ha), Finset.prod_congr rfl (fun a ha => c_cls (e := -1) ha)]
      simp [hcn]
    rw [h2, map_prod, ← Finset.prod_mul_distrib, L]
    apply Finset.prod_congr rfl
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have h : C (c a * E (-a)) * C (c a * E a) = (1 : ℂ[X]) := by
      rw [← C_mul, E_neg]
      have : c a * (E a)⁻¹ * (c a * E a) = 1 := by
        have h3 := c_sq ha
        have h4 := E_ne a
        field_simp
        linear_combination h3
      rw [this, C_1]
    rw [C_neg]; linear_combination (-1 : ℂ[X]) * h
  have hdeg : (∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (X - C (c a * E a))).natDegree = 2 * n := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _), Finset.sum_congr rfl (fun a _ => natDegree_X_sub_C _)]; simp [hcd]
  have hm : (∏ a ∈ univ.filter (fun a : ZMod p => a ≠ 0), (X - C (c a * E a))).Monic :=
    monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [hdeg]; omega)
  · rw [h1, coeff_C_mul]
    have := hm.coeff_natDegree
    rw [hdeg] at this
    rw [this, mul_one]
  · rw [h1, coeff_C_mul]
    have := prod_X_sub_C_coeff_card_pred (univ.filter (fun a : ZMod p => a ≠ 0)) (fun a => c a * E a)
      (by rw [hcd]; omega)
    rw [hcd, sum_ne _ (by simp [c_zero])] at this
    rw [this, G]; ring

def L_zero {a : ZMod p} (ha : a ≠ 0) : (L p).eval (c a * E a) = 0 := by
  rw [L, eval_prod]
  apply prod_eq_zero (i := a) (by simpa using ha)
  have h3 := c_sq ha
  have h4 := E_ne a
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, E_neg]
  field_simp
  linear_combination -h3

def L_eval {e : ℤ} (hp : 3 < p) (he : e = q (2 : ZMod p) * q (-1 : ZMod p)) :
    (L p).eval (- c (2 : ZMod p)) * al p e = al p (q (-1 : ZMod p)) * al p (-e) := by
  have h1 : (L p).eval (- c (2 : ZMod p)) = be p e * al p (-e) := by
    have h0 : (-1 : ZMod p) ≠ 0 := by simp
    rw [L, eval_prod, prod_ne_zero_split]
    have e1 : ∏ a ∈ cls p 1, eval (-c (2 : ZMod p)) (1 - C (c a * E (-a)) * X)
        = ∏ a ∈ cls p (q (-1 : ZMod p)), (1 + c (2 : ZMod p) * E a) := by
      rw [← mul_one (q (-1 : ZMod p)), ← prod_cls h0]
      apply Finset.prod_congr rfl; intro a ha
      rw [c_cls ha]; simp; ring
    have e2 : ∏ a ∈ cls p (-1), eval (-c (2 : ZMod p)) (1 - C (c a * E (-a)) * X)
        = ∏ a ∈ cls p (-q (-1 : ZMod p)), (1 - c (2 : ZMod p) * E a) := by
      rw [← mul_neg_one (q (-1 : ZMod p)), ← prod_cls h0]
      apply Finset.prod_congr rfl; intro a ha
      rw [c_cls ha]; simp; ring
    rw [e1, e2, he]
    unfold be al c
    rcases q_cases (two_ne hp) with h | h <;> rcases q_cases h0 with h' | h' <;> rw [h, h'] <;>
      simp <;> try simp only [sub_eq_add_neg, mul_comm]
  have hb := be_al hp e
  have : q (2 : ZMod p) * e = q (-1 : ZMod p) := by
    rw [he]; linear_combination q (-1 : ZMod p) * q_sq (two_ne hp)
  rw [this] at hb
  rw [h1]; linear_combination al p (-e) * hb

def sum_pairs (f : ℕ → ℂ) (N : ℕ) : ∑ m ∈ range (2 * N), f m
    = ∑ i ∈ range N, f (2 * i) + ∑ i ∈ range N, f (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]; ring

def hodd {p : ℕ} (x : ℤ) (hx : x % 2 = 1) (h1 : -p < x) (h2 : x < p) : (x : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)
  rw [this] at hx; norm_num at hx

def odd1 {p k i j : ℕ} (hn : p = 2 * (k + 2) + 1) (hj : j < k + 2) (hi : i < k + 3) :
    -2 * (j : ZMod p) - 1 + 2 * (i : ZMod p) ≠ 0 := by
  have := hodd (p := p) (-2 * (j : ℤ) - 1 + 2 * i) (by omega) (by omega) (by omega)
  push_cast at this; exact this

def odd3 {p k i j : ℕ} (hn : p = 2 * (k + 2) + 1) (hj : j < k + 2) (hi : i < k + 2) :
    -2 * (j : ZMod p) - 3 + 2 * ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
  have := hodd (p := p) (-2 * (j : ℤ) - 3 + 2 * (i + 1 : ℕ)) (by omega) (by omega) (by omega)
  push_cast at this ⊢; exact this

def odd0 {p k j : ℕ} (hn : p = 2 * (k + 2) + 1) (hj : j < k + 2) (hj' : j ≠ k + 1) :
    -2 * (j : ZMod p) - 3 ≠ 0 := by
  have := hodd (p := p) (-2 * (j : ℤ) - 3) (by omega) (by omega) (by omega)
  push_cast at this; exact this

/-- part one, before the sign analysis -/
def part1 {k : ℕ} (hn : p = 2 * (k + 2) + 1) :
    sg (k + 2) * PP p (q (2 : ZMod p)) ^ 2 * (c (-1 : ZMod p) * (3 + c (-3 : ZMod p) - p))
      = 3 * ((L p).eval (- c (2 : ZMod p)) * G p ^ k * PP p 1 *
      (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ)
        else c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p))).det) := by
  have hp : 3 < p := by omega
  obtain ⟨l0, l1, l2, l3⟩ := L_low (p := p) hp
  obtain ⟨hdeg, lt, lt'⟩ := L_high (p := p) hp hn
  have lz : (L p).coeff (2 * (k + 2) + 1) = 0 := coeff_eq_zero_of_natDegree_lt hdeg
  set F : ℂ → ℂ := fun z => ∑ i ∈ range (k + 3), (L p).coeff (2 * i) * z ^ i with hF
  set O : ℂ → ℂ := fun z => ∑ i ∈ range (k + 3), (L p).coeff (2 * i + 1) * z ^ i with hO
  have hev : ∀ z, (L p).eval z = F (z ^ 2) + z * O (z ^ 2) := by
    intro z
    rw [eval_eq_sum_range' (n := 2 * (k + 3)) (by omega), sum_pairs, hF, hO]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hE2 : ∀ a : ZMod p, E a ^ 2 = E (2 * a) := fun a => by rw [E_pow]; push_cast; rfl
  have rel : ∀ a : ZMod p, a ≠ 0 → F (E (2 * a)) + c a * E a * O (E (2 * a)) = 0 := by
    intro a ha
    have := L_zero ha
    rw [hev, mul_pow, pow_two (c a), c_sq ha, one_mul, hE2] at this
    exact this
  have c22 := c_sq (two_ne hp)
  have aux : ∀ (w : ℕ → ℂ) (N : ℕ) (m : ZMod p), ∑ a : ZMod p, E (a * m) * ∑ i ∈ range N, w i * E (2 * a) ^ i
      = ∑ i ∈ range N, w i * (if m + 2 * (i : ZMod p) = 0 then (p : ℂ) else 0) := by
    intro w N m
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← sum_E, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [E_pow, mul_left_comm, ← E_add]; congr 2; ring
  have expand : ∀ (w : ℕ → ℂ) (j : Fin (k+2)),
      ∑ i : Fin (k+2), w i * T1 p (k+2) i j
      = c (2 : ZMod p) * ∑ a : ZMod p, c a * (E (a * (-2 * ((j : ℕ) : ZMod p))) * ∑ i ∈ range (k+2), w i * E (2 * a) ^ i)
        - ∑ i ∈ range (k+2), w i := by
    intro w j
    rw [Finset.sum_range (fun i => w i)]
    simp only [T1, Matrix.of_apply, mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have h1 := gauss hp (2 * (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))
    rw [c_mul] at h1
    have h2 : G p * c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) = c (2 : ZMod p) *
        ∑ a : ZMod p, c a * E (a * (2 * (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))) := by
      rw [h1]; linear_combination (-(G p * c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))) * c22
    rw [h2, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have : E (a * (2 * (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))) = E (a * (-2 * ((j : ℕ) : ZMod p))) * E (2 * a) ^ (i : ℕ) := by
      rw [E_pow, ← E_add]; congr 1; ring
    rw [this]; ring
  have hb := border (T1 p (k+2)) (fun i => (L p).coeff (2 * i + 1))
    (fun i => (L p).coeff 1 * (L p).coeff (2 * (i + 1)) - (L p).coeff (2 * (i + 1) + 1))
    (c (2 : ZMod p) * F 1 - O 1)
    (c (2 : ZMod p) * ((L p).coeff 1 * O 1 - F 1) - ∑ i ∈ range (k+2), ((L p).coeff 1 * (L p).coeff (2 * (i + 1)) - (L p).coeff (2 * (i + 1) + 1)))
    (c (2 : ZMod p) * p) (by
      intro j
      rw [expand (fun i => (L p).coeff (2 * i + 1))]
      have hO' : ∀ z, ∑ i ∈ range (k+2), (L p).coeff (2 * i + 1) * z ^ i = O z := by
        intro z; rw [hO]; simp only; rw [sum_range_succ _ (k+2), lz]; simp
      simp_rw [hO']
      have h1 : ∀ a : ZMod p, c a * (E (a * (-2 * ((j : ℕ) : ZMod p))) * O (E (2 * a)))
          = (if a = 0 then F 1 else 0) - E (a * (-2 * ((j : ℕ) : ZMod p) - 1)) * F (E (2 * a)) := by
        intro a
        split_ifs with ha
        · subst ha; simp [c_zero, E_zero]
        · have e1 : E (a * (-2 * ((j : ℕ) : ZMod p))) = E (a * (-2 * ((j : ℕ) : ZMod p) - 1)) * E a := by
            rw [← E_add]; congr 1; ring
          rw [e1]; linear_combination (E (a * (-2 * ((j : ℕ) : ZMod p) - 1))) * rel a ha
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_sub_distrib, Finset.sum_ite_eq' univ (0 : ZMod p)]
      simp only [mem_univ, if_true]
      rw [hF]; simp only
      rw [aux, Finset.sum_eq_zero (s := range (k+3)) (f := fun i => (L p).coeff (2 * i) * (if (-2 * ((j : ℕ) : ZMod p) - 1) + 2 * (i : ZMod p) = 0 then (p : ℂ) else 0))]
      · have := hO' 1
        simp only [one_pow, mul_one] at this ⊢
        rw [this, sub_zero]
      · intro i hi
        rw [mem_range] at hi
        rw [if_neg, mul_zero]
        exact odd1 hn j.2 hi) (by
      intro j
      rw [expand (fun i => (L p).coeff 1 * (L p).coeff (2 * (i + 1)) - (L p).coeff (2 * (i + 1) + 1))]
      rw [← add_sub_assoc]
      congr 1
      have h2 : ∀ a : ZMod p, E (2 * a) * ∑ i ∈ range (k+2), ((L p).coeff 1 * (L p).coeff (2 * (i + 1)) - (L p).coeff (2 * (i + 1) + 1)) * E (2 * a) ^ i
          = (L p).coeff 1 * F (E (2 * a)) - O (E (2 * a)) := by
        intro a
        rw [hF, hO]; simp only
        rw [sum_range_succ' _ (k+2), sum_range_succ' _ (k+2)]
        simp only [mul_zero, zero_add, pow_zero, l0]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
        rw [mul_one, mul_one, sub_self, add_zero]
        apply Finset.sum_congr rfl; intro i _
        ring
      have h1 : ∀ a : ZMod p, c a * (E (a * (-2 * ((j : ℕ) : ZMod p))) * ∑ i ∈ range (k+2), ((L p).coeff 1 * (L p).coeff (2 * (i + 1)) - (L p).coeff (2 * (i + 1) + 1)) * E (2 * a) ^ i)
          = (if a = 0 then (L p).coeff 1 * O 1 - F 1 else 0) - (L p).coeff 1 * (E (a * (-2 * ((j : ℕ) : ZMod p) - 1)) * O (E (2 * a)))
            + E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * F (E (2 * a)) := by
        intro a
        have e0 : E (a * (-2 * ((j : ℕ) : ZMod p))) = E (a * (-2 * ((j : ℕ) : ZMod p) - 2)) * E (2 * a) := by
          rw [← E_add]; congr 1; ring
        rw [e0, mul_assoc (E _) (E _), h2]
        split_ifs with ha
        · subst ha; simp [c_zero, E_zero]
        · have e1 : E (a * (-2 * ((j : ℕ) : ZMod p) - 2)) = E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * E a := by
            rw [← E_add]; congr 1; ring
          have e2 : E (a * (-2 * ((j : ℕ) : ZMod p) - 1)) = E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * E a * E a := by
            rw [← E_add, ← E_add]; congr 1; ring
          rw [e1, e2]
          have r1 := rel a ha
          have r2 := c_sq ha
          linear_combination (E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * E a * c a * (L p).coeff 1 - E (a * (-2 * ((j : ℕ) : ZMod p) - 3))) * r1 - ((L p).coeff 1 * E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * E a * E a * O (E (2 * a))) * r2
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' univ (0 : ZMod p), ← Finset.mul_sum]
      simp only [mem_univ, if_true]
      have z1 : ∑ a : ZMod p, E (a * (-2 * ((j : ℕ) : ZMod p) - 1)) * O (E (2 * a)) = 0 := by
        rw [hO]; simp only
        rw [aux (fun i => (L p).coeff (2 * i + 1))]
        apply Finset.sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        rw [if_neg, mul_zero]
        exact odd1 hn j.2 hi
      have z2 : ∑ a : ZMod p, E (a * (-2 * ((j : ℕ) : ZMod p) - 3)) * F (E (2 * a)) = if j = Fin.last (k+1) then (p : ℂ) else 0 := by
        rw [hF]; simp only
        rw [aux (fun i => (L p).coeff (2 * i)), sum_range_succ', Finset.sum_eq_zero, zero_add]
        · simp only [mul_zero, l0, one_mul, Nat.cast_zero, add_zero]
          by_cases hj : j = Fin.last (k+1)
          · rw [if_pos hj, if_pos]
            rw [hj]; simp only [Fin.val_last]
            have : ((2 * (k + 2) + 1 : ℕ) : ZMod p) = 0 := by rw [← hn]; simp
            push_cast at this ⊢
            linear_combination -this
          · rw [if_neg hj, if_neg]
            have h3 : (j : ℕ) ≠ k + 1 := fun h => hj (Fin.ext (by simp [h]))
            exact odd0 hn j.2 h3
        · intro i hi
          rw [mem_range] at hi
          rw [if_neg, mul_zero]
          exact odd3 hn j.2 hi
      rw [z1, z2]
      split_ifs <;> ring)
  simp only [Fin.val_zero, Fin.val_last, mul_zero, zero_add, mul_one] at hb
  have hd := det_shift (G p) (Matrix.of fun i j : Fin (k+1) => c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)))
  simp only [Matrix.of_apply] at hd
  have hT := T1_det hp hn
  generalize (T1 p (k+2)).det = T at hb hT
  simp only [T1, Matrix.of_apply, Fin.val_castSucc] at hb
  rw [hd] at hb
  rw [show k + 1 + 1 = k + 2 by ring, lz, show 2 * (k + 1) + 1 = 2 * (k + 2) - 1 by omega, lt, lt', sub_zero,
    show 2 + 1 = 3 by norm_num] at hb
  have hG := G_sq hp
  have hc := c_neg_one_sq p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hLe : (L p).eval (- c (2 : ZMod p)) = F 1 - c (2 : ZMod p) * O 1 := by
    rw [hev, neg_sq, pow_two, c22]; ring
  have hsq : ((-1 : ℂ)) ^ (k+2) * (-1) ^ (k+2) = 1 := by rw [← mul_pow]; norm_num
  have hK : 3 * ((L p).coeff 1 ^ 2 + G p * ((L p).coeff 1 * (L p).coeff 2 - (L p).coeff 3))
      = p * (c (-1 : ZMod p) * (3 + c (-3 : ZMod p) - p)) := by
    have e1 : 6 * ((L p).coeff 1 ^ 2 + G p * ((L p).coeff 1 * (L p).coeff 2 - (L p).coeff 3))
        = 6 * (c (-1 : ZMod p) * c (-1 : ZMod p)) * G p ^ 2 - 2 * c (-1 : ZMod p) * (c (-1 : ZMod p) * c (-1 : ZMod p)) * G p ^ 2 * G p ^ 2
          + 2 * c (-3 : ZMod p) * G p ^ 2 := by
      rw [l1]; linear_combination (-3 * G p * (c (-1 : ZMod p) * G p)) * l2 - G p * l3
    rw [hc, hG] at e1
    have e2 : 6 * ((L p).coeff 1 ^ 2 + G p * ((L p).coeff 1 * (L p).coeff 2 - (L p).coeff 3))
      = 2 * (p * (c (-1 : ZMod p) * (3 + c (-3 : ZMod p) - p))) := by
      rw [e1]; linear_combination (-2 * c (-1 : ZMod p) * p ^ 2) * hc
    linear_combination e2 / 2
  apply mul_left_cancel₀ hp0
  rw [hLe]
  generalize (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ) else c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p))).det = M at *
  generalize ((-1 : ℂ)) ^ (k+2) = s at *
  linear_combination (3 * PP p 1) * hb - (3 * s * ((L p).coeff 1 ^ 2 + G p * ((L p).coeff 1 * (L p).coeff 2 - (L p).coeff 3))) * hT + (sg (k+2) * PP p (q (2 : ZMod p)) ^ 2) * (-hK) + (-3 * sg (k+2) * PP p (q (2 : ZMod p)) ^ 2 * ((L p).coeff 1 ^ 2 + G p * ((L p).coeff 1 * (L p).coeff 2 - (L p).coeff 3))) * hsq + (3 * F 1 * p * G p ^ k * PP p 1 * M) * c22

end part1
end OMA.A372409

namespace OMA.A372409
open Finset

section local_count

def rt (K n : ℕ) : Finset ℕ := (range n).filter (fun t => (n : ℤ) ∣ (t : ℤ) ^ 2 + t + K)

def f_congr {m : ℤ} {s t : ℤ} (K : ℤ) (h : m ∣ s - t) : m ∣ s ^ 2 + s + K ↔ m ∣ t ^ 2 + t + K := by
  have : s ^ 2 + s + K = (s - t) * (s + t + 1) + (t ^ 2 + t + K) := by ring
  rw [this, Int.dvd_add_right (h.mul_right _)]

def rt_mul (K : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) :
    (rt K (m * n)).card = (rt K m).card * (rt K n).card := by
  rw [← Finset.card_product]
  have hmod : ∀ a b : ℕ, (b : ℤ) ∣ ((a : ℕ) : ℤ) - ((a % b : ℕ) : ℤ) := by
    intro a b; push_cast; exact Int.dvd_self_sub_emod
  have key : ∀ t : ℕ, ((m * n : ℕ) : ℤ) ∣ (t : ℤ) ^ 2 + t + K ↔
      ((m : ℤ) ∣ ((t % m : ℕ) : ℤ) ^ 2 + (t % m : ℕ) + K ∧ (n : ℤ) ∣ ((t % n : ℕ) : ℤ) ^ 2 + (t % n : ℕ) + K) := by
    intro t
    rw [← f_congr (K : ℤ) (hmod t m), ← f_congr (K : ℤ) (hmod t n)]
    constructor
    · intro hd
      push_cast at hd
      exact ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩
    · rintro ⟨h1, h2⟩
      push_cast
      exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 h) h1 h2
  refine Finset.card_bij (fun t _ => (t % m, t % n)) ?_ ?_ ?_
  · intro t ht
    simp only [rt, mem_filter, mem_range, mem_product] at *
    have := (key t).1 ht.2
    exact ⟨⟨Nat.mod_lt _ hm, this.1⟩, ⟨Nat.mod_lt _ hn, this.2⟩⟩
  · intro a ha b hb hab
    simp only [rt, mem_filter, mem_range, Prod.mk.injEq] at *
    have h1 : a ≡ b [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨hab.1, hab.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt h1 ha.1 hb.1
  · rintro ⟨a, b⟩ hab
    simp only [rt, mem_filter, mem_range, mem_product] at hab
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder h a b
    have h1 : x % (m * n) % m = a := by
      rw [Nat.mod_mul_right_mod]; rw [hx1]; exact Nat.mod_eq_of_lt hab.1.1
    have h2 : x % (m * n) % n = b := by
      rw [Nat.mod_mul_left_mod]; rw [hx2]; exact Nat.mod_eq_of_lt hab.2.1
    refine ⟨x % (m * n), ?_, by rw [h1, h2]⟩
    simp only [rt, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hm hn), (key _).2 ?_⟩
    rw [h1, h2]; exact ⟨hab.1.2, hab.2.2⟩

variable {p : ℕ} [Fact p.Prime]

/-- solvability modulo a prime -/
def solv {K : ℕ} (hK : p + 1 = 4 * K) (hp : 3 < p) {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) :
    (∃ t : ℤ, (l : ℤ) ∣ t ^ 2 + t + K) ↔ q (l : ZMod p) = 1 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hlp ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hp0 : (p : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hlp ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 h)
  have hpm : p % 4 = 3 := by omega
  rw [show (q (l : ZMod p) = 1) ↔ IsSquare (l : ZMod p) from quadraticChar_one_iff_isSquare hl0]
  by_cases h2 : l = 2
  · subst h2
    rw [show ((2 : ℕ) : ZMod p) = 2 by norm_num, ZMod.exists_sq_eq_two_iff (by omega)]
    constructor
    · rintro ⟨t, ht⟩
      have h3 : (2 : ℤ) ∣ t ^ 2 + t := by
        rw [show t ^ 2 + t = t * (t + 1) by ring]; exact (Int.even_mul_succ_self t).two_dvd
      have h4 := (Int.dvd_add_right h3).1 (by exact_mod_cast ht)
      omega
    · intro h; refine ⟨0, ?_⟩; push_cast; omega
  · have hodd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left h2
    have hl2 : (2 : ZMod l) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      have := hl.two_le; omega
    have step1 : (∃ t : ℤ, (l : ℤ) ∣ t ^ 2 + t + K) ↔ IsSquare (-(p : ZMod l)) := by
      have hKl : ((p : ZMod l) + 1) = 4 * (K : ZMod l) := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod l) hK
      constructor
      · rintro ⟨t, ht⟩
        have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ht
        push_cast at h3
        exact ⟨2 * t + 1, by linear_combination (-4) * h3 - hKl⟩
      · rintro ⟨x, hx⟩
        refine ⟨(((x - 1) / 2 : ZMod l).val : ℤ), ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        field_simp
        linear_combination (-1) * hx - hKl
    rw [step1]
    have hql : ringChar (ZMod l) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
    rcases Nat.odd_mod_four_iff.1 hodd with h4 | h4
    · have hm1 : IsSquare (-1 : ZMod l) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := l) (q := p) h4 (by omega)]
      constructor
      · intro h; have := hm1.mul h; simpa using this
      · intro h; have := hm1.mul h; simpa using this
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hpm h4 (Ne.symm hlp)]
      have hm1 : quadraticChar (ZMod l) (-1) = -1 := by
        rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]; omega
      rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.2 hp0), ← quadraticChar_neg_one_iff_not_isSquare,
        neg_eq_neg_one_mul, map_mul, hm1]
      constructor <;> intro h <;> linarith

def two_t {K : ℕ} (hK : p + 1 = 4 * K) {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {t : ℤ}
    (ht : (l : ℤ) ∣ t ^ 2 + t + K) : ¬ (l : ℤ) ∣ 2 * t + 1 := by
  intro h
  have h1 : (l : ℤ) ∣ p := by
    have h2 : ((p : ℤ)) = 4 * (t ^ 2 + t + K) - (2 * t + 1) * (2 * t + 1) := by
      have : (p : ℤ) + 1 = 4 * K := by exact_mod_cast hK
      linear_combination this
    rw [h2]; exact dvd_sub (ht.mul_left _) (h.mul_left _)
  have h3 : l ∣ p := by exact_mod_cast h1
  exact hlp ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 h3)

def hensel {K : ℕ} (hK : p + 1 = 4 * K) {l : ℕ} (hl : l.Prime) (hlp : l ≠ p)
    (h : ∃ t : ℤ, (l : ℤ) ∣ t ^ 2 + t + K) (j : ℕ) : ∃ t : ℤ, ((l : ℤ) ^ (j + 1)) ∣ t ^ 2 + t + K := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨t, w, hw⟩ := ih
    have hd : (l : ℤ) ∣ t ^ 2 + t + K := ⟨(l : ℤ) ^ j * w, by rw [hw]; ring⟩
    have h2 := two_t hK hl hlp hd
    have hco : IsCoprime (l : ℤ) (2 * t + 1) :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hl)).2 h2
    obtain ⟨u, v, huv⟩ := hco
    refine ⟨t - (l : ℤ) ^ (j + 1) * (w * v), w * u + (l : ℤ) ^ j * (w * v) ^ 2, ?_⟩
    linear_combination hw - (l : ℤ) ^ (j+1) * w * huv

def rt_card {K : ℕ} (hK : p + 1 = 4 * K) (hp : 3 < p) {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) (j : ℕ) :
    ((rt K (l ^ (j + 1))).card : ℤ) = 1 + q (l : ZMod p) := by
  have hl0 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hlp ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hdl : (l : ℤ) ∣ (l : ℤ) ^ (j + 1) := dvd_pow_self _ (by omega)
  rcases q_cases hl0 with hq | hq
  · obtain ⟨t0, ht0⟩ := hensel hK hl hlp ((solv hK hp hl hlp).2 hq) j
    set N : ℕ := l ^ (j + 1) with hN
    have hNc : ((l : ℤ) ^ (j + 1)) = (N : ℤ) := by rw [hN]; push_cast; rfl
    rw [hNc] at ht0 hdl
    have hNpos : 0 < N := pow_pos hl.pos _
    set s : ℤ := t0 % N with hs
    have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
    have hs1 : s < N := Int.emod_lt_of_pos _ (by omega)
    have hsr : (N : ℤ) ∣ s ^ 2 + s + K := (f_congr (K : ℤ) Int.dvd_self_sub_emod).1 ht0
    have hset : rt K N = {s.toNat, (N - 1 - s).toNat} := by
      ext t
      simp only [rt, mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have hprod : (l : ℤ) ^ (j + 1) ∣ ((t : ℤ) - s) * (t + s + 1) := by
          rw [hNc]
          have h8 : ((t : ℤ) - s) * (t + s + 1) = ((t : ℤ) ^ 2 + t + K) - (s ^ 2 + s + K) := by ring
          rw [h8]; exact dvd_sub h2 hsr
        have hlsq := two_t hK hl hlp (hdl.trans hsr)
        have hpr := Nat.prime_iff_prime_int.1 hl
        by_cases hc : (l : ℤ) ∣ (t : ℤ) - s
        · have hc2 : ¬ (l : ℤ) ∣ t + s + 1 := by
            intro h; apply hlsq
            have h8 : 2 * s + 1 = ((t : ℤ) + s + 1) - (t - s) := by ring
            rw [h8]; exact dvd_sub h hc
          have hcop : IsCoprime ((l : ℤ) ^ (j + 1)) ((t : ℤ) + s + 1) :=
            IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpr).2 hc2)
          have hd := hcop.dvd_of_dvd_mul_right hprod
          rw [hNc] at hd
          have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
          left; omega
        · have hcop : IsCoprime ((l : ℤ) ^ (j + 1)) ((t : ℤ) - s) :=
            IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpr).2 hc)
          have hd := hcop.dvd_of_dvd_mul_left hprod
          rw [hNc] at hd
          obtain ⟨z, hz⟩ := hd
          have hz1 : z = 1 := by
            have h5 : 0 < z := by by_contra hh; nlinarith
            have h6 : z < 2 := by by_contra hh; nlinarith
            omega
          rw [hz1] at hz
          right; omega
      · rintro (rfl | rfl)
        · refine ⟨by omega, ?_⟩
          rw [Int.toNat_of_nonneg hs0]; exact hsr
        · refine ⟨by omega, ?_⟩
          rw [Int.toNat_of_nonneg (by omega)]
          have : ((N : ℤ) - 1 - s) ^ 2 + (N - 1 - s) + K = N * (N - 1 - 2 * s) + (s ^ 2 + s + K) := by ring
          rw [this]; exact dvd_add (dvd_mul_right _ _) hsr
    rw [hset, card_pair, hq]
    · norm_num
    · intro h
      have : s = N - 1 - s := by omega
      apply two_t hK hl hlp (hdl.trans hsr)
      rw [show 2 * s + 1 = N by linarith]; exact hdl
  · rw [hq]
    have : rt K (l ^ (j+1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [rt, mem_filter, mem_range] at ht
      have := (solv hK hp hl hlp).1 ⟨t, hdl.trans (by have := ht.2; push_cast at this; exact this)⟩
      rw [hq] at this; norm_num at this
    rw [this]; simp

def rt_p {K : ℕ} (hK : p + 1 = 4 * K) (hp : 3 < p) (j : ℕ) :
    (rt K (p ^ (j + 1))).card = if j = 0 then 1 else 0 := by
  have hpp : p.Prime := Fact.out
  have hpr := Nat.prime_iff_prime_int.1 hpp
  have hKz : (p : ℤ) + 1 = 4 * K := by exact_mod_cast hK
  have h2t : ∀ t : ℤ, (p : ℤ) ∣ t ^ 2 + t + K → (p : ℤ) ∣ 2 * t + 1 := by
    intro t ht
    apply hpr.dvd_of_dvd_pow (n := 2)
    have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t + K) - p := by linear_combination hKz
    rw [this]; exact dvd_sub (ht.mul_left _) dvd_rfl
  split_ifs with hj
  · subst hj
    rw [Finset.card_eq_one]
    refine ⟨(p - 1) / 2, ?_⟩
    ext t
    simp only [rt, mem_filter, mem_range, mem_singleton, zero_add, pow_one]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz⟩ := h2t _ h2
      have hz1 : z = 1 := by
        have h5 : 0 < z := by by_contra hh; nlinarith
        have h6 : z < 2 := by by_contra hh; nlinarith
        omega
      rw [hz1] at hz; omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      have h3 : (((p - 1) / 2 : ℕ) : ℤ) = 2 * K - 1 := by omega
      rw [h3]
      have : (2 * (K:ℤ) - 1) ^ 2 + (2 * K - 1) + K = K * p := by linear_combination (-(K : ℤ)) * hKz
      rw [this]; exact dvd_mul_left _ _
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [rt, mem_filter, mem_range] at ht
    have hd : (p : ℤ) ^ 2 ∣ (t : ℤ) ^ 2 + t + K := by
      refine (pow_dvd_pow (p : ℤ) (show 2 ≤ j + 1 by omega)).trans ?_
      have := ht.2; push_cast at this; exact this
    have hd1 : (p : ℤ) ∣ (t : ℤ) ^ 2 + t + K := (dvd_pow_self _ two_ne_zero).trans hd
    have h4 := pow_dvd_pow_of_dvd (h2t _ hd1) 2
    have : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 1 := by
      have h5 : (p : ℤ) ^ 1 = 4 * ((t : ℤ) ^ 2 + t + K) - (2 * t + 1) ^ 2 := by linear_combination hKz
      rw [h5]; exact dvd_sub (hd.mul_left _) h4
    have := (pow_dvd_pow_iff (hpr.ne_zero) hpr.not_unit).1 this
    omega

open ArithmeticFunction

def rhoA (K : ℕ) : ArithmeticFunction ℤ := ⟨fun n => (rt K n).card, by simp [rt]⟩
noncomputable def sqA : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩
noncomputable def chA (p : ℕ) [Fact p.Prime] : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else q (n : ZMod p), by simp⟩

def rhoA_mul (K : ℕ) : (rhoA K).IsMultiplicative := by
  refine ⟨by simp [rhoA, rt], ?_⟩
  intro m n h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [rhoA, ArithmeticFunction.coe_mk]
  rw [rt_mul K hm hn h]; push_cast; rfl

def sqA_mul : sqA.IsMultiplicative := by
  refine ⟨by simp [sqA], ?_⟩
  intro m n h
  simp only [sqA, ArithmeticFunction.coe_mk]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
    constructor
    · rintro ⟨r, hr⟩
      have h1 : m * n = r ^ 2 := by rw [hr]; ring
      obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) h1
      obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow (a := n) (b := m) (Nat.isUnit_iff.2 h.symm) (by rw [mul_comm]; exact h1)
      exact ⟨⟨d, by rw [hd]; ring⟩, ⟨e, by rw [he]; ring⟩⟩
    · rintro ⟨h1, h2⟩; exact h1.mul h2
  by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n <;> simp [this, hm, hn, h1, h2]

def chA_mul : (chA p).IsMultiplicative := by
  refine ⟨by simp [chA, q], ?_⟩
  intro m n _
  simp only [chA, ArithmeticFunction.coe_mk]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [hm, hn, mul_eq_zero, or_self, if_false]
  push_cast; exact q_mul _ _

def sq_pow {l : ℕ} (hl : l.Prime) (i : ℕ) : sqA (l ^ i) = if Even i then 1 else 0 := by
  simp only [sqA, ArithmeticFunction.coe_mk]
  have : IsSquare (l ^ i) ↔ Even i := by
    constructor
    · rintro ⟨r, hr⟩
      have h1 := congrArg (fun x => x.factorization l) hr
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hl.ne_zero hr.1
      simp only [hl.factorization_pow, Nat.factorization_mul hr0 hr0] at h1
      simp at h1; exact ⟨_, h1⟩
    · rintro ⟨r, rfl⟩; exact ⟨l ^ r, pow_add _ _ _⟩
  simp [this, hl.ne_zero]

/-- representation count identity -/
def conv_id {K : ℕ} (hK : p + 1 = 4 * K) (hp : 3 < p) :
    sqA * rhoA K = chA p * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (sqA_mul.mul (rhoA_mul K)) _
    (chA_mul.mul isMultiplicative_zeta.natCast)]
  intro l e hl
  rw [mul_apply, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => sqA a * rhoA K b),
    Nat.sum_divisorsAntidiagonal (fun a b => chA p a * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)]
  rw [Nat.sum_divisors_prime_pow hl, Nat.sum_divisors_prime_pow hl]
  have hdiv : ∀ i ∈ range (e + 1), l ^ e / l ^ i = l ^ (e - i) := by
    intro i hi; rw [mem_range] at hi; exact Nat.pow_div (by omega) hl.pos
  set u : ℤ := q (l : ZMod p) with hu
  have h1 : ∑ i ∈ range (e + 1), chA p (l ^ i) * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (l ^ e / l ^ i) = ∑ i ∈ range (e + 1), u ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    rw [hdiv i hi]
    simp only [chA, ArithmeticFunction.coe_mk, natCoe_apply, zeta_apply, pow_eq_zero_iff', hl.ne_zero, false_and, if_false]
    push_cast
    rw [hu]; simp only [q, map_pow]; norm_num
  have h2 : ∑ i ∈ range (e + 1), sqA (l ^ i) * rhoA K (l ^ e / l ^ i)
      = ∑ i ∈ range (e + 1), (if Even i then 1 else 0) * rhoA K (l ^ (e - i)) := by
    apply Finset.sum_congr rfl; intro i hi
    rw [hdiv i hi, sq_pow hl]
  rw [h1, h2]
  clear h1 h2 hdiv
  have r0 : rhoA K (l ^ 0) = 1 := by simp [rhoA, rt]
  have r1 : rhoA K (l ^ 1) = 1 + u := by
    by_cases hlp : l = p
    · subst hlp
      have := rt_p hK hp 0
      simp only [rhoA, ArithmeticFunction.coe_mk]
      rw [show (1 : ℕ) = 0 + 1 by rfl, this, hu]; simp [q]
    · simp only [rhoA, ArithmeticFunction.coe_mk]
      exact rt_card hK hp hl hlp 0
  have r2 : ∀ j, rhoA K (l ^ (j + 2)) = u ^ (j + 1) + u ^ (j + 2) := by
    intro j
    by_cases hlp : l = p
    · subst hlp
      have := rt_p hK hp (j + 1)
      simp only [rhoA, ArithmeticFunction.coe_mk]
      rw [show j + 2 = (j + 1) + 1 by rfl, this, hu]; simp [q]
    · simp only [rhoA, ArithmeticFunction.coe_mk]
      rw [rt_card hK hp hl hlp (j + 1), ← hu]
      have hl0 : (l : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h; exact hlp ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
      rcases q_cases hl0 with h | h <;> rw [hu, h]
      · simp
      · ring
  induction e using Nat.twoStepInduction with
  | zero => simpa using r0
  | one => simpa [Finset.sum_range_succ] using r1
  | more e ih _ =>
    rw [sum_range_succ', sum_range_succ', sum_range_succ _ (e+2), sum_range_succ _ (e+1), ← ih]
    simp only [show e + 2 - 0 = e + 2 by rfl, r2]
    have : ∑ k ∈ range (e + 1), (if Even (k + 1 + 1) then (1:ℤ) else 0) * rhoA K (l ^ (e + 2 - (k + 1 + 1)))
        = ∑ k ∈ range (e + 1), (if Even k then (1:ℤ) else 0) * rhoA K (l ^ (e - k)) := by
      apply Finset.sum_congr rfl; intro k _
      rw [show e + 2 - (k + 1 + 1) = e - k by omega]
      simp [Nat.even_add_one]
    rw [this]; simp; ring

end local_count
end OMA.A372409

namespace OMA.A372409
open Finset

section forms

def Qf (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2
def Bf (f : ℤ × ℤ × ℤ) (x y z w : ℤ) : ℤ := 2 * f.1 * x * z + f.2.1 * (x * w + y * z) + 2 * f.2.2 * y * w
def dsc (f : ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 4 * f.1 * f.2.2

def disc_act (f : ℤ × ℤ × ℤ) {x y z w : ℤ} (h : x * w - y * z = 1) :
    Bf f x y z w ^ 2 - 4 * Qf f x y * Qf f z w = dsc f := by
  have : Bf f x y z w ^ 2 - 4 * Qf f x y * Qf f z w = dsc f * (x * w - y * z) ^ 2 := by
    unfold Bf Qf dsc; ring
  rw [this, h]; ring

/-- strictly reduced forms -/
def Rd (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ dsc f = -p ∧ -f.1 < f.2.1 ∧ f.2.1 ≤ f.1 ∧ f.1 < f.2.2

noncomputable def Hs (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (1 : ℤ) p).filter
    (fun t : ℤ × ℤ × ℤ => t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1))

def ne_ac {p : ℕ} (hpp : p.Prime) (hp : 3 < p) {a b : ℤ} (ha : 0 < a) (h1 : b ^ 2 - 4 * a * a = -p)
    (h2 : |b| ≤ a) : False := by
  have hpr := Nat.prime_iff_prime_int.1 hpp
  have hb := abs_le.1 h2
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = |b| := ⟨_, rfl⟩
  have hu2 : u ^ 2 = b ^ 2 := by rw [hu, sq_abs]
  have hu0 : 0 ≤ u := by rw [hu]; exact abs_nonneg _
  rw [← hu] at h2
  have h3 : (2 * a - u) * (2 * a + u) = p := by linear_combination -hu2 - h1
  have h4 : (2 * a - u) ∣ (p : ℤ) := ⟨_, h3.symm⟩
  have h5 : ((2 * a - u).toNat : ℤ) = 2 * a - u := Int.toNat_of_nonneg (by omega)
  rw [← h5] at h4
  have h6 : (2 * a - u).toNat ∣ p := by exact_mod_cast h4
  rcases (Nat.dvd_prime hpp).1 h6 with h7 | h7
  · have h8 : 2 * a - u = 1 := by omega
    have : a = 1 := by omega
    subst this
    have : u = 1 := by omega
    subst this
    norm_num at h3; omega
  · have h8 : 2 * a - u = p := by omega
    rw [h8] at h3
    have h9 : 2 * a + u = 1 := by
      have : (p : ℤ) * (2 * a + u) = p * 1 := by linarith
      exact mul_left_cancel₀ hpr.ne_zero this
    omega

def mem_Hs {p : ℕ} (hpp : p.Prime) (hp : 3 < p) (f : ℤ × ℤ × ℤ) : f ∈ Hs p ↔ Rd p f := by
  obtain ⟨a, b, c⟩ := f
  simp only [Hs, mem_filter, mem_product, mem_Icc, Rd, dsc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, _⟩, h2, h3, h4, h5⟩
    have hb := abs_le.1 h3
    refine ⟨by omega, h2, ?_, hb.2, ?_⟩
    · rcases lt_or_eq_of_le hb.1 with h | h
      · exact h
      · exfalso
        have := h5 (Or.inl (by rw [← h, abs_neg, abs_of_pos (by omega)]))
        omega
    · rcases lt_or_eq_of_le h4 with h | h
      · exact h
      · subst h; exact absurd (ne_ac hpp hp (by omega) h2 h3) not_false
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hbb : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hac : a ^ 2 < a * c := by nlinarith
    have hcp : c ≤ p := by nlinarith
    have hb : |b| ≤ a := abs_le.2 ⟨by omega, h4⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, hcp⟩, h2, hb, by omega, ?_⟩
    rintro (h | h)
    · by_contra hn
      rw [abs_of_neg (by omega)] at h; omega
    · omega

def reduce_exists {p : ℕ} (hpp : p.Prime) (hp : 3 < p) (N : ℕ) : ∀ a b c : ℤ, 0 < a → a ≤ N →
    b ^ 2 - 4 * a * c = -p → ∃ f, Rd p f ∧ ∃ x y z w : ℤ, x * w - y * z = 1 ∧ Qf f x y = a ∧
      Bf f x y z w = b ∧ Qf f z w = c := by
  induction N with
  | zero => intro a b c h1 h2; push_cast at h2; omega
  | succ N ih =>
    intro a b c ha haN hd
    set r := (b + a - 1) % (2 * a) with hr
    set j := (b + a - 1) / (2 * a) with hj
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < 2 * a := Int.emod_lt_of_pos _ (by omega)
    have hrj : 2 * a * j + r = b + a - 1 := Int.mul_ediv_add_emod _ _
    set b' := r - a + 1 with hb'
    have hbj : b = b' + 2 * a * j := by rw [hb']; linarith
    set c' := c - b * j + a * j ^ 2 with hc'
    have hd' : b' ^ 2 - 4 * a * c' = -p := by rw [← hd, hc', hbj]; ring
    have hb1 : -a < b' := by omega
    have hb2 : b' ≤ a := by omega
    have hp0 : (0 : ℤ) < p := by omega
    have hc0 : 0 < c' := by
      by_contra h; nlinarith [sq_nonneg b']
    rcases lt_trichotomy a c' with h | h | h
    · refine ⟨(a, b', c'), ⟨ha, hd', hb1, hb2, h⟩, 1, 0, j, 1, by ring, ?_, ?_, ?_⟩
      · simp [Qf]
      · simp only [Bf]; rw [hbj]; ring
      · simp only [Qf]; rw [hc', hbj]; ring
    · rw [← h] at hd'
      exact absurd (ne_ac hpp hp ha hd' (abs_le.2 ⟨by omega, hb2⟩)) not_false
    · obtain ⟨f, hf, x, y, z, w, h1, h2, h3, h4⟩ := ih c' (-b') a hc0 (by push_cast at haN; omega) (by rw [← hd']; ring)
      refine ⟨f, hf, z, w, -x + j * z, -y + j * w, by linear_combination h1, h4, ?_, ?_⟩
      · have : Bf f z w (-x + j * z) (-y + j * w) = -Bf f x y z w + 2 * j * Qf f z w := by
          unfold Bf Qf; ring
        rw [this, h3, h4, hbj]; ring
      · have : Qf f (-x + j * z) (-y + j * w) = Qf f x y - j * Bf f x y z w + j ^ 2 * Qf f z w := by
          unfold Bf Qf; ring
        rw [this, h2, h3, h4, hc', hbj]; ring

def Rd_lt {p : ℕ} {f : ℤ × ℤ × ℤ} (hf : Rd p f) {x y : ℤ} (hy : y ≠ 0) : f.1 < Qf f x y := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  simp only [Qf] at *
  have hy2 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  have k1 : 0 ≤ x ^ 2 + x * y + y ^ 2 - 1 := by
    by_contra h
    have : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
    nlinarith [sq_nonneg (2 * x + y)]
  have k2 : 0 ≤ x ^ 2 - x * y + y ^ 2 - 1 := by
    have : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * x - y) ^ 2 + 3 * y ^ 2 := by ring
    by_contra h
    nlinarith [sq_nonneg (2 * x - y)]
  rcases le_total 0 (x * y) with hxy | hxy
  · have e : b * x * y = b * (x * y) := by ring
    rw [e]
    nlinarith [mul_nonneg hxy (by omega : 0 ≤ b + a), mul_nonneg h1.le k2, mul_pos (by omega : 0 < c - a) (by omega : 0 < y ^ 2)]
  · have e : b * x * y = b * (x * y) := by ring
    rw [e]
    nlinarith [mul_nonneg (neg_nonneg.2 hxy) (by omega : 0 ≤ a - b), mul_nonneg h1.le k1, mul_pos (by omega : 0 < c - a) (by omega : 0 < y ^ 2)]

def Rd_unique {p : ℕ} {f g : ℤ × ℤ × ℤ} (hf : Rd p f) (hg : Rd p g) {x y z w : ℤ}
    (h : x * w - y * z = 1) (h1 : Qf f x y = g.1) (h2 : Bf f x y z w = g.2.1) (h3 : Qf f z w = g.2.2) :
    f = g ∧ y = 0 ∧ z = 0 ∧ ((x = 1 ∧ w = 1) ∨ (x = -1 ∧ w = -1)) := by
  have hy : y = 0 := by
    by_contra hy
    have e1 := Rd_lt hf (x := x) hy
    have e2 := Rd_lt hg (x := w) (neg_ne_zero.2 hy)
    have e3 : Qf g w (-y) = f.1 := by
      have : Qf g w (-y) = f.1 * (x * w - y * z) ^ 2 := by
        unfold Qf; rw [← h1, ← h2, ← h3]; unfold Qf Bf; ring
      rw [this, h]; ring
    rw [h1] at e1; rw [e3] at e2; omega
  subst hy
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  obtain ⟨k1, k2, k3, k4, k5⟩ := hf
  obtain ⟨l1, l2, l3, l4, l5⟩ := hg
  simp only [Qf, Bf, dsc] at *
  have hxw : x * w = 1 := by linarith
  have hx := Int.eq_one_or_neg_one_of_mul_eq_one' hxw
  have hz : z = 0 ∧ a = a' ∧ b = b' ∧ c = c' := by
    have ha : a = a' := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    subst ha
    have hz : z = 0 := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : b' - b = 2 * a * z := by linarith
        have u1 : 2 * a * z < 2 * a := by linarith
        have u2 : -(2 * a) < 2 * a * z := by linarith
        have : z < 1 := by by_contra hh; nlinarith
        have : -1 < z := by by_contra hh; nlinarith
        omega
      · have : b - b' = 2 * a * z := by linarith
        have u1 : 2 * a * z < 2 * a := by linarith
        have u2 : -(2 * a) < 2 * a * z := by linarith
        have : z < 1 := by by_contra hh; nlinarith
        have : -1 < z := by by_contra hh; nlinarith
        omega
    subst hz
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
  exact ⟨by simp, by simp, by simp, hx⟩

def core_unique {p : ℕ} {f g : ℤ × ℤ × ℤ} (hf : Rd p f) (hg : Rd p g) {n x y z w x' y' z' w' : ℤ} (hn : 0 < n)
    (h : x * w - y * z = 1) (h' : x' * w' - y' * z' = 1) (h1 : Qf f x y = n) (h1' : Qf g x' y' = n)
    (h2 : 2 * n ∣ Bf f x y z w - Bf g x' y' z' w') :
    f = g ∧ ((x = x' ∧ y = y') ∨ (x = -x' ∧ y = -y')) := by
  obtain ⟨j, hj⟩ := h2
  -- replace (z, w)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = z - j * x := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w - j * y := ⟨_, rfl⟩
  have k : x * W - y * Z = 1 := by rw [hZ, hW]; linear_combination h
  have k2 : Bf f x y Z W = Bf g x' y' z' w' := by
    have : Bf f x y Z W = Bf f x y z w - 2 * j * Qf f x y := by rw [hZ, hW]; unfold Bf Qf; ring
    rw [this, h1]; linear_combination hj
  have k3 : Qf f Z W = Qf g z' w' := by
    have e1 := disc_act f k
    have e2 := disc_act g h'
    rw [hf.2.1, k2, h1] at e1
    rw [hg.2.1, h1'] at e2
    have : 4 * n * (Qf f Z W) = 4 * n * Qf g z' w' := by linarith
    exact mul_left_cancel₀ (by omega) this
  have k1 : Qf f x y = Qf g x' y' := by rw [h1, h1']
  have u := Rd_unique hf hg (x := x * w' - Z * y') (y := y * w' - W * y') (z := -x * z' + Z * x') (w := -y * z' + W * x')
    (by linear_combination k * (x' * w' - y' * z') + h') (by
      have : Qf f (x * w' - Z * y') (y * w' - W * y') = w' ^ 2 * Qf f x y - w' * y' * Bf f x y Z W + y' ^ 2 * Qf f Z W := by
        unfold Qf Bf; ring
      rw [this, k1, k2, k3]
      have : w' ^ 2 * Qf g x' y' - w' * y' * Bf g x' y' z' w' + y' ^ 2 * Qf g z' w' = g.1 * (x' * w' - y' * z') ^ 2 := by
        unfold Qf Bf; ring
      rw [this, h']; ring) (by
      have : Bf f (x * w' - Z * y') (y * w' - W * y') (-x * z' + Z * x') (-y * z' + W * x') = -2 * w' * z' * Qf f x y + (w' * x' + y' * z') * Bf f x y Z W - 2 * y' * x' * Qf f Z W := by
        unfold Qf Bf; ring
      rw [this, k1, k2, k3]
      have : -2 * w' * z' * Qf g x' y' + (w' * x' + y' * z') * Bf g x' y' z' w' - 2 * y' * x' * Qf g z' w' = g.2.1 * (x' * w' - y' * z') ^ 2 := by
        unfold Qf Bf; ring
      rw [this, h']; ring) (by
      have : Qf f (-x * z' + Z * x') (-y * z' + W * x') = z' ^ 2 * Qf f x y - z' * x' * Bf f x y Z W + x' ^ 2 * Qf f Z W := by
        unfold Qf Bf; ring
      rw [this, k1, k2, k3]
      have : z' ^ 2 * Qf g x' y' - z' * x' * Bf g x' y' z' w' + x' ^ 2 * Qf g z' w' = g.2.2 * (x' * w' - y' * z') ^ 2 := by
        unfold Qf Bf; ring
      rw [this, h']; ring)
  obtain ⟨u0, u1, u2, u3⟩ := u
  refine ⟨u0, ?_⟩
  have ex : x = (x * w' - Z * y') * x' + (-x * z' + Z * x') * y' := by linear_combination (-x) * h'
  have ey : y = (y * w' - W * y') * x' + (-y * z' + W * x') * y' := by linear_combination (-y) * h'
  rw [u2] at ex
  rw [u1] at ey
  rcases u3 with ⟨v1, v2⟩ | ⟨v1, v2⟩
  · left; rw [v1] at ex; rw [v2] at ey; constructor <;> linarith
  · right; rw [v1] at ex; rw [v2] at ey; constructor <;> linarith

def Rd_box {p : ℕ} (hp : 3 < p) {f : ℤ × ℤ × ℤ} (hf : Rd p f) {x y n : ℤ} (hn : 0 < n) (h : Qf f x y = n) :
    x ^ 2 ≤ 4 * n ∧ y ^ 2 ≤ 4 * n := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  simp only [Qf, dsc] at *
  have hbb : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hac : a ^ 2 < a * c := by nlinarith
  have hcp : c ≤ p := by nlinarith
  have hp0 : (0 : ℤ) < p := by omega
  constructor
  · have e : p * x ^ 2 ≤ 4 * c * n := by
      have : 4 * c * n = p * x ^ 2 + (b * x + 2 * c * y) ^ 2 := by rw [← h]; linear_combination (-x ^ 2) * h2
      rw [this]; nlinarith [sq_nonneg (b * x + 2 * c * y)]
    have : p * x ^ 2 ≤ p * (4 * n) := by nlinarith
    exact le_of_mul_le_mul_left this hp0
  · have e : p * y ^ 2 ≤ 4 * a * n := by
      have : 4 * a * n = p * y ^ 2 + (2 * a * x + b * y) ^ 2 := by rw [← h]; linear_combination (-y ^ 2) * h2
      rw [this]; nlinarith [sq_nonneg (2 * a * x + b * y)]
    have : p * y ^ 2 ≤ p * (4 * n) := by nlinarith
    exact le_of_mul_le_mul_left this hp0

/-- representations of n by reduced forms -/
noncomputable def Wn (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (Hs p ×ˢ (Icc (-(2 * n : ℤ)) (2 * n) ×ˢ Icc (-(2 * n : ℤ)) (2 * n))).filter (fun e => Qf e.1 e.2.1 e.2.2 = n)

def mem_Wn {p n : ℕ} (hpp : p.Prime) (hp : 3 < p) (hn : 0 < n) (e : (ℤ × ℤ × ℤ) × ℤ × ℤ) :
    e ∈ Wn p n ↔ Rd p e.1 ∧ Qf e.1 e.2.1 e.2.2 = n := by
  simp only [Wn, mem_filter, mem_product, mem_Icc, mem_Hs hpp hp]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b1, b2⟩ := Rd_box hp h1 (by omega) h2
    have hn1 : (1 : ℤ) ≤ n := by omega
    refine ⟨⟨h1, ⟨?_, ?_⟩, ?_, ?_⟩, h2⟩ <;> nlinarith

/-- the root attached to a primitive representation -/
noncomputable def tau (n : ℕ) (e : (ℤ × ℤ × ℤ) × ℤ × ℤ) : ℕ :=
  (((Bf e.1 e.2.1 e.2.2 (-Int.gcdB e.2.1 e.2.2) (Int.gcdA e.2.1 e.2.2) - 1) / 2) % n).toNat

def gcd_one {x y : ℤ} (h : Int.gcd x y = 1) : x * Int.gcdA x y - y * (-Int.gcdB x y) = 1 := by
  have := Int.gcd_eq_gcd_ab x y
  rw [h] at this; push_cast at this; linarith

def Bodd {p : ℕ} {K : ℕ} (hK : p + 1 = 4 * K) {B n C : ℤ} (h : B ^ 2 - 4 * n * C = -p) : B % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one B with h1 | h1
  · exfalso
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h1
    have : (p : ℤ) + 1 = 4 * K := by exact_mod_cast hK
    rw [hk] at h
    have h2 : 4 * (k ^ 2 - n * C + K) = 1 := by linear_combination h - this
    omega
  · exact h1

def tau_spec {p K n : ℕ} (hK : p + 1 = 4 * K) (hn : 0 < n) {f : ℤ × ℤ × ℤ} {x y : ℤ} (hf : Rd p f)
    (h : Qf f x y = n) (hg : Int.gcd x y = 1) : tau n (f, x, y) ∈ rt K n ∧
    ∃ z w, x * w - y * z = 1 ∧ 2 * (n : ℤ) ∣ Bf f x y z w - (2 * (tau n (f, x, y) : ℤ) + 1) := by
  have g1 := gcd_one hg
  have e1 := disc_act f g1
  rw [hf.2.1, h] at e1
  have o := Bodd hK e1
  set B := Bf f x y (-Int.gcdB x y) (Int.gcdA x y) with hB
  have hKz : (p : ℤ) + 1 = 4 * K := by exact_mod_cast hK
  obtain ⟨s, hs⟩ : ∃ s, s = (B - 1) / 2 := ⟨_, rfl⟩
  have hs2 : B = 2 * s + 1 := by omega
  have ht : ((tau n (f, x, y) : ℕ) : ℤ) = s % n := by
    unfold tau; simp only; rw [← hB, ← hs]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨?_, _, _, g1, ?_⟩
  · simp only [rt, mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · have := Int.emod_lt_of_pos s (b := n) (by omega)
      omega
    · rw [ht, ← f_congr (K : ℤ) Int.dvd_self_sub_emod]
      refine ⟨Qf f (-Int.gcdB x y) (Int.gcdA x y), ?_⟩
      rw [hs2] at e1
      linarith
  · rw [ht, ← hB, hs2]
    obtain ⟨z, hz⟩ : (n : ℤ) ∣ s - s % n := Int.dvd_self_sub_emod
    exact ⟨z, by linear_combination 2 * hz⟩

def prim_count {p K n : ℕ} (hpp : p.Prime) (hp : 3 < p) (hK : p + 1 = 4 * K) (hn : 0 < n) :
    ((Wn p n).filter (fun e => Int.gcd e.2.1 e.2.2 = 1)).card = (rt K n).card * 2 := by
  have hKz : (p : ℤ) + 1 = 4 * K := by exact_mod_cast hK
  rw [Finset.card_eq_sum_card_fiberwise (f := tau n) (t := rt K n)]
  · rw [Finset.sum_const_nat]
    intro t ht
    simp only [rt, mem_filter, mem_range] at ht
    obtain ⟨htn, C, hC⟩ := ht
    obtain ⟨f, hf, x, y, z, w, h1, h2, h3, h4⟩ := reduce_exists hpp hp n n (2 * t + 1) C (by omega) (by omega)
      (by linear_combination 4 * hC + hKz)
    have hmem : ∀ a b : ℤ, ∀ c d : ℤ, Qf f a b = n → a * d - b * c = 1 → Bf f a b c d = 2 * t + 1 →
        (f, a, b) ∈ ((Wn p n).filter (fun e => Int.gcd e.2.1 e.2.2 = 1)).filter (fun e => tau n e = t) := by
      intro a b c d q1 q2 q3
      have hg : Int.gcd a b = 1 := by
        rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨d, -c, by linear_combination q2⟩
      simp only [mem_filter, mem_Wn hpp hp hn]
      refine ⟨⟨⟨hf, q1⟩, hg⟩, ?_⟩
      obtain ⟨r1, z0, w0, r2, r3⟩ := tau_spec hK hn hf q1 hg
      simp only [rt, mem_filter, mem_range] at r1
      have hB : Bf f a b c d = Bf f a b z0 w0 + 2 * (c * w0 - d * z0) * Qf f a b := by
        have ec : c = (c * w0 - d * z0) * a + z0 := by linear_combination (-c) * r2 + z0 * q2
        have ed : d = (c * w0 - d * z0) * b + w0 := by linear_combination (-d) * r2 + w0 * q2
        generalize c * w0 - d * z0 = m at ec ed
        rw [ec, ed]; unfold Bf Qf; ring
      rw [q1] at hB
      rw [q3] at hB
      have hd : (n : ℤ) ∣ (tau n (f, a, b) : ℤ) - t := by
        obtain ⟨k, hk⟩ := r3
        refine ⟨-k - (c * w0 - d * z0), ?_⟩
        have : 2 * ((tau n (f, a, b) : ℤ) - t) = 2 * (n * (-k - (c * w0 - d * z0))) := by linear_combination -hB - hk
        omega
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    rw [Finset.card_eq_two]
    refine ⟨(f, x, y), (f, -x, -y), ?_, ?_⟩
    · intro h
      simp only [Prod.mk.injEq, true_and] at h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy] at h1; simp at h1
    · apply Finset.Subset.antisymm
      · rintro ⟨g, a, b⟩ he
        simp only [mem_filter, mem_Wn hpp hp hn] at he
        obtain ⟨⟨⟨hg, q1⟩, q2⟩, q3⟩ := he
        obtain ⟨r1, z0, w0, r2, r3⟩ := tau_spec hK hn hg q1 q2
        rw [q3, ← h3] at r3
        obtain ⟨u1, u2⟩ := core_unique hg hf (by omega) r2 h1 q1 h2 r3
        subst u1
        simp only [mem_insert, mem_singleton, Prod.mk.injEq, true_and]
        exact u2
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact hmem x y z w h2 h1 h3
        · refine hmem (-x) (-y) (-z) (-w) ?_ (by linear_combination h1) ?_
          · rw [← h2]; unfold Qf; ring
          · rw [← h3]; unfold Bf; ring
  · rintro ⟨f, x, y⟩ he
    simp only [coe_filter, Set.mem_setOf_eq, mem_Wn hpp hp hn] at he
    exact (tau_spec hK hn he.1.1 he.1.2 he.2).1

def Wn_card {p : ℕ} [Fact p.Prime] {K n : ℕ} (hp : 3 < p) (hK : p + 1 = 4 * K) (hn : 0 < n) :
    ((Wn p n).card : ℤ) = 2 * ∑ d ∈ n.divisors, q (d : ZMod p) := by
  have hpp : p.Prime := Fact.out
  have hid := congrArg (fun F : ArithmeticFunction ℤ => F n) (conv_id hK hp)
  simp only [ArithmeticFunction.mul_apply] at hid
  rw [Nat.sum_divisorsAntidiagonal (fun a b => sqA a * rhoA K b),
    Nat.sum_divisorsAntidiagonal (fun a b => chA p a * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)] at hid
  have h1 : ∑ i ∈ n.divisors, chA p i * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (n / i)
      = ∑ d ∈ n.divisors, q (d : ZMod p) := by
    apply Finset.sum_congr rfl; intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hdn : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    simp only [chA, ArithmeticFunction.coe_mk, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hd0, hdn, if_false]
    push_cast; ring
  rw [← h1, ← hid, Finset.mul_sum]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => Int.gcd e.2.1 e.2.2 ^ 2) (t := n.divisors)]
  · push_cast
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdn := Nat.dvd_of_mem_divisors hd
    by_cases hsq : IsSquare d
    · obtain ⟨g, rfl⟩ := hsq
      have hg0 : 0 < g := Nat.pos_of_mul_pos_left hd0
      obtain ⟨m, hm⟩ := hdn
      have hm0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h; (subst h; omega); exact h
      have e1 : n / (g * g) = m := by rw [hm]; exact Nat.mul_div_cancel_left _ hd0
      rw [e1]
      have e2 : sqA (g * g) = 1 := by simp [sqA, hg0.ne']
      rw [e2, one_mul]
      have e3 : rhoA K m = ((rt K m).card : ℤ) := rfl
      rw [e3]
      have := prim_count hpp hp hK hm0
      have e4 : ((Wn p n).filter (fun e => Int.gcd e.2.1 e.2.2 ^ 2 = g * g)).card
          = ((Wn p m).filter (fun e => Int.gcd e.2.1 e.2.2 = 1)).card := by
        symm
        have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
        refine Finset.card_bij (fun e _ => (e.1, (g : ℤ) * e.2.1, (g : ℤ) * e.2.2)) ?_ ?_ ?_
        · rintro ⟨f, x, y⟩ he
          simp only [mem_filter, mem_Wn hpp hp hn, mem_Wn hpp hp hm0] at *
          refine ⟨⟨he.1.1, ?_⟩, ?_⟩
          · have : Qf f (g * x) (g * y) = g * g * Qf f x y := by unfold Qf; ring
            rw [this, he.1.2, hm]; push_cast; ring
          · rw [Int.gcd_mul_left, he.2]; simp; ring
        · rintro ⟨f, x, y⟩ _ ⟨f', x', y'⟩ _ h
          simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hgz, or_false] at h
          simp only [Prod.mk.injEq]; exact h
        · rintro ⟨f, x, y⟩ he
          simp only [mem_filter, mem_Wn hpp hp hn] at he
          have hg' : Int.gcd x y = g := by
            have : Int.gcd x y ^ 2 = g ^ 2 := by rw [he.2]; ring
            exact Nat.pow_left_injective two_ne_zero this
          obtain ⟨x', hx⟩ : (g : ℤ) ∣ x := by rw [← hg']; exact Int.gcd_dvd_left ..
          obtain ⟨y', hy⟩ : (g : ℤ) ∣ y := by rw [← hg']; exact Int.gcd_dvd_right ..
          refine ⟨(f, x', y'), ?_, by simp [hx, hy]⟩
          simp only [mem_filter, mem_Wn hpp hp hm0]
          refine ⟨⟨he.1.1, ?_⟩, ?_⟩
          · have h5 : Qf f x y = g * g * Qf f x' y' := by rw [hx, hy]; unfold Qf; ring
            rw [he.1.2, hm] at h5
            push_cast at h5
            exact (mul_left_cancel₀ (mul_ne_zero hgz hgz) h5).symm
          · rw [hx, hy, Int.gcd_mul_left] at hg'
            simp only [Int.natAbs_natCast] at hg'
            exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [hg', mul_one])
      rw [e4, this]; push_cast; ring
    · have e2 : sqA d = 0 := by simp [sqA, hsq]
      rw [e2, Finset.filter_eq_empty_iff.2]
      · simp
      · intro e _ h
        exact hsq ⟨_, by rw [← h]; ring⟩
  · rintro ⟨f, x, y⟩ he
    have he := (mem_Wn hpp hp hn _).1 (Finset.mem_coe.1 he)
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hn.ne'⟩
    have hx : ((Int.gcd x y : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left ..
    have hy : ((Int.gcd x y : ℕ) : ℤ) ∣ y := Int.gcd_dvd_right ..
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    have : ((Int.gcd x y : ℕ) : ℤ) ^ 2 ∣ (n : ℤ) := by
      refine ⟨Qf f x' y', ?_⟩
      rw [← he.2]
      generalize ((Int.gcd x y : ℕ) : ℤ) = g at *
      simp only [Qf]; rw [hx', hy']; ring
    exact_mod_cast this

end forms
end OMA.A372409

namespace OMA.A372409
open Finset Filter Topology

section lvalue
variable {p : ℕ} [Fact p.Prime]

noncomputable def xr (p : ℕ) [Fact p.Prime] (i : ℕ) : ℝ := (q (i : ZMod p) : ℤ)

def xr_le (i : ℕ) : |xr p i| ≤ 1 := by
  unfold xr
  by_cases h : (i : ZMod p) = 0
  · rw [h]; simp [q]
  · rcases q_cases h with h | h <;> rw [h] <;> simp

def sum_range_p (hp : 3 < p) : ∑ i ∈ range p, xr p i = 0 := by
  have h := sum_q hp
  have h2 : ((∑ a : ZMod p, q a : ℤ) : ℝ) = 0 := by rw [h]; simp
  rw [← h2, Int.cast_sum]
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    simp only [mem_range] at ha hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    exact hab
  · intro b _
    exact ⟨b.val, by simpa using ZMod.val_lt b, ZMod.natCast_zmod_val b⟩

def xr_bound (hp : 3 < p) (n : ℕ) : |∑ i ∈ range n, xr p i| ≤ p := by
  have h1 : ∀ k r : ℕ, ∑ i ∈ range (p * k + r), xr p i = ∑ i ∈ range r, xr p i := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show p * (k + 1) + r = p + (p * k + r) by ring, Finset.sum_range_add, sum_range_p hp, zero_add, ← ih]
      apply Finset.sum_congr rfl; intro i _
      unfold xr; push_cast; simp
  rw [← Nat.div_add_mod n p, h1]
  have hlt := Nat.mod_lt n (show p > 0 by omega)
  calc |∑ i ∈ range (n % p), xr p i| ≤ ∑ i ∈ range (n % p), |xr p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n % p), (1 : ℝ) := Finset.sum_le_sum fun i _ => xr_le i
    _ = (n % p : ℕ) := by simp
    _ ≤ p := by exact_mod_cast hlt.le

def exists_l (hp : 3 < p) : ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ range n, xr p i / i) atTop (𝓝 l) := by
  have hA : Antitone (fun i : ℕ => (1 : ℝ) / (i + 1)) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    apply one_div_le_one_div_of_le <;> [positivity; linarith]
  have h0 : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ n, ‖∑ i ∈ range n, xr p (i + 1)‖ ≤ (p : ℝ) := by
    intro n
    have := xr_bound hp (n + 1)
    rw [sum_range_succ'] at this
    have h : xr p 0 = 0 := by simp [xr, q]
    rw [h, add_zero] at this; exact this
  have hc := hA.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0 hb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  refine hl.congr fun n => ?_
  rw [sum_range_succ']
  simp [div_eq_inv_mul]

def abel_bound (w z : ℕ → ℝ) (B : ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hz : ∀ n, |∑ i ∈ range n, z i| ≤ B) (n : ℕ) : |∑ i ∈ range n, w i * z i| ≤ B * w 0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hz 0)
  rcases n with _ | n
  · simpa using mul_nonneg hB (hw0 0)
  have key : ∀ n, |∑ i ∈ range (n+1), w i * z i - w n * ∑ i ∈ range (n+1), z i| ≤ B * (w 0 - w n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ i ∈ range (n+1+1), w i * z i - w (n+1) * ∑ i ∈ range (n+1+1), z i
          = (∑ i ∈ range (n+1), w i * z i - w n * ∑ i ∈ range (n+1), z i) + (w n - w (n+1)) * ∑ i ∈ range (n+1), z i := by
        rw [sum_range_succ _ (n+1), sum_range_succ _ (n+1)]; ring
      rw [e]
      have h1 : 0 ≤ w n - w (n+1) := sub_nonneg.2 (hw (Nat.le_succ n))
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ B * (w 0 - w n) + (w n - w (n+1)) * B := by
            rw [abs_mul, abs_of_nonneg h1]
            exact add_le_add ih (mul_le_mul_of_nonneg_left (hz _) h1)
        _ = _ := by ring
  have h2 : |w n * ∑ i ∈ range (n+1), z i| ≤ w n * B := by
    rw [abs_mul, abs_of_nonneg (hw0 n)]; exact mul_le_mul_of_nonneg_left (hz _) (hw0 n)
  calc _ = |(∑ i ∈ range (n+1), w i * z i - w n * ∑ i ∈ range (n+1), z i) + w n * ∑ i ∈ range (n+1), z i| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ B * (w 0 - w n) + w n * B := add_le_add (key n) h2
    _ = _ := by ring

def floor_sum (hp : 3 < p) {l : ℝ} (hl : Tendsto (fun n => ∑ i ∈ range n, xr p i / i) atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => (∑ d ∈ range (N + 1), xr p d * ((N / d : ℕ) : ℝ)) / N) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨D0, hD0⟩ := hl (ε / 4) hε4
  obtain ⟨D1, hD1⟩ := exists_nat_gt (2 * (p : ℝ) / (ε / 4))
  set D := max D0 D1 with hD
  obtain ⟨N0, hN0⟩ := exists_nat_gt (((D : ℝ) + 1) / (ε / 4))
  refine ⟨max N0 (D + 1), fun N hN => ?_⟩
  have hNN : N0 ≤ N := (le_max_left _ _).trans hN
  have hND : D + 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨n, hn⟩ : ∃ n, N + 1 = (D + 1) + n := ⟨N - D, by omega⟩
  rw [hn, Finset.sum_range_add]
  -- tail
  have tail : |∑ i ∈ range n, xr p (D + 1 + i) * ((N / (D + 1 + i) : ℕ) : ℝ)| ≤ 2 * p * ((N : ℝ) / (D + 1)) := by
    have hw : Antitone (fun i : ℕ => ((N / (D + 1 + i) : ℕ) : ℝ)) := by
      intro a b hab
      simp only
      exact_mod_cast Nat.div_le_div_left (by omega) (by omega)
    have hz : ∀ k, |∑ i ∈ range k, xr p (D + 1 + i)| ≤ 2 * p := by
      intro k
      have e : ∑ i ∈ range k, xr p (D + 1 + i) = ∑ i ∈ range (D + 1 + k), xr p i - ∑ i ∈ range (D + 1), xr p i := by
        rw [Finset.sum_range_add]; ring
      rw [e]
      have h1 := xr_bound hp (D + 1 + k)
      have h2 := xr_bound hp (D + 1)
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have := abel_bound _ _ _ hw (fun i => Nat.cast_nonneg _) hz n
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (xr p (D + 1 + i)) _)]
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [add_zero]
    have := @Nat.cast_div_le ℝ _ _ _ N (D + 1)
    push_cast at this; exact this
  have head : |∑ d ∈ range (D + 1), xr p d * ((N / d : ℕ) : ℝ) - N * ∑ d ∈ range (D + 1), xr p d / d| ≤ D + 1 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ range (D + 1), |xr p d * ((N / d : ℕ) : ℝ) - N * (xr p d / d)| ≤ 1 := by
      intro d _
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have e : xr p d * ((N / d : ℕ) : ℝ) - N * (xr p d / d) = xr p d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) := by ring
        rw [e, abs_mul]
        have h1 : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
          have h2 := @Nat.cast_div_le ℝ _ _ _ N d
          have h3 : (N : ℝ) / d < (N / d : ℕ) + 1 := by
            rw [div_lt_iff₀ (by exact_mod_cast hd)]
            have := Nat.lt_div_mul_add (a := N) hd
            have h4 : N < (N / d + 1) * d := by rw [add_mul, one_mul]; exact this
            exact_mod_cast h4
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ 1 * 1 := mul_le_mul (xr_le d) h1 (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hS := hD0 (D + 1) (by have := le_max_left D0 D1; omega)
  rw [Real.dist_eq] at hS ⊢
  set T := ∑ i ∈ range n, xr p (D + 1 + i) * ((N / (D + 1 + i) : ℕ) : ℝ)
  set H := ∑ d ∈ range (D + 1), xr p d * ((N / d : ℕ) : ℝ)
  set S := ∑ d ∈ range (D + 1), xr p d / d
  have e : (H + T) / N - l = (H - N * S) / N + T / N + (S - l) := by field_simp; ring
  rw [e]
  have t1 : |(H - N * S) / N| < ε / 4 := by
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    refine lt_of_le_of_lt head ?_
    rw [div_lt_iff₀ hε4] at hN0
    have : (N0 : ℝ) ≤ N := Nat.cast_le.2 hNN
    have h5 := mul_le_mul_of_nonneg_right this hε4.le
    linarith
  have t2 : |T / N| < ε / 4 := by
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    refine lt_of_le_of_lt tail ?_
    have hD1' : (D1 : ℝ) ≤ D := by exact_mod_cast le_max_right D0 D1
    rw [div_lt_iff₀ hε4] at hD1
    have hDp : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hDp]
    have h5 := mul_le_mul_of_nonneg_right hD1' hε4.le
    have k : 2 * (p : ℝ) < ε / 4 * ((D : ℝ) + 1) := by linarith
    have := mul_lt_mul_of_pos_right k hNpos
    linarith
  calc _ ≤ |(H - N * S) / N| + |T / N| + |S - l| := abs_add_three _ _ _
    _ < ε := by linarith

def div_sum (N : ℕ) : ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, (xr p d) = ∑ d ∈ range (N + 1), xr p d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, xr p d = ∑ d ∈ range (N + 1), if d ∣ n then xr p d else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    constructor
    · rintro ⟨h, _⟩; exact ⟨by have := Nat.le_of_dvd hn.1 h; omega, h⟩
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

end lvalue
end OMA.A372409

namespace OMA.A372409
open Finset Filter Topology Pointwise

section lattice

def disc_volume : MeasureTheory.volume {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1} = ENNReal.ofReal Real.pi := by
  have h : {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1}
      = Complex.measurableEquivPi.symm ⁻¹' (Metric.closedBall (0 : ℂ) 1) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, mem_closedBall_zero_iff, Complex.measurableEquivPi_symm_apply]
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  rw [h, Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv, Complex.volume_closedBall]
  simp [NNReal.pi]
  exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm

variable {p : ℕ}

def ell (f : ℤ × ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {v | (f.1 : ℝ) * v 0 ^ 2 + f.2.1 * v 0 * v 1 + f.2.2 * v 1 ^ 2 ≤ 1}

def Rd_real {f : ℤ × ℤ × ℤ} (hf : Rd p f) : (0 : ℝ) < f.1 ∧ (f.2.1 : ℝ) ^ 2 - 4 * f.1 * f.2.2 = -p ∧ (0 : ℝ) < f.2.2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨by exact_mod_cast h1, by unfold dsc at h2; exact_mod_cast h2, by exact_mod_cast h1.trans h5⟩

def ell_preim {f : ℤ × ℤ × ℤ} (hf : Rd p f) : ell f =
    (Matrix.toLin' !![Real.sqrt f.1, f.2.1 / (2 * Real.sqrt f.1); 0, Real.sqrt p / (2 * Real.sqrt f.1)])
      ⁻¹' {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1} := by
  obtain ⟨h1, h2, h3⟩ := Rd_real hf
  have hs := Real.sq_sqrt h1.le
  have hs0 : Real.sqrt f.1 ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hsp := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  ext v
  simp only [ell, Set.mem_setOf_eq, Set.mem_preimage, Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have : (f.1 : ℝ) * v 0 ^ 2 + f.2.1 * v 0 * v 1 + f.2.2 * v 1 ^ 2 = (Real.sqrt f.1 * v 0 + f.2.1 / (2 * Real.sqrt f.1) * v 1) ^ 2 + (Real.sqrt p / (2 * Real.sqrt f.1) * v 1) ^ 2 := by
    have e1 : (Real.sqrt f.1 * v 0 + f.2.1 / (2 * Real.sqrt f.1) * v 1) ^ 2 = Real.sqrt f.1 ^ 2 * v 0 ^ 2 + f.2.1 * v 0 * v 1 + f.2.1 ^ 2 / (4 * Real.sqrt f.1 ^ 2) * v 1 ^ 2 := by
      field_simp; ring
    have e2 : (Real.sqrt p / (2 * Real.sqrt f.1) * v 1) ^ 2 = Real.sqrt p ^ 2 / (4 * Real.sqrt f.1 ^ 2) * v 1 ^ 2 := by
      field_simp; ring
    rw [e1, e2, hs, hsp]
    field_simp
    linear_combination (-(v 1 ^ 2)) * h2
  rw [this]

def disc_convex : Convex ℝ {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1))), mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

def ell_volume (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : Rd p f) : MeasureTheory.volume.real (ell f) = 2 * Real.pi / Real.sqrt p := by
  obtain ⟨h1, h2, h3⟩ := Rd_real hf
  have hs0 : Real.sqrt f.1 ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hp0 : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hdet : LinearMap.det (Matrix.toLin' !![Real.sqrt f.1, f.2.1 / (2 * Real.sqrt f.1); 0, Real.sqrt p / (2 * Real.sqrt f.1)]) = Real.sqrt p / 2 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]; field_simp; ring
  rw [MeasureTheory.Measure.real, ell_preim hf, MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity), hdet, disc_volume,
    ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity)]
  field_simp

def ell_bound (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : Rd p f) : Bornology.IsBounded (ell f) := by
  obtain ⟨h1, h2, h3⟩ := Rd_real hf
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 + 4 * f.1 / p + 4 * f.2.2 / p, fun v hv => ?_⟩
  simp only [ell, Set.mem_setOf_eq] at hv
  have ha0 : 0 ≤ 4 * (f.1 : ℝ) / p := by positivity
  have hc0 : 0 ≤ 4 * (f.2.2 : ℝ) / p := by positivity
  have hx : v 0 ^ 2 ≤ 4 * f.2.2 / p := by
    rw [le_div_iff₀ hp0]
    nlinarith [sq_nonneg ((f.2.1 : ℝ) * v 0 + 2 * f.2.2 * v 1), mul_le_mul_of_nonneg_left hv h3.le]
  have hy : v 1 ^ 2 ≤ 4 * f.1 / p := by
    rw [le_div_iff₀ hp0]
    nlinarith [sq_nonneg (2 * (f.1 : ℝ) * v 0 + f.2.1 * v 1), mul_le_mul_of_nonneg_left hv h1.le]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 0 + 1)]
  · simp only [Fin.mk_one]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 1 - 1), sq_nonneg (v 1 + 1)]

noncomputable def cntB (f : ℤ × ℤ × ℤ) (N : ℕ) : ℕ :=
  ((Icc (-(2 * N : ℤ)) (2 * N) ×ˢ Icc (-(2 * N : ℤ)) (2 * N)).filter (fun e : ℤ × ℤ => Qf f e.1 e.2 ≤ N)).card

def Q_pos {f : ℤ × ℤ × ℤ} (hp : 0 < p) (hf : Rd p f) {x y : ℤ} (h : Qf f x y ≤ 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  simp only [Qf, dsc] at *
  have hp0 : (0 : ℤ) < p := by omega
  have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) = p * y ^ 2 + (2 * a * x + b * y) ^ 2 := by linear_combination (-y ^ 2) * h2
  have hy : y = 0 := by
    by_contra hy
    have := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg (2 * a * x + b * y), mul_pos hp0 this]
  subst hy
  refine ⟨?_, rfl⟩
  by_contra hx
  have := sq_pos_of_ne_zero hx
  nlinarith [mul_pos h1 this]

def Q_box {f : ℤ × ℤ × ℤ} (hp : 3 < p) (hf : Rd p f) {x y : ℤ} {N : ℕ} (h : Qf f x y ≤ N) :
    (-(2 * N : ℤ) ≤ x ∧ x ≤ 2 * N) ∧ (-(2 * N : ℤ) ≤ y ∧ y ≤ 2 * N) := by
  rcases le_or_gt (Qf f x y) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ := Q_pos (by omega) hf h0
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨b1, b2⟩ := Rd_box hp hf h0 rfl
    have hn1 : (1 : ℤ) ≤ N := by omega
    have c1 : x ^ 2 ≤ 4 * N := by linarith
    have c2 : y ^ 2 ≤ 4 * N := by linarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

def W_total (hpp : p.Prime) (hp : 3 < p) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Wn p n).card + (Hs p).card = ∑ f ∈ Hs p, cntB f N := by
  set U : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) := (Hs p ×ˢ (Icc (-(2 * N : ℤ)) (2 * N) ×ˢ Icc (-(2 * N : ℤ)) (2 * N))).filter
    (fun e => Qf e.1 e.2.1 e.2.2 ≤ N) with hU
  have h1 : U.card = ∑ f ∈ Hs p, cntB f N := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Hs p)]
    · apply Finset.sum_congr rfl
      intro f hf
      unfold cntB
      symm
      refine Finset.card_bij (fun e _ => (f, e)) ?_ ?_ ?_
      · intro e he
        simp only [hU, mem_filter, mem_product] at *
        exact ⟨⟨⟨hf, he.1⟩, he.2⟩, trivial⟩
      · intro a _ b _ h; simpa using h
      · rintro ⟨g, e⟩ he
        simp only [hU, mem_filter, mem_product] at he
        obtain ⟨⟨⟨_, h2⟩, h3⟩, rfl⟩ := he
        exact ⟨e, by simp only [mem_filter, mem_product]; exact ⟨h2, h3⟩, rfl⟩
    · intro e he
      simp only [hU, coe_filter, mem_product, Set.mem_setOf_eq] at he
      exact he.1.1
  rw [← h1]
  rw [← Finset.card_filter_add_card_filter_not (s := U) (fun e => 0 < Qf e.1 e.2.1 e.2.2)]
  congr 1
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun e => (Qf e.1 e.2.1 e.2.2).toNat) (t := Ioc 0 N)]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [mem_Ioc] at hn
      congr 1
      ext e
      rw [mem_Wn hpp hp hn.1]
      simp only [hU, mem_filter, mem_product, mem_Icc, mem_Hs hpp hp]
      constructor
      · rintro ⟨h2, h3⟩
        have hb := Q_box (N := N) hp h2 (x := e.2.1) (y := e.2.2) (by rw [h3]; omega)
        exact ⟨⟨⟨⟨h2, hb⟩, by rw [h3]; omega⟩, by rw [h3]; omega⟩, by rw [h3]; simp⟩
      · rintro ⟨⟨⟨⟨h2, _⟩, _⟩, h4⟩, h5⟩
        exact ⟨h2, by omega⟩
    · intro e he
      simp only [hU, coe_filter, mem_filter, Set.mem_setOf_eq] at he
      rw [Finset.mem_coe, mem_Ioc]; dsimp only; omega
  · refine Finset.card_bij (fun f _ => (f, 0, 0)) ?_ ?_ ?_
    · intro f hf
      simp only [hU, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨hf, ⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩, ?_⟩ <;> simp [Qf]
    · intro a _ b _ h; simpa using h
    · rintro ⟨f, x, y⟩ he
      simp only [hU, mem_filter, mem_product, mem_Icc] at he
      have := Q_pos (by omega) ((mem_Hs hpp hp f).1 he.1.1.1) (not_lt.1 he.2)
      exact ⟨f, he.1.1.1, by rw [this.1, this.2]⟩

def mem_lat (v : Fin 2 → ℝ) : v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = v i := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp

def cnt_eq (hp : 3 < p) {f : ℤ × ℤ × ℤ} (hf : Rd p f) {m : ℕ} (hm : 0 < m) :
    Nat.card ↑(ell f ∩ (m : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ))) = cntB f (m ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  set φ : ℤ × ℤ → (Fin 2 → ℝ) := fun e => ![(m : ℝ)⁻¹ * e.1, (m : ℝ)⁻¹ * e.2] with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [hφ, hm0] at h0 h1
    rw [h0, h1]
  have key : ∀ x y : ℤ, φ (x, y) ∈ ell f ↔ Qf f x y ≤ ((m ^ 2 : ℕ) : ℤ) := by
    intro x y
    simp only [ell, Set.mem_setOf_eq, hφ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (f.1 : ℝ) * ((m : ℝ)⁻¹ * x) ^ 2 + f.2.1 * ((m : ℝ)⁻¹ * x) * ((m : ℝ)⁻¹ * y) + f.2.2 * ((m : ℝ)⁻¹ * y) ^ 2 = (Qf f x y : ℝ) / (m : ℝ) ^ 2 := by
      unfold Qf; push_cast; field_simp
    rw [this, div_le_one (by positivity)]
    exact_mod_cast Iff.rfl
  have hset : (ell f ∩ (m : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)))
      = φ '' (((Icc (-(2 * (m ^ 2 : ℕ) : ℤ)) (2 * (m ^ 2 : ℕ)) ×ˢ Icc (-(2 * (m ^ 2 : ℕ) : ℤ)) (2 * (m ^ 2 : ℕ))).filter (fun e : ℤ × ℤ => Qf f e.1 e.2 ≤ (m ^ 2 : ℕ)) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext v
    constructor
    · rintro ⟨h1, w, hw, rfl⟩
      rw [SetLike.mem_coe, mem_lat] at hw
      obtain ⟨x, hx⟩ := hw 0
      obtain ⟨y, hy⟩ := hw 1
      have e : φ (x, y) = (m : ℝ)⁻¹ • w := by
        ext i; fin_cases i <;> simp [hφ, hx, hy]
      have h2 : Qf f x y ≤ ((m ^ 2 : ℕ) : ℤ) := (key x y).1 (by rw [e]; exact h1)
      refine ⟨(x, y), ?_, e⟩
      simp only [Finset.mem_coe, mem_filter, mem_product, mem_Icc]
      exact ⟨Q_box hp hf h2, h2⟩
    · rintro ⟨⟨x, y⟩, he, rfl⟩
      simp only [Finset.mem_coe, mem_filter] at he
      refine ⟨(key x y).2 he.2, ![(x : ℝ), (y : ℝ)], ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_lat]
        intro i; fin_cases i
        · exact ⟨x, by simp⟩
        · exact ⟨y, by simp⟩
      · ext i; fin_cases i <;> simp [hφ]
  rw [hset, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq, Set.ncard_coe_finset, cntB]

def cnt_tendsto (hp : 3 < p) {f : ℤ × ℤ × ℤ} (hf : Rd p f) :
    Tendsto (fun m : ℕ => (cntB f (m ^ 2) : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 (2 * Real.pi / Real.sqrt p)) := by
  have h := tendsto_card_div_pow_atTop_volume (ell f) (ell_bound (by omega) hf) (by
      unfold ell
      exact measurableSet_le (by fun_prop) (by fun_prop)) (by
      apply Convex.addHaar_frontier
      rw [ell_preim hf]
      exact disc_convex.linear_preimage _)
  rw [ell_volume (by omega) hf] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [cnt_eq hp hf hm]; simp

def class_number {p : ℕ} [Fact p.Prime] {K : ℕ} (hp : 3 < p) (hK : p + 1 = 4 * K) :
    Tendsto (fun n => ∑ i ∈ range n, xr p i / i) atTop (𝓝 ((Hs p).card * Real.pi / Real.sqrt p)) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨l, hl⟩ := exists_l (p := p) hp
  have h1 := floor_sum hp hl
  have h2 : Tendsto (fun m : ℕ => (∑ d ∈ range (m ^ 2 + 1), xr p d * ((m ^ 2 / d : ℕ) : ℝ)) / ((m ^ 2 : ℕ) : ℝ)) atTop (𝓝 l) :=
    h1.comp (tendsto_pow_atTop two_ne_zero)
  have h3 : Tendsto (fun m : ℕ => ∑ f ∈ Hs p, (cntB f (m ^ 2) : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 (∑ f ∈ Hs p, 2 * Real.pi / Real.sqrt p)) :=
    tendsto_finsetSum _ fun f hf => cnt_tendsto hp ((mem_Hs hpp hp f).1 hf)
  have h4 : Tendsto (fun m : ℕ => ((Hs p).card : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h5 : Tendsto (fun m : ℕ => ∑ f ∈ Hs p, (cntB f (m ^ 2) : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 (2 * l + 0)) := by
    refine ((h2.const_mul 2).add h4).congr fun m => ?_
    have ht := W_total hpp hp (m ^ 2)
    have ht' : (∑ n ∈ Ioc 0 (m ^ 2), ((Wn p n).card : ℝ)) + (Hs p).card = ∑ f ∈ Hs p, (cntB f (m ^ 2) : ℝ) := by exact_mod_cast ht
    have hw : ∑ n ∈ Ioc 0 (m ^ 2), ((Wn p n).card : ℝ) = 2 * ∑ d ∈ range (m ^ 2 + 1), xr p d * ((m ^ 2 / d : ℕ) : ℝ) := by
      rw [← div_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [mem_Ioc] at hn
      have := congrArg (Int.cast : ℤ → ℝ) (Wn_card hp hK hn.1)
      push_cast at this
      rw [this]; rfl
    rw [← Finset.sum_div, ← ht', hw]; push_cast; ring
  have h6 := tendsto_nhds_unique h3 h5
  rw [Finset.sum_const, nsmul_eq_mul, add_zero] at h6
  have : l = (Hs p).card * Real.pi / Real.sqrt p := by linarith [h6, show ((Hs p).card : ℝ) * (2 * Real.pi / Real.sqrt p) = 2 * ((Hs p).card * Real.pi / Real.sqrt p) by ring]
  rw [← this]; exact hl

end lattice
end OMA.A372409

namespace OMA.A372409
open Finset Filter Topology

section alpha
variable {p : ℕ} [Fact p.Prime]

def E_norm (a : ZMod p) : ‖E a‖ = 1 := by
  unfold E; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

def E_conj (a : ZMod p) : (starRingEnd ℂ) (E a) = E (-a) := by
  rw [E_neg, Complex.inv_def, Complex.normSq_eq_norm_sq, E_norm]; simp

def one_sub_re {a : ZMod p} (ha : a ≠ 0) : 0 < (1 - E a).re := by
  have h1 : (E a).re ≤ 1 := by
    have := Complex.re_le_norm (E a); rw [E_norm] at this; exact this
  rw [Complex.sub_re, Complex.one_re]
  rcases lt_or_eq_of_le h1 with h | h
  · linarith
  · exfalso
    have h2 : (E a).re ^ 2 + (E a).im ^ 2 = 1 := by
      have := Complex.sq_norm (E a)
      rw [E_norm, Complex.normSq_apply] at this; linarith
    rw [h] at h2
    have h3 : (E a).im = 0 := by nlinarith
    exact ha (E_one_iff.1 (Complex.ext (by simp [h]) (by simp [h3])))

def abel_log (hp : 3 < p) {l : ℝ} (hl : Tendsto (fun n => ∑ i ∈ range n, xr p i / i) atTop (𝓝 l)) :
    ∑ a : ZMod p, c a * Complex.log (1 - E a) = - (G p * l) := by
  have h1 : Tendsto (fun n => ∑ i ∈ range n, (c (i : ZMod p) / i : ℂ)) atTop (𝓝 (l : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto l).comp hl
    refine this.congr fun n => ?_
    simp only [Function.comp]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    unfold xr c; push_cast; rfl
  have h2 := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt h1
  rw [tendsto_map'_iff] at h2
  have h3 : ∀ r : ℝ, 0 < r → r < 1 → G p * ∑' n : ℕ, (c (n : ZMod p) / n : ℂ) * (r : ℂ) ^ n
      = - ∑ a : ZMod p, c a * Complex.log (1 - r * E a) := by
    intro r hr0 hr1
    have h4 : ∀ a ∈ (univ : Finset (ZMod p)), HasSum (fun n : ℕ => c a * ((r * E a) ^ n / n)) (c a * (- Complex.log (1 - r * E a))) := by
      intro a _
      apply HasSum.mul_left
      apply Complex.hasSum_taylorSeries_neg_log
      rw [norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    have h5 := hasSum_sum h4
    have h6 : (fun n : ℕ => ∑ a : ZMod p, c a * ((r * E a) ^ n / n)) = fun n : ℕ => G p * ((c (n : ZMod p) / n : ℂ) * (r : ℂ) ^ n) := by
      funext n
      have g := gauss hp (n : ZMod p)
      have : ∑ a : ZMod p, c a * ((r * E a) ^ n / n) = (r : ℂ) ^ n / n * ∑ a : ZMod p, c a * E (a * (n : ZMod p)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [mul_pow, E_pow, mul_comm (n : ZMod p) a]; ring
      rw [this, g]; ring
    rw [h6] at h5
    rw [← tsum_mul_left, h5.tsum_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  have h7 : Tendsto (fun r : ℝ => - ∑ a : ZMod p, c a * Complex.log (1 - r * E a)) (𝓝[<] 1) (𝓝 (- ∑ a : ZMod p, c a * Complex.log (1 - E a))) := by
    apply Tendsto.neg
    apply tendsto_finsetSum
    intro a _
    by_cases ha : a = 0
    · subst ha; simp [c_zero]
    · apply Tendsto.const_mul
      have hs : (1 - E a) ∈ Complex.slitPlane := Or.inl (one_sub_re ha)
      have hc : Tendsto (fun r : ℝ => (1 - (r : ℂ) * E a)) (𝓝[<] 1) (𝓝 (1 - E a)) := by
        have : ContinuousAt (fun r : ℝ => (1 - (r : ℂ) * E a)) 1 := by fun_prop
        have h := this.tendsto
        simp only [Complex.ofReal_one, one_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact hc.clog hs
  have h8 : Tendsto (fun r : ℝ => G p * ∑' n : ℕ, (c (n : ZMod p) / n : ℂ) * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 (G p * l)) :=
    Tendsto.const_mul _ h2
  have h9 := h8.congr' (f₂ := fun r : ℝ => - ∑ a : ZMod p, c a * Complex.log (1 - r * E a)) (by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with r hr
    exact h3 r hr.1 hr.2)
  have := tendsto_nhds_unique h9 h7
  rw [this, neg_neg]

def q_neg_one_three {K : ℕ} (hK : p + 1 = 4 * K) : q (-1 : ZMod p) = -1 := by
  have h : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  exact quadraticChar_neg_one_iff_not_isSquare.2 h

def c_neg_one_three {K : ℕ} (hK : p + 1 = 4 * K) : c (-1 : ZMod p) = -1 := by
  unfold c; rw [q_neg_one_three hK]; simp

def al_neg {K : ℕ} (hp : 3 < p) (hK : p + 1 = 4 * K) : al p (-1) = - al p 1 := by
  have h0 : (-1 : ZMod p) ≠ 0 := by simp
  have h1 := prod_cls h0 1 (fun a => 1 - E a)
  rw [q_neg_one_three hK, mul_one] at h1
  unfold al
  rw [← h1]
  have h2 : ∀ a : ZMod p, 1 - E (-1 * a) = (-1) * (E (-1 * a) * (1 - E a)) := by
    intro a
    have := E_ne a
    rw [neg_one_mul, E_neg]; field_simp; ring
  rw [Finset.prod_congr rfl (fun a _ => h2 a), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_cls h0 1 (fun a => E a), prod_E hp, Finset.prod_const]
  have : Odd (cls p 1).card := by
    have := card_cls hp (e := 1) (Or.inl rfl)
    rw [Nat.odd_iff]; omega
  rw [this.neg_one_pow]; ring

/-- the sign of the product over residues through the class number -/
def alpha_sign {K : ℕ} (hp : 3 < p) (hK : p + 1 = 4 * K) :
    al p 1 = (-1) ^ (((Hs p).card + 1) / 2) * G p ∧ (Hs p).card % 2 = 1 := by
  have hl := class_number (p := p) hp hK
  have hlog := abel_log hp hl
  set h : ℕ := (Hs p).card with hh
  rw [sum_c_split] at hlog
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hsq := Real.sq_sqrt hp0.le
  have hs0 := Real.sqrt_pos.2 hp0
  have hs0c : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsqc : (Real.sqrt p : ℂ) ^ 2 = p := by exact_mod_cast hsq
  set s1 := ∑ a ∈ cls p 1, Complex.log (1 - E a) with hs1
  set s2 := ∑ a ∈ cls p (-1), Complex.log (1 - E a) with hs2
  have hne : ∀ e : ℤ, e ≠ 0 → ∀ a ∈ cls p e, a ≠ 0 := by
    intro e he a ha
    rw [mem_cls] at ha; exact q_ne (by rw [ha]; exact he)
  have hexp : ∀ e : ℤ, e ≠ 0 → Complex.exp (∑ a ∈ cls p e, Complex.log (1 - E a)) = al p e := by
    intro e he
    rw [Complex.exp_sum, al]
    apply Finset.prod_congr rfl
    intro a ha
    apply Complex.exp_log
    intro h0
    have := one_sub_re (hne e he a ha)
    rw [h0] at this; simp at this
  have e1 := hexp 1 (by norm_num)
  have e2 := hexp (-1) (by norm_num)
  have hconj : s2 = (starRingEnd ℂ) s1 := by
    rw [hs1, hs2, map_sum]
    have := sum_cls (p := p) (k := -1) (by simp) 1 (fun a => Complex.log (1 - E a))
    rw [q_neg_one_three hK, mul_one] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Complex.log_conj]
    · rw [map_sub, map_one, E_conj, neg_one_mul]
    · have := one_sub_re (hne 1 (by norm_num) a ha)
      have hs : (1 - E a) ∈ Complex.slitPlane := Or.inl this
      exact Complex.slitPlane_arg_ne_pi hs
  have hre : (s1 + s2) = ((2 * s1.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have hr : Complex.exp ((s1 + s2) / 2) = (Real.sqrt p : ℂ) := by
    have h1 : Complex.exp ((s1 + s2) / 2) = ((Real.exp s1.re : ℝ) : ℂ) := by
      rw [hre]; push_cast; congr 1; ring
    have h2 : ((Real.exp s1.re : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
      have h0 : Complex.exp (s1 + s2) = (p : ℂ) := by
        rw [Complex.exp_add, hs1, hs2, e1, e2, al_mul]
      rw [← h1, ← Complex.exp_nat_mul, ← h0]
      congr 1; push_cast; ring
    have h3 : Real.exp s1.re ^ 2 = p := by exact_mod_cast h2
    rw [h1, ← h3, Real.sqrt_sq (Real.exp_pos _).le]
  have hal : al p 1 = Real.sqrt p * Complex.exp (-(G p * ((h * Real.pi / Real.sqrt p : ℝ) : ℂ)) / 2) := by
    rw [← e1, ← hr, ← Complex.exp_add]
    congr 1
    linear_combination (1/2) * hlog
  have hG := G_sq (p := p) hp
  rw [c_neg_one_three hK] at hG
  set t : ℂ := Complex.exp (-(G p * ((Real.pi / Real.sqrt p : ℝ) : ℂ)) / 2) with ht
  have hth : al p 1 = Real.sqrt p * t ^ h := by
    rw [hal, ht, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have htG : t = - G p / Real.sqrt p := by
    have hfac : (G p - Complex.I * Real.sqrt p) * (G p + Complex.I * Real.sqrt p) = 0 := by
      have hI := Complex.I_sq
      linear_combination hG + hsqc - (Real.sqrt p : ℂ) ^ 2 * hI
    rcases mul_eq_zero.1 hfac with h1 | h1
    · have hG' : G p = Complex.I * Real.sqrt p := by linear_combination h1
      rw [ht, hG']
      have : -(Complex.I * (Real.sqrt p : ℂ) * ((Real.pi / Real.sqrt p : ℝ) : ℂ)) / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp; field_simp
    · have hG' : G p = -(Complex.I * Real.sqrt p) := by linear_combination h1
      rw [ht, hG']
      have : -(-(Complex.I * (Real.sqrt p : ℂ)) * ((Real.pi / Real.sqrt p : ℝ) : ℂ)) / 2 = (((Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp; field_simp
  have ht2 : t ^ 2 = -1 := by
    rw [htG, div_pow, neg_sq, hG, hsqc]
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    field_simp
  have hpar : h % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one h with h0 | h0
    · exfalso
      have h3 := al_mul (p := p)
      rw [al_neg hp hK, hth] at h3
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h0
      have h4 : (t ^ h) ^ 2 = 1 := by
        rw [hj, ← pow_mul, mul_assoc, pow_mul, ht2, mul_comm j, pow_mul]; norm_num
      have h5 : (2 * (p : ℂ)) = 0 := by linear_combination -h3 - hsqc - (Real.sqrt p : ℂ)^2 * h4
      have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      simp [this] at h5
    · exact h0
  refine ⟨?_, hpar⟩
  obtain ⟨j, hj⟩ : ∃ j, h = 2 * j + 1 := ⟨h / 2, by omega⟩
  rw [hth, hj, show (2 * j + 1 + 1) / 2 = j + 1 by omega, pow_succ, pow_mul, ht2, htG, pow_succ]
  field_simp

end alpha
end OMA.A372409

namespace OMA.A372409
open Finset

section final
variable {p : ℕ} [Fact p.Prime]

noncomputable def M1 (p k : ℕ) [Fact p.Prime] : ℂ := (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ)
        else c (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p))).det
noncomputable def M2 (p k : ℕ) [Fact p.Prime] : ℂ := (Matrix.of fun i j : Fin (k+1) => if i = 0 then (1:ℂ)
        else c (((i : ℕ) + j + 2 : ℕ) : ZMod p)).det

def odd_pow (x : ℂ) (h : x * x = 1) (j : ℕ) : x ^ (2 * j + 1) = x := by
  rw [pow_succ, pow_mul, pow_two, h, one_pow, one_mul]

def nsq2 : ¬ IsSquare (2 : ZMod 3) := by decide

def q_neg_one_one (h : p % 4 = 1) : q (-1 : ZMod p) = 1 := by
  have h : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  exact (quadraticChar_one_iff_isSquare (by simp)).2 h

def q_neg_three (hp : 3 < p) : q (-3 : ZMod p) = if p % 3 = 1 then 1 else -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpp : p.Prime := Fact.out
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 (Nat.dvd_of_mod_eq_zero h); omega
  have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (by omega)
  have hsq : IsSquare ((p : ℕ) : ZMod 3) ↔ p % 3 = 1 := by
    rw [← ZMod.natCast_mod]
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> rw [h]
    · simp
    · simp; exact nsq2
  have h30 : ((3 : ℕ) : ZMod p) ≠ 0 := by have := three_ne hp; exact_mod_cast this
  rw [show (-3 : ZMod p) = (-1) * ((3 : ℕ) : ZMod p) by norm_num, q_mul]
  rcases Nat.odd_mod_four_iff.1 hodd with h4 | h4
  · rw [q_neg_one_one h4, one_mul]
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) h4 (by norm_num)
    rw [hsq] at hr
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare h30).2 (hr.2 h)
    · exact quadraticChar_neg_one_iff_not_isSquare.2 (fun h' => h (hr.1 h'))
  · have e1 : q (-1 : ZMod p) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 (by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega)
    rw [e1]
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) h4 (by norm_num) (by omega)
    rw [hsq] at hr
    split_ifs with h
    · have : q ((3 : ℕ) : ZMod p) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 (fun h' => hr.1 h' h)
      rw [this]; norm_num
    · have : q ((3 : ℕ) : ZMod p) = 1 := (quadraticChar_one_iff_isSquare h30).2 (hr.2 h)
      rw [this]; norm_num

def fl (hp : 3 < p) : 3 * (((p - 2) / 3 : ℕ) : ℂ) = p - 3 - c (-3 : ZMod p) := by
  have hpp : p.Prime := Fact.out
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 (Nat.dvd_of_mod_eq_zero h); omega
  unfold c
  rw [q_neg_three hp]
  split_ifs with h
  · have : 3 * ((p - 2) / 3) + 4 = p := by omega
    have e : (3 * (((p - 2) / 3 : ℕ) : ℂ)) + 4 = p := by exact_mod_cast this
    push_cast; linear_combination e
  · have : 3 * ((p - 2) / 3) + 2 = p := by omega
    have e : (3 * (((p - 2) / 3 : ℕ) : ℂ)) + 2 = p := by exact_mod_cast this
    push_cast; linear_combination e

def alA {α P β s X M Λ : ℂ} (hΛ : Λ * α = β * α) (hα : α ≠ 0) (hP : P ≠ 0) (hβ : β ≠ 0)
    (h : s * (P * β) ^ 2 * X = 3 * (Λ * P * (P * β) * M)) : s * X = 3 * M := by
  have e : Λ = β := mul_right_cancel₀ hα hΛ
  rw [e] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hP hβ))
  linear_combination h

def alB {α P β s X M Λ : ℂ} (hΛ : Λ * β = α * α) (hα : α ≠ 0) (hP : P ≠ 0)
    (h : s * (P * α) ^ 2 * X = 3 * (Λ * P * (P * β) * M)) : s * X = 3 * M := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hP hα))
  linear_combination h + (3 * P * P * M) * hΛ

def alC {s c3 P M F : ℂ} (hF : 3 * F = P - 3 - c3) (h : s * (3 + c3 - P) = 3 * M) : M = F * (s * -1) := by
  linear_combination (-1 / 3) * h + (s / 3) * hF

def alD {P β T s M : ℂ} (hP : P ≠ 0) (hβ : β ≠ 0) (h : T * s * (P * β) * 1 = - β * P * M) : M = T * (s * -1) := by
  apply mul_left_cancel₀ (mul_ne_zero hP hβ)
  linear_combination h

def alE {s P δ c3 M F p' : ℂ} (hF : 3 * F = p' - 3 - c3) (hs : s ≠ 0) (hP : P ≠ 0) (hδ : δ ≠ 0) (hδ2 : δ * δ = 1)
    (h : s * P ^ 2 * (-1 * (3 + c3 - p')) = 3 * (δ * (s * P) * P * M)) : M = F * δ := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (mul_ne_zero hs (mul_ne_zero hP hP))) hδ)
  linear_combination -h - (s * (P * P)) * hF - (3 * (s * (P * P)) * F) * hδ2

def alF {s P δ T M : ℂ} (hs : s ≠ 0) (hP : P ≠ 0) (hδ : δ ≠ 0) (hδ2 : δ * δ = 1)
    (h : T * s * P * -1 = δ * (s * P) * M) : M = T * -δ := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs hP) hδ)
  linear_combination -h + (T * (s * P)) * hδ2

def ar1 {p k : ℕ} (hn : p = 2 * (k + 2) + 1) (h4 : p % 4 = 1) : ∃ m : ℕ, k = 2 * m ∧ 3 < p ∧
    (p : ℤ) = 4 * m + 5 ∧ (p + 3) / 4 = m + 2 ∧ (p - 5) / 2 = k := ⟨k / 2, by omega⟩

def ar3 {p k : ℕ} (hn : p = 2 * (k + 2) + 1) (h4 : p % 4 = 3) : ∃ m K : ℕ, k = 2 * m + 1 ∧ p + 1 = 4 * K ∧ 3 < p ∧
    (p : ℤ) = 4 * m + 7 ∧ (p - 5) / 2 = k := ⟨k / 2, (p + 1) / 4, by omega⟩

def ar4 {h : ℕ} (hh : h % 2 = 1) : (h + 1) / 2 = (h - 1) / 2 + 1 := by omega

def final_one {k : ℕ} (hn : p = 2 * (k + 2) + 1) (h4 : p % 4 = 1) :
    M1 p k = (((p - 2) / 3 : ℕ) : ℂ) * (-1) ^ ((p + 3) / 4) ∧ M2 p k = 2 ^ ((p - 5) / 2) * (-1) ^ ((p + 3) / 4) := by
  obtain ⟨m, hm, hp, hpz, he, he2⟩ := ar1 hn h4
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq1 := q_neg_one_one h4
  have hc1 : c (-1 : ZMod p) = 1 := by unfold c; rw [hq1]; simp
  have hNp : NN p 1 = m := by
    have := NN_count hp (e := 1) (Or.inl rfl)
    rw [hq1] at this; exact Int.natCast_inj.1 (by push_cast; linarith)
  have hNm : NN p (-1) = m + 1 := by
    have := NN_count hp (e := -1) (Or.inr rfl)
    rw [hq1] at this; exact Int.natCast_inj.1 (by push_cast; linarith)
  have hab := al_mul (p := p)
  have hG := G_sq (p := p) hp
  rw [hc1, one_mul] at hG
  have hGk : G p ^ k = (p : ℂ) ^ m := by rw [hm, pow_mul, hG]
  have hα := al_ne (p := p) (e := 1) (by norm_num)
  have hβ := al_ne (p := p) (e := -1) (by norm_num)
  have hP1 : PP p 1 = (p : ℂ) ^ m * al p (-1) := by
    rw [PP_eq, hNp, hNm, ← hab, mul_pow]; ring
  have hPm : PP p (-1) = (p : ℂ) ^ m * al p 1 := by
    rw [PP_eq, hNp, hNm, neg_neg, ← hab, mul_pow]; ring
  have hs : sg (k + 2) = (-1) ^ (m + 1) := by
    unfold sg
    have : (k + 2) * (k + 2 - 1) / 2 = (m + 1) * (2 * m + 1) := by
      rw [hm, show 2 * m + 2 - 1 = 2 * m + 1 from rfl, show (2 * m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [this, pow_mul]
    exact odd_pow _ (by rw [← mul_pow]; norm_num) _
  have hpm : (p : ℂ) ^ m ≠ 0 := pow_ne_zero _ hp0
  have hk : ((-1 : ℂ)) ^ (k + 2) = 1 := by rw [hm, show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; simp
  rw [he, he2]
  constructor
  · have h1 := part1 hn
    rw [← M1, hs, hc1, one_mul, hGk, hP1] at h1
    have hL := L_eval hp (e := q (2 : ZMod p)) (by rw [hq1, mul_one])
    rw [hq1] at hL
    have hfl := fl hp
    rw [pow_succ _ (m + 1)]
    refine alC hfl ?_
    rcases q_cases (two_ne hp) with h2 | h2
    · rw [h2] at hL h1
      rw [hP1] at h1
      rw [mul_comm (al p 1)] at hL
      exact alA hL hα hpm hβ h1
    · rw [h2] at hL h1
      rw [neg_neg] at hL
      rw [hPm] at h1
      exact alB hL hα hpm h1
  · have h2 := part2 hn
    rw [← M2, hs, hP1, hk, hGk] at h2
    rw [pow_succ _ (m+1)]
    exact alD hpm hβ h2

def final_three {k : ℕ} (hn : p = 2 * (k + 2) + 1) (h4 : p % 4 = 3) :
    M1 p k = (((p - 2) / 3 : ℕ) : ℂ) * (-1) ^ (((Hs p).card + 1) / 2) ∧
    M2 p k = 2 ^ ((p - 5) / 2) * (-1) ^ (((Hs p).card - 1) / 2) := by
  obtain ⟨m, K, hm, hK, hp, hpz, he2⟩ := ar3 hn h4
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq1 := q_neg_one_three hK
  have hc1 := c_neg_one_three hK
  obtain ⟨hαG, hodd⟩ := alpha_sign hp hK
  have hhe := ar4 hodd
  set δ : ℂ := (-1) ^ (((Hs p).card + 1) / 2) with hδ
  have hδ2 : δ * δ = 1 := by rw [hδ, ← mul_pow]; norm_num
  have hδ' : ((-1 : ℂ)) ^ (((Hs p).card - 1) / 2) = - δ := by rw [hδ, hhe, pow_succ]; ring
  have hNp : NN p 1 = m + 1 := by
    have := NN_count hp (e := 1) (Or.inl rfl)
    rw [hq1] at this; exact Int.natCast_inj.1 (by push_cast; linarith)
  have hNm : NN p (-1) = m + 1 := by
    have := NN_count hp (e := -1) (Or.inr rfl)
    rw [hq1] at this; exact Int.natCast_inj.1 (by push_cast; linarith)
  have hab := al_mul (p := p)
  have hG := G_sq (p := p) hp
  rw [hc1] at hG
  have hGk : G p ^ k * G p = (-(p : ℂ)) ^ (m + 1) := by rw [hm, ← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, hG]; ring
  have hβ := al_neg hp hK
  have hα := al_ne (p := p) (e := 1) (by norm_num)
  have hP : ∀ e : ℤ, e = 1 ∨ e = -1 → PP p e = (p : ℂ) ^ (m + 1) := by
    intro e he
    rw [PP_eq, hNp, hNm, ← mul_pow, al_mul' he]
  have hs : sg (k + 2) = (-1) ^ (m + 1) := by
    unfold sg
    have : (k + 2) * (k + 2 - 1) / 2 = (m + 1) * (2 * (m + 1) + 1) := by
      rw [hm, show 2 * m + 1 + 2 - 1 = 2 * m + 2 from rfl, show (2 * m + 1 + 2) * (2 * m + 2) = 2 * ((m + 1) * (2 * (m + 1) + 1)) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [this, pow_mul]
    exact odd_pow _ (by rw [← mul_pow]; norm_num) _
  have hpm : (p : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hp0
  have hsp : (-(p : ℂ)) ^ (m + 1) = (-1) ^ (m + 1) * (p : ℂ) ^ (m + 1) := by rw [← mul_pow]; ring
  have hss : ((-1 : ℂ)) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  have hk : ((-1 : ℂ)) ^ (k + 2) = -1 := by rw [hm, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]; simp
  rw [he2, hδ']
  have hαk : al p 1 * G p ^ k = δ * ((-1) ^ (m + 1) * (p : ℂ) ^ (m + 1)) := by
    rw [hαG, ← hsp, ← hGk]; ring
  constructor
  · have h1 := part1 hn
    rw [← M1, hs, hc1, hP _ (q_cases (two_ne hp)), hP _ (Or.inl rfl)] at h1
    have hL : (L p).eval (- c (2 : ZMod p)) = al p 1 := by
      have hL := L_eval hp (e := - q (2 : ZMod p)) (by rw [hq1]; ring)
      rw [hq1, hβ] at hL
      rcases q_cases (two_ne hp) with h2 | h2
      · rw [h2, hβ, neg_neg] at hL
        exact mul_right_cancel₀ hα (by linear_combination -hL)
      · rw [h2, neg_neg, hβ] at hL
        exact mul_right_cancel₀ hα (by linear_combination hL)
    rw [hL, hαk] at h1
    have hfl := fl hp
    exact alE hfl (pow_ne_zero _ (by norm_num)) hpm (pow_ne_zero _ (by norm_num)) hδ2 h1
  · have h2 := part2 hn
    rw [← M2, hs, hP _ (Or.inl rfl), hk, hβ, neg_neg, hαk] at h2
    exact alF (pow_ne_zero _ (by norm_num)) hpm (pow_ne_zero _ (by norm_num)) hδ2 h2

def jac_cast (x : ℤ) : ((jacobiSym x p : ℤ) : ℂ) = c (x : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl

end final
end OMA.A372409

namespace OMA.A372409
open Finset

def a_cast' (k m : ℕ) [Fact (2 * (k + 2) + 1).Prime] (hm : m = k + 1) :
    (((Matrix.of fun i j : Fin m =>
      if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) (2 * (k + 2) + 1)).det : ℤ) : ℂ)
      = M1 (2 * (k + 2) + 1) k := by
  subst hm
  unfold M1
  change (Int.castRingHom ℂ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
  by_cases h : i = 0
  · subst h; simp
  · have h' : ¬ (i.val = 0) := fun h0 => h (Fin.ext h0)
    rw [if_neg h, if_neg h', jac_cast]
    push_cast; rfl

def a_cast (k : ℕ) [Fact (2 * (k + 2) + 1).Prime] :
    ((OMA.S_oeis_a372409.a (k + 2) : ℤ) : ℂ) = M1 (2 * (k + 2) + 1) k :=
  a_cast' k (k + 2 - 1) rfl

def S_cast' (k m : ℕ) [Fact (2 * (k + 2) + 1).Prime] (hm : m = k + 1) :
    (((Matrix.of fun i j : Fin m =>
      if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) (2 * (k + 2) + 1)).det : ℤ) : ℂ)
      = M2 (2 * (k + 2) + 1) k := by
  subst hm
  unfold M2
  change (Int.castRingHom ℂ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
  by_cases h : i = 0
  · subst h; simp
  · have h' : ¬ (i.val = 0) := fun h0 => h (Fin.ext h0)
    rw [if_neg h, if_neg h', jac_cast]
    congr 1; push_cast; ring

end OMA.A372409

theorem OMA.solution : OMA.R_oeis_a372409_R1.H1 := by
  intro n hn hpp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  haveI : Fact (2 * (k + 2) + 1).Prime := ⟨hpp⟩
  have hc := OMA.A372409.a_cast k
  have hh : OMA.S_oeis_a372409.h (2 * (k + 2) + 1) = (OMA.A372409.Hs (2 * (k + 2) + 1)).card := rfl
  rw [hh]
  have h2 : (2 * (k + 2) + 1) % 4 = 1 ∨ (2 * (k + 2) + 1) % 4 = 3 := by omega
  rcases h2 with h4 | h4
  · rw [if_pos h4]
    rw [(OMA.A372409.final_one rfl h4).1] at hc
    apply Int.cast_injective (α := ℂ); rw [hc]; simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  · rw [if_neg (by omega)]
    rw [(OMA.A372409.final_three rfl h4).1] at hc
    apply Int.cast_injective (α := ℂ); rw [hc]; simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
