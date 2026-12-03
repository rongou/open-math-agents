import OMAStatements.S_oeis_a302392
import Mathlib

namespace OMA.S_oeis_a302392

open PowerSeries in
section
end

def nest : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, N, _, w => if N = 0 then w [] else 0
  | m+1, N, c, w => ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l))

lemma nest_zero (N c : ℕ) (w : List ℕ → ℤ) : nest 0 N c w = if N = 0 then w [] else 0 := rfl
lemma nest_succ (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_cong : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    (∀ l : List ℕ, l.length = m → l.sum = N → (∀ x ∈ l, c ≤ x) → w l = w' l) →
    nest m N c w = nest m N c w'
  | 0, N, c, w, w', h => by
    unfold nest
    by_cases hN : N = 0
    · simp only [hN, if_true]; exact h [] rfl (by simp [hN]) (by simp)
    · simp [hN]
  | m+1, N, c, w, w', h => by
    unfold nest
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Icc] at hx
    apply nest_cong
    intro l hl hs hge
    apply h
    · simp [hl]
    · have : x ≤ N := le_trans hx.2 (Nat.div_le_self _ _)
      simp [hs]; omega
    · intro y hy
      simp at hy
      rcases hy with rfl | hy
      · exact hx.1
      · exact le_trans hx.1 (hge y hy)

lemma nest_add : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    nest m N c (fun l => w l + w' l) = nest m N c w + nest m N c w'
  | 0, N, c, w, w' => by unfold nest; split_ifs <;> simp
  | m+1, N, c, w, w' => by
    unfold nest
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_add m _ _ _ _

lemma nest_smul : ∀ (m N c : ℕ) (r : ℤ) (w : List ℕ → ℤ),
    nest m N c (fun l => r * w l) = r * nest m N c w
  | 0, N, c, r, w => by unfold nest; split_ifs <;> simp
  | m+1, N, c, r, w => by
    unfold nest
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_smul m _ _ _ _

lemma nest_sub (m N c : ℕ) (w w' : List ℕ → ℤ) :
    nest m N c (fun l => w l - w' l) = nest m N c w - nest m N c w' := by
  have e : (fun l => w l - w' l) = fun l => w l + (-1) * w' l := by funext l; ring
  rw [e, nest_add, nest_smul]; ring

lemma nest_vanish : ∀ (m N c : ℕ) (w : List ℕ → ℤ), 1 ≤ c → N < m → nest m N c w = 0
  | 0, N, c, w, _, h => by omega
  | m+1, N, c, w, hc, h => by
    unfold nest
    have : N / (m+1) = 0 := Nat.div_eq_of_lt h
    rw [this]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega

lemma nest_split (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = nest (m+1) N (c+1) w +
      (if c ≤ N / (m+1) then nest m (N - c) c (fun l => w (c :: l)) else 0) := by
  by_cases h : c ≤ N / (m+1)
  · have e : Finset.Icc c (N / (m+1)) = insert c (Finset.Icc (c+1) (N / (m+1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [nest_succ, nest_succ m N (c+1), e, Finset.sum_insert (by simp)]
    simp only [h, if_true]; ring
  · have e1 : Finset.Icc c (N / (m+1)) = ∅ := by ext x; simp; omega
    have e2 : Finset.Icc (c+1) (N / (m+1)) = ∅ := by ext x; simp; omega
    rw [nest_succ, nest_succ m N (c+1), e1, e2]; simp [h]

lemma sum_Icc_shift (c b : ℕ) (hb : 1 ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc (c+1) b, f x = ∑ y ∈ Finset.Icc c (b-1), f (y+1) := by
  apply Finset.sum_nbij' (fun x => x - 1) (fun y => y + 1)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro y hy; simp
  · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega

lemma nest_shift : ∀ (m N c : ℕ) (w : List ℕ → ℤ),
    nest (m+1) N (c+1) w =
      (if m+1 ≤ N then nest (m+1) (N - (m+1)) c (fun l => w (l.map Nat.succ)) else 0)
  | m, N, c, w => by
    by_cases hN : m + 1 ≤ N
    · simp only [hN, if_true]
      have hb : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hb2 : (N - (m+1)) / (m+1) = N / (m+1) - 1 := by
        have : N = (N - (m+1)) + (m+1) := by omega
        conv_rhs => rw [this]
        rw [Nat.add_div_right _ (by omega)]; simp
      rw [nest_succ, nest_succ, sum_Icc_shift _ _ hb, hb2]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hy2 : (y+1) * (m+1) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
      cases m with
      | zero =>
        simp only [nest_zero]
        have : N - (y+1) = 0 ↔ N - 1 - y = 0 := by omega
        simp only [this]
        simp
      | succ m' =>
        rw [nest_shift m' (N - (y+1)) y]
        have h0 : y + 1 + (m'+1) ≤ N := by nlinarith
        have h1 : m' + 1 ≤ N - (y+1) := by omega
        simp only [h1, if_true]
        have e : N - (y+1) - (m'+1) = N - (m'+1+1) - y := by omega
        rw [e]
        apply nest_cong
        intro l _ _ _
        simp
    · have : N / (m+1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hN, if_false]
      rw [nest_succ, this]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Icc] at hx
      omega

lemma nest_step (m N : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N 1 w = if m+1 ≤ N then
      nest (m+1) (N - (m+1)) 1 (fun l => w (l.map Nat.succ)) + nest m (N - 1) 1 (fun l => w (1 :: l))
      else 0 := by
  rw [nest_split, nest_shift]
  by_cases h : m + 1 ≤ N
  · have h2 : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    simp [h, h2]
  · have h2 : ¬ 1 ≤ N / (m+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    simp [h, h2]

lemma nest_one (N c : ℕ) (w : List ℕ → ℤ) : nest 1 N c w = if c ≤ N then w [N] else 0 := by
  rw [nest_succ]
  simp only [Nat.div_one, nest_zero]
  by_cases h : c ≤ N
  · rw [Finset.sum_eq_single N]
    · simp [h]
    · intro b hb hne
      have : N - b ≠ 0 := by simp at hb; omega
      simp [this]
    · intro hN; simp at hN; omega
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      simp at hx; omega

lemma nest_succ2 (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+2) N c w = ∑ x ∈ Finset.Icc c (N / (m+2)), nest (m+1) (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_const (m N c : ℕ) (r : ℤ) : nest m N c (fun _ => r) = r * nest m N c (fun _ => 1) := by
  have := nest_smul m N c r (fun _ => 1)
  simpa using this

def wO (l : List ℕ) : ℤ := (l.map (fun x => ((x % 2 : ℕ) : ℤ))).sum
def sP (m N : ℕ) : ℤ := nest m N 1 (fun _ => 1)
def sO (m N : ℕ) : ℤ := nest m N 1 wO
lemma sP_vanish (m N : ℕ) (h : N < m) : sP m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sO_vanish (m N : ℕ) (h : N < m) : sO m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma wO_map_succ (l : List ℕ) : wO (l.map Nat.succ) = (l.length : ℤ) - wO l := by
  induction l with
  | nil => simp [wO]
  | cons x l ih =>
    simp only [wO, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    have : ((Nat.succ x % 2 : ℕ) : ℤ) = 1 - ((x % 2 : ℕ) : ℤ) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
    rw [this]; push_cast; ring

lemma wO_cons (x : ℕ) (l : List ℕ) : wO (x :: l) = ((x % 2 : ℕ) : ℤ) + wO l := by
  simp [wO]

lemma sP_succ (m N : ℕ) : sP (m+1) N =
    if m+1 ≤ N then sP (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sP; rw [nest_step]

lemma sO_succ (m N : ℕ) : sO (m+1) N =
    if m+1 ≤ N then ((m:ℤ)+1) * sP (m+1) (N-(m+1)) - sO (m+1) (N-(m+1)) + sP m (N-1) + sO m (N-1)
    else 0 := by
  unfold sO; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wO (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => ((m:ℤ)+1) * 1 - wO l) := by
      apply nest_cong; intro l hl _ _
      rw [wO_map_succ, hl]; push_cast; ring
    have e2 : nest m (N-1) 1 (fun l => wO (1 :: l)) = nest m (N-1) 1 (fun l => 1 + wO l) := by
      apply nest_cong; intro l _ _ _
      rw [wO_cons]; simp
    rw [e1, e2, nest_sub, nest_add, nest_const]
    unfold sP; simp only [mul_one]; ring
  · rfl

open PowerSeries

lemma ps_step (F H G : ℕ → ℤ) (m : ℕ) (hG : ∀ N, N < m → G N = 0)
    (h : ∀ N, F N = if m+1 ≤ N then H (N-(m+1)) + G (N-1) else 0) :
    mk F = X^(m+1) * mk H + X * mk G := by
  ext N
  rw [coeff_mk, map_add, coeff_X_pow_mul', coeff_mk, h N]
  rcases N with _ | N
  · simp
  · rw [coeff_succ_X_mul, coeff_mk]
    by_cases hN : m + 1 ≤ N + 1
    · simp [hN]
    · simp only [hN, if_false, zero_add]
      rw [hG N (by omega)]

lemma mk_add (u v : ℕ → ℤ) : mk (fun n => u n + v n) = mk u + mk v := by
  ext n; simp [coeff_mk]

lemma coeff_zmul (c : ℤ) (φ : ℤ⟦X⟧) (n : ℕ) : coeff n ((c : ℤ⟦X⟧) * φ) = c * coeff n φ := by
  rw [← map_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul]; simp

lemma mk_zmul (c : ℤ) (u : ℕ → ℤ) : mk (fun n => c * u n) = (c : ℤ⟦X⟧) * mk u := by
  ext n; rw [coeff_zmul]; simp [coeff_mk]

lemma ps_ne_zero (D : ℤ⟦X⟧) (h : constantCoeff D = 1) : D ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma mkP0 : mk (sP 0) = 1 := by
  ext n; simp only [coeff_mk, sP, nest_zero, coeff_one]

lemma mkZ0 (w : List ℕ → ℤ) (hw : w [] = 0) : mk (fun N => nest 0 N 1 w) = 0 := by
  ext n; simp only [coeff_mk, nest_zero, map_zero]
  by_cases h : n = 0 <;> simp [h, hw]

lemma mkO0 : mk (sO 0) = 0 := mkZ0 wO (by simp [wO])
lemma rel_O1 : mk (sO 1) = X^1 * (((-1:ℤ):ℤ⟦X⟧) * mk (sO 1) + ((1:ℤ):ℤ⟦X⟧) * mk (sP 1)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 0) + ((1:ℤ):ℤ⟦X⟧) * mk (sO 0)) := by
  have h := ps_step (sO 1) (fun N => (-1:ℤ) * sO 1 N + (1:ℤ) * sP 1 N) (fun N => (1:ℤ) * sP 0 N + (1:ℤ) * sO 0 N) 0
    (fun N hN => by simp only [sP_vanish 0 N hN, sO_vanish 0 N hN, mul_zero, add_zero])
    (fun N => by rw [sO_succ 0 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_O2 : mk (sO 2) = X^2 * (((-1:ℤ):ℤ⟦X⟧) * mk (sO 2) + ((2:ℤ):ℤ⟦X⟧) * mk (sP 2)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 1) + ((1:ℤ):ℤ⟦X⟧) * mk (sO 1)) := by
  have h := ps_step (sO 2) (fun N => (-1:ℤ) * sO 2 N + (2:ℤ) * sP 2 N) (fun N => (1:ℤ) * sP 1 N + (1:ℤ) * sO 1 N) 1
    (fun N hN => by simp only [sP_vanish 1 N hN, sO_vanish 1 N hN, mul_zero, add_zero])
    (fun N => by rw [sO_succ 1 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_O3 : mk (sO 3) = X^3 * (((-1:ℤ):ℤ⟦X⟧) * mk (sO 3) + ((3:ℤ):ℤ⟦X⟧) * mk (sP 3)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 2) + ((1:ℤ):ℤ⟦X⟧) * mk (sO 2)) := by
  have h := ps_step (sO 3) (fun N => (-1:ℤ) * sO 3 N + (3:ℤ) * sP 3 N) (fun N => (1:ℤ) * sP 2 N + (1:ℤ) * sO 2 N) 2
    (fun N hN => by simp only [sP_vanish 2 N hN, sO_vanish 2 N hN, mul_zero, add_zero])
    (fun N => by rw [sO_succ 2 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P1 : mk (sP 1) = X^1 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 1)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 0)) := by
  have h := ps_step (sP 1) (fun N => (1:ℤ) * sP 1 N) (fun N => (1:ℤ) * sP 0 N) 0
    (fun N hN => by simp only [sP_vanish 0 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 0 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P2 : mk (sP 2) = X^2 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 2)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 1)) := by
  have h := ps_step (sP 2) (fun N => (1:ℤ) * sP 2 N) (fun N => (1:ℤ) * sP 1 N) 1
    (fun N hN => by simp only [sP_vanish 1 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 1 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P3 : mk (sP 3) = X^3 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 3)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 2)) := by
  have h := ps_step (sP 3) (fun N => (1:ℤ) * sP 3 N) (fun N => (1:ℤ) * sP 2 N) 2
    (fun N hN => by simp only [sP_vanish 2 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 2 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

def bseq : ℕ → ℤ := fun N => (1:ℤ) * sO 3 N
lemma aeq (n : ℕ) : (a n : ℤ) = bseq (3*n) := by
  simp only [bseq, sO, one_mul, a, nest_succ2, nest_one, Nat.cast_sum, zero_add, Nat.reduceAdd]
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v0 hv0 => ?_)
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v1 hv1 => ?_)
  simp only [Finset.mem_Icc] at hv0 hv1
  rw [if_pos (by omega)]
  simp [wO]; omega

theorem keyB : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^4 + X^5 + (-1:ℤ⟦X⟧) * X^6 + X^7 + X^10 + (-1:ℤ⟦X⟧) * X^11) * mk bseq = ((3:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + (2:ℤ⟦X⟧) * X^5 + X^7 + X^8) := by
  have hD_P0 : (1:ℤ⟦X⟧) * mk (sP 0) = 1 := by rw [mkP0]; ring
  have hD_P1 : (1 + (-1:ℤ⟦X⟧) * X) * mk (sP 1) = (X) := by
    linear_combination (1) * rel_P1 + (X) * hD_P0
  have hD_P2 : ((-1:ℤ⟦X⟧) + X + X^2 + (-1:ℤ⟦X⟧) * X^3) * mk (sP 2) = ((-1:ℤ⟦X⟧) * X^2) := by
    linear_combination ((-1:ℤ⟦X⟧) + X) * rel_P2 + ((-1:ℤ⟦X⟧) * X) * hD_P1
  have hD_P3 : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^4 + X^5 + (-1:ℤ⟦X⟧) * X^6) * mk (sP 3) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^3) * rel_P3 + ((-1:ℤ⟦X⟧) * X) * hD_P2
  have hD_O0 : (1:ℤ⟦X⟧) * mk (sO 0) = 0 := by rw [mkO0]; ring
  have hD_O1 : ((-1:ℤ⟦X⟧) + X^2) * mk (sO 1) = ((-1:ℤ⟦X⟧) * X) := by
    linear_combination ((-1:ℤ⟦X⟧) + X) * rel_O1 + ((-1:ℤ⟦X⟧) * X) * hD_P1 + ((-1:ℤ⟦X⟧) * X + X^2) * hD_P0 + ((-1:ℤ⟦X⟧) * X + X^2) * hD_O0
  have hD_O2 : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^4 + X^5) * mk (sO 2) = ((2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^4) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^3) * rel_O2 + ((-2:ℤ⟦X⟧) * X^2) * hD_P2 + (X + (-1:ℤ⟦X⟧) * X^3) * hD_P1 + ((-1:ℤ⟦X⟧) * X + X^2) * hD_O1
  have hD_O3 : ((-1:ℤ⟦X⟧) + X + X^4 + (-1:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^10 + X^11) * mk (sO 3) = ((-3:ℤ⟦X⟧) * X^3 + X^4 + (-2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^8) := by
    linear_combination ((-1:ℤ⟦X⟧) + X + X^3 + (-1:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7 + X^8) * rel_O3 + ((-3:ℤ⟦X⟧) * X^3 + (-3:ℤ⟦X⟧) * X^5) * hD_P3 + (X + X^3 + (-1:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^6) * hD_P2 + ((-1:ℤ⟦X⟧) * X + X^4) * hD_O2
  have hb : mk bseq = ((1:ℤ):ℤ⟦X⟧) * mk (sO 3) := by
    unfold bseq
    simp only [mk_add, mk_zmul]
  rw [hb]
  linear_combination (1:ℤ) * (((-1:ℤ⟦X⟧))) * hD_O3
theorem keyQ : (1 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^6 + X^9 + (-1:ℤ⟦X⟧) * X^12 + X^15 + X^18 + (-1:ℤ⟦X⟧) * X^21) * mk bseq = ((3:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^4 + (4:ℤ⟦X⟧) * X^5 + X^6 + (6:ℤ⟦X⟧) * X^7 + (4:ℤ⟦X⟧) * X^8 + (6:ℤ⟦X⟧) * X^9 + (2:ℤ⟦X⟧) * X^10 + (6:ℤ⟦X⟧) * X^11 + (4:ℤ⟦X⟧) * X^12 + (6:ℤ⟦X⟧) * X^13 + (2:ℤ⟦X⟧) * X^14 + (3:ℤ⟦X⟧) * X^15 + (2:ℤ⟦X⟧) * X^16 + (2:ℤ⟦X⟧) * X^17 + X^18) := by
  apply mul_left_cancel₀ (ps_ne_zero ((1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^4 + X^5 + (-1:ℤ⟦X⟧) * X^6 + X^7 + X^10 + (-1:ℤ⟦X⟧) * X^11)) (by simp))
  linear_combination ((1 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^6 + X^9 + (-1:ℤ⟦X⟧) * X^12 + X^15 + X^18 + (-1:ℤ⟦X⟧) * X^21)) * keyB
theorem keyQ' : mk bseq - ((1:ℤ):ℤ⟦X⟧) * (X^3 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^6 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^9 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^12 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^15 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^18 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^21 * mk bseq) = (((3:ℤ):ℤ⟦X⟧) * X^3 + ((2:ℤ):ℤ⟦X⟧) * X^4 + ((4:ℤ):ℤ⟦X⟧) * X^5 + ((1:ℤ):ℤ⟦X⟧) * X^6 + ((6:ℤ):ℤ⟦X⟧) * X^7 + ((4:ℤ):ℤ⟦X⟧) * X^8 + ((6:ℤ):ℤ⟦X⟧) * X^9 + ((2:ℤ):ℤ⟦X⟧) * X^10 + ((6:ℤ):ℤ⟦X⟧) * X^11 + ((4:ℤ):ℤ⟦X⟧) * X^12 + ((6:ℤ):ℤ⟦X⟧) * X^13 + ((2:ℤ):ℤ⟦X⟧) * X^14 + ((3:ℤ):ℤ⟦X⟧) * X^15 + ((2:ℤ):ℤ⟦X⟧) * X^16 + ((2:ℤ):ℤ⟦X⟧) * X^17 + ((1:ℤ):ℤ⟦X⟧) * X^18) := by
  linear_combination keyQ
theorem key (n : ℕ) (hn : 7 < n) : (a n : ℤ) = (1:ℤ) * (a (n - 1) : ℤ) + (1:ℤ) * (a (n - 2) : ℤ) + (-1:ℤ) * (a (n - 3) : ℤ) + (1:ℤ) * (a (n - 4) : ℤ) + (-1:ℤ) * (a (n - 5) : ℤ) + (-1:ℤ) * (a (n - 6) : ℤ) + (1:ℤ) * (a (n - 7) : ℤ) := by
  have h := congrArg (coeff (3*n)) keyQ'
  simp only [map_sub, map_add, coeff_zmul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, if_pos (show 3 ≤ 3*n by omega), if_pos (show 6 ≤ 3*n by omega), if_pos (show 9 ≤ 3*n by omega), if_pos (show 12 ≤ 3*n by omega), if_pos (show 15 ≤ 3*n by omega), if_pos (show 18 ≤ 3*n by omega), if_pos (show 21 ≤ 3*n by omega), if_neg (show 3*n ≠ 3 from by omega), if_neg (show 3*n ≠ 4 from by omega), if_neg (show 3*n ≠ 5 from by omega), if_neg (show 3*n ≠ 6 from by omega), if_neg (show 3*n ≠ 7 from by omega), if_neg (show 3*n ≠ 8 from by omega), if_neg (show 3*n ≠ 9 from by omega), if_neg (show 3*n ≠ 10 from by omega), if_neg (show 3*n ≠ 11 from by omega), if_neg (show 3*n ≠ 12 from by omega), if_neg (show 3*n ≠ 13 from by omega), if_neg (show 3*n ≠ 14 from by omega), if_neg (show 3*n ≠ 15 from by omega), if_neg (show 3*n ≠ 16 from by omega), if_neg (show 3*n ≠ 17 from by omega), if_neg (show 3*n ≠ 18 from by omega), mul_zero, add_zero, sub_zero] at h
  have e0 : bseq (3*n) = (a n : ℤ) := (aeq n).symm
  have e1 : bseq (3*n - 3) = (a (n - 1) : ℤ) := by rw [aeq (n - 1)] <;> (try (congr 1; omega))
  have e2 : bseq (3*n - 6) = (a (n - 2) : ℤ) := by rw [aeq (n - 2)] <;> (try (congr 1; omega))
  have e3 : bseq (3*n - 9) = (a (n - 3) : ℤ) := by rw [aeq (n - 3)] <;> (try (congr 1; omega))
  have e4 : bseq (3*n - 12) = (a (n - 4) : ℤ) := by rw [aeq (n - 4)] <;> (try (congr 1; omega))
  have e5 : bseq (3*n - 15) = (a (n - 5) : ℤ) := by rw [aeq (n - 5)] <;> (try (congr 1; omega))
  have e6 : bseq (3*n - 18) = (a (n - 6) : ℤ) := by rw [aeq (n - 6)] <;> (try (congr 1; omega))
  have e7 : bseq (3*n - 21) = (a (n - 7) : ℤ) := by rw [aeq (n - 7)] <;> (try (congr 1; omega))
  rw [e0] at h
  rw [e1] at h
  rw [e2] at h
  rw [e3] at h
  rw [e4] at h
  rw [e5] at h
  rw [e6] at h
  rw [e7] at h
  linarith

end OMA.S_oeis_a302392

theorem OMA.solution : type_of% @OMA.S_oeis_a302392.main := by
  intro n hn
  have := OMA.S_oeis_a302392.key n hn
  linarith
