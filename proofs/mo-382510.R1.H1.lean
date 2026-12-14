import OMAReductions.R_mo_382510_R1

-- Step mo-382510.R1.H1: hypothesis H1 of reduction mo-382510.R1
-- Credit: @MatEE404
-- H1 := the differential squares to zero, and the nonalternating sector P is contracted:
-- D * S + S * D = P and D * P = D for some S.
-- Proof: write D as a sum of one-position raising terms T_i (sign (-1)^(prefix degree)).
-- Raising changes no colors; raising at j shifts the sign at i by one exactly when j < i,
-- so T_i T_j + T_j T_i = 0 and T_i T_i = 0, whence D * D = 0. For S pick, from the color
-- word alone, one equal-color adjacency i0 and lower the degree at i0 with the same sign.
-- Then D S + S D is the identity on bad words (the i0 terms) and the other terms cancel
-- by the same sign shift; on alternating words D and S vanish.

open OMA.S_mo_382510 (Letter Word degree firstColor prefixDegree differential)
open scoped Classical

namespace OMA_mo382510_H1

variable {n : ℕ}

def col (u : Word n) : Fin n → Fin 3 := fun i => (u i).1

def E (u : Word n) (i : Fin n) : Prop :=
  ∃ hi : i.val + 1 < n, (col u i = 0 ↔ col u ⟨i.val + 1, hi⟩ = 0)

def raise (u : Word n) (i : Fin n) : Word n := Function.update u i ((u i).1, true)

def lower (u : Word n) (i : Fin n) : Word n := Function.update u i ((u i).1, false)

def sg (u : Word n) (i : Fin n) : ℚ := (-1 : ℚ) ^ prefixDegree u i

noncomputable def T (i : Fin n) (v u : Word n) : ℚ :=
  if E u i ∧ (u i).2 = false ∧ v = raise u i then sg u i else 0

lemma D_apply (v u : Word n) : differential n v u = ∑ i, T i v u := by
  simp only [differential, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val + 1 < n
  · rw [dif_pos hi]
    try dsimp only
    by_cases h : (u i).2 = false ∧ (firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)) ∧
        v = Function.update u i ((u i).1, true)
    · rw [if_pos h, T, if_pos ⟨⟨hi, h.2.1⟩, h.1, h.2.2⟩]
      rfl
    · rw [if_neg h, T, if_neg]
      rintro ⟨⟨hi', he⟩, h1, h2⟩
      exact h ⟨h1, he, h2⟩
  · rw [dif_neg hi, T, if_neg]
    rintro ⟨⟨hi', _⟩, _⟩
    exact hi hi'

/-! Words after raising or lowering one position. -/

lemma col_update (u : Word n) (k : Fin n) (l : Letter) (hl : l.1 = (u k).1) :
    col (Function.update u k l) = col u := by
  funext m
  by_cases h : m = k
  · subst h
    simp [col, hl]
  · simp [col, Function.update_of_ne h]

lemma E_raise (u : Word n) (k i : Fin n) : E (raise u k) i ↔ E u i := by
  unfold E
  rw [show col (raise u k) = col u from col_update u k _ rfl]

lemma E_lower (u : Word n) (k i : Fin n) : E (lower u k) i ↔ E u i := by
  unfold E
  rw [show col (lower u k) = col u from col_update u k _ rfl]

lemma col_raise (u : Word n) (k : Fin n) : col (raise u k) = col u := col_update u k _ rfl

lemma raise_self_snd (u : Word n) (k : Fin n) : (raise u k k).2 = true := by
  simp [raise]

lemma lower_self_snd (u : Word n) (k : Fin n) : (lower u k k).2 = false := by
  simp [lower]

lemma raise_ne (u : Word n) {m k : Fin n} (h : m ≠ k) : raise u k m = u m := by
  simp [raise, Function.update_of_ne h]

lemma lower_ne (u : Word n) {m k : Fin n} (h : m ≠ k) : lower u k m = u m := by
  simp [lower, Function.update_of_ne h]

lemma raise_lower_self (u : Word n) (k : Fin n) (hb : (u k).2 = true) :
    raise (lower u k) k = u := by
  funext m
  by_cases hm : m = k
  · subst hm
    simp [raise, lower, Prod.ext_iff, hb]
  · rw [raise_ne _ hm, lower_ne _ hm]

lemma lower_raise_self (u : Word n) (k : Fin n) (hb : (u k).2 = false) :
    lower (raise u k) k = u := by
  funext m
  by_cases hm : m = k
  · subst hm
    simp [raise, lower, Prod.ext_iff, hb]
  · rw [lower_ne _ hm, raise_ne _ hm]

lemma raise_lower_comm (u : Word n) {j k : Fin n} (h : j ≠ k) :
    raise (lower u k) j = lower (raise u j) k := by
  funext m
  by_cases hmj : m = j
  · subst hmj
    rw [lower_ne _ h]
    simp [raise, lower, Function.update_of_ne h]
  · by_cases hmk : m = k
    · subst hmk
      rw [raise_ne _ hmj]
      simp [raise, lower, Function.update_of_ne (Ne.symm h)]
    · rw [raise_ne _ hmj, lower_ne _ hmk, lower_ne _ hmk, raise_ne _ hmj]

lemma raise_raise_comm (u : Word n) {i j : Fin n} (h : i ≠ j) :
    raise (raise u j) i = raise (raise u i) j := by
  funext m
  by_cases hmi : m = i
  · subst hmi
    rw [raise_ne _ h]
    simp [raise, Function.update_of_ne h]
  · by_cases hmj : m = j
    · subst hmj
      rw [raise_ne _ hmi]
      simp [raise, Function.update_of_ne (Ne.symm h)]
    · rw [raise_ne _ hmi, raise_ne _ hmj, raise_ne _ hmj, raise_ne _ hmi]

/-! Signs. -/

lemma pd_update (u : Word n) (k i : Fin n) (l : Letter) :
    prefixDegree (Function.update u k l) i + (if k < i then degree (u k) else 0) =
      prefixDegree u i + (if k < i then degree l else 0) := by
  have key : ∀ x : Word n, prefixDegree x i = (if k < i then degree (x k) else 0) +
      ∑ j ∈ Finset.univ.erase k, (if j < i then degree (x j) else 0) := by
    intro x
    exact (Finset.add_sum_erase _ (fun j => if j < i then degree (x j) else 0)
      (Finset.mem_univ k)).symm
  rw [key, key u]
  have hs : ∑ j ∈ Finset.univ.erase k, (if j < i then degree (Function.update u k l j) else 0) =
      ∑ j ∈ Finset.univ.erase k, (if j < i then degree (u j) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self]
  split_ifs <;> omega

lemma sg_update_not (u : Word n) (k i : Fin n) (l : Letter) (h : ¬ k < i) :
    sg (Function.update u k l) i = sg u i := by
  have := pd_update u k i l
  rw [if_neg h, if_neg h] at this
  unfold sg
  rw [show prefixDegree (Function.update u k l) i = prefixDegree u i by omega]

lemma sg_raise_not (u : Word n) (k i : Fin n) (h : ¬ k < i) : sg (raise u k) i = sg u i :=
  sg_update_not u k i _ h

lemma sg_lower_not (u : Word n) (k i : Fin n) (h : ¬ k < i) : sg (lower u k) i = sg u i :=
  sg_update_not u k i _ h

lemma sg_raise_lt (u : Word n) (k i : Fin n) (h : k < i) (hk : (u k).2 = false) :
    sg (raise u k) i = - sg u i := by
  have := pd_update u k i ((u k).1, true)
  rw [if_pos h, if_pos h] at this
  simp [degree, hk] at this
  unfold sg raise
  rw [show prefixDegree (Function.update u k ((u k).1, true)) i = prefixDegree u i + 1 by omega,
    pow_succ]
  ring

lemma sg_lower_lt (u : Word n) (k i : Fin n) (h : k < i) (hk : (u k).2 = true) :
    sg (lower u k) i = - sg u i := by
  have := pd_update u k i ((u k).1, false)
  rw [if_pos h, if_pos h] at this
  simp [degree, hk] at this
  unfold sg lower
  rw [show prefixDegree u i = prefixDegree (Function.update u k ((u k).1, false)) i + 1 by omega,
    pow_succ]
  ring

lemma sg_sq (u : Word n) (i : Fin n) : sg u i * sg u i = 1 := by
  unfold sg
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-! The single terms. -/

lemma T_off (i : Fin n) (u : Word n) {v : Word n} (hv : v ≠ raise u i) : T i v u = 0 := by
  unfold T
  rw [if_neg]
  rintro ⟨_, _, h⟩
  exact hv h

lemma T_raise (i : Fin n) (u : Word n) :
    T i (raise u i) u = if E u i ∧ (u i).2 = false then sg u i else 0 := by
  unfold T
  by_cases h : E u i ∧ (u i).2 = false
  · rw [if_pos ⟨h.1, h.2, rfl⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]

lemma T_zero_of_not (i : Fin n) (v u : Word n) (h : ¬ ∃ j, E u j) : T i v u = 0 := by
  unfold T
  rw [if_neg]
  rintro ⟨hE, _⟩
  exact h ⟨i, hE⟩

noncomputable def G (w u : Word n) (i j : Fin n) : ℚ := ∑ v, T i w v * T j v u

lemma G_eq (w u : Word n) (i j : Fin n) :
    G w u i j = T i w (raise u j) * (if E u j ∧ (u j).2 = false then sg u j else 0) := by
  unfold G
  rw [Finset.sum_eq_single (raise u j)]
  · rw [T_raise]
  · intro v _ hv
    rw [T_off j u hv, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma G_anti (w u : Word n) (i j : Fin n) : G w u i j + G w u j i = 0 := by
  rw [G_eq, G_eq]
  by_cases hij : i = j
  · subst hij
    have h0 : T i w (raise u i) = 0 := by
      unfold T
      rw [if_neg]
      rintro ⟨_, h2, _⟩
      rw [raise_self_snd] at h2
      exact Bool.noConfusion h2
    rw [h0]
    ring
  · have e1 : T i w (raise u j) =
        if E u i ∧ (u i).2 = false ∧ w = raise (raise u i) j then sg (raise u j) i else 0 := by
      unfold T
      rw [E_raise, raise_ne _ hij, raise_raise_comm _ hij]
    have e2 : T j w (raise u i) =
        if E u j ∧ (u j).2 = false ∧ w = raise (raise u i) j then sg (raise u i) j else 0 := by
      unfold T
      rw [E_raise, raise_ne _ (Ne.symm hij)]
    rw [e1, e2]
    by_cases hi : E u i ∧ (u i).2 = false
    · by_cases hj : E u j ∧ (u j).2 = false
      · by_cases hw : w = raise (raise u i) j
        · rw [if_pos ⟨hi.1, hi.2, hw⟩, if_pos hj, if_pos ⟨hj.1, hj.2, hw⟩, if_pos hi]
          rcases lt_or_gt_of_ne hij with h | h
          · rw [sg_raise_not u j i (not_lt.mpr h.le), sg_raise_lt u i j h hi.2]
            ring
          · rw [sg_raise_lt u j i h hj.2, sg_raise_not u i j (not_lt.mpr h.le)]
            ring
        · rw [if_neg (show ¬ (E u i ∧ (u i).2 = false ∧ w = raise (raise u i) j) from
              fun h => hw h.2.2),
            if_neg (show ¬ (E u j ∧ (u j).2 = false ∧ w = raise (raise u i) j) from
              fun h => hw h.2.2)]
          ring
      · rw [if_neg hj, if_neg (show ¬ (E u j ∧ (u j).2 = false ∧ w = raise (raise u i) j) from
            fun h => hj ⟨h.1, h.2.1⟩)]
        ring
    · rw [if_neg (show ¬ (E u i ∧ (u i).2 = false ∧ w = raise (raise u i) j) from
          fun h => hi ⟨h.1, h.2.1⟩), if_neg hi]
      ring

lemma DD (n : ℕ) : differential n * differential n = 0 := by
  ext w u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [D_apply]
  have h1 : ∑ v, (∑ i, T i w v) * (∑ j, T j v u) = ∑ i, ∑ j, G w u i j := by
    unfold G
    calc ∑ v, (∑ i, T i w v) * (∑ j, T j v u) = ∑ v, ∑ i, ∑ j, T i w v * T j v u := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul_sum]
      _ = ∑ i, ∑ v, ∑ j, T i w v * T j v u := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ v, T i w v * T j v u := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1]
  have h2 : (∑ i, ∑ j, G w u i j) + (∑ i, ∑ j, G w u j i) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    exact G_anti w u i j
  have h3 : (∑ i, ∑ j, G w u j i) = ∑ i, ∑ j, G w u i j := Finset.sum_comm
  linarith

/-! The contraction. -/

noncomputable def I (c : Fin n → Fin 3) : Option (Fin n) :=
  if h : ∃ i : Fin n, ∃ hi : i.val + 1 < n, (c i = 0 ↔ c ⟨i.val + 1, hi⟩ = 0) then
    some (Classical.choose h) else none

lemma I_some {u : Word n} {i : Fin n} (h : I (col u) = some i) : E u i := by
  unfold I at h
  by_cases hh : ∃ i : Fin n, ∃ hi : i.val + 1 < n,
      (col u i = 0 ↔ col u ⟨i.val + 1, hi⟩ = 0)
  · rw [dif_pos hh] at h
    cases h
    exact Classical.choose_spec hh
  · rw [dif_neg hh] at h
    cases h

lemma I_none {u : Word n} (h : I (col u) = none) : ¬ ∃ i, E u i := by
  unfold I at h
  by_cases hh : ∃ i : Fin n, ∃ hi : i.val + 1 < n,
      (col u i = 0 ↔ col u ⟨i.val + 1, hi⟩ = 0)
  · rw [dif_pos hh] at h
    cases h
  · exact hh

def Sf : Option (Fin n) → Word n → Word n → ℚ
  | none, _, _ => 0
  | some i, v, u => if (u i).2 = true ∧ v = lower u i then sg u i else 0

noncomputable def Smat (n : ℕ) : Matrix (Word n) (Word n) ℚ := Matrix.of fun v u => Sf (I (col u)) v u

lemma K_eq (w u : Word n) (i0 j : Fin n) :
    T j w (lower u i0) * (if (u i0).2 = true then sg u i0 else 0) +
      Sf (some i0) w (raise u j) * (if E u j ∧ (u j).2 = false then sg u j else 0) =
      if j = i0 then (if E u i0 ∧ w = u then 1 else 0) else 0 := by
  simp only [Sf]
  by_cases hj : j = i0
  · subst hj
    rw [if_pos rfl]
    unfold T
    rw [E_lower, lower_self_snd, raise_self_snd]
    cases hb : (u j).2
    · -- degree false at j
      rw [lower_raise_self u j hb]
      by_cases hE : E u j
      · by_cases hw : w = u
        · simp only [hE, hw, true_and, and_true, if_true]
          simp only [Bool.false_eq_true, if_false, mul_zero, zero_add]
          rw [sg_raise_not u j j (lt_irrefl j), sg_sq]
        · simp [hw]
      · simp [hE]
    · rw [raise_lower_self u j hb]
      by_cases hE : E u j
      · by_cases hw : w = u
        · simp only [hE, hw, true_and, and_true, if_true]
          simp only [Bool.true_eq_false, if_false, mul_zero, add_zero, and_false]
          rw [sg_lower_not u j j (lt_irrefl j), sg_sq]
        · simp [hw]
      · simp [hE]
  · rw [if_neg hj]
    unfold T
    rw [E_lower, lower_ne _ hj, raise_ne _ (Ne.symm hj), raise_lower_comm _ hj]
    cases hb : (u i0).2
    · simp
    · simp only [if_true, true_and]
      by_cases hc : E u j ∧ (u j).2 = false
      · by_cases hw : w = lower (raise u j) i0
        · rw [if_pos ⟨hc.1, hc.2, hw⟩, if_pos hw, if_pos hc]
          rcases lt_or_gt_of_ne hj with h | h
          · rw [sg_lower_not u i0 j (not_lt.mpr h.le), sg_raise_lt u j i0 h hc.2]
            ring
          · rw [sg_lower_lt u i0 j h hb, sg_raise_not u j i0 (not_lt.mpr h.le)]
            ring
        · rw [if_neg (fun h => hw h.2.2), if_neg hw]
          ring
      · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]
        ring

lemma DSSD (w u : Word n) :
    (differential n * Smat n + Smat n * differential n) w u =
      if w = u ∧ ∃ i, E u i then 1 else 0 := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Smat, Matrix.of_apply]
  cases hI : I (col u) with
  | none =>
    have hne := I_none hI
    rw [if_neg (fun h => hne h.2)]
    have hT : ∀ i v, T i v u = 0 := fun i v => T_zero_of_not i v u hne
    simp [D_apply, hT, Sf]
  | some i0 =>
    have hE0 : E u i0 := I_some hI
    have hex : ∃ i, E u i := ⟨i0, hE0⟩
    have hA : ∑ v, differential n w v * Sf (some i0) v u =
        differential n w (lower u i0) * (if (u i0).2 = true then sg u i0 else 0) := by
      rw [Finset.sum_eq_single (lower u i0)]
      · simp only [Sf]
        by_cases hb : (u i0).2 = true <;> simp [hb]
      · intro v _ hv
        simp only [Sf]
        rw [if_neg (fun h => hv h.2), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hB : ∑ v, Sf (I (col v)) w v * differential n v u =
        ∑ j, Sf (some i0) w (raise u j) * (if E u j ∧ (u j).2 = false then sg u j else 0) := by
      simp only [D_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (raise u j)]
      · rw [T_raise, col_raise, hI]
      · intro v _ hv
        rw [T_off j u hv, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hA, hB, D_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [K_eq]
    rw [Finset.sum_ite_eq' Finset.univ i0]
    simp [hE0, hex]

lemma DP (n : ℕ) (v u : Word n) :
    differential n v u * (if ∃ i, E u i then (1 : ℚ) else 0) = differential n v u := by
  by_cases h : ∃ i, E u i
  · rw [if_pos h, mul_one]
  · rw [if_neg h, mul_zero, D_apply]
    simp [T_zero_of_not _ _ _ h]

end OMA_mo382510_H1

open OMA_mo382510_H1 in
theorem OMA.solution : OMA.R_mo_382510_R1.H1 := by
  intro n bad P
  have hbad : ∀ u, bad u ↔ ∃ i, E u i := fun u => Iff.rfl
  refine ⟨DD n, Smat n, ?_, ?_⟩
  · ext w u
    rw [DSSD]
    simp only [P, Matrix.diagonal_apply]
    by_cases hw : w = u
    · subst hw
      by_cases hb : bad w
      · rw [if_pos ⟨rfl, (hbad w).mp hb⟩, if_pos rfl, if_pos hb]
      · rw [if_neg (fun h => hb ((hbad w).mpr h.2)), if_pos rfl, if_neg hb]
    · rw [if_neg (fun h => hw h.1), if_neg hw]
  · ext v u
    rw [Matrix.mul_diagonal]
    by_cases hb : bad u
    · rw [if_pos hb, mul_one]
    · rw [if_neg hb, mul_zero, D_apply]
      simp [T_zero_of_not _ _ _ (fun h => hb ((hbad u).mpr h))]
