import OMAStatements.S_mo_289891
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

open OMA.S_mo_289891
open scoped BigOperators

namespace OMA.P_mo_289891

private theorem bump_comm {n : ℕ} (i j : Fin n) (e : Fin n → ℕ) :
    bumpIdx j (bumpIdx i e) = bumpIdx i (bumpIdx j e) := by
  funext k
  simp only [bumpIdx]
  split_ifs <;> rfl

private theorem mixed {n : ℕ} (H : FPS n) (i j : Fin n) :
    dQ i (dP j H) = dP j (dQ i H) := by
  funext q p
  unfold dQ dP
  ring

private theorem qq {n : ℕ} (H : FPS n) (i j : Fin n) :
    dQ i (dQ j H) = dQ j (dQ i H) := by
  by_cases hij : i = j
  · subst j
    rfl
  funext q p
  simp only [dQ, bump_comm i j q, bumpIdx, if_neg hij, if_neg (Ne.symm hij)]
  ring

private theorem pp {n : ℕ} (H : FPS n) (i j : Fin n) :
    dP i (dP j H) = dP j (dP i H) := by
  let G : FPS n := fun q p => H p q
  funext q p
  exact congrFun (congrFun (qq G i j) p) q

private theorem ham_closed {n : ℕ} (H : FPS n) :
    isSymplecticClosed (hamVF H).1 (hamVF H).2 := by
  refine ⟨?_, fun i j => pp H j i, ?_⟩
  · intro i j
    funext q p
    simpa only [hamVF, dQ, mul_neg] using
      congrArg Neg.neg (congrFun (congrFun (qq H j i) q) p)
  · intro i j q p
    have h := congrFun (congrFun (mixed H j i) q) p
    simp only [dP] at h
    simp only [hamVF, dP, mul_neg, h, add_neg_cancel]

private theorem sum_eq (n : ℕ) (f : Fin n → ℚ) :
    finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, Fin.sum_univ_succ, ih]

private theorem closed_div {n : ℕ} (A B : Fin n → FPS n)
    (h : isSymplecticClosed A B) (q p : Fin n → ℕ) : divVF A B q p = 0 := by
  simp [divVF, sum_eq, fun i => h.2.2 i i q p]

private def idx (k : ℕ) : Fin 1 → ℕ := fun _ => k

private theorem idx_eta (e : Fin 1 → ℕ) : idx (e 0) = e := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rfl

private theorem idx_bump (k : ℕ) : bumpIdx 0 (idx k) = idx (k + 1) := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [bumpIdx, idx, hi]

private def primitive (A B : Fin 1 → FPS 1) : FPS 1 := fun q p =>
  match p 0 with
  | k + 1 => A 0 q (idx k) / ((k + 1 : ℕ) : ℚ)
  | 0 => match q 0 with
    | k + 1 => -B 0 (idx k) (idx 0) / ((k + 1 : ℕ) : ℚ)
    | 0 => 0

private theorem ham_primitive (A B : Fin 1 → FPS 1)
    (h : isSymplecticClosed A B) : hamVF (primitive A B) = (A, B) := by
  apply Prod.ext
  · funext i q p
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [← idx_eta p]
    simp only [hamVF, dP, idx_bump, primitive, idx]
    have hp : (((p 0 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    rw [mul_comm, div_mul_cancel₀ _ hp]
  · funext i q p
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    generalize hq : q 0 = a
    generalize hp : p 0 = b
    rw [← idx_eta q, ← idx_eta p, hq, hp]
    have ha : (((a + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    cases b with
    | zero =>
      simp only [hamVF, dQ, idx_bump, primitive, idx]
      rw [mul_comm, div_mul_cancel₀ _ ha, neg_neg]
    | succ b =>
      have hb : (((b + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      have hm := h.2.2 0 0 (idx a) (idx b)
      simp only [dQ, dP, idx_bump, idx] at hm
      simp only [hamVF, dQ, idx_bump, primitive, idx]
      rw [← mul_div_assoc, ← neg_div, div_eq_iff hb]
      rw [mul_comm (B 0 _ _)]
      exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hm)).symm

private theorem bump_eq {n : ℕ} (i : Fin n) (q r : Fin n → ℕ) :
    bumpIdx i q = bumpIdx i r ↔ q = r := by
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    by_cases e : j = i <;> simpa [bumpIdx, e] using hj
  · rintro rfl
    rfl

private theorem var_diag {n : ℕ} (i : Fin n) (q p : Fin n → ℕ) :
    dQ i (varQ i) q p = (if q = (fun _ => 0) ∧ p = (fun _ => 0) then 1 else 0) := by
  classical
  by_cases h : q = (fun _ => 0) ∧ p = (fun _ => 0)
  · simp [dQ, varQ, h.1, h.2]
  · simp [dQ, varQ, bump_eq, h]

private theorem counter_at (n : ℕ) (hn : 2 ≤ n) (q p : Fin n → ℕ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let c : ℚ := if q = (fun _ => 0) ∧ p = (fun _ => 0) then 1 else 0
    ∀ i, dQ i ((counterVF n hn).1 i) q p + dP i ((counterVF n hn).2 i) q p =
      (if i = i₀ then c else 0) - (if i = i₁ then c else 0) := by
  classical
  intro i₀ i₁ c i
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; contradiction
  change dQ i (if i = i₀ then varQ i₀ else if i = i₁ then
    fun q p => -varQ i₁ q p else fun _ _ => 0) q p + dP i (fun _ _ => 0) q p = _
  by_cases h₀ : i = i₀
  · subst i
    simp [hne, dP, var_diag, c]
  by_cases h₁ : i = i₁
  · subst i
    simp only [h₀, if_false, if_true, dP, mul_zero, add_zero, zero_sub, dQ, mul_neg]
    exact congrArg Neg.neg (var_diag i₁ q p)
  · simp [h₀, h₁, dP, dQ]

end OMA.P_mo_289891

open OMA.P_mo_289891

theorem OMA.solution : type_of% @OMA.S_mo_289891.main := by
  classical
  refine ⟨fun n H => ⟨mixed H, qq H, pp H, ham_closed H, closed_div _ _ (ham_closed H)⟩,
    fun _ => closed_div, ?_, ?_, ?_⟩
  · intro A B
    have iff_closed : (∀ q p, divVF A B q p = 0) ↔ isSymplecticClosed A B := by
      refine ⟨fun h => ⟨?_, ?_, ?_⟩, closed_div A B⟩
      · intro i j
        rw [Subsingleton.elim i j]
      · intro i j
        rw [Subsingleton.elim i j]
      · intro i j q p
        rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
        simpa [divVF, finSumQ] using h q p
    refine ⟨iff_closed, fun h => ⟨primitive A B, ham_primitive A B (iff_closed.mp h)⟩, ?_⟩
    rintro ⟨H, hH⟩
    have hc := ham_closed H
    rw [hH] at hc
    exact iff_closed.mpr hc
  · intro n hn
    let i₀ : Fin n := ⟨0, by omega⟩
    have hnc : ¬ isSymplecticClosed (counterVF n hn).1 (counterVF n hn).2 := by
      intro h
      have hz := h.2.2 i₀ i₀ (fun _ => 0) (fun _ => 0)
      rw [counter_at] at hz
      norm_num [i₀, Fin.ext_iff] at hz
    refine ⟨?_, hnc, ?_⟩
    · intro q p
      simp only [divVF, sum_eq, counter_at, Finset.sum_sub_distrib]
      simp
    · intro H hH
      apply hnc
      rw [← hH]
      exact ham_closed H
  · intro L H hL periodic affine
    have h := affine 0 L 0
    rw [periodic, sub_self] at h
    exact hL (neg_eq_zero.mp h.symm)
