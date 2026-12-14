import OMAStatements.S_mo_115633
import Mathlib

open OMA.S_mo_115633

namespace OMA.P_mo_115633

def A (P : FPS4) : FPS4 := fun i j k l => P (i+3) j k l
def B (P : FPS4) : FPS4 := fun i j k l => if i < 3 then P i (j+3) k l else 0
def C (P : FPS4) : FPS4 := fun i j k l => if i < 3 ∧ j < 3 then P i j (k+3) l else 0
def D (P : FPS4) : FPS4 := fun i j k l => if i < 3 ∧ j < 3 ∧ k < 3 then P i j k (l+3) else 0
def E (P : FPS4) : FPS4 := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then P 2 2 2 l else 0

def recover (P : FPS4) (i j k l : ℕ) : ℚ :=
  P i j k l
  - (if 1 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k then recover P (i-1+3) (j-2) (k-2) l else 0) / 2
  + (if 2 ≤ i ∧ 1 ≤ j ∧ 2 ≤ k ∧ i-2 < 3 then recover P (i-2) (j-1+3) (k-2) l else 0) / 2
  - (if 2 ≤ i ∧ 2 ≤ j ∧ 1 ≤ k ∧ i-2 < 3 ∧ j-2 < 3
     then recover P (i-2) (j-2) (k-1+3) l else 0) / 2
termination_by i+j+k
decreasing_by all_goals omega

theorem small (P : FPS4) (i j k l : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3) (hl : l < 3)
    (hne : ¬ (i = 2 ∧ j = 2 ∧ k = 2)) (h : ∀ x, proj78 P x = 0) :
    recover P i j k l = 0 := by
  have hx := h ⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩), hne⟩
  change (if i = 1 ∧ j = 2 ∧ k = 2 then _ else if i = 2 ∧ j = 1 ∧ k = 2 then _
    else if i = 2 ∧ j = 2 ∧ k = 1 then _ else _) = 0 at hx
  have hA : recover P 3 0 0 l = P 3 0 0 l := by rw [recover]; simp
  have hB : recover P 0 3 0 l = P 0 3 0 l := by rw [recover]; simp
  have hC : recover P 0 0 3 l = P 0 0 3 l := by rw [recover]; simp
  interval_cases i <;> interval_cases j <;> interval_cases k
  all_goals first
    | contradiction
    | rw [recover.eq_1]
      norm_num [hA,hB,hC] at hx ⊢
      linarith only [hx]

theorem f4kernel (P : FPS4) : InTjurinaF4 P ↔ ∀ idx, proj81 P idx = 0 := by
  constructor
  · rintro ⟨q0,q1,q2,q3,q4,rfl⟩ ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩
    simp [proj81, mulF4, fpsAdd, fpsSmul, mulMonom, show ¬ 3 ≤ i by omega,
      show ¬ 3 ≤ j by omega, show ¬ 3 ≤ k by omega, show ¬ 3 ≤ l by omega,
      show ¬ 4 ≤ i by omega, show ¬ 4 ≤ j by omega, show ¬ 4 ≤ k by omega, show ¬ 4 ≤ l by omega]
  · intro h
    refine ⟨0, fun i j k l => A P i j k l / 4, fun i j k l => B P i j k l / -4,
      fun i j k l => C P i j k l / 4, fun i j k l => D P i j k l / -4, ?_⟩
    funext i j k l
    have hii : i < 3 ↔ ¬ 3 ≤ i := by omega
    have hjj : j < 3 ↔ ¬ 3 ≤ j := by omega
    have hkk : k < 3 ↔ ¬ 3 ≤ k := by omega
    simp only [mulF4, fpsAdd, fpsSmul, mulMonom, A, B, C, D, Nat.zero_le, true_and, and_true,
      Nat.sub_zero, Pi.zero_apply, ite_self, mul_zero, add_zero, zero_add, hii, hjj, hkk]
    by_cases hi : 3 ≤ i <;> by_cases hj : 3 ≤ j <;> by_cases hk : 3 ≤ k <;> by_cases hl : 3 ≤ l
    all_goals
      simp only [hi, hj, hk, hl, not_true_eq_false, not_false_eq_true, true_and, and_true,
        false_and, and_false, if_true, if_false, zero_div, mul_zero, add_zero, zero_add]
    all_goals first
      | exact h (⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩,⟨l,by omega⟩)
      | rw [Nat.sub_add_cancel hi]; ring
      | rw [Nat.sub_add_cancel hj]; ring
      | rw [Nat.sub_add_cancel hk]; ring
      | rw [Nat.sub_add_cancel hl]; ring

theorem fkernel_forward (P : FPS4) (h : InTjurinaF P) (x : Idx78) : proj78 P x = 0 := by
  obtain ⟨q0,q1,q2,q3,q4,rfl⟩ := h
  obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩,hne⟩ := x
  have h3 : ¬ 3 ≤ l := by omega
  have h4 : ¬ 4 ≤ l := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k
  all_goals norm_num at hne
  all_goals norm_num [proj78, mulF, mulF4, fpsAdd, fpsSmul, mulMonom, h3, h4] <;> ring

theorem shift_smul (a b c d : ℕ) (v : ℚ) (T : FPS4) (i j k l : ℕ) :
    mulMonom a b c d (fun i j k l => v * T i j k l) i j k l =
      v * mulMonom a b c d T i j k l := by
  unfold mulMonom
  split <;> simp

theorem shift_mix (a b c d e f g h : ℕ) (u v : ℚ) (Q T : FPS4) (i j k l : ℕ) :
    mulMonom a b c d (fun i j k l => u * Q i j k l + v * mulMonom e f g h T i j k l) i j k l =
      u * mulMonom a b c d Q i j k l +
      v * mulMonom (a+e) (b+f) (c+g) (d+h) T i j k l := by
  simp only [mulMonom]
  split_ifs <;> first
    | rfl
    | omega
    | simp only [Nat.sub_sub, mul_zero, add_zero, zero_add]

theorem assemble (R T : FPS4) : InTjurinaF (fun i j k l =>
    mulMonom 3 0 0 0 (A R) i j k l + mulMonom 0 3 0 0 (B R) i j k l +
    mulMonom 0 0 3 0 (C R) i j k l + mulMonom 0 0 0 3 (D R) i j k l +
    mulMonom 1 2 2 0 (A R) i j k l / 2 - mulMonom 2 1 2 0 (B R) i j k l / 2 +
    mulMonom 2 2 1 0 (C R) i j k l / 2 + mulMonom 2 2 2 0 T i j k l) := by
  refine ⟨fun i j k l => -2 * T i j k l,
    fun i j k l => (1/4) * A R i j k l + (1/2) * mulMonom 1 0 0 0 T i j k l,
    fun i j k l => (-1/4) * B R i j k l + (1/2) * mulMonom 0 1 0 0 T i j k l,
    fun i j k l => (1/4) * C R i j k l + (1/2) * mulMonom 0 0 1 0 T i j k l,
    fun i j k l => (-1/4) * D R i j k l + (1/2) * mulMonom 0 0 0 1 T i j k l, ?_⟩
  funext i j k l
  simp only [mulF, mulF4, fpsAdd, fpsSmul, shift_smul, shift_mix]
  ring

theorem reverseF (P : FPS4) (h : ∀ x, proj78 P x = 0) : InTjurinaF P := by
  let R := recover P
  convert assemble R (E R) using 1
  funext i j k l
  have hr := recover.eq_1 P i j k l
  change R i j k l = _ at hr
  simp only [mulMonom, A, B, C, D, E, Nat.zero_le, true_and, and_true, Nat.sub_zero]
  have hp : (if 3 ≤ i then R (i-3+3) j k l else 0) +
      (if 3 ≤ j then if i < 3 then R i (j-3+3) k l else 0 else 0) +
      (if 3 ≤ k then if i < 3 ∧ j < 3 then R i j (k-3+3) l else 0 else 0) +
      (if 3 ≤ l then if i < 3 ∧ j < 3 ∧ k < 3 then R i j k (l-3+3) else 0 else 0) +
      (if 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k then
        if i-2 = 0 ∧ j-2 = 0 ∧ k-2 = 0 ∧ l < 3 then R 2 2 2 l else 0 else 0) = R i j k l := by
    split_ifs
    all_goals first
      | omega
      | (try simp only [zero_add, add_zero])
        first
        | congr 1 <;> omega
        | have hi : i < 3 := by omega
          have hj : j < 3 := by omega
          have hk : k < 3 := by omega
          have hl : l < 3 := by omega
          have hh : ¬ (i = 2 ∧ j = 2 ∧ k = 2) := by omega
          exact (small P i j k l hi hj hk hl hh h).symm
  simp only [ite_and] at hr hp ⊢
  dsimp only [R] at hr hp ⊢
  linarith only [hr,hp]

theorem onto81 (v : Idx81 → ℚ) : ∃ P, ∀ idx, proj81 P idx = v idx := by
  refine ⟨fun i j k l => if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 then
    v (⟨i,h.1⟩,⟨j,h.2.1⟩,⟨k,h.2.2.1⟩,⟨l,h.2.2.2⟩) else 0, ?_⟩
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩
  simp [proj81, hi, hj, hk, hl]

theorem onto78 (v : Idx78 → ℚ) : ∃ P, ∀ x, proj78 P x = v x := by
  refine ⟨fun i j k l => if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 ∧ ¬ (i = 2 ∧ j = 2 ∧ k = 2) then
    v ⟨(⟨i,h.1⟩,⟨j,h.2.1⟩,⟨k,h.2.2.1⟩,⟨l,h.2.2.2.1⟩),h.2.2.2.2⟩ else 0, ?_⟩
  rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩,hne⟩
  change ¬ (i = 2 ∧ j = 2 ∧ k = 2) at hne
  dsimp only [proj78]
  split
  · next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    norm_num [hl]
  · split
    · next h =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      norm_num [hl]
    · split
      · next h =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        norm_num [hl]
      · simp [hi, hj, hk, hl, hne]

theorem part3 : Part3 := by
  rintro ⟨φ,ψ,ha,hs,hl,hr⟩
  let e : (Idx81 → ℚ) ≃ₗ[ℚ] (Idx78 → ℚ) :=
    { toFun := φ, invFun := ψ, left_inv := hl, right_inv := hr
      map_add' := fun v w => funext (ha v w)
      map_smul' := fun c v => funext (hs c v) }
  have h := e.finrank_eq
  simpa [Module.finrank_pi, show Fintype.card Idx81 = 81 by decide,
    show Fintype.card Idx78 = 78 by decide] using h

theorem part4 : Part4 := by
  intro L a d ha b c ⟨t,ht⟩
  classical
  by_contra h
  push_neg at h
  let approx := fun x k => ∃ q r, x = L.add (L.mul a q) r ∧ L.inPow k r
  have last (x : L.A) (hx : ¬ ∃ q, x = L.mul a q) : ∃ k, approx x k ∧ ¬ approx x (k+1) := by
    have ex : ∃ k, ¬ approx x k := by
      by_contra hn
      push_neg at hn
      exact hx (L.krull_principal a x hn)
    have hz : approx x 0 := ⟨L.zero, L.add (L.neg (L.mul a L.zero)) x,
      by rw [← L.add_assoc, L.add_neg, L.zero_add], L.inPow_zero _⟩
    cases he : Nat.find ex with
    | zero => exact (Nat.find_spec ex (he ▸ hz)).elim
    | succ k =>
      refine ⟨k, ?_, he ▸ Nat.find_spec ex⟩
      by_contra hn
      exact Nat.find_min ex (by omega) hn
  obtain ⟨k,⟨q,x,hb,hx⟩,hk⟩ := last b (by simpa only [not_exists] using h.1)
  obtain ⟨l,⟨r,y,hc,hy⟩,hl⟩ := last c (by simpa only [not_exists] using h.2)
  have hp : L.add (L.mul a (L.add (L.add (L.mul q (L.mul a r)) (L.mul q y)) (L.mul r x)))
      (L.mul x y) = L.mul a t := by
    rw [← ht, hb, hc]
    have rd (u v w : L.A) : L.mul (L.add u v) w = L.add (L.mul u w) (L.mul v w) := by
      rw [L.mul_comm _ w, L.left_distrib, L.mul_comm w u, L.mul_comm w v]
    have lc (u v w : L.A) : L.mul u (L.mul v w) = L.mul v (L.mul u w) := by
      rw [← L.mul_assoc, L.mul_comm u v, L.mul_assoc]
    simp only [L.left_distrib, rd]
    have ac (u v w : L.A) : L.add u (L.add v w) = L.add v (L.add u w) := by
      rw [← L.add_assoc, L.add_comm u v, L.add_assoc]
    simp [L.mul_assoc, L.mul_comm, lc, L.add_assoc, L.add_comm, ac]
  have hh : L.mul x y = L.mul a
      (L.add (L.neg (L.add (L.add (L.mul q (L.mul a r)) (L.mul q y)) (L.mul r x))) t) := by
    have hz : L.add (L.mul a L.zero) (L.mul a L.zero) = L.mul a L.zero := by
      rw [← L.left_distrib,L.zero_add]
    have hz' := congrArg (fun w => L.add w (L.neg (L.mul a L.zero))) hz
    change L.add (L.add _ _) _ = L.add _ _ at hz'
    rw [L.add_assoc, L.add_neg, L.add_comm _ L.zero, L.zero_add] at hz'
    rw [L.left_distrib, ← hp, ← L.add_assoc, ← L.left_distrib,
      L.add_comm (L.neg _) _, L.add_neg, hz', L.zero_add]
  rcases ha.2.2 k l x y hx hy ⟨_,L.zero,by rw [hh, L.add_comm _ L.zero, L.zero_add], L.zero_inPow _⟩ with
    ⟨s,z,hs,hz⟩ | ⟨s,z,hs,hz⟩
  · exact hk ⟨L.add q s,z,by rw [hb,hs,L.left_distrib,L.add_assoc],hz⟩
  · exact hl ⟨L.add r s,z,by rw [hc,hs,L.left_distrib,L.add_assoc],hz⟩

end OMA.P_mo_115633

open OMA.P_mo_115633

theorem OMA.solution : type_of% @OMA.S_mo_115633.main := by
  refine ⟨⟨?_, ?_, f4kernel, onto81⟩, ⟨fun P => ⟨fkernel_forward P, reverseF P⟩, onto78, ?_, ?_⟩, part3, part4⟩
  · intros
    ring
  · intros
    simp_all [mul_eq_zero]
  · convert assemble 0 (monom 0 0 0 0) using 1
    funext i j k l
    simp only [mulMonom, A, B, C, D, Pi.zero_apply, ite_self, zero_add, zero_div,
      sub_zero, add_zero, monom, Nat.zero_le, true_and, and_true, Nat.sub_zero]
    split_ifs <;> first | rfl | omega
  · intro h
    have hz := (f4kernel _).mp h (2,2,2,0)
    norm_num [proj81, monom] at hz
