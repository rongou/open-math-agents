import OMAReductions.R_mo_426102_R1
import Mathlib

-- Step mo-426102.R1.H2: hypothesis H2 of reduction mo-426102.R1.
-- Vendors the merged root proof proofs/mo-426102.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_mo_426102_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
open OMA.S_mo_426102

namespace LabA

/-- The box [0, 1/2] x [1/2, 1]. -/
def InQ (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1

/-- Squared Euclidean distance. -/
def sqd (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Reachable from (0, 1). -/
def Orb (p : ℝ × ℝ) : Prop :=
  Relation.ReflTransGen (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x) (0, 1) p

lemma orb_p0 : Orb (0, 1) := by
  unfold Orb
  exact Relation.ReflTransGen.refl

lemma orb_A {p : ℝ × ℝ} (h : Orb p) : Orb (aProcess p) := by
  unfold Orb at h ⊢
  exact Relation.ReflTransGen.tail h (Or.inl rfl)

lemma orb_B {p : ℝ × ℝ} (h : Orb p) : Orb (bProcess p) := by
  unfold Orb at h ⊢
  exact Relation.ReflTransGen.tail h (Or.inr rfl)

lemma inQ_A {p : ℝ × ℝ} (h : InQ p) : InQ (aProcess p) := by
  unfold InQ at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpos : (0 : ℝ) < 2 * (1 + p.1) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 ≤ p.1 / (2 * (1 + p.1))
    exact div_nonneg h1 hpos.le
  · show p.1 / (2 * (1 + p.1)) ≤ 1 / 2
    rw [div_le_iff₀ hpos]
    linarith
  · show 1 / 2 ≤ 1 / 2 + p.2 / (2 * (1 + p.1))
    have h5 : 0 ≤ p.2 / (2 * (1 + p.1)) := div_nonneg (by linarith) hpos.le
    linarith
  · show 1 / 2 + p.2 / (2 * (1 + p.1)) ≤ 1
    have h5 : p.2 / (2 * (1 + p.1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

lemma inQ_B {p : ℝ × ℝ} (h : InQ p) : InQ (bProcess p) := by
  unfold InQ at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 ≤ p.2 - 1 / 2
    linarith
  · show p.2 - 1 / 2 ≤ 1 / 2
    linarith
  · show 1 / 2 ≤ p.1 + 1 / 2
    linarith
  · show p.1 + 1 / 2 ≤ 1
    linarith

lemma sq_mul_le (x y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : (x * y) ^ 2 ≤ x ^ 2 := by
  have h : y ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

lemma fin_ineq (s t S T d : ℝ) (h1 : S ^ 2 ≤ s ^ 2) (h2 : T ^ 2 ≤ t ^ 2)
    (h3 : (S * d) ^ 2 ≤ S ^ 2) :
    (S / 2) ^ 2 + ((T - d * S) / 2) ^ 2 ≤ 3 / 4 * (s ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (T + d * S), sq_nonneg t, h1, h2, h3]

lemma key (a b c d u v : ℝ) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hu0 : 0 < u) (hv0 : 0 < v) (hua : u * (1 + a) = 1) (hvc : v * (1 + c) = 1) :
    (a * u / 2 - c * v / 2) ^ 2 + ((1 / 2 + b * u / 2) - (1 / 2 + d * v / 2)) ^ 2
      ≤ 3 / 4 * ((a - c) ^ 2 + (b - d) ^ 2) := by
  have hu1 : u ≤ 1 := by nlinarith [mul_nonneg hu0.le ha0]
  have hv1 : v ≤ 1 := by nlinarith [mul_nonneg hv0.le hc0]
  have hw0 : 0 ≤ u * v := mul_nonneg hu0.le hv0.le
  have hw1 : u * v ≤ 1 := by nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hv1)]
  have e0 : v - u = (a - c) * (u * v) := by
    linear_combination (-v) * hua + u * hvc
  have hx : a * u / 2 - c * v / 2 = (a - c) * (u * v) / 2 := by
    linear_combination (1 / 2) * e0 + (1 / 2) * hua - (1 / 2) * hvc
  have hy : (1 / 2 + b * u / 2) - (1 / 2 + d * v / 2)
      = ((b - d) * u - d * ((a - c) * (u * v))) / 2 := by
    linear_combination (-(d / 2)) * e0
  rw [hx, hy]
  exact fin_ineq (a - c) (b - d) ((a - c) * (u * v)) ((b - d) * u) d
    (sq_mul_le (a - c) (u * v) hw0 hw1) (sq_mul_le (b - d) u hu0.le hu1)
    (sq_mul_le ((a - c) * (u * v)) d hd0 hd1)

lemma div_two_mul (x y : ℝ) : x / (2 * y) = x * y⁻¹ / 2 := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma sqd_A {p q : ℝ × ℝ} (hp : InQ p) (hq : InQ q) :
    sqd (aProcess p) (aProcess q) ≤ 3 / 4 * sqd p q := by
  unfold InQ at hp hq
  obtain ⟨ha0, -, -, -⟩ := hp
  obtain ⟨hc0, -, hd0, hd1⟩ := hq
  have hA : (0 : ℝ) < 1 + p.1 := by linarith
  have hC : (0 : ℝ) < 1 + q.1 := by linarith
  have hd0' : (0 : ℝ) ≤ q.2 := by linarith
  have h := key p.1 p.2 q.1 q.2 (1 + p.1)⁻¹ (1 + q.1)⁻¹ ha0 hc0 hd0' hd1
    (inv_pos.mpr hA) (inv_pos.mpr hC) (inv_mul_cancel₀ hA.ne') (inv_mul_cancel₀ hC.ne')
  have e1 : (aProcess p).1 = p.1 * (1 + p.1)⁻¹ / 2 := by
    show p.1 / (2 * (1 + p.1)) = p.1 * (1 + p.1)⁻¹ / 2
    exact div_two_mul _ _
  have e2 : (aProcess p).2 = 1 / 2 + p.2 * (1 + p.1)⁻¹ / 2 := by
    show 1 / 2 + p.2 / (2 * (1 + p.1)) = 1 / 2 + p.2 * (1 + p.1)⁻¹ / 2
    exact congrArg (fun t : ℝ => 1 / 2 + t) (div_two_mul _ _)
  have e3 : (aProcess q).1 = q.1 * (1 + q.1)⁻¹ / 2 := by
    show q.1 / (2 * (1 + q.1)) = q.1 * (1 + q.1)⁻¹ / 2
    exact div_two_mul _ _
  have e4 : (aProcess q).2 = 1 / 2 + q.2 * (1 + q.1)⁻¹ / 2 := by
    show 1 / 2 + q.2 / (2 * (1 + q.1)) = 1 / 2 + q.2 * (1 + q.1)⁻¹ / 2
    exact congrArg (fun t : ℝ => 1 / 2 + t) (div_two_mul _ _)
  show ((aProcess p).1 - (aProcess q).1) ^ 2 + ((aProcess p).2 - (aProcess q).2) ^ 2
      ≤ 3 / 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  rw [e1, e2, e3, e4]
  exact h

lemma sqd_B (p q : ℝ × ℝ) : sqd (bProcess p) (bProcess q) = sqd p q := by
  show ((p.2 - 1 / 2) - (q.2 - 1 / 2)) ^ 2 + ((p.1 + 1 / 2) - (q.1 + 1 / 2)) ^ 2
      = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
  ring

lemma aProcess_p0 : aProcess (0, 1) = (0, 1) := by
  unfold aProcess
  norm_num

lemma bProcess_p0 : bProcess (0, 1) = (1 / 2, 1 / 2) := by
  unfold bProcess
  norm_num

lemma aProcess_q0 : aProcess (1 / 2, 1 / 2) = (1 / 6, 2 / 3) := by
  unfold aProcess
  norm_num

lemma bProcess_m0 : bProcess (1 / 6, 2 / 3) = (1 / 6, 2 / 3) := by
  unfold bProcess
  norm_num

inductive Linked : ℕ → ℝ × ℝ → ℝ × ℝ → Prop
  | base : Linked 0 (0, 1) (1 / 2, 1 / 2)
  | stepA (n : ℕ) (p q : ℝ × ℝ) : Linked n p q → Linked (n + 1) (aProcess p) (aProcess q)
  | stepBA (n : ℕ) (p q : ℝ × ℝ) : Linked n p q →
      Linked (n + 1) (bProcess (aProcess p)) (bProcess (aProcess q))

lemma linked_props {n : ℕ} {p q : ℝ × ℝ} (h : Linked n p q) :
    InQ p ∧ InQ q ∧ Orb p ∧ Orb q ∧ sqd p q ≤ (3 / 4 : ℝ) ^ n / 2 := by
  induction h with
  | base =>
    refine ⟨?_, ?_, orb_p0, ?_, ?_⟩
    · unfold InQ
      norm_num
    · unfold InQ
      norm_num
    · have h := orb_B orb_p0
      rwa [bProcess_p0] at h
    · unfold sqd
      norm_num
  | stepA n p q h ih =>
    obtain ⟨hp, hq, op, oq, hs⟩ := ih
    refine ⟨inQ_A hp, inQ_A hq, orb_A op, orb_A oq, ?_⟩
    have h1 := sqd_A hp hq
    have h2 : (3 / 4 : ℝ) ^ (n + 1) / 2 = 3 / 4 * ((3 / 4 : ℝ) ^ n / 2) := by ring
    rw [h2]
    linarith
  | stepBA n p q h ih =>
    obtain ⟨hp, hq, op, oq, hs⟩ := ih
    refine ⟨inQ_B (inQ_A hp), inQ_B (inQ_A hq), orb_B (orb_A op), orb_B (orb_A oq), ?_⟩
    have h1 := sqd_A hp hq
    have h2 : (3 / 4 : ℝ) ^ (n + 1) / 2 = 3 / 4 * ((3 / 4 : ℝ) ^ n / 2) := by ring
    rw [h2, sqd_B]
    linarith

lemma linked_p0_m : Linked (0 + 1) (0, 1) (1 / 6, 2 / 3) := by
  have h := Linked.stepA 0 _ _ Linked.base
  rw [aProcess_p0, aProcess_q0] at h
  exact h

lemma linked_q0_m : Linked (0 + 1) (1 / 2, 1 / 2) (1 / 6, 2 / 3) := by
  have h := Linked.stepBA 0 _ _ Linked.base
  rw [aProcess_p0, aProcess_q0, bProcess_p0, bProcess_m0] at h
  exact h

lemma linked_mid {n : ℕ} {p q : ℝ × ℝ} (h : Linked n p q) :
    ∃ m : ℝ × ℝ, Linked (n + 1) p m ∧ Linked (n + 1) q m := by
  induction h with
  | base => exact ⟨(1 / 6, 2 / 3), linked_p0_m, linked_q0_m⟩
  | stepA n p q h ih =>
    obtain ⟨m, h1, h2⟩ := ih
    exact ⟨aProcess m, Linked.stepA _ _ _ h1, Linked.stepA _ _ _ h2⟩
  | stepBA n p q h ih =>
    obtain ⟨m, h1, h2⟩ := ih
    exact ⟨bProcess (aProcess m), Linked.stepBA _ _ _ h1, Linked.stepBA _ _ _ h2⟩

lemma sign_aux (x y z : ℝ) (h1 : x * y ≤ 0) (h2 : 0 < x * z) : y * z ≤ 0 := by
  by_contra h
  have h' : 0 < y * z := not_le.mp h
  nlinarith [mul_pos h2 h', mul_nonneg (neg_nonneg.mpr h1) (sq_nonneg z)]

lemma bisect (r : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    ∃ p q : ℝ × ℝ, Linked n p q ∧ (p.2 - r * p.1) * (q.2 - r * q.1) ≤ 0 := by
  induction n with
  | zero =>
    refine ⟨(0, 1), (1 / 2, 1 / 2), Linked.base, ?_⟩
    show ((1 : ℝ) - r * 0) * (1 / 2 - r * (1 / 2)) ≤ 0
    nlinarith
  | succ n ih =>
    obtain ⟨p, q, h, hpq⟩ := ih
    obtain ⟨m, h1, h2⟩ := linked_mid h
    by_cases hm : (p.2 - r * p.1) * (m.2 - r * m.1) ≤ 0
    · exact ⟨p, m, h1, hm⟩
    · exact ⟨q, m, h2, sign_aux _ _ _ hpq (not_le.mp hm)⟩

lemma sq_le_of_mul_nonpos (x y : ℝ) (h : x * y ≤ 0) : y ^ 2 ≤ (y - x) ^ 2 := by
  nlinarith [sq_nonneg x]

lemma cs_aux (r k1 l1 k2 l2 : ℝ) :
    ((l2 - r * k2) - (l1 - r * k1)) ^ 2 ≤ (1 + r ^ 2) * ((k1 - k2) ^ 2 + (l1 - l2) ^ 2) := by
  nlinarith [sq_nonneg ((k1 - k2) + r * (l1 - l2))]

lemma exists_delta (r ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 4 * r * δ < ε := by
  have h8 : (0 : ℝ) < 8 * r := by linarith
  refine ⟨min (1 / 4) (ε / (8 * r)), lt_min (by norm_num) (div_pos hε h8), min_le_left _ _, ?_⟩
  have h2 : min (1 / 4) (ε / (8 * r)) ≤ ε / (8 * r) := min_le_right _ _
  have h3 : min (1 / 4) (ε / (8 * r)) * (8 * r) ≤ ε := (le_div_iff₀ h8).mp h2
  nlinarith

lemma final_step (r ε k l δ : ℝ) (hl : 1 / 2 ≤ l) (hk0 : 0 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδε : 4 * r * δ < ε) (hf : |l - r * k| ≤ δ) :
    k ≠ 0 ∧ |l / k - r| < ε := by
  have h1 : l - r * k ≤ δ := (abs_le.mp hf).2
  have h2 : -δ ≤ l - r * k := (abs_le.mp hf).1
  have hrk : 1 / 4 ≤ r * k := by linarith
  have hkpos : 0 < k := by
    by_contra hneg
    have hk : k = 0 := le_antisymm (not_lt.mp hneg) hk0
    rw [hk] at hrk
    norm_num at hrk
  have h4 : δ ≤ (4 * r * δ) * k := by
    nlinarith [mul_le_mul_of_nonneg_left hrk hδ0.le]
  have h5 : (4 * r * δ) * k < ε * k := mul_lt_mul_of_pos_right hδε hkpos
  have hδk : δ < ε * k := lt_of_le_of_lt h4 h5
  refine ⟨hkpos.ne', ?_⟩
  rw [abs_lt]
  constructor
  · have h6 : (r - ε) * k < l := by nlinarith
    have h7 := (lt_div_iff₀ hkpos).mpr h6
    linarith
  · have h6 : l < (r + ε) * k := by nlinarith
    have h7 := (div_lt_iff₀ hkpos).mpr h6
    linarith

theorem result : type_of% @OMA.S_mo_426102.main := by
  intro r hr ε hε
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  obtain ⟨δ, hδ0, hδ1, hδε⟩ := exists_delta (r : ℝ) ε hr1 hε
  have hden : (0 : ℝ) < 1 + (r : ℝ) ^ 2 := by positivity
  have hC : (0 : ℝ) < 2 * δ ^ 2 / (1 + (r : ℝ) ^ 2) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨p, q, hL, hpq⟩ := bisect (r : ℝ) hr1 n
  obtain ⟨hp, hq, op, oq, hs⟩ := linked_props hL
  have h1 := sq_le_of_mul_nonpos _ _ hpq
  have h2 := cs_aux (r : ℝ) p.1 p.2 q.1 q.2
  have h3 : (1 + (r : ℝ) ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
      ≤ (1 + (r : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ n / 2) :=
    mul_le_mul_of_nonneg_left hs hden.le
  have h4 : (3 / 4 : ℝ) ^ n * (1 + (r : ℝ) ^ 2) < 2 * δ ^ 2 := (lt_div_iff₀ hden).mp hn
  have hfq : (q.2 - (r : ℝ) * q.1) ^ 2 ≤ δ ^ 2 := by nlinarith
  have habs : |q.2 - (r : ℝ) * q.1| ≤ δ := abs_le_of_sq_le_sq hfq hδ0.le
  unfold InQ at hq
  exact ⟨q, oq, final_step (r : ℝ) ε q.1 q.2 δ hq.2.2.1 hq.1 hδ0 hδ1 hδε habs⟩

end LabA

theorem OMA.root : type_of% @OMA.S_mo_426102.main := LabA.result

/-- Step H2: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_mo_426102_R1.H2 :=
  fun r hr => OMA.root r (by omega)
