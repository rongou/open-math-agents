import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.lean

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2
-- Credit: @mjsechrest2

namespace OMA.P_Erdos1052_H2

private lemma pow_succ_bound (k x : ℕ) (hx : 1 ≤ x) :
    x * (x + 1) ^ k ≤ (x + (2 ^ k - 1)) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by rw [pow_succ]; omega
    calc
      x * (x + 1) ^ (k + 1) = (x * (x + 1) ^ k) * (x + 1) := by rw [pow_succ]; ring
      _ ≤ ((x + (2 ^ k - 1)) * x ^ k) * (x + 1) := Nat.mul_le_mul_right (x + 1) ih
      _ = (x * x + (2 ^ k) * x + (2 ^ k - 1)) * x ^ k := by
        have : (x + (2 ^ k - 1)) * (x + 1) = x * x + (2 ^ k) * x + (2 ^ k - 1) := by
          zify [h1]; ring
        rw [mul_right_comm, this]
      _ ≤ (x * x + (2 ^ k) * x + (2 ^ k - 1) * x) * x ^ k := by
        apply Nat.mul_le_mul_right
        have : 2 ^ k - 1 ≤ (2 ^ k - 1) * x := Nat.le_mul_of_pos_right _ hx
        omega
      _ = (x + (2 ^ (k + 1) - 1)) * x ^ (k + 1) := by
        rw [h2, pow_succ]
        ring

private lemma exists_min_perm : ∀ (a : List ℕ), a ≠ [] →
    ∃ x b, a.Perm (x :: b) ∧ ∀ y ∈ a, x ≤ y
  | [], h => absurd rfl h
  | [x], _ => ⟨x, [], List.Perm.refl _, by simp⟩
  | x :: y :: t, _ => by
    obtain ⟨m, b, hperm, hmin⟩ := exists_min_perm (y :: t) (List.cons_ne_nil y t)
    rcases le_total x m with hxm | hmx
    · refine ⟨x, y :: t, List.Perm.refl _, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_refl _
      · exact le_trans hxm (hmin z hz)
    · refine ⟨m, x :: b, ?_, ?_⟩
      · exact (List.Perm.cons x hperm).trans (List.Perm.swap m x b)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hmx
        · exact hmin z hz

private lemma list_prod_succ_le (x : ℕ) : ∀ (a : List ℕ), (∀ y ∈ a, x ≤ y) →
    x ^ a.length * (a.map Nat.succ).prod ≤ (x + 1) ^ a.length * a.prod
  | [], _ => by simp
  | y :: t, h => by
    have hxy : x ≤ y := h y (by simp)
    have ht := list_prod_succ_le x t (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    have h1 : x * (y + 1) ≤ (x + 1) * y := by nlinarith
    calc
      x ^ t.length * x * ((y + 1) * (t.map Nat.succ).prod)
          = (x * (y + 1)) * (x ^ t.length * (t.map Nat.succ).prod) := by ring
      _ ≤ ((x + 1) * y) * ((x + 1) ^ t.length * t.prod) := Nat.mul_le_mul h1 ht
      _ = (x + 1) ^ t.length * (x + 1) * (y * t.prod) := by ring

private lemma list_prod_pos : ∀ (a : List ℕ), (∀ y ∈ a, 0 < y) → 0 < a.prod
  | [], _ => by simp
  | y :: t, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h y (by simp)) (list_prod_pos t (fun z hz => h z (by simp [hz])))

private lemma list_prod_lt_succ : ∀ (a : List ℕ), a ≠ [] → (∀ y ∈ a, 0 < y) →
    a.prod < (a.map Nat.succ).prod
  | [], h, _ => absurd rfl h
  | [y], _, _ => by simp
  | y :: z :: t, _, h => by
    have ht := list_prod_lt_succ (z :: t) (List.cons_ne_nil z t) (fun u hu => h u (by simp [hu]))
    have hy : 0 < y := h y (by simp)
    simp only [List.map_cons, List.prod_cons, Nat.succ_eq_add_one] at ht ⊢
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht hy)
      (Nat.mul_le_mul_right _ (Nat.le_succ y))

private lemma bounded_egyptian : ∀ (k : ℕ) (p q : ℕ), 0 < q → q < p →
    ∃ B : ℕ, ∀ a : List ℕ, a.length ≤ k → (∀ y ∈ a, 0 < y) →
      q * (a.map Nat.succ).prod = p * a.prod → a.prod ≤ B
  | 0, p, q, _, hqp => by
    refine ⟨0, fun a hlen _ heq => ?_⟩
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha
    simp at heq
    omega
  | k + 1, p, q, hq, hqp => by
    have hchild : ∀ x : ℕ, ∃ Bx : ℕ,
        ∀ b : List ℕ, b.length ≤ k → (∀ y ∈ b, 0 < y) →
          (q * (x + 1)) * (b.map Nat.succ).prod = (p * x) * b.prod → x * b.prod ≤ Bx := by
      intro x
      by_cases hlt : q * (x + 1) < p * x
      · obtain ⟨B, hB⟩ := bounded_egyptian k (p * x) (q * (x + 1))
          (Nat.mul_pos hq (Nat.succ_pos x)) hlt
        exact ⟨x * B, fun b hlen hpos heq => Nat.mul_le_mul_left x (hB b hlen hpos heq)⟩
      · refine ⟨x, fun b _ hpos heq => ?_⟩
        by_cases hb : b = []
        · subst hb; simp
        · exfalso
          have hltb := list_prod_lt_succ b hb hpos
          have hposb := list_prod_pos b hpos
          have hqx : 0 < q * (x + 1) := Nat.mul_pos hq (Nat.succ_pos x)
          nlinarith
    choose Bfun hBfun using hchild
    let M := q * 2 ^ (k + 1)
    refine ⟨(Finset.Icc 1 M).sup Bfun, fun a hlen hpos heq => ?_⟩
    by_cases ha : a = []
    · subst ha; simp at heq; omega
    obtain ⟨x, b, hperm, hmin⟩ := exists_min_perm a ha
    have hx_mem : x ∈ a := hperm.symm.subset (by simp)
    have hx_pos : 1 ≤ x := hpos x hx_mem
    have hprod_pos : 0 < a.prod := list_prod_pos a hpos
    have h1 := list_prod_succ_le x a hmin
    have h2 : p * x ^ a.length * a.prod ≤ q * (x + 1) ^ a.length * a.prod := by
      calc
        p * x ^ a.length * a.prod = x ^ a.length * (p * a.prod) := by ring
        _ = x ^ a.length * (q * (a.map Nat.succ).prod) := by rw [heq]
        _ = q * (x ^ a.length * (a.map Nat.succ).prod) := by ring
        _ ≤ q * ((x + 1) ^ a.length * a.prod) := Nat.mul_le_mul_left q h1
        _ = q * (x + 1) ^ a.length * a.prod := by ring
    have h3 : p * x ^ a.length ≤ q * (x + 1) ^ a.length :=
      Nat.le_of_mul_le_mul_right h2 hprod_pos
    have h4 : p * x * x ^ a.length ≤ q * (x + (2 ^ a.length - 1)) * x ^ a.length := by
      calc
        p * x * x ^ a.length = x * (p * x ^ a.length) := by ring
        _ ≤ x * (q * (x + 1) ^ a.length) := Nat.mul_le_mul_left x h3
        _ = q * (x * (x + 1) ^ a.length) := by ring
        _ ≤ q * ((x + (2 ^ a.length - 1)) * x ^ a.length) :=
          Nat.mul_le_mul_left q (pow_succ_bound a.length x hx_pos)
        _ = q * (x + (2 ^ a.length - 1)) * x ^ a.length := by ring
    have hxpow_pos : 0 < x ^ a.length := pow_pos hx_pos _
    have h5 : p * x ≤ q * (x + (2 ^ a.length - 1)) :=
      Nat.le_of_mul_le_mul_right h4 hxpow_pos
    have hpow_le : 2 ^ a.length ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) hlen
    have hx_le : x ≤ M := by
      dsimp [M]
      have : 2 ^ a.length - 1 ≤ 2 ^ (k + 1) := le_trans (Nat.sub_le _ _) hpow_le
      nlinarith
    have hx_in : x ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hx_pos, hx_le⟩
    have hlen_b : b.length ≤ k := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hpos_b : ∀ y ∈ b, 0 < y := fun y hy => hpos y (hperm.symm.subset (by simp [hy]))
    have hprod_a : a.prod = x * b.prod := by
      rw [hperm.prod_eq, List.prod_cons]
    have hprod_succ_a : (a.map Nat.succ).prod = (x + 1) * (b.map Nat.succ).prod := by
      rw [(hperm.map Nat.succ).prod_eq, List.map_cons, List.prod_cons]
    have heq_b : (q * (x + 1)) * (b.map Nat.succ).prod = (p * x) * b.prod := by
      rw [hprod_a, hprod_succ_a] at heq
      linarith
    rw [hprod_a]
    exact (hBfun x b hlen_b hpos_b heq_b).trans (Finset.le_sup (f := Bfun) hx_in)

end OMA.P_Erdos1052_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1.H2 := by
  intro k
  obtain ⟨B, hB⟩ := OMA.P_Erdos1052_H2.bounded_egyptian k 2 1 (by decide) (by decide)
  refine ⟨B, fun a hlen heq => ?_⟩
  by_cases h0 : 0 ∈ a
  · have hzero : a.prod = 0 := List.prod_eq_zero h0
    omega
  · have hpos : ∀ y ∈ a, 0 < y := fun y hy => Nat.pos_of_ne_zero (fun h => h0 (h ▸ hy))
    exact hB a hlen hpos (by simpa using heq)
