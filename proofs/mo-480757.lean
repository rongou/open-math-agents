import OMAStatements.S_mo_480757
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w3C
open OMA.S_mo_480757 Finset

variable {R : Type*} [CommRing R] {n : ℕ}

theorem sgn_eq {a b : ℕ} (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem inv_eq_sum (S T : Finset (Fin n)) :
    invCount S T = ∑ s ∈ S, (T.filter (fun t => t < s)).card := by
  unfold invCount
  rw [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

theorem inv_insert_left {j : Fin n} {S : Finset (Fin n)} (h : j ∉ S) (T : Finset (Fin n)) :
    invCount (insert j S) T = invCount S T + posIn j T := by
  rw [inv_eq_sum, inv_eq_sum, Finset.sum_insert h, posIn, add_comm]

theorem inv_insert_right {j : Fin n} {T : Finset (Fin n)} (h : j ∉ T) (S : Finset (Fin n)) :
    invCount S (insert j T) = invCount S T + (S.filter (fun s => j < s)).card := by
  rw [inv_eq_sum, inv_eq_sum, Finset.card_filter (fun s => j < s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.filter_insert]
  split_ifs with hjs
  · rw [Finset.card_insert_of_notMem (by simp [h])]
  · simp

theorem pos_union {j : Fin n} {A B : Finset (Fin n)} (h : Disjoint A B) :
    posIn j (A ∪ B) = posIn j A + posIn j B := by
  unfold posIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem pos_add_gt {j : Fin n} {S : Finset (Fin n)} (h : j ∉ S) :
    posIn j S + (S.filter (fun s => j < s)).card = S.card := by
  unfold posIn
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => i < j)]
  congr 2
  ext x
  simp only [Finset.mem_filter, not_lt]
  constructor
  · rintro ⟨hx, hjx⟩; exact ⟨hx, le_of_lt hjx⟩
  · rintro ⟨hx, hjx⟩
    refine ⟨hx, lt_of_le_of_ne hjx ?_⟩
    rintro rfl; exact h hx

theorem pos_insert {j k : Fin n} {S : Finset (Fin n)} (h : j ∉ S) :
    posIn k (insert j S) = posIn k S + if j < k then 1 else 0 := by
  unfold posIn
  rw [Finset.filter_insert]
  split_ifs with hjk
  · rw [Finset.card_insert_of_notMem (by simp [h])]
  · simp

theorem cc (X : Fin n → R) (ω : Finset (Fin n) → R) : contract X (contract X ω) = 0 := by
  funext S
  simp only [contract, Pi.zero_apply]
  set f : Fin n → Fin n → R := fun j k => if j ∈ S then 0 else
    (if k ∈ insert j S then 0 else
      X j * (-1 : R) ^ posIn j S * (X k * (-1) ^ posIn k (insert j S) * ω (insert k (insert j S))))
    with hf
  have e1 : ∀ j, (if j ∈ S then (0 : R) else X j * (-1 : R) ^ posIn j S *
      ∑ k : Fin n, if k ∈ insert j S then 0 else
        X k * (-1) ^ posIn k (insert j S) * ω (insert k (insert j S))) = ∑ k, f j k := by
    intro j
    simp only [hf]
    split_ifs with hj
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
  have anti : ∀ j k, f j k = - f k j := by
    intro j k
    simp only [hf]
    by_cases hj : j ∈ S
    · by_cases hk : k ∈ S
      · simp [hj, hk]
      · have : j ∈ insert k S := Finset.mem_insert_of_mem hj
        simp [hj, hk, this]
    · by_cases hk : k ∈ S
      · have : k ∈ insert j S := Finset.mem_insert_of_mem hk
        simp [hj, hk, this]
      · by_cases hjk : j = k
        · subst hjk; simp
        · have h1 : k ∉ insert j S := by simp [hk, Ne.symm hjk]
          have h2 : j ∉ insert k S := by simp [hj, hjk]
          simp only [hj, hk, h1, h2, if_false]
          rw [pos_insert hj, pos_insert hk, Finset.insert_comm]
          rcases lt_or_gt_of_ne hjk with hl | hl
          · have : ¬ k < j := not_lt.2 (le_of_lt hl)
            simp only [hl, this, if_true, if_false, pow_add, pow_one, add_zero]
            ring
          · have : ¬ j < k := not_lt.2 (le_of_lt hl)
            simp only [hl, this, if_true, if_false, pow_add, pow_one, add_zero]
            ring
  have diag : ∀ j, f j j = 0 := by
    intro j; simp [hf]
  rw [Finset.sum_congr rfl fun j _ => e1 j]
  have split : ∀ j k, f j k = (if j < k then f j k else 0) + (if k < j then f j k else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt.2 (le_of_lt h)]
    · subst h; simp [diag]
    · simp [h, not_lt.2 (le_of_lt h)]
  have : ∑ j, ∑ k, f j k = ∑ j, ∑ k, (if j < k then f j k else 0) +
      ∑ j, ∑ k, (if k < j then f j k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => split j k
  rw [this, Finset.sum_comm (f := fun j k => if k < j then f j k else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [anti k j]
  split_ifs <;> simp


theorem sg2 {a b c d : ℕ} (h : (a + b) % 2 = (c + d) % 2) :
    (-1 : R) ^ a * (-1) ^ b = (-1) ^ c * (-1) ^ d := by
  rw [← pow_add, ← pow_add, sgn_eq h]

theorem sg3 {a b c d e : ℕ} (h : (a + b) % 2 = (c + d + e) % 2) :
    (-1 : R) ^ a * (-1) ^ b = (-1) ^ c * (-1) ^ d * (-1) ^ e := by
  rw [← pow_add, ← pow_add, ← pow_add, sgn_eq h]

theorem sgc {a b c d e : ℕ} (h : (a + b + c) % 2 = (d + e + 1) % 2) :
    (-1 : R) ^ a * (-1) ^ b * (-1) ^ c = -((-1) ^ d * (-1) ^ e) := by
  rw [← pow_add, ← pow_add, ← pow_add, sgn_eq h, pow_succ]; ring

theorem wedge_eq (α β : Finset (Fin n) → R) (V : Finset (Fin n)) :
    wedge α β V = ∑ S, ∑ T, if Disjoint S T ∧ S ∪ T = V then
      (-1 : R) ^ invCount S T * α S * β T else 0 := by
  unfold wedge
  rw [← Finset.sum_subset (Finset.subset_univ V.powerset)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.sum_eq_single (V \ S)]
    · rw [if_pos ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS⟩]
    · intro T _ hT
      rw [if_neg]
      rintro ⟨hd, hu⟩
      apply hT
      rw [← hu, Finset.union_sdiff_cancel_left hd]
    · simp
  · intro S _ hS
    apply Finset.sum_eq_zero
    intro T _
    rw [if_neg]
    rintro ⟨_, hu⟩
    apply hS
    rw [Finset.mem_powerset, ← hu]
    exact Finset.subset_union_left

theorem reindex (j : Fin n) (H : Finset (Fin n) → Finset (Fin n) → R) :
    ∑ S, (if j ∈ S then 0 else H S (insert j S)) = ∑ S, (if j ∈ S then H (S.erase j) S else 0) := by
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, add_zero]
  refine Finset.sum_nbij' (insert j) (fun S => S.erase j) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro S hS; simp
  · intro S hS
    simp at hS
    exact Finset.erase_insert hS
  · intro S hS
    simp at hS
    exact Finset.insert_erase hS
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.erase_insert hS]

theorem pw (X : Fin n → R) (α β : Finset (Fin n) → R) (U : Finset (Fin n)) (j : Fin n)
    (S T : Finset (Fin n)) :
    (if j ∈ U then (0 : R) else (if Disjoint S T ∧ S ∪ T = insert j U then
      X j * (-1) ^ posIn j U * ((-1) ^ invCount S T * α S * β T) else 0)) =
    (if j ∈ S then (if Disjoint (S.erase j) T ∧ S.erase j ∪ T = U then
      (-1) ^ invCount (S.erase j) T * (X j * (-1) ^ posIn j (S.erase j) * α S) * β T else 0) else 0) +
    (if j ∈ T then (if Disjoint S (T.erase j) ∧ S ∪ T.erase j = U then
      (-1) ^ invCount S (T.erase j) * ((-1) ^ S.card * α S) *
        (X j * (-1) ^ posIn j (T.erase j) * β T) else 0) else 0) := by
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T
  · -- both
    obtain ⟨S', hS', rfl⟩ : ∃ S', j ∉ S' ∧ S = insert j S' :=
      ⟨S.erase j, Finset.notMem_erase j S, (Finset.insert_erase hS).symm⟩
    obtain ⟨T', hT', rfl⟩ : ∃ T', j ∉ T' ∧ T = insert j T' :=
      ⟨T.erase j, Finset.notMem_erase j T, (Finset.insert_erase hT).symm⟩
    have hL : ¬ Disjoint (insert j S') (insert j T') := by
      rw [Finset.disjoint_insert_left]; simp
    simp only [hL, false_and, if_false, ite_self, Finset.mem_insert_self, if_true,
      Finset.erase_insert hS', Finset.erase_insert hT']
    by_cases hc : Disjoint S' T' ∧ insert j (S' ∪ T') = U
    · obtain ⟨hd, rfl⟩ := hc
      have c1 : Disjoint S' (insert j T') ∧ S' ∪ insert j T' = insert j (S' ∪ T') :=
        ⟨Finset.disjoint_insert_right.2 ⟨hS', hd⟩, Finset.union_insert _ _ _⟩
      have c2 : Disjoint (insert j S') T' ∧ insert j S' ∪ T' = insert j (S' ∪ T') :=
        ⟨Finset.disjoint_insert_left.2 ⟨hT', hd⟩, Finset.insert_union _ _ _⟩
      rw [if_pos c1, if_pos c2]
      have hs : (-1 : R) ^ invCount (insert j S') T' * (-1) ^ (insert j S').card *
          (-1) ^ posIn j T' = -((-1) ^ invCount S' (insert j T') * (-1) ^ posIn j S') := by
        apply sgc
        rw [inv_insert_left hS', inv_insert_right hT', Finset.card_insert_of_notMem hS',
          ← pos_add_gt hS']
        omega
      linear_combination (-(X j * α (insert j S') * β (insert j T'))) * hs
    · have c1 : ¬ (Disjoint S' (insert j T') ∧ S' ∪ insert j T' = U) := by
        rintro ⟨h1, h2⟩
        apply hc
        refine ⟨(Finset.disjoint_insert_right.1 h1).2, ?_⟩
        rw [← h2, Finset.union_insert]
      have c2 : ¬ (Disjoint (insert j S') T' ∧ insert j S' ∪ T' = U) := by
        rintro ⟨h1, h2⟩
        apply hc
        refine ⟨(Finset.disjoint_insert_left.1 h1).2, ?_⟩
        rw [← h2, Finset.insert_union]
      rw [if_neg c1, if_neg c2]; simp
  · -- j ∈ S, j ∉ T
    obtain ⟨S', hS', rfl⟩ : ∃ S', j ∉ S' ∧ S = insert j S' :=
      ⟨S.erase j, Finset.notMem_erase j S, (Finset.insert_erase hS).symm⟩
    simp only [hT, if_false, add_zero, Finset.mem_insert_self, if_true, Finset.erase_insert hS']
    by_cases hU : j ∈ U
    · rw [if_pos hU, if_neg]
      rintro ⟨_, h2⟩
      rw [← h2] at hU
      rcases Finset.mem_union.1 hU with h | h
      · exact hS' h
      · exact hT h
    · rw [if_neg hU]
      by_cases hc : Disjoint S' T ∧ S' ∪ T = U
      · obtain ⟨hd, rfl⟩ := hc
        have c1 : Disjoint (insert j S') T ∧ insert j S' ∪ T = insert j (S' ∪ T) :=
          ⟨Finset.disjoint_insert_left.2 ⟨hT, hd⟩, Finset.insert_union _ _ _⟩
        rw [if_pos c1, if_pos ⟨hd, rfl⟩]
        have hs : (-1 : R) ^ posIn j (S' ∪ T) * (-1) ^ invCount (insert j S') T =
            (-1) ^ invCount S' T * (-1) ^ posIn j S' := by
          apply sg2
          rw [inv_insert_left hS', pos_union hd]
          omega
        linear_combination (X j * α (insert j S') * β T) * hs
      · rw [if_neg hc, if_neg]
        rintro ⟨h1, h2⟩
        apply hc
        refine ⟨(Finset.disjoint_insert_left.1 h1).2, ?_⟩
        rw [Finset.insert_union] at h2
        have hn : j ∉ S' ∪ T := by simp [hS', hT]
        have := congrArg (fun A => Finset.erase A j) h2
        simpa only [Finset.erase_insert hn, Finset.erase_insert hU] using this
  · -- j ∉ S, j ∈ T
    obtain ⟨T', hT', rfl⟩ : ∃ T', j ∉ T' ∧ T = insert j T' :=
      ⟨T.erase j, Finset.notMem_erase j T, (Finset.insert_erase hT).symm⟩
    simp only [hS, if_false, zero_add, Finset.mem_insert_self, if_true, Finset.erase_insert hT']
    by_cases hU : j ∈ U
    · rw [if_pos hU, if_neg]
      rintro ⟨_, h2⟩
      rw [← h2] at hU
      rcases Finset.mem_union.1 hU with h | h
      · exact hS h
      · exact hT' h
    · rw [if_neg hU]
      by_cases hc : Disjoint S T' ∧ S ∪ T' = U
      · obtain ⟨hd, rfl⟩ := hc
        have c1 : Disjoint S (insert j T') ∧ S ∪ insert j T' = insert j (S ∪ T') :=
          ⟨Finset.disjoint_insert_right.2 ⟨hS, hd⟩, Finset.union_insert _ _ _⟩
        rw [if_pos c1, if_pos ⟨hd, rfl⟩]
        have hs : (-1 : R) ^ posIn j (S ∪ T') * (-1) ^ invCount S (insert j T') =
            (-1) ^ invCount S T' * (-1) ^ S.card * (-1) ^ posIn j T' := by
          apply sg3
          rw [inv_insert_right hT', pos_union hd, ← pos_add_gt hS]
          omega
        linear_combination (X j * α S * β (insert j T')) * hs
      · rw [if_neg hc, if_neg]
        rintro ⟨h1, h2⟩
        apply hc
        refine ⟨(Finset.disjoint_insert_right.1 h1).2, ?_⟩
        rw [Finset.union_insert] at h2
        have hn : j ∉ S ∪ T' := by simp [hS, hT']
        have := congrArg (fun A => Finset.erase A j) h2
        simpa only [Finset.erase_insert hn, Finset.erase_insert hU] using this
  · -- neither
    simp only [hS, hT, if_false, add_zero]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have : j ∈ S ∪ T := by rw [h2.2]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_union.1 this with h | h
      · exact hS h
      · exact hT h
    · rfl


/-- sign-twisted form -/
def par (α : Finset (Fin n) → R) : Finset (Fin n) → R := fun S => (-1) ^ S.card * α S

def H1 (X : Fin n → R) (α β : Finset (Fin n) → R) (U : Finset (Fin n)) (j : Fin n)
    (T S' S2 : Finset (Fin n)) : R :=
  if Disjoint S' T ∧ S' ∪ T = U then
    (-1) ^ invCount S' T * (X j * (-1) ^ posIn j S' * α S2) * β T else 0

def H2 (X : Fin n → R) (α β : Finset (Fin n) → R) (U : Finset (Fin n)) (j : Fin n)
    (S T' T2 : Finset (Fin n)) : R :=
  if Disjoint S T' ∧ S ∪ T' = U then
    (-1) ^ invCount S T' * ((-1) ^ S.card * α S) * (X j * (-1) ^ posIn j T' * β T2) else 0

theorem swap3 (F : Fin n → Finset (Fin n) → Finset (Fin n) → R) :
    ∑ S, ∑ T, ∑ j, F j S T = ∑ j, ∑ S, ∑ T, F j S T := by
  rw [Finset.sum_congr rfl fun S _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem cartan_gen (X : Fin n → R) (α β : Finset (Fin n) → R) (U : Finset (Fin n)) :
    contract X (wedge α β) U = wedge (contract X α) β U + wedge (par α) (contract X β) U := by
  have hL : contract X (wedge α β) U = ∑ j, ∑ S, ∑ T, (if j ∈ U then (0 : R) else
      (if Disjoint S T ∧ S ∪ T = insert j U then
        X j * (-1) ^ posIn j U * ((-1) ^ invCount S T * α S * β T) else 0)) := by
    unfold contract
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ U
    · simp [hj]
    · simp only [hj, if_false]
      rw [wedge_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [mul_ite, mul_zero]
  have hR1 : wedge (contract X α) β U = ∑ j, ∑ S, ∑ T,
      (if j ∈ S then H1 X α β U j T (S.erase j) S else 0) := by
    rw [wedge_eq]
    have step : ∀ S T, (if Disjoint S T ∧ S ∪ T = U then
        (-1 : R) ^ invCount S T * contract X α S * β T else 0) =
        ∑ j, (if j ∈ S then 0 else H1 X α β U j T S (insert j S)) := by
      intro S T
      unfold H1 contract
      by_cases hc : Disjoint S T ∧ S ∪ T = U
      · simp only [hc, and_self, if_true]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · simp [hc]
    rw [Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => step S T, swap3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun T _ => reindex j (fun S S2 => H1 X α β U j T S S2)]
    exact Finset.sum_comm
  have hR2 : wedge (par α) (contract X β) U = ∑ j, ∑ S, ∑ T,
      (if j ∈ T then H2 X α β U j S (T.erase j) T else 0) := by
    rw [wedge_eq]
    have step : ∀ S T, (if Disjoint S T ∧ S ∪ T = U then
        (-1 : R) ^ invCount S T * par α S * contract X β T else 0) =
        ∑ j, (if j ∈ T then 0 else H2 X α β U j S T (insert j T)) := by
      intro S T
      unfold H2 contract par
      by_cases hc : Disjoint S T ∧ S ∪ T = U
      · simp only [hc, and_self, if_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · simp [hc]
    rw [Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => step S T, swap3]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun S _ => reindex j (fun T T2 => H2 X α β U j S T T2)
  rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact pw X α β U j S T

theorem wedge_smul_left (c : R) (α β : Finset (Fin n) → R) (U : Finset (Fin n)) :
    wedge (fun S => c * α S) β U = c * wedge α β U := by
  unfold wedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_; ring

theorem cartan_hom (X : Fin n → R) (p : ℕ) (α β : Finset (Fin n) → R)
    (h : ∀ S, S.card ≠ p → α S = 0) :
    contract X (wedge α β) =
      wedge (contract X α) β + fun U => (-1 : R) ^ p * wedge α (contract X β) U := by
  funext U
  rw [cartan_gen, Pi.add_apply]
  congr 1
  have : par α = fun S => (-1 : R) ^ p * α S := by
    funext S
    unfold par
    by_cases hS : S.card = p
    · rw [hS]
    · rw [h S hS]; ring
  rw [this, wedge_smul_left]


theorem contract_zero (X : Fin n → R) : contract X (0 : Finset (Fin n) → R) = 0 := by
  funext S; simp [contract]

theorem contract_add (X : Fin n → R) (α β : Finset (Fin n) → R) :
    contract X (α + β) = contract X α + contract X β := by
  funext S
  simp only [contract, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem contract_smul (X : Fin n → R) (r : R) (α : Finset (Fin n) → R) :
    contract X (fun S => r * α S) = fun S => r * contract X α S := by
  funext S
  simp only [contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem contract_homog_zero (X : Fin n → R) (ω : Finset (Fin n) → R) :
    contract X (homogPart 0 ω) = 0 := by
  funext S
  simp only [contract, homogPart, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h1 h2
  · rfl
  · exact absurd h2 (by simp)
  · ring

theorem contract_homog_succ (X : Fin n → R) (ω : Finset (Fin n) → R) (q : ℕ) :
    contract X (homogPart (q + 1) ω) = homogPart q (contract X ω) := by
  funext S
  simp only [contract, homogPart]
  by_cases hS : S.card = q
  · rw [if_pos hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj]
    · rw [if_neg hj, if_neg hj, if_pos (by rw [Finset.card_insert_of_notMem hj, hS])]
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj]
    · rw [if_neg hj, if_neg (by rw [Finset.card_insert_of_notMem hj]; omega)]; ring

section ideal
variable {I : Set (Finset (Fin n) → R)}

theorem hI_zero (h : IsHomogIdeal I) : (0 : Finset (Fin n) → R) ∈ I := h.1
theorem hI_add (h : IsHomogIdeal I) {α β} : α ∈ I → β ∈ I → α + β ∈ I := h.2.1 α β
theorem hI_smul (h : IsHomogIdeal I) (r : R) {α} : α ∈ I → (fun S => r * α S) ∈ I := h.2.2.1 r α
theorem hI_left (h : IsHomogIdeal I) {α} (β) : α ∈ I → wedge α β ∈ I := h.2.2.2.1 α β
theorem hI_right (h : IsHomogIdeal I) (α) {β} : β ∈ I → wedge α β ∈ I := h.2.2.2.2.1 α β
theorem hI_homog (h : IsHomogIdeal I) {α} : α ∈ I → ∀ p, homogPart p α ∈ I := h.2.2.2.2.2 α

theorem hI_sum (h : IsHomogIdeal I) {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin n) → R)
    (hf : ∀ i ∈ s, f i ∈ I) : (∑ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hI_zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hI_add h (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem hI_par (h : IsHomogIdeal I) {α} (hα : α ∈ I) : par α ∈ I := by
  have e : par α = ∑ p ∈ Finset.range (n + 1), (fun S => (-1 : R) ^ p * homogPart p α S) := by
    funext S
    rw [Finset.sum_apply]
    simp only [par, homogPart, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    exact Finset.mem_range.2 (by omega)
  rw [e]
  exact hI_sum h _ _ fun p _ => hI_smul h _ (hI_homog h hα p)

theorem step_ideal (h : IsHomogIdeal I) :
    IsHomogIdeal {ω | ω ∈ I ∧ ∀ X : Fin n → R, contract X ω ∈ I} := by
  refine ⟨⟨hI_zero h, fun X => by rw [contract_zero]; exact hI_zero h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro α β ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨hI_add h h1 h3, fun X => by rw [contract_add]; exact hI_add h (h2 X) (h4 X)⟩
  · rintro r α ⟨h1, h2⟩
    exact ⟨hI_smul h r h1, fun X => by rw [contract_smul]; exact hI_smul h r (h2 X)⟩
  · rintro α β ⟨h1, h2⟩
    refine ⟨hI_left h β h1, fun X => ?_⟩
    have : contract X (wedge α β) = wedge (contract X α) β + wedge (par α) (contract X β) := by
      funext U; exact cartan_gen X α β U
    rw [this]
    exact hI_add h (hI_left h _ (h2 X)) (hI_left h _ (hI_par h h1))
  · rintro α β ⟨h1, h2⟩
    refine ⟨hI_right h α h1, fun X => ?_⟩
    have : contract X (wedge α β) = wedge (contract X α) β + wedge (par α) (contract X β) := by
      funext U; exact cartan_gen X α β U
    rw [this]
    exact hI_add h (hI_right h _ h1) (hI_right h _ (h2 X))
  · rintro α ⟨h1, h2⟩ p
    refine ⟨hI_homog h h1 p, fun X => ?_⟩
    cases p with
    | zero => rw [contract_homog_zero]; exact hI_zero h
    | succ q => rw [contract_homog_succ]; exact hI_homog h (h2 X) q

theorem sym_one (I : Set (Finset (Fin n) → R)) : symbolicPow I 1 = I := rfl

theorem sym_succ (I : Set (Finset (Fin n) → R)) {k : ℕ} (hk : 1 ≤ k) :
    symbolicPow I (k + 1) = {ω | ω ∈ symbolicPow I k ∧ ∀ X : Fin n → R, contract X ω ∈ symbolicPow I k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

theorem sym_ideal (h : IsHomogIdeal I) : ∀ k ≥ 1, IsHomogIdeal (symbolicPow I k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => rw [sym_succ I hk]; exact step_ideal ih

theorem sym_mono {k : ℕ} (hk : 1 ≤ k) {ω} (hω : ω ∈ symbolicPow I (k + 1)) : ω ∈ symbolicPow I k := by
  rw [sym_succ I hk] at hω; exact hω.1

theorem sym_contract {k : ℕ} (hk : 1 ≤ k) {ω} (hω : ω ∈ symbolicPow I (k + 1)) (X : Fin n → R) :
    contract X ω ∈ symbolicPow I k := by
  rw [sym_succ I hk] at hω; exact hω.2 X

theorem iter_char : ∀ k ≥ 1, ∀ ω, ω ∈ symbolicPow I k ↔
    ∀ Xs : List (Fin n → R), Xs.length < k → iterContract Xs ω ∈ I := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro ω
    constructor
    · intro hω Xs hXs
      rw [List.length_eq_zero_iff.1 (show Xs.length = 0 by omega)]; exact hω
    · intro H; exact H [] (by simp)
  | succ k hk ih =>
    intro ω
    rw [sym_succ I hk]
    constructor
    · rintro ⟨h1, h2⟩ Xs hXs
      cases Xs with
      | nil => exact (ih ω).1 h1 [] (by simp; omega)
      | cons X Xs => exact (ih _).1 (h2 X) Xs (by simp at hXs; omega)
    · intro H
      refine ⟨(ih ω).2 fun Xs hXs => H Xs (by omega), fun X => (ih _).2 fun Xs hXs => ?_⟩
      exact H (X :: Xs) (by simp; omega)

theorem mult (h : IsHomogIdeal I) : ∀ N a b, 1 ≤ a → 1 ≤ b → a + b = N → ∀ α β,
    α ∈ symbolicPow I a → β ∈ symbolicPow I b → wedge α β ∈ symbolicPow I N := by
  intro N
  induction N with
  | zero => intro a b ha hb hN; omega
  | succ N ih =>
    intro a b ha hb hN α β hα hβ
    have hN1 : 1 ≤ N := by omega
    have hJ := sym_ideal h N hN1
    rw [sym_succ I hN1]
    refine ⟨?_, fun X => ?_⟩
    · by_cases ha2 : 2 ≤ a
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        exact ih a' b (by omega) hb (by omega) α β (sym_mono (by omega) hα) hβ
      · by_cases hb2 : 2 ≤ b
        · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          exact ih a b' ha (by omega) (by omega) α β hα (sym_mono (by omega) hβ)
        · have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          have hN' : N = 1 := by omega
          subst ha1 hb1 hN'
          exact hI_left h β hα
    · have : contract X (wedge α β) = wedge (contract X α) β + wedge (par α) (contract X β) := by
        funext U; exact cartan_gen X α β U
      rw [this]
      refine hI_add hJ ?_ ?_
      · by_cases ha2 : 2 ≤ a
        · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          exact ih a' b (by omega) hb (by omega) _ β (sym_contract (by omega) hα X) hβ
        · have ha1 : a = 1 := by omega
          subst ha1
          have : b = N := by omega
          subst this
          exact hI_right hJ _ hβ
      · have hpa : par α ∈ symbolicPow I a := hI_par (sym_ideal h a ha) hα
        by_cases hb2 : 2 ≤ b
        · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          exact ih a b' ha (by omega) (by omega) _ _ hpa (sym_contract (by omega) hβ X)
        · have hb1 : b = 1 := by omega
          subst hb1
          have : a = N := by omega
          subst this
          exact hI_left hJ _ hpa

theorem pow_sub (h : IsHomogIdeal I) {k : ℕ} {ω} (hω : InIdealPow I k ω) :
    1 ≤ k → ω ∈ symbolicPow I k := by
  induction hω with
  | base hα => intro _; exact hα
  | zero => intro hk; exact hI_zero (sym_ideal h _ hk)
  | add _ _ ih1 ih2 => intro hk; exact hI_add (sym_ideal h _ hk) (ih1 hk) (ih2 hk)
  | @mul k α β hα hβ ih =>
    intro _
    by_cases hk : k = 0
    · subst hk; exact hI_left h β hα
    · exact mult h (k + 1) 1 k le_rfl (by omega) (by omega) α β hα (ih (by omega))

end ideal


/-- vanishing below a weight threshold -/
def Qs (wt : Finset (Fin n) → ℕ) (m : ℕ) : Set (Finset (Fin n) → R) :=
  {ω | ∀ S, wt S < m → ω S = 0}

/-- a single basis form -/
def sgl (A : Finset (Fin n)) (c : R) : Finset (Fin n) → R := fun T => if T = A then c else 0

theorem Qs_ideal (wt : Finset (Fin n) → ℕ) (hmono : ∀ S U, S ⊆ U → wt S ≤ wt U) (m : ℕ) :
    IsHomogIdeal (Qs (R := R) wt m) := by
  refine ⟨fun S _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β hα hβ S hS; simp [hα S hS, hβ S hS]
  · intro r α hα S hS; simp [hα S hS]
  · intro α β hα U hU
    unfold wedge
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hα S (lt_of_le_of_lt (hmono S U (Finset.mem_powerset.1 hS)) hU)]; ring
  · intro α β hβ U hU
    unfold wedge
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hβ _ (lt_of_le_of_lt (hmono _ U Finset.sdiff_subset) hU)]; ring
  · intro α hα p S hS
    simp [homogPart, hα S hS]

theorem contract_single (j : Fin n) (ω : Finset (Fin n) → R) (S : Finset (Fin n)) :
    contract (Pi.single j 1) ω S = if j ∈ S then 0 else (-1) ^ posIn j S * ω (insert j S) := by
  unfold contract
  rw [Finset.sum_eq_single j]
  · split_ifs <;> simp
  · intro i _ hi
    split_ifs <;> simp [Pi.single_apply, hi]
  · simp

theorem Qs_step (wt : Finset (Fin n) → ℕ)
    (hins : ∀ j S, j ∉ S → wt (insert j S) ≤ wt S + 1)
    (hdec : ∀ S, 1 ≤ wt S → ∃ j ∈ S, wt (S.erase j) + 1 ≤ wt S) {m : ℕ} (hm : 1 ≤ m)
    (ω : Finset (Fin n) → R) :
    (ω ∈ Qs wt m ∧ ∀ X : Fin n → R, contract X ω ∈ Qs wt m) ↔ ω ∈ Qs wt (m + 1) := by
  constructor
  · rintro ⟨h1, h2⟩ S hS
    by_cases hS' : wt S < m
    · exact h1 S hS'
    · obtain ⟨j, hj, hj'⟩ := hdec S (by omega)
      have := h2 (Pi.single j 1) (S.erase j) (by omega)
      rw [contract_single, if_neg (Finset.notMem_erase j S), Finset.insert_erase hj] at this
      exact ((isUnit_neg_one (α := R)).pow _).mul_right_eq_zero.1 this
  · intro h
    refine ⟨fun S hS => h S (by omega), fun X S hS => ?_⟩
    unfold contract
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rfl
    · rw [h _ (by have := hins j S hj; omega)]; ring

theorem sym_Qs (wt : Finset (Fin n) → ℕ) (hmono : ∀ S U, S ⊆ U → wt S ≤ wt U)
    (hins : ∀ j S, j ∉ S → wt (insert j S) ≤ wt S + 1)
    (hdec : ∀ S, 1 ≤ wt S → ∃ j ∈ S, wt (S.erase j) + 1 ≤ wt S) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k ≥ 1, symbolicPow (Qs (R := R) wt m) k = Qs wt (m + k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [sym_one]; congr 1
  | succ k hk ih =>
    rw [sym_succ _ hk, ih]
    ext ω
    have := Qs_step (R := R) wt hins hdec (m := m + k - 1) (by omega) ω
    rw [show m + (k + 1) - 1 = m + k - 1 + 1 by omega, ← this]
    rfl

theorem sgl_zero (A : Finset (Fin n)) : sgl A (0 : R) = 0 := by
  funext T; simp [sgl]

theorem wedge_sgl (A B : Finset (Fin n)) (a b : R) (h : Disjoint A B) :
    wedge (sgl A a) (sgl B b) = sgl (A ∪ B) ((-1) ^ invCount A B * a * b) := by
  funext U
  rw [wedge_eq, Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp only [sgl, if_true]
      by_cases hU : U = A ∪ B
      · rw [if_pos hU, if_pos ⟨h, hU.symm⟩]
      · rw [if_neg hU, if_neg (fun hc => hU hc.2.symm)]
    · intro T _ hT; simp [sgl, hT]
    · simp
  · intro S _ hS
    refine Finset.sum_eq_zero fun T _ => ?_
    simp [sgl, hS]
  · simp

theorem pow_sum {I : Set (Finset (Fin n) → R)} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → R) (hf : ∀ i ∈ s, InIdealPow I k (f i)) :
    InIdealPow I k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InIdealPow.zero : InIdealPow I k 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InIdealPow.add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem pow_of_sgl {I : Set (Finset (Fin n) → R)} (L : ℕ → Finset (Fin n) → Prop)
    (h1 : ∀ S c, L 1 S → sgl S c ∈ I)
    (h2 : ∀ k ≥ 1, ∀ S, L (k + 1) S → ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ L 1 A ∧ L k B) :
    ∀ k ≥ 1, ∀ S (c : R), L k S → InIdealPow I k (sgl S c) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro S c hS; exact InIdealPow.base (h1 S c hS)
  | succ k hk ih =>
    intro S c hS
    obtain ⟨A, B, hd, rfl, hA, hB⟩ := h2 k hk S hS
    have e : wedge (sgl A ((-1) ^ invCount A B * c)) (sgl B (1 : R)) = sgl (A ∪ B) c := by
      rw [wedge_sgl A B _ _ hd]
      congr 1
      have : (-1 : R) ^ invCount A B * (-1) ^ invCount A B = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination c * this
    rw [← e]
    exact InIdealPow.mul (h1 A _ hA) (ih B 1 hB)

theorem decomp (ω : Finset (Fin n) → R) : ω = ∑ S, sgl S (ω S) := by
  funext U
  rw [Finset.sum_apply]
  simp [sgl]

theorem pow_of_Q {I : Set (Finset (Fin n) → R)} (L : ℕ → Finset (Fin n) → Prop)
    (h1 : ∀ S c, L 1 S → sgl S c ∈ I)
    (h2 : ∀ k ≥ 1, ∀ S, L (k + 1) S → ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ L 1 A ∧ L k B)
    {k : ℕ} (hk : 1 ≤ k) (ω : Finset (Fin n) → R) (hω : ∀ S, ¬ L k S → ω S = 0) :
    InIdealPow I k ω := by
  classical
  rw [decomp ω]
  refine pow_sum _ _ fun S _ => ?_
  by_cases hS : L k S
  · exact pow_of_sgl L h1 h2 k hk S _ hS
  · rw [hω S hS, sgl_zero]; exact InIdealPow.zero


/-- count of small indices -/
def cnt (r : ℕ) (S : Finset (Fin n)) : ℕ := (S.filter (fun i => i.val < r)).card

theorem cnt_mono (r : ℕ) : ∀ S U : Finset (Fin n), S ⊆ U → cnt r S ≤ cnt r U :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem cnt_ins (r : ℕ) : ∀ (j : Fin n) S, j ∉ S → cnt r (insert j S) ≤ cnt r S + 1 := by
  intro j S _
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

theorem cnt_dec (r : ℕ) : ∀ S : Finset (Fin n), 1 ≤ cnt r S →
    ∃ j ∈ S, j.val < r ∧ cnt r (S.erase j) + 1 = cnt r S := by
  intro S hS
  unfold cnt at *
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hS
  have hj' := Finset.mem_filter.1 hj
  refine ⟨j, hj'.1, hj'.2, ?_⟩
  rw [Finset.filter_erase, Finset.card_erase_of_mem hj]
  omega

theorem card_dec : ∀ S : Finset (Fin n), 1 ≤ S.card → ∃ j ∈ S, (S.erase j).card + 1 ≤ S.card := by
  intro S hS
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hS
  exact ⟨j, hj, by rw [Finset.card_erase_of_mem hj]; omega⟩

theorem pf_eq (r : ℕ) : pfaffianIdeal R n r = Qs (cnt r) 1 := by
  ext ω
  simp only [pfaffianIdeal, Qs, cnt, Set.mem_setOf_eq]
  constructor
  · intro h S hS; exact h S (by omega)
  · intro h S hS; exact h S (by omega)

theorem deg_eq (d : ℕ) : degIdeal R n d = Qs Finset.card d := rfl

theorem deg_pow_le {d : ℕ} : ∀ {k} {ω : Finset (Fin n) → R}, InIdealPow (degIdeal R n d) k ω →
    ω ∈ degIdeal R n (k * d) := by
  intro k ω h
  induction h with
  | base hα => simpa using hα
  | zero => exact (Qs_ideal (R := R) Finset.card (fun _ _ h => Finset.card_le_card h) _).1
  | add _ _ ih1 ih2 =>
    exact (Qs_ideal (R := R) Finset.card (fun _ _ h => Finset.card_le_card h) _).2.1 _ _ ih1 ih2
  | @mul k α β hα _ ih =>
    intro U hU
    unfold wedge
    refine Finset.sum_eq_zero fun S hS => ?_
    have hsub := Finset.mem_powerset.1 hS
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    by_cases h1 : S.card < d
    · rw [hα S h1]; ring
    · rw [ih (U \ S) (by rw [Nat.add_mul] at hU; omega)]; ring

end OMA.X174w3C

open OMA.S_mo_480757 OMA.X174w3C in
theorem OMA.solution : type_of% @OMA.S_mo_480757.main := by
  intro R _ n
  refine ⟨fun X p α β h => cartan_hom X p α β h, cc, ?_, ?_, ?_⟩
  · intro I hI
    exact ⟨sym_ideal hI, iter_char, fun a ha b hb α β hα hβ => mult hI (a + b) a b ha hb rfl α β hα hβ,
      fun k hk ω hω => pow_sub hI hω hk⟩
  · intro r k _ hk
    have hid : IsHomogIdeal (pfaffianIdeal R n r) := by
      rw [pf_eq]; exact Qs_ideal _ (cnt_mono r) 1
    have hsym : symbolicPow (pfaffianIdeal R n r) k = Qs (cnt r) k := by
      rw [pf_eq, sym_Qs (cnt r) (cnt_mono r) (cnt_ins r)
        (fun S hS => by obtain ⟨j, hj, _, h⟩ := cnt_dec r S hS; exact ⟨j, hj, le_of_eq h⟩) le_rfl k hk]
      congr 1; omega
    refine ⟨hid, fun ω => by rw [hsym]; rfl, fun ω => ?_⟩
    constructor
    · intro hω
      rw [hsym] at hω
      refine pow_of_Q (fun k S => k ≤ cnt r S) ?_ ?_ hk ω (fun S hS => hω S (by omega))
      · intro S c hS T hT
        simp only [sgl]
        rw [if_neg]
        rintro rfl
        rw [pf_eq] at *
        simp only [cnt] at hS hT
        omega
      · intro k _ S hS
        obtain ⟨j, hj, hjr, hdec⟩ := cnt_dec r S (by omega)
        refine ⟨{j}, S.erase j, by simp, ?_, ?_, by omega⟩
        · rw [← Finset.insert_eq, Finset.insert_erase hj]
        · simp only [cnt]; rw [Finset.filter_singleton, if_pos hjr]; simp
    · intro hω; exact pow_sub hid hω hk
  · intro d k hd hk
    have hmono : ∀ S U : Finset (Fin n), S ⊆ U → S.card ≤ U.card := fun _ _ h => Finset.card_le_card h
    have hins : ∀ (j : Fin n) (S : Finset (Fin n)), j ∉ S → (insert j S).card ≤ S.card + 1 :=
      fun j S _ => Finset.card_insert_le _ _
    have hid : IsHomogIdeal (degIdeal R n d) := Qs_ideal _ hmono d
    have hsym : symbolicPow (degIdeal R n d) k = degIdeal R n (d + k - 1) :=
      sym_Qs Finset.card hmono hins card_dec hd k hk
    have hpow : ∀ ω, InIdealPow (degIdeal R n d) k ω ↔ ω ∈ degIdeal R n (k * d) := by
      intro ω
      constructor
      · exact deg_pow_le
      · intro hω
        refine pow_of_Q (fun k S => k * d ≤ S.card) ?_ ?_ hk ω (fun S hS => hω S (by omega))
        · intro S c hS T hT
          simp only [sgl]
          rw [if_neg]
          rintro rfl
          omega
        · intro k _ S hS
          obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := S) (n := d)
            (by rw [Nat.add_mul] at hS; omega)
          refine ⟨A, S \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA, by simp [hAc], ?_⟩
          have := Finset.card_sdiff_add_card_eq_card hA
          show k * d ≤ (S \ A).card
          rw [Nat.add_mul] at hS
          omega
    refine ⟨hid, fun ω => by rw [hsym], hpow, ?_⟩
    intro hnt hd2 hk2 hn
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := d + k - 1) (by simpa using hn)
    refine ⟨sgl S 1, ?_, ?_⟩
    · rw [hsym]
      intro T hT
      simp only [sgl]
      rw [if_neg]
      rintro rfl
      omega
    · intro h
      have h1 := (hpow _).1 h S (by
        rw [hS]
        have : (k - 1) * (d - 1) ≥ 1 := Nat.one_le_iff_ne_zero.2 (by
          apply Nat.mul_ne_zero <;> omega)
        have e : (k - 1) * (d - 1) + d + k = k * d + 1 := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        omega)
      simp [sgl] at h1
