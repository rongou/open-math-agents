import OMAStatements.S_mo_34260
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.P_mo_34260

open OMA.S_mo_34260

section QArithmetic

variable {k : Type*} [Field k]

private lemma q_sub_inv_ne_zero {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq2
  have h' : q = q⁻¹ := sub_eq_zero.mp h
  calc q ^ 2 = q * q := sq q
    _ = q * q⁻¹ := by rw [← h']
    _ = 1 := mul_inv_cancel₀ hq

private lemma qWeight1_mul_inv {q : k} (hq : q ≠ 0) (a : Fin 4) :
    qWeight1 k q a * qWeight1 k q⁻¹ a = 1 := by
  fin_cases a
  · simp [qWeight1, inv_mul_cancel₀ hq]
  · simp [qWeight1]
  · simp [qWeight1]
  · simp [qWeight1, mul_inv_cancel₀ hq]

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

private lemma qWeight1_eq_zpow (q : k) (a : Fin 4) :
    qWeight1 k q a = q ^ ((qDeg1 a : ℤ) - 1) := by
  fin_cases a
  · simp [qWeight1, qDeg1]
  · simp [qWeight1, qDeg1]
  · simp [qWeight1, qDeg1]
  · simp [qWeight1, qDeg1]

private lemma qWeight_eq_zpow {n : ℕ} {q : k} (hq : q ≠ 0) (s : Fin n → Fin 4) :
    qWeight k q s = q ^ ((qDeg s : ℤ) - (n : ℤ)) := by
  unfold qWeight qDeg
  have hprod : ∏ i : Fin n, qWeight1 k q (s i) =
      ∏ i : Fin n, q ^ ((qDeg1 (s i) : ℤ) - 1) :=
    Finset.prod_congr rfl fun i _ => qWeight1_eq_zpow q (s i)
  have hzprod : ∀ S : Finset (Fin n),
      ∏ i ∈ S, q ^ ((qDeg1 (s i) : ℤ) - 1) = q ^ (∑ i ∈ S, ((qDeg1 (s i) : ℤ) - 1)) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hq]
  rw [hprod, hzprod]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sum]

private lemma qWeight_mul_inv {n : ℕ} {q : k} (hq : q ≠ 0) (s : Fin n → Fin 4) :
    qWeight k q s * qWeight k q⁻¹ s = 1 := by
  unfold qWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => qWeight1_mul_inv hq (s i)

private lemma qWeight_inv_mul {n : ℕ} {q : k} (hq : q ≠ 0) (s : Fin n → Fin 4) :
    qWeight k q⁻¹ s * qWeight k q s = 1 := by
  rw [mul_comm]
  exact qWeight_mul_inv hq s

private lemma qInt_neg (q : k) (m : ℤ) : qInt k q (-m) = -qInt k q m := by
  unfold qInt
  rw [neg_neg]
  ring

private lemma qInt_ne_zero {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    qInt k q (m : ℤ) ≠ 0 := by
  unfold qInt
  have hsub : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hq2
  refine mul_ne_zero ?_ (inv_ne_zero hsub)
  intro h
  have h1 : q ^ (m : ℤ) = q ^ (-(m : ℤ)) := sub_eq_zero.mp h
  have h2 : q ^ (2 * m) = 1 := by
    have h3 : q ^ ((m : ℤ) + (m : ℤ)) = 1 := by
      calc q ^ ((m : ℤ) + (m : ℤ))
          = q ^ (m : ℤ) * q ^ (m : ℤ) := zpow_add₀ hq _ _
        _ = q ^ (-(m : ℤ)) * q ^ (m : ℤ) := by rw [h1]
        _ = q ^ (-(m : ℤ) + (m : ℤ)) := (zpow_add₀ hq _ _).symm
        _ = 1 := by simp
    have h4 : ((m : ℤ) + (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by omega
    rw [h4, zpow_natCast] at h3
    exact h3
  exact hqn m hm1 hmn h2

private lemma qInt_succ {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (r : ℕ) :
    qInt k q (r : ℤ) * q ^ ((r : ℤ) - 1) + q ^ (2 * (r : ℤ)) =
      qInt k q ((r + 1 : ℕ) : ℤ) * q ^ (r : ℤ) := by
  have hsub : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hq2
  apply mul_right_cancel₀ hsub
  unfold qInt
  have hL :
      ((q ^ (r : ℤ) - q ^ (-(r : ℤ))) * (q - q⁻¹)⁻¹ * q ^ ((r : ℤ) - 1) +
        q ^ (2 * (r : ℤ))) * (q - q⁻¹) =
      (q ^ (r : ℤ) - q ^ (-(r : ℤ))) * q ^ ((r : ℤ) - 1) +
        q ^ (2 * (r : ℤ)) * (q - q⁻¹) := by
    rw [add_mul, mul_assoc ((q ^ (r : ℤ) - q ^ (-(r : ℤ))) * (q - q⁻¹)⁻¹),
      mul_comm (q ^ ((r : ℤ) - 1)), ← mul_assoc, mul_assoc (q ^ (r : ℤ) - q ^ (-(r : ℤ))),
      inv_mul_cancel₀ hsub, mul_one]
  have hR :
      ((q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * (q - q⁻¹)⁻¹ * q ^ (r : ℤ)) *
        (q - q⁻¹) =
      (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * q ^ (r : ℤ) := by
    rw [mul_assoc ((q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * (q - q⁻¹)⁻¹),
      mul_comm (q ^ (r : ℤ)), ← mul_assoc,
      mul_assoc (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))),
      inv_mul_cancel₀ hsub, mul_one]
  rw [hL, hR]
  have e1 : q ^ (r : ℤ) * q ^ ((r : ℤ) - 1) = q ^ (2 * (r : ℤ) - 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have e2 : q ^ (-(r : ℤ)) * q ^ ((r : ℤ) - 1) = q⁻¹ := by
    rw [← zpow_add₀ hq]; have : -(r : ℤ) + ((r : ℤ) - 1) = -1 := by ring
    rw [this, zpow_neg_one]
  have e3 : q ^ (2 * (r : ℤ)) * q = q ^ (2 * (r : ℤ) + 1) := by
    rw [← zpow_add_one₀ hq]
  have e4 : q ^ (2 * (r : ℤ)) * q⁻¹ = q ^ (2 * (r : ℤ) - 1) :=
    (zpow_sub_one₀ hq _).symm
  have e5 : q ^ ((r + 1 : ℕ) : ℤ) * q ^ (r : ℤ) = q ^ (2 * (r : ℤ) + 1) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  have e6 : q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (r : ℤ) = q⁻¹ := by
    rw [← zpow_add₀ hq]; have : -((r + 1 : ℕ) : ℤ) + (r : ℤ) = -1 := by push_cast; ring
    rw [this, zpow_neg_one]
  rw [sub_mul, mul_sub, sub_mul, e1, e2, e3, e4, e5, e6]
  ring

private lemma qInt_succ_neg {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (r : ℕ) :
    qInt k q (r : ℤ) * q ^ (1 - (r : ℤ)) + q ^ (-(2 * (r : ℤ))) =
      qInt k q ((r + 1 : ℕ) : ℤ) * q ^ (-(r : ℤ)) := by
  have hsub : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hq2
  apply mul_right_cancel₀ hsub
  unfold qInt
  have hL :
      ((q ^ (r : ℤ) - q ^ (-(r : ℤ))) * (q - q⁻¹)⁻¹ * q ^ (1 - (r : ℤ)) +
        q ^ (-(2 * (r : ℤ)))) * (q - q⁻¹) =
      (q ^ (r : ℤ) - q ^ (-(r : ℤ))) * q ^ (1 - (r : ℤ)) +
        q ^ (-(2 * (r : ℤ))) * (q - q⁻¹) := by
    rw [add_mul, mul_assoc ((q ^ (r : ℤ) - q ^ (-(r : ℤ))) * (q - q⁻¹)⁻¹),
      mul_comm (q ^ (1 - (r : ℤ))), ← mul_assoc, mul_assoc (q ^ (r : ℤ) - q ^ (-(r : ℤ))),
      inv_mul_cancel₀ hsub, mul_one]
  have hR :
      ((q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * (q - q⁻¹)⁻¹ * q ^ (-(r : ℤ))) *
        (q - q⁻¹) =
      (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * q ^ (-(r : ℤ)) := by
    rw [mul_assoc ((q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * (q - q⁻¹)⁻¹),
      mul_comm (q ^ (-(r : ℤ))), ← mul_assoc,
      mul_assoc (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))),
      inv_mul_cancel₀ hsub, mul_one]
  rw [hL, hR]
  have e1 : q ^ (r : ℤ) * q ^ (1 - (r : ℤ)) = q := by
    rw [← zpow_add₀ hq]; have : (r : ℤ) + (1 - (r : ℤ)) = 1 := by ring
    rw [this, zpow_one]
  have e2 : q ^ (-(r : ℤ)) * q ^ (1 - (r : ℤ)) = q ^ (1 - 2 * (r : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have e3 : q ^ (-(2 * (r : ℤ))) * q = q ^ (1 - 2 * (r : ℤ)) := by
    rw [← zpow_add_one₀ hq]; congr 1; ring
  have e4 : q ^ (-(2 * (r : ℤ))) * q⁻¹ = q ^ (-(2 * (r : ℤ)) - 1) :=
    (zpow_sub_one₀ hq _).symm
  have e5 : q ^ ((r + 1 : ℕ) : ℤ) * q ^ (-(r : ℤ)) = q := by
    rw [← zpow_add₀ hq]; have : ((r + 1 : ℕ) : ℤ) + -(r : ℤ) = 1 := by push_cast; ring
    rw [this, zpow_one]
  have e6 : q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (-(r : ℤ)) = q ^ (-(2 * (r : ℤ)) - 1) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  rw [sub_mul, mul_sub, sub_mul, e1, e2, e3, e4, e5, e6]
  ring

private lemma prod_telescoping {n : ℕ} (a b : Fin n → k) :
    ∑ i : Fin n,
      (∏ j ∈ Finset.univ.filter (· < i), a j) * (b i - a i) *
        (∏ j ∈ Finset.univ.filter (i < ·), b j) =
      (∏ j : Fin n, b j) - (∏ j : Fin n, a j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast_lt : Finset.univ.filter (· < Fin.last m) =
        Finset.univ.map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hx
        exact ⟨⟨x.1, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2
    have hlast_gt : Finset.univ.filter (Fin.last m < ·) = ∅ := by
      ext x
      simp [Fin.le_last]
    have hcast_lt (i : Fin m) :
        (Finset.univ.filter (· < i.castSucc)) =
          (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hx
        have hlt : x.1 < m := lt_trans hx i.2
        exact ⟨⟨x.1, hlt⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hcast_gt (i : Fin m) :
        Finset.univ.filter (i.castSucc < ·) =
          insert (Fin.last m) ((Finset.univ.filter (i < ·)).map Fin.castSuccEmb) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hx
        by_cases hlast : x = Fin.last m
        · exact Or.inl hlast
        · right
          have hlt : x.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h => hlast (Fin.ext h))
          exact ⟨⟨x.1, hlt⟩, hx, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact i.2
        · exact hy
    have hsum :
        ∑ i : Fin m,
            (∏ j ∈ Finset.univ.filter (· < i.castSucc), a j) * (b i.castSucc - a i.castSucc) *
              (∏ j ∈ Finset.univ.filter (i.castSucc < ·), b j) =
          (∑ i : Fin m,
            (∏ j ∈ Finset.univ.filter (· < i), a j.castSucc) * (b i.castSucc - a i.castSucc) *
              (∏ j ∈ Finset.univ.filter (i < ·), b j.castSucc)) * b (Fin.last m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcast_lt i, hcast_gt i, Finset.prod_map, Finset.prod_insert]
      · rw [Finset.prod_map]
        simp only [Fin.castSuccEmb_apply]
        ring
      · simp [Fin.ne_of_lt]
    rw [hsum, ih (fun i => a i.castSucc) (fun i => b i.castSucc), hlast_lt, hlast_gt,
      Finset.prod_map, Finset.prod_empty]
    simp only [Fin.castSuccEmb_apply, mul_one]
    ring

end QArithmetic

section DegreeAndRepresentation

variable {k : Type*} [Field k]

private lemma qDeg_update_0_of_3 {n : ℕ} (s : Fin n → Fin 4) (i : Fin n) (hsi : s i = 3) :
    qDeg (Function.update s i 0) + 2 = qDeg s := by
  unfold qDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, qDeg1 (Function.update s i 0 j) =
        ∑ j ∈ Finset.univ.erase i, qDeg1 (s j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsi, Function.update_self, hrest]
  simp [qDeg1, add_comm]

private lemma qDeg_update_3_of_0 {n : ℕ} (s : Fin n → Fin 4) (i : Fin n) (hsi : s i = 0) :
    qDeg (Function.update s i 3) = qDeg s + 2 := by
  have h := qDeg_update_0_of_3 (Function.update s i 3) i (Function.update_self i 3 s)
  have hupd : Function.update (Function.update s i 3) i 0 = s := by
    ext j
    by_cases hij : j = i
    · subst hij; simp [hsi]
    · simp [Function.update_of_ne hij]
  rw [hupd] at h
  exact h.symm

private lemma qDeg_le {n : ℕ} (s : Fin n → Fin 4) : qDeg s ≤ 2 * n := by
  have h1 : ∀ a : Fin 4, qDeg1 a ≤ 2 := by intro a; fin_cases a <;> decide
  unfold qDeg
  calc ∑ i : Fin n, qDeg1 (s i)
      ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => h1 (s i)
    _ = 2 * n := by simp [mul_comm]

private lemma qExtDeg_eq_zero_of_gt {n p : ℕ} (hp : 2 * n < p) (v : QExt k n)
    (hv : v ∈ qExtDeg k n p) : v = 0 := by
  ext s
  exact hv s (Nat.ne_of_lt (lt_of_le_of_lt (qDeg_le s) hp))

private lemma qLefschetzL_deg (n : ℕ) (q : k) (p : ℕ) (v : QExt k n)
    (hv : v ∈ qExtDeg k n p) : qLefschetzL k n q v ∈ qExtDeg k n (p + 2) := by
  intro s hs
  simp only [qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hsi
  · have hupd : qDeg (Function.update s i 0) ≠ p := by
      intro heq
      apply hs
      have h := qDeg_update_0_of_3 s i hsi
      omega
    rw [hv _ hupd, mul_zero]
  · rfl

private lemma qLefschetzL_pow_deg (n : ℕ) (q : k) (p r : ℕ) (v : QExt k n)
    (hv : v ∈ qExtDeg k n p) : (qLefschetzL k n q ^ r) v ∈ qExtDeg k n (p + 2 * r) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    have hstep : (qLefschetzL k n q ^ (r + 1)) v =
        qLefschetzL k n q ((qLefschetzL k n q ^ r) v) := by
      rw [pow_succ']; rfl
    rw [hstep]
    have hdeg : p + 2 * (r + 1) = (p + 2 * r) + 2 := by omega
    rw [hdeg]
    exact qLefschetzL_deg n q (p + 2 * r) _ ih

private lemma qLefschetzLam_deg (n : ℕ) (q : k) (p : ℕ) (v : QExt k n)
    (hv : v ∈ qExtDeg k n (p + 2)) : qLefschetzLam k n q v ∈ qExtDeg k n p := by
  intro s hs
  simp only [qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hsi
  · have hupd : qDeg (Function.update s i 3) ≠ p + 2 := by
      intro heq
      apply hs
      have h := qDeg_update_3_of_0 s i hsi
      omega
    rw [hv _ hupd, mul_zero]
  · rfl

private lemma qLefschetzLam_eq_zero_of_lt_two (n : ℕ) (q : k) (p : ℕ) (hp : p < 2)
    (v : QExt k n) (hv : v ∈ qExtDeg k n p) : qLefschetzLam k n q v = 0 := by
  ext s
  simp only [qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hsi
  · have hupd : qDeg (Function.update s i 3) ≠ p := by
      have h := qDeg_update_3_of_0 s i hsi
      omega
    rw [hv _ hupd, mul_zero]
  · rfl

private lemma qLefschetzK_deg {n : ℕ} {q : k} (hq : q ≠ 0) (p : ℕ) (v : QExt k n)
    (hv : v ∈ qExtDeg k n p) :
    qLefschetzK k n q v = q ^ ((p : ℤ) - (n : ℤ)) • v := by
  ext s
  simp only [qLefschetzK, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hs : qDeg s = p
  · rw [qWeight_eq_zpow hq s, hs]
  · rw [hv s hs, mul_zero, mul_zero]

private lemma qLefschetzKi_deg {n : ℕ} {q : k} (hq : q ≠ 0) (p : ℕ) (v : QExt k n)
    (hv : v ∈ qExtDeg k n p) :
    qLefschetzKi k n q v = q ^ ((n : ℤ) - (p : ℤ)) • v := by
  ext s
  simp only [qLefschetzKi, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hs : qDeg s = p
  · rw [qWeight_eq_zpow (inv_ne_zero hq) s, hs, inv_zpow, ← zpow_neg, neg_sub]
  · rw [hv s hs, mul_zero, mul_zero]

private lemma op_kk_inv {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzK k n q * qLefschetzKi k n q = 1 := by
  apply LinearMap.ext; intro v; funext s
  change qWeight k q s * (qWeight k q⁻¹ s * v s) = v s
  rw [← mul_assoc, qWeight_mul_inv hq s, one_mul]

private lemma op_k_inv_k {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzKi k n q * qLefschetzK k n q = 1 := by
  apply LinearMap.ext; intro v; funext s
  change qWeight k q⁻¹ s * (qWeight k q s * v s) = v s
  rw [← mul_assoc, qWeight_inv_mul hq s, one_mul]

private lemma op_kek {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzK k n q * qLefschetzL k n q * qLefschetzKi k n q =
      q ^ 2 • qLefschetzL k n q := by
  apply LinearMap.ext; intro v; funext s
  change qWeight k q s *
      (∑ i : Fin n, if s i = 3 then
        (∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) *
          (qWeight k q⁻¹ (Function.update s i 0) * v (Function.update s i 0))
      else 0) =
    q ^ 2 *
      (∑ i : Fin n, if s i = 3 then
        (∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) * v (Function.update s i 0)
      else 0)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hsi
  · have hdeg := qDeg_update_0_of_3 s i hsi
    have hw : qWeight k q s * qWeight k q⁻¹ (Function.update s i 0) = q ^ 2 := by
      rw [qWeight_eq_zpow hq s, qWeight_eq_zpow (inv_ne_zero hq) _, inv_zpow, ← zpow_neg,
        ← zpow_add₀ hq]
      have hexp : ((qDeg s : ℤ) - n) + -((qDeg (Function.update s i 0) : ℤ) - n) = (2 : ℤ) := by
        omega
      rw [hexp, zpow_two, pow_two]
    calc qWeight k q s * ((∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) *
            (qWeight k q⁻¹ (Function.update s i 0) * v (Function.update s i 0)))
        = (qWeight k q s * qWeight k q⁻¹ (Function.update s i 0)) *
            ((∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) *
              v (Function.update s i 0)) := by ring
      _ = _ := by rw [hw]
  · simp

private lemma op_kfk {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzK k n q * qLefschetzLam k n q * qLefschetzKi k n q =
      (q ^ 2)⁻¹ • qLefschetzLam k n q := by
  apply LinearMap.ext; intro v; funext s
  change qWeight k q s *
      (∑ i : Fin n, if s i = 0 then
        (∏ j ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s j)) *
          (qWeight k q⁻¹ (Function.update s i 3) * v (Function.update s i 3))
      else 0) =
    (q ^ 2)⁻¹ *
      (∑ i : Fin n, if s i = 0 then
        (∏ j ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s j)) * v (Function.update s i 3)
      else 0)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hsi
  · have hdeg := qDeg_update_3_of_0 s i hsi
    have hw : qWeight k q s * qWeight k q⁻¹ (Function.update s i 3) = (q ^ 2)⁻¹ := by
      rw [qWeight_eq_zpow hq s, qWeight_eq_zpow (inv_ne_zero hq) _, inv_zpow, ← zpow_neg,
        ← zpow_add₀ hq]
      have hexp : ((qDeg s : ℤ) - n) + -((qDeg (Function.update s i 3) : ℤ) - n) = -(2 : ℤ) := by
        omega
      rw [hexp, zpow_neg, zpow_two, pow_two]
    calc qWeight k q s * ((∏ j ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s j)) *
            (qWeight k q⁻¹ (Function.update s i 3) * v (Function.update s i 3)))
        = (qWeight k q s * qWeight k q⁻¹ (Function.update s i 3)) *
            ((∏ j ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s j)) *
              v (Function.update s i 3)) := by ring
      _ = _ := by rw [hw]
  · simp

private lemma op_ef {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    qLefschetzL k n q * qLefschetzLam k n q - qLefschetzLam k n q * qLefschetzL k n q =
      (q - q⁻¹)⁻¹ • (qLefschetzK k n q - qLefschetzKi k n q) := by
  have hsub : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hq2
  apply LinearMap.ext; intro v; funext s
  change (∑ i : Fin n,
        if s i = 3 then
          (∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) *
            (∑ j : Fin n,
              if Function.update s i 0 j = 0 then
                (∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (Function.update s i 0 m)) *
                  v (Function.update (Function.update s i 0) j 3)
              else 0)
        else 0) -
      (∑ j : Fin n,
        if s j = 0 then
          (∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (s m)) *
            (∑ i : Fin n,
              if Function.update s j 3 i = 3 then
                (∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s j 3 m)) *
                  v (Function.update (Function.update s j 3) i 0)
              else 0)
        else 0) =
    (q - q⁻¹)⁻¹ * (qWeight k q s * v s - qWeight k q⁻¹ s * v s)
  let A (i j : Fin n) : k :=
    if s i = 3 then
      if Function.update s i 0 j = 0 then
        (∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m)) *
          ((∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (Function.update s i 0 m)) *
            v (Function.update (Function.update s i 0) j 3))
      else 0
    else 0
  let B (i j : Fin n) : k :=
    if s j = 0 then
      if Function.update s j 3 i = 3 then
        (∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (s m)) *
          ((∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s j 3 m)) *
            v (Function.update (Function.update s j 3) i 0))
      else 0
    else 0
  have hL :
      (∑ i : Fin n,
        if s i = 3 then
          (∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) *
            (∑ j : Fin n,
              if Function.update s i 0 j = 0 then
                (∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (Function.update s i 0 m)) *
                  v (Function.update (Function.update s i 0) j 3)
              else 0)
        else 0) = ∑ i : Fin n, ∑ j : Fin n, A i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hsi : s i = 3
    · simp only [A, hsi, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp [A, hsi]
  have hR :
      (∑ j : Fin n,
        if s j = 0 then
          (∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (s m)) *
            (∑ i : Fin n,
              if Function.update s j 3 i = 3 then
                (∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s j 3 m)) *
                  v (Function.update (Function.update s j 3) i 0)
              else 0)
        else 0) = ∑ i : Fin n, ∑ j : Fin n, B i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hsj : s j = 0
    · simp only [B, hsj, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp [B, hsj]
  have hoff : ∀ i j : Fin n, i ≠ j → A i j = B i j := by
    intro i j hij
    simp only [A, B, Function.update_of_ne hij.symm, Function.update_of_ne hij]
    by_cases hsi : s i = 3
    · by_cases hsj : s j = 0
      · simp only [hsi, hsj, ↓reduceIte]
        rw [Function.update_comm hij]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hj_in : j ∈ Finset.univ.filter (i < ·) := by simp [hlt]
          have hi_in : i ∈ Finset.univ.filter (· < j) := by simp [hlt]
          have hP1 :
              ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m) =
                qWeight1 k q (s j) *
                  ∏ m ∈ (Finset.univ.filter (i < ·)).erase j, qWeight1 k q (s m) :=
            (Finset.mul_prod_erase _ _ hj_in).symm
          have hP2 :
              ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (Function.update s i 0 m) =
                qWeight1 k q⁻¹ 0 *
                  ∏ m ∈ (Finset.univ.filter (· < j)).erase i, qWeight1 k q⁻¹ (s m) := by
            rw [← Finset.mul_prod_erase _ _ hi_in, Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun m hm => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
          have hQ1 :
              ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (s m) =
                qWeight1 k q⁻¹ (s i) *
                  ∏ m ∈ (Finset.univ.filter (· < j)).erase i, qWeight1 k q⁻¹ (s m) :=
            (Finset.mul_prod_erase _ _ hi_in).symm
          have hQ2 :
              ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s j 3 m) =
                qWeight1 k q 3 *
                  ∏ m ∈ (Finset.univ.filter (i < ·)).erase j, qWeight1 k q (s m) := by
            rw [← Finset.mul_prod_erase _ _ hj_in, Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun m hm => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
          rw [hP1, hP2, hQ1, hQ2, hsi, hsj]
          have hw0 : qWeight1 k q 0 = q⁻¹ := rfl
          have hw0i : qWeight1 k q⁻¹ 0 = q := by simp [qWeight1]
          have hw3 : qWeight1 k q 3 = q := rfl
          have hw3i : qWeight1 k q⁻¹ 3 = q⁻¹ := rfl
          rw [hw0, hw0i, hw3, hw3i]
          ring
        · have hP2 :
              ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (Function.update s i 0 m) =
                ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q⁻¹ (s m) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            have hmj : m < j := (Finset.mem_filter.mp hm).2
            rw [Function.update_of_ne (ne_of_lt (lt_trans hmj hgt))]
          have hQ2 :
              ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s j 3 m) =
                ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m) := by
            refine Finset.prod_congr rfl fun m hm => ?_
            have him : i < m := (Finset.mem_filter.mp hm).2
            rw [Function.update_of_ne (ne_of_gt (lt_trans hgt him))]
          rw [hP2, hQ2]
          ring
      · simp [hsi, hsj]
    · simp [hsi]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  have hdiag :
      ∑ i : Fin n, ((∑ j : Fin n, A i j) - (∑ j : Fin n, B i j)) =
        ∑ i : Fin n, (A i i - B i i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hoff i j hji.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag]
  apply mul_left_cancel₀ hsub
  rw [← mul_assoc, mul_inv_cancel₀ hsub, one_mul, Finset.mul_sum]
  have hterm (i : Fin n) :
      (q - q⁻¹) * (A i i - B i i) =
        ((∏ m ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s m)) *
          (qWeight1 k q (s i) - qWeight1 k q⁻¹ (s i)) *
          (∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m))) * v s := by
    have hP1 :
        ∏ m ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (Function.update s i 0 m) =
          ∏ m ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s m) :=
      Finset.prod_congr rfl fun m hm => by
        rw [Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hm).2)]
    have hP2 :
        ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (Function.update s i 3 m) =
          ∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m) :=
      Finset.prod_congr rfl fun m hm => by
        rw [Function.update_of_ne (ne_of_gt (Finset.mem_filter.mp hm).2)]
    simp only [A, B, Function.update_self, ↓reduceIte, hP1, hP2]
    rcases fin4_cases (s i) with hsi | hsi | hsi | hsi
    · have hupd : Function.update (Function.update s i 3) i 0 = s := by
        ext m; by_cases hm : m = i
        · subst hm; simp [hsi]
        · simp [Function.update_of_ne hm]
      simp [hsi, hupd, qWeight1]
      ring
    · simp [hsi, qWeight1]
    · simp [hsi, qWeight1]
    · have hupd : Function.update (Function.update s i 0) i 3 = s := by
        ext m; by_cases hm : m = i
        · subst hm; simp [hsi]
        · simp [Function.update_of_ne hm]
      simp [hsi, hupd, qWeight1]
      ring
  have hsum_eq :
      ∑ i : Fin n, (q - q⁻¹) * (A i i - B i i) =
        (∑ i : Fin n,
          (∏ m ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s m)) *
            (qWeight1 k q (s i) - qWeight1 k q⁻¹ (s i)) *
            (∏ m ∈ Finset.univ.filter (i < ·), qWeight1 k q (s m))) * v s := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum_eq, prod_telescoping (fun j => qWeight1 k q⁻¹ (s j)) (fun j => qWeight1 k q (s j))]
  unfold qWeight
  ring

private noncomputable def uqRep {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    UqSL2 k q →ₐ[k] Module.End k (QExt k n) :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      ![qLefschetzL k n q, qLefschetzLam k n q, qLefschetzK k n q, qLefschetzKi k n q], by
      intro x y hrel
      cases hrel with
      | kk_inv =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Matrix.cons_val]
        exact op_kk_inv hq
      | k_inv_k =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Matrix.cons_val]
        exact op_k_inv_k hq
      | kek =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
          Matrix.cons_val]
        exact op_kek hq
      | kfk =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_one,
          Matrix.cons_val]
        exact op_kfk hq
      | ef =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact op_ef hq hq2⟩

end DegreeAndRepresentation

section PrimitiveAndLefschetz

variable {k : Type*} [Field k]

private lemma op_K_mul_L {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzK k n q * qLefschetzL k n q =
      q ^ (2 : ℤ) • (qLefschetzL k n q * qLefschetzK k n q) := by
  have h := congrArg (fun f => f * qLefschetzK k n q) (op_kek (n := n) hq)
  simp only [mul_assoc, op_k_inv_k hq, mul_one, smul_mul_assoc] at h
  simpa [zpow_two] using h

private lemma op_Ki_mul_L {n : ℕ} {q : k} (hq : q ≠ 0) :
    qLefschetzKi k n q * qLefschetzL k n q =
      q ^ (-(2 : ℤ)) • (qLefschetzL k n q * qLefschetzKi k n q) := by
  have h := congrArg (fun f => qLefschetzKi k n q * f) (op_kek (n := n) hq)
  simp only [← mul_assoc, op_k_inv_k hq, one_mul, mul_smul_comm] at h
  have h' := congrArg (fun f => q ^ (-(2 : ℤ)) • f) h.symm
  have hinv : q ^ (-(2 : ℤ)) * q ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; norm_num
  rw [smul_smul, hinv, one_smul] at h'
  exact h'

private lemma op_K_mul_L_pow {n : ℕ} {q : k} (hq : q ≠ 0) (r : ℕ) :
    qLefschetzK k n q * qLefschetzL k n q ^ r =
      q ^ (2 * (r : ℤ)) • (qLefschetzL k n q ^ r * qLefschetzK k n q) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, op_K_mul_L hq, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← zpow_add₀ hq, ← mul_assoc]
    congr 1
    congr 1
    push_cast
    ring

private lemma op_Ki_mul_L_pow {n : ℕ} {q : k} (hq : q ≠ 0) (r : ℕ) :
    qLefschetzKi k n q * qLefschetzL k n q ^ r =
      q ^ (-(2 * (r : ℤ))) • (qLefschetzL k n q ^ r * qLefschetzKi k n q) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, op_Ki_mul_L hq, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← zpow_add₀ hq, ← mul_assoc]
    congr 1
    congr 1
    push_cast
    ring

private lemma comm_L_pow_Lam {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (r : ℕ) (hr : 1 ≤ r) :
    qLefschetzL k n q ^ r * qLefschetzLam k n q -
        qLefschetzLam k n q * qLefschetzL k n q ^ r =
      (qInt k q (r : ℤ) * (q - q⁻¹)⁻¹) •
        (qLefschetzL k n q ^ (r - 1) *
          (q ^ ((r : ℤ) - 1) • qLefschetzK k n q -
            q ^ (1 - (r : ℤ)) • qLefschetzKi k n q)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    have h1 : qInt k q (1 : ℤ) = 1 := by
      unfold qInt
      simp [mul_inv_cancel₀ (q_sub_inv_ne_zero hq hq2)]
    simp only [zero_add, pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, sub_self,
      zpow_zero, one_smul, h1]
    exact op_ef hq hq2
  | succ m ih =>
    have hsplit :
        qLefschetzL k n q ^ (m + 1 + 1) * qLefschetzLam k n q -
            qLefschetzLam k n q * qLefschetzL k n q ^ (m + 1 + 1) =
          qLefschetzL k n q *
            (qLefschetzL k n q ^ (m + 1) * qLefschetzLam k n q -
              qLefschetzLam k n q * qLefschetzL k n q ^ (m + 1)) +
          (qLefschetzL k n q * qLefschetzLam k n q -
              qLefschetzLam k n q * qLefschetzL k n q) *
            qLefschetzL k n q ^ (m + 1) := by
      rw [pow_succ', mul_sub, sub_mul]
      simp only [mul_assoc]
      abel
    rw [hsplit, ih (by omega), op_ef hq hq2]
    have hstep1 :
        qLefschetzL k n q *
          ((qInt k q ((m + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹) •
            (qLefschetzL k n q ^ m *
              (q ^ (((m + 1 : ℕ) : ℤ) - 1) • qLefschetzK k n q -
                q ^ (1 - ((m + 1 : ℕ) : ℤ)) • qLefschetzKi k n q))) =
        (qInt k q ((m + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹ * q ^ (((m + 1 : ℕ) : ℤ) - 1)) •
          (qLefschetzL k n q ^ (m + 1) * qLefschetzK k n q) -
        (qInt k q ((m + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹ * q ^ (1 - ((m + 1 : ℕ) : ℤ))) •
          (qLefschetzL k n q ^ (m + 1) * qLefschetzKi k n q) := by
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', mul_sub, mul_smul_comm, mul_smul_comm,
        smul_sub, smul_smul, smul_smul]
    have hstep2 :
        ((q - q⁻¹)⁻¹ • (qLefschetzK k n q - qLefschetzKi k n q)) * qLefschetzL k n q ^ (m + 1) =
        ((q - q⁻¹)⁻¹ * q ^ (2 * ((m + 1 : ℕ) : ℤ))) •
          (qLefschetzL k n q ^ (m + 1) * qLefschetzK k n q) -
        ((q - q⁻¹)⁻¹ * q ^ (-(2 * ((m + 1 : ℕ) : ℤ)))) •
          (qLefschetzL k n q ^ (m + 1) * qLefschetzKi k n q) := by
      rw [smul_mul_assoc, sub_mul, op_K_mul_L_pow hq (m + 1), op_Ki_mul_L_pow hq (m + 1),
        smul_sub, smul_smul, smul_smul]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hstep1, hstep2]
    have hc1 :
        qInt k q ((m + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹ * q ^ (((m + 1 : ℕ) : ℤ) - 1) +
          (q - q⁻¹)⁻¹ * q ^ (2 * ((m + 1 : ℕ) : ℤ)) =
        (qInt k q ((m + 1 + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹) * q ^ ((m + 1 : ℕ) : ℤ) := by
      have h := qInt_succ hq hq2 (m + 1)
      calc _ = (q - q⁻¹)⁻¹ * (qInt k q ((m + 1 : ℕ) : ℤ) * q ^ (((m + 1 : ℕ) : ℤ) - 1) +
                q ^ (2 * ((m + 1 : ℕ) : ℤ))) := by ring
        _ = (q - q⁻¹)⁻¹ * (qInt k q ((m + 1 + 1 : ℕ) : ℤ) * q ^ ((m + 1 : ℕ) : ℤ)) := by rw [h]
        _ = _ := by ring
    have hc2 :
        qInt k q ((m + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹ * q ^ (1 - ((m + 1 : ℕ) : ℤ)) +
          (q - q⁻¹)⁻¹ * q ^ (-(2 * ((m + 1 : ℕ) : ℤ))) =
        (qInt k q ((m + 1 + 1 : ℕ) : ℤ) * (q - q⁻¹)⁻¹) * q ^ (-((m + 1 : ℕ) : ℤ)) := by
      have h := qInt_succ_neg hq hq2 (m + 1)
      calc _ = (q - q⁻¹)⁻¹ * (qInt k q ((m + 1 : ℕ) : ℤ) * q ^ (1 - ((m + 1 : ℕ) : ℤ)) +
                q ^ (-(2 * ((m + 1 : ℕ) : ℤ)))) := by ring
        _ = (q - q⁻¹)⁻¹ * (qInt k q ((m + 1 + 1 : ℕ) : ℤ) * q ^ (-((m + 1 : ℕ) : ℤ))) := by rw [h]
        _ = _ := by ring
    have hexp1 : ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hexp2 : 1 - ((m + 1 + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp1, hexp2, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul, smul_smul,
      ← hc1, ← hc2, add_smul, add_smul]
    abel

private lemma lam_L_pow_primitive {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    {p : ℕ} {x : QExt k n} (hx : x ∈ qPrimitive k n q p) (r : ℕ) (hr : 1 ≤ r) :
    qLefschetzLam k n q ((qLefschetzL k n q ^ r) x) =
      (qInt k q (r : ℤ) * qInt k q ((n : ℤ) - p - r + 1)) •
        (qLefschetzL k n q ^ (r - 1)) x := by
  have hcomm := LinearMap.congr_fun (comm_L_pow_Lam (n := n) hq hq2 r hr) x
  have hlamx : qLefschetzLam k n q x = 0 := hx.2
  have hKx := qLefschetzK_deg hq p x hx.1
  have hKix := qLefschetzKi_deg hq p x hx.1
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hlamx, map_zero,
    zero_sub, hKx, hKix, smul_smul, ← zpow_add₀ hq, ← sub_smul, map_smul] at hcomm
  have hneg := congrArg Neg.neg hcomm
  rw [neg_neg, ← neg_smul] at hneg
  rw [hneg]
  congr 1
  unfold qInt
  have e1 : ((r : ℤ) - 1) + ((p : ℤ) - (n : ℤ)) = -((n : ℤ) - p - r + 1) := by ring
  have e2 : (1 - (r : ℤ)) + ((n : ℤ) - (p : ℤ)) = (n : ℤ) - p - r + 1 := by ring
  rw [e1, e2]
  ring

private lemma L_pow_primitive_zero {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {p : ℕ} (hp : p ≤ n) {x : QExt k n} (hx : x ∈ qPrimitive k n q p) :
    (qLefschetzL k n q ^ (n - p + 1)) x = 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    apply qExtDeg_eq_zero_of_gt (p := 0 + 2 * (n - 0 + 1)) (by omega)
    exact qLefschetzL_pow_deg n q 0 (n - 0 + 1) x hx.1
  · have haux : ∀ d : ℕ, ∀ m : ℕ, n - p + 1 ≤ m → m + d = n + 1 →
        (qLefschetzL k n q ^ m) x = 0 := by
      intro d
      induction d with
      | zero =>
        intro m _ hmd
        apply qExtDeg_eq_zero_of_gt (p := p + 2 * m) (by omega)
        exact qLefschetzL_pow_deg n q p m x hx.1
      | succ d ih =>
        intro m hm hmd
        have hm1 : (qLefschetzL k n q ^ (m + 1)) x = 0 :=
          ih (m + 1) (by omega) (by omega)
        have hlam := lam_L_pow_primitive hq hq2 hx (m + 1) (by omega)
        rw [hm1, map_zero, Nat.add_sub_cancel] at hlam
        by_cases hmn : m < n
        swap
        · have hdeg : 2 * n < p + 2 * m := by omega
          exact qExtDeg_eq_zero_of_gt hdeg _ (qLefschetzL_pow_deg n q p m x hx.1)
        have h1 : 1 ≤ m + 1 := by omega
        have h2 : m + 1 ≤ n := by omega
        have hidx1 : qInt k q ((m + 1 : ℕ) : ℤ) ≠ 0 := qInt_ne_zero hq hq2 hqn h1 h2
        have hdiff_pos : 1 ≤ m - (n - p) := by omega
        have hdiff_le : m - (n - p) ≤ n := by omega
        have hidx2 : qInt k q ((n : ℤ) - p - (m + 1 : ℕ) + 1) ≠ 0 := by
          have heq : (n : ℤ) - p - ((m + 1 : ℕ) : ℤ) + 1 = -((m - (n - p) : ℕ) : ℤ) := by omega
          rw [heq, qInt_neg, neg_ne_zero]
          exact qInt_ne_zero hq hq2 hqn hdiff_pos hdiff_le
        have hcne : qInt k q ((m + 1 : ℕ) : ℤ) *
            qInt k q ((n : ℤ) - p - ((m + 1 : ℕ) : ℤ) + 1) ≠ 0 :=
          mul_ne_zero hidx1 hidx2
        exact (smul_eq_zero.mp hlam.symm).resolve_left hcne
    exact haux p (n - p + 1) le_rfl (by omega)

private lemma lam_pow_L_pow_primitive {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    {p : ℕ} {x : QExt k n} (hx : x ∈ qPrimitive k n q p) (r : ℕ) :
    (qLefschetzLam k n q ^ r) ((qLefschetzL k n q ^ r) x) =
      (∏ j ∈ Finset.Icc 1 r,
        qInt k q (j : ℤ) * qInt k q ((n : ℤ) - p - (j : ℤ) + 1)) • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (qLefschetzLam k n q ^ (r + 1)) ((qLefschetzL k n q ^ (r + 1)) x) =
        (qLefschetzLam k n q ^ r) (qLefschetzLam k n q ((qLefschetzL k n q ^ (r + 1)) x)) := by
      rw [pow_succ]; rfl
    rw [hpow, lam_L_pow_primitive hq hq2 hx (r + 1) (by omega), Nat.add_sub_cancel,
      map_smul, ih, smul_smul]
    congr 1
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]

private lemma lam_pow_L_pow_primitive_lt {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    {p : ℕ} {x : QExt k n} (hx : x ∈ qPrimitive k n q p) {r r' : ℕ} (hlt : r' < r) :
    (qLefschetzLam k n q ^ r) ((qLefschetzL k n q ^ r') x) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : (qLefschetzLam k n q ^ (r' + d + 1)) ((qLefschetzL k n q ^ r') x) =
      (qLefschetzLam k n q ^ d)
        (qLefschetzLam k n q ((qLefschetzLam k n q ^ r') ((qLefschetzL k n q ^ r') x))) := by
    have hpow : qLefschetzLam k n q ^ (r' + d + 1) =
        qLefschetzLam k n q ^ d * (qLefschetzLam k n q * qLefschetzLam k n q ^ r') := by
      have hexp : r' + d + 1 = d + (1 + r') := by omega
      rw [hexp, pow_add, pow_add, pow_one]
    rw [hpow]; rfl
  rw [h1, lam_pow_L_pow_primitive hq hq2 hx r', map_smul, hx.2, smul_zero, map_zero]

private lemma decomp_unique {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {p : ℕ}
    {x : Fin (p / 2 + 1) → QExt k n}
    (hx : ∀ r : Fin (p / 2 + 1),
      (r.1 < p - n → x r = 0) ∧ (p - n ≤ r.1 → x r ∈ qPrimitive k n q (p - 2 * r.1)))
    (hsum : ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) = 0) :
    ∀ r : Fin (p / 2 + 1), x r = 0 := by
  have hdown : ∀ m : ℕ, ∀ r : Fin (p / 2 + 1), p / 2 - r.1 < m → x r = 0 := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      by_cases hlt : p / 2 - r.1 < m
      · exact ih r hlt
      · by_cases hrlt : r.1 < p - n
        · exact (hx r).1 hrlt
        · push Not at hrlt
          have hlam := congrArg (qLefschetzLam k n q ^ r.1) hsum
          rw [map_zero, map_sum] at hlam
          rw [Finset.sum_eq_single r] at hlam
          · rw [lam_pow_L_pow_primitive hq hq2 ((hx r).2 hrlt) r.1] at hlam
            have hprod_ne :
                ∏ j ∈ Finset.Icc 1 r.1,
                  qInt k q (j : ℤ) *
                    qInt k q ((n : ℤ) - (p - 2 * r.1 : ℕ) - (j : ℤ) + 1) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro j hj
              rw [Finset.mem_Icc] at hj
              have heq : (n : ℤ) - (p - 2 * r.1 : ℕ) - (j : ℤ) + 1 =
                  ((n + 2 * r.1 - p - j + 1 : ℕ) : ℤ) := by omega
              rw [heq]
              exact mul_ne_zero (qInt_ne_zero hq hq2 hqn hj.1 (by omega))
                (qInt_ne_zero hq hq2 hqn (by omega) (by omega))
            exact (smul_eq_zero.mp hlam).resolve_left hprod_ne
          · intro w _ hwr
            rcases lt_or_gt_of_ne (fun h => hwr (Fin.ext h)) with hwlt | hwgt
            · by_cases hwlt2 : w.1 < p - n
              · rw [(hx w).1 hwlt2, map_zero, map_zero]
              · push Not at hwlt2
                exact lam_pow_L_pow_primitive_lt hq hq2 ((hx w).2 hwlt2) hwlt
            · rw [ih w (by omega), map_zero, map_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
  intro r
  exact hdown (p / 2 - r.1 + 1) r (by omega)

private lemma decomp_exists_le {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1) :
    ∀ p ≤ n, ∀ v ∈ qExtDeg k n p,
      ∃ x : Fin (p / 2 + 1) → QExt k n,
        (∀ r : Fin (p / 2 + 1), x r ∈ qPrimitive k n q (p - 2 * r.1)) ∧
        v = ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp v hv
    by_cases hp2 : p < 2
    · have hdiv : p / 2 = 0 := by omega
      have hlam0 : qLefschetzLam k n q v = 0 := qLefschetzLam_eq_zero_of_lt_two n q p hp2 v hv
      refine ⟨fun _ => v, ?_, ?_⟩
      · intro r
        have hr0 : r.1 = 0 := by omega
        rw [hr0, mul_zero, Nat.sub_zero]
        exact ⟨hv, hlam0⟩
      · have hcard : p / 2 + 1 = 1 := by omega
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro r _ hr
          exact absurd (Fin.ext (by omega : r.1 = 0)) hr
        · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hp2
      obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp2
      have hlamv : qLefschetzLam k n q v ∈ qExtDeg k n p' := qLefschetzLam_deg n q p' v hv
      obtain ⟨y, hy_prim, hy_sum⟩ := ih p' (by omega) (by omega) (qLefschetzLam k n q v) hlamv
      let coeff (s : Fin (p' / 2 + 1)) : k :=
        qInt k q ((s.1 + 1 : ℕ) : ℤ) *
          qInt k q ((n : ℤ) - (p' - 2 * s.1 : ℕ) - ((s.1 + 1 : ℕ) : ℤ) + 1)
      have hcoeff_ne (s : Fin (p' / 2 + 1)) : coeff s ≠ 0 := by
        have h1 : 1 ≤ s.1 + 1 := by omega
        have h2 : s.1 + 1 ≤ n := by omega
        have h3 : 1 ≤ n - (p' - 2 * s.1) - s.1 := by omega
        have h4 : n - (p' - 2 * s.1) - s.1 ≤ n := by omega
        have heq : (n : ℤ) - (p' - 2 * s.1 : ℕ) - ((s.1 + 1 : ℕ) : ℤ) + 1 =
            ((n - (p' - 2 * s.1) - s.1 : ℕ) : ℤ) := by omega
        show qInt k q ((s.1 + 1 : ℕ) : ℤ) * _ ≠ 0
        rw [heq]
        exact mul_ne_zero (qInt_ne_zero hq hq2 hqn h1 h2) (qInt_ne_zero hq hq2 hqn h3 h4)
      let tailSum : QExt k n :=
        ∑ s : Fin (p' / 2 + 1), (qLefschetzL k n q ^ (s.1 + 1)) ((coeff s)⁻¹ • y s)
      have htail_deg : tailSum ∈ qExtDeg k n (p' + 2) := by
        refine Submodule.sum_mem _ fun s _ => ?_
        have hdeg := qLefschetzL_pow_deg n q (p' - 2 * s.1) (s.1 + 1) ((coeff s)⁻¹ • y s)
          (Submodule.smul_mem _ _ (hy_prim s).1)
        have heq : p' - 2 * s.1 + 2 * (s.1 + 1) = p' + 2 := by omega
        rwa [heq] at hdeg
      have htail_lam : qLefschetzLam k n q tailSum = qLefschetzLam k n q v := by
        rw [hy_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, map_smul, lam_L_pow_primitive hq hq2 (hy_prim s) (s.1 + 1) (by omega),
          Nat.add_sub_cancel, smul_smul, inv_mul_cancel₀ (hcoeff_ne s), one_smul]
      let x0 : QExt k n := v - tailSum
      have hx0_prim : x0 ∈ qPrimitive k n q (p' + 2) := by
        refine ⟨Submodule.sub_mem _ hv htail_deg, ?_⟩
        change qLefschetzLam k n q (v - tailSum) = 0
        rw [map_sub, htail_lam, sub_self]
      have hdiv : (p' + 2) / 2 = p' / 2 + 1 := by omega
      let x : Fin ((p' + 2) / 2 + 1) → QExt k n := fun r =>
        if hr0 : r.1 = 0 then x0
        else (coeff ⟨r.1 - 1, by omega⟩)⁻¹ • y ⟨r.1 - 1, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · intro r
        by_cases hr0 : r.1 = 0
        · simp only [x, hr0, ↓reduceDIte, mul_zero, Nat.sub_zero]
          exact hx0_prim
        · simp only [x, hr0, ↓reduceDIte]
          have heq : p' + 2 - 2 * r.1 = p' - 2 * (r.1 - 1) := by omega
          rw [heq]
          exact Submodule.smul_mem _ _ (hy_prim ⟨r.1 - 1, by omega⟩)
      · have hsplit :
            ∑ r : Fin ((p' + 2) / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) =
              x0 + tailSum := by
          have hfin :
              ∑ r : Fin ((p' + 2) / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) =
                (qLefschetzL k n q ^ 0) (x ⟨0, by omega⟩) +
                ∑ s : Fin ((p' + 2) / 2), (qLefschetzL k n q ^ (s.1 + 1)) (x s.succ) := by
            rw [Fin.sum_univ_succ]
            rfl
          rw [hfin]
          have h0 : (qLefschetzL k n q ^ 0) (x ⟨0, by omega⟩) = x0 := by
            simp [x]
          rw [h0]
          congr 1
          refine Finset.sum_bij (fun s _ => (⟨s.1, by omega⟩ : Fin (p' / 2 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun s _ => ?_)
          simp [x]
        rw [hsplit]
        exact (sub_add_cancel v tailSum).symm

private lemma hard_lefschetz_inj {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {p : ℕ} (hp : p ≤ n) {v : QExt k n} (hv : v ∈ qExtDeg k n p)
    (hL : (qLefschetzL k n q ^ (n - p)) v = 0) : v = 0 := by
  obtain ⟨x, hx_prim, hx_sum⟩ := decomp_exists_le hq hq2 hqn p hp v hv
  let p' := 2 * n - p
  have hp' : p' ≤ 2 * n := Nat.sub_le _ _
  let y : Fin (p' / 2 + 1) → QExt k n := fun r =>
    if hr : r.1 < n - p then 0
    else x ⟨r.1 - (n - p), by omega⟩
  have hy : ∀ r : Fin (p' / 2 + 1),
      (r.1 < p' - n → y r = 0) ∧ (p' - n ≤ r.1 → y r ∈ qPrimitive k n q (p' - 2 * r.1)) := by
    intro r
    have hpn : p' - n = n - p := by omega
    rw [hpn]
    constructor
    · intro hlt; simp [y, hlt]
    · intro hge
      have hnot : ¬ r.1 < n - p := Nat.not_lt.mpr hge
      simp only [y, hnot, ↓reduceDIte]
      have heq : p' - 2 * r.1 = p - 2 * (r.1 - (n - p)) := by omega
      rw [heq]
      exact hx_prim ⟨r.1 - (n - p), by omega⟩
  have hysum : ∑ r : Fin (p' / 2 + 1), (qLefschetzL k n q ^ r.1) (y r) = 0 := by
    rw [← hL, hx_sum, map_sum]
    have hbij :
        ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ (n - p)) ((qLefschetzL k n q ^ r.1) (x r)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (p' / 2 + 1) => n - p ≤ r.1),
            (qLefschetzL k n q ^ r.1) (y r) := by
      refine Finset.sum_bij
        (fun r _ => (⟨r.1 + (n - p), by omega⟩ : Fin (p' / 2 + 1)))
        (fun r _ => by simp; omega)
        (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨⟨b.1 - (n - p), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun r _ => ?_)
      have hnot : ¬ r.1 + (n - p) < n - p := by omega
      simp only [y, hnot, ↓reduceDIte, Nat.add_sub_cancel]
      have hpow : (qLefschetzL k n q ^ (n - p)) ((qLefschetzL k n q ^ r.1) (x r)) =
          (qLefschetzL k n q ^ (r.1 + (n - p))) (x r) := by
        rw [Nat.add_comm r.1 (n - p), pow_add]; rfl
      exact hpow
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
    simp [y, hr]
  have hy0 := decomp_unique hq hq2 hqn hy hysum
  rw [hx_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hxr : x r = 0 := by
    have h0 := hy0 ⟨r.1 + (n - p), by omega⟩
    have hnot : ¬ r.1 + (n - p) < n - p := by omega
    simpa [y, hnot, Nat.add_sub_cancel] using h0
  rw [hxr, map_zero]

private def dualFlip1 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 3 => 0

private lemma dualFlip1_invol (a : Fin 4) : dualFlip1 (dualFlip1 a) = a := by
  fin_cases a <;> rfl

private lemma qDeg1_dualFlip1 (a : Fin 4) : qDeg1 (dualFlip1 a) + qDeg1 a = 2 := by
  fin_cases a <;> rfl

private def dualFlip {n : ℕ} (s : Fin n → Fin 4) : Fin n → Fin 4 :=
  fun i => dualFlip1 (s i)

private lemma dualFlip_invol {n : ℕ} (s : Fin n → Fin 4) : dualFlip (dualFlip s) = s := by
  funext i; exact dualFlip1_invol (s i)

private lemma qDeg_dualFlip {n : ℕ} (s : Fin n → Fin 4) : qDeg (dualFlip s) + qDeg s = 2 * n := by
  unfold qDeg dualFlip
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin n, (qDeg1 (dualFlip1 (s i)) + qDeg1 (s i))
      = ∑ _i : Fin n, 2 := Finset.sum_congr rfl fun i _ => qDeg1_dualFlip1 (s i)
    _ = 2 * n := by simp [mul_comm]

private def qExtDualEquiv (n p : ℕ) (hp : p ≤ 2 * n) :
    qExtDeg k n p ≃ₗ[k] qExtDeg k n (2 * n - p) where
  toFun v := ⟨fun s => v.1 (dualFlip s), fun s hs => by
    apply v.2
    intro hdeg
    apply hs
    have h := qDeg_dualFlip s
    omega⟩
  invFun w := ⟨fun s => w.1 (dualFlip s), fun s hs => by
    apply w.2
    intro hdeg
    apply hs
    have h := qDeg_dualFlip s
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext s; simp [dualFlip_invol]
  right_inv w := by ext s; simp [dualFlip_invol]

private lemma hard_lefschetz_surj {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {p : ℕ} (hp : p ≤ n) {w : QExt k n} (hw : w ∈ qExtDeg k n (2 * n - p)) :
    ∃ v ∈ qExtDeg k n p, (qLefschetzL k n q ^ (n - p)) v = w := by
  let f : qExtDeg k n p →ₗ[k] qExtDeg k n (2 * n - p) :=
    { toFun := fun v => ⟨(qLefschetzL k n q ^ (n - p)) v.1, by
        have hdeg := qLefschetzL_pow_deg n q p (n - p) v.1 v.2
        have heq : p + 2 * (n - p) = 2 * n - p := by omega
        rwa [heq] at hdeg⟩
      map_add' := fun u v => by ext s; simp [map_add]
      map_smul' := fun c v => by ext s; simp [map_smul] }
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have h0 : (qLefschetzL k n q ^ (n - p)) (u.1 - v.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv
    exact sub_eq_zero.mp (hard_lefschetz_inj hq hq2 hqn hp (Submodule.sub_mem _ u.2 v.2) h0)
  have hrank : Module.finrank k (qExtDeg k n p) = Module.finrank k (qExtDeg k n (2 * n - p)) :=
    (qExtDualEquiv (k := k) n p (by omega)).finrank_eq
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  obtain ⟨v, hv⟩ := hsurj ⟨w, hw⟩
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

private lemma decomp_exists_all {n : ℕ} {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1)
    {p : ℕ} (hp : p ≤ 2 * n) {v : QExt k n} (hv : v ∈ qExtDeg k n p) :
    ∃! x : Fin (p / 2 + 1) → QExt k n,
      (∀ r : Fin (p / 2 + 1),
        (r.1 < p - n → x r = 0) ∧
        (p - n ≤ r.1 → x r ∈ qPrimitive k n q (p - 2 * r.1))) ∧
      v = ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) := by
  have hex :
      ∃ x : Fin (p / 2 + 1) → QExt k n,
        (∀ r : Fin (p / 2 + 1),
          (r.1 < p - n → x r = 0) ∧
          (p - n ≤ r.1 → x r ∈ qPrimitive k n q (p - 2 * r.1))) ∧
        v = ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (x r) := by
    by_cases hpn : p ≤ n
    · obtain ⟨x, hx_prim, hx_sum⟩ := decomp_exists_le hq hq2 hqn p hpn v hv
      refine ⟨x, fun r => ⟨fun hlt => by omega, fun _ => hx_prim r⟩, hx_sum⟩
    · push Not at hpn
      let p' := 2 * n - p
      have hp' : p' ≤ n := by omega
      have hv' : v ∈ qExtDeg k n (2 * n - p') := by
        have heq : 2 * n - p' = p := by omega
        rwa [heq]
      obtain ⟨w, hw, hLw⟩ := hard_lefschetz_surj hq hq2 hqn hp' hv'
      obtain ⟨y, hy_prim, hy_sum⟩ := decomp_exists_le hq hq2 hqn p' hp' w hw
      let x : Fin (p / 2 + 1) → QExt k n := fun r =>
        if hr : r.1 < p - n then 0
        else y ⟨r.1 - (p - n), by omega⟩
      refine ⟨x, ?_, ?_⟩
      · intro r
        constructor
        · intro hlt; simp [x, hlt]
        · intro hge
          have hnot : ¬ r.1 < p - n := Nat.not_lt.mpr hge
          simp only [x, hnot, ↓reduceDIte]
          have heq : p - 2 * r.1 = p' - 2 * (r.1 - (p - n)) := by omega
          rw [heq]
          exact hy_prim ⟨r.1 - (p - n), by omega⟩
      · have hnp : n - p' = p - n := by omega
        rw [← hLw, hnp, hy_sum, map_sum]
        have hbij :
            ∑ s : Fin (p' / 2 + 1), (qLefschetzL k n q ^ (p - n)) ((qLefschetzL k n q ^ s.1) (y s)) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin (p / 2 + 1) => p - n ≤ r.1),
                (qLefschetzL k n q ^ r.1) (x r) := by
          refine Finset.sum_bij
            (fun s _ => (⟨s.1 + (p - n), by omega⟩ : Fin (p / 2 + 1)))
            (fun s _ => by simp; omega)
            (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun b hb => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact ⟨⟨b.1 - (p - n), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun s _ => ?_)
          have hnot : ¬ s.1 + (p - n) < p - n := by omega
          simp only [x, hnot, ↓reduceDIte, Nat.add_sub_cancel]
          have hpow : (qLefschetzL k n q ^ (p - n)) ((qLefschetzL k n q ^ s.1) (y s)) =
              (qLefschetzL k n q ^ (s.1 + (p - n))) (y s) := by
            rw [Nat.add_comm s.1 (p - n), pow_add]; rfl
          exact hpow
        rw [hbij]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
        simp [x, hr]
  obtain ⟨x, hx, hx_sum⟩ := hex
  refine ⟨x, ⟨hx, hx_sum⟩, fun y ⟨hy, hy_sum⟩ => ?_⟩
  funext r
  have hdiff : ∀ r : Fin (p / 2 + 1),
      (r.1 < p - n → (y r - x r) = 0) ∧
      (p - n ≤ r.1 → (y r - x r) ∈ qPrimitive k n q (p - 2 * r.1)) := by
    intro r
    exact ⟨fun hlt => by rw [(hy r).1 hlt, (hx r).1 hlt, sub_self],
      fun hge => Submodule.sub_mem _ ((hy r).2 hge) ((hx r).2 hge)⟩
  have hdiff_sum :
      ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (y r - x r) = 0 := by
    simp only [map_sub, Finset.sum_sub_distrib, ← hy_sum, ← hx_sum, sub_self]
  exact sub_eq_zero.mp (decomp_unique hq hq2 hqn hdiff hdiff_sum r)

end PrimitiveAndLefschetz

section SymplecticCommutantAndNontriviality

variable {k : Type*} [Field k]

private lemma qWeight_update_12 {n : ℕ} (q : k) (s : Fin n → Fin 4) (i : Fin n)
    (hsi : s i = 1 ∨ s i = 2) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    qWeight k q (Function.update s i a) = qWeight k q s := by
  unfold qWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    rcases hsi with h | h <;> rcases ha with ha | ha <;> simp [h, ha, qWeight1]
  · rw [Function.update_of_ne hji]

private lemma symp_comm_K (n : ℕ) (q : k) (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k) :
    sympSiteAction k n i g * qLefschetzK k n q =
      qLefschetzK k n q * sympSiteAction k n i g := by
  apply LinearMap.ext; intro v; funext s
  change (match s i with
      | 0 => qWeight k q s * v s
      | 1 => g 0 0 * (qWeight k q (Function.update s i 1) * v (Function.update s i 1)) +
          g 0 1 * (qWeight k q (Function.update s i 2) * v (Function.update s i 2))
      | 2 => g 1 0 * (qWeight k q (Function.update s i 1) * v (Function.update s i 1)) +
          g 1 1 * (qWeight k q (Function.update s i 2) * v (Function.update s i 2))
      | 3 => qWeight k q s * v s) =
    qWeight k q s *
      (match s i with
      | 0 => v s
      | 1 => g 0 0 * v (Function.update s i 1) + g 0 1 * v (Function.update s i 2)
      | 2 => g 1 0 * v (Function.update s i 1) + g 1 1 * v (Function.update s i 2)
      | 3 => v s)
  rcases fin4_cases (s i) with hsi | hsi | hsi | hsi
  · simp [hsi]
  · simp only [hsi]
    rw [qWeight_update_12 q s i (Or.inl hsi) 1 (Or.inl rfl),
      qWeight_update_12 q s i (Or.inl hsi) 2 (Or.inr rfl)]
    ring
  · simp only [hsi]
    rw [qWeight_update_12 q s i (Or.inr hsi) 1 (Or.inl rfl),
      qWeight_update_12 q s i (Or.inr hsi) 2 (Or.inr rfl)]
    ring
  · simp [hsi]

private lemma symp_comm_Ki (n : ℕ) (q : k) (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k) :
    sympSiteAction k n i g * qLefschetzKi k n q =
      qLefschetzKi k n q * sympSiteAction k n i g :=
  symp_comm_K n q⁻¹ i g

private lemma prod_gt_update_12 {n : ℕ} (q : k) (s : Fin n → Fin 4) (i j : Fin n)
    (hsi : s i = 1 ∨ s i = 2) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    ∏ m ∈ Finset.univ.filter (j < ·), qWeight1 k q (Function.update s i a m) =
      ∏ m ∈ Finset.univ.filter (j < ·), qWeight1 k q (s m) := by
  refine Finset.prod_congr rfl fun m _ => ?_
  by_cases hmi : m = i
  · subst hmi
    rw [Function.update_self]
    rcases hsi with h | h <;> rcases ha with ha | ha <;> simp [h, ha, qWeight1]
  · rw [Function.update_of_ne hmi]

private lemma prod_lt_update_12 {n : ℕ} (q : k) (s : Fin n → Fin 4) (i j : Fin n)
    (hsi : s i = 1 ∨ s i = 2) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q (Function.update s i a m) =
      ∏ m ∈ Finset.univ.filter (· < j), qWeight1 k q (s m) := by
  refine Finset.prod_congr rfl fun m _ => ?_
  by_cases hmi : m = i
  · subst hmi
    rw [Function.update_self]
    rcases hsi with h | h <;> rcases ha with ha | ha <;> simp [h, ha, qWeight1]
  · rw [Function.update_of_ne hmi]

private lemma symp_comm_L (n : ℕ) (q : k) (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k) :
    sympSiteAction k n i g * qLefschetzL k n q =
      qLefschetzL k n q * sympSiteAction k n i g := by
  apply LinearMap.ext; intro v; funext s
  change sympSiteAction k n i g (qLefschetzL k n q v) s =
    qLefschetzL k n q (sympSiteAction k n i g v) s
  rcases fin4_cases (s i) with hsi | hsi | hsi | hsi
  · simp only [sympSiteAction, qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk, hsi]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hsj
    · have hij : i ≠ j := fun h => by subst h; simp [hsi] at hsj
      simp [Function.update_of_ne hij, hsi]
    · rfl
  · simp only [sympSiteAction, qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk, hsi,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hsi]
    · simp only [Function.update_of_ne hji]
      split_ifs with hsj
      · rw [prod_gt_update_12 q s i j (Or.inl hsi) 1 (Or.inl rfl),
          prod_gt_update_12 q s i j (Or.inl hsi) 2 (Or.inr rfl),
          Function.update_of_ne (Ne.symm hji), hsi,
          Function.update_comm hji 0 1, Function.update_comm hji 0 2]
        ring
      · simp
  · simp only [sympSiteAction, qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk, hsi,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hsi]
    · simp only [Function.update_of_ne hji]
      split_ifs with hsj
      · rw [prod_gt_update_12 q s i j (Or.inr hsi) 1 (Or.inl rfl),
          prod_gt_update_12 q s i j (Or.inr hsi) 2 (Or.inr rfl),
          Function.update_of_ne (Ne.symm hji), hsi,
          Function.update_comm hji 0 1, Function.update_comm hji 0 2]
        ring
      · simp
  · simp only [sympSiteAction, qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk, hsi]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hsj
    · by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne (Ne.symm hji), hsi]
    · rfl

private lemma symp_comm_Lam (n : ℕ) (q : k) (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k) :
    sympSiteAction k n i g * qLefschetzLam k n q =
      qLefschetzLam k n q * sympSiteAction k n i g := by
  apply LinearMap.ext; intro v; funext s
  change sympSiteAction k n i g (qLefschetzLam k n q v) s =
    qLefschetzLam k n q (sympSiteAction k n i g v) s
  rcases fin4_cases (s i) with hsi | hsi | hsi | hsi
  · simp only [sympSiteAction, qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, hsi]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hsj
    · by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne (Ne.symm hji), hsi]
    · rfl
  · simp only [sympSiteAction, qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, hsi,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hsi]
    · simp only [Function.update_of_ne hji]
      split_ifs with hsj
      · rw [prod_lt_update_12 q⁻¹ s i j (Or.inl hsi) 1 (Or.inl rfl),
          prod_lt_update_12 q⁻¹ s i j (Or.inl hsi) 2 (Or.inr rfl),
          Function.update_of_ne (Ne.symm hji), hsi,
          Function.update_comm hji 3 1, Function.update_comm hji 3 2]
        ring
      · simp
  · simp only [sympSiteAction, qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, hsi,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hsi]
    · simp only [Function.update_of_ne hji]
      split_ifs with hsj
      · rw [prod_lt_update_12 q⁻¹ s i j (Or.inr hsi) 1 (Or.inl rfl),
          prod_lt_update_12 q⁻¹ s i j (Or.inr hsi) 2 (Or.inr rfl),
          Function.update_of_ne (Ne.symm hji), hsi,
          Function.update_comm hji 3 1, Function.update_comm hji 3 2]
        ring
      · simp
  · simp only [sympSiteAction, qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, hsi]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hsj
    · have hij : i ≠ j := fun h => by subst h; simp [hsi] at hsj
      simp [Function.update_of_ne hij, hsi]
    · rfl

private lemma nontrivial_ops {n : ℕ} {q : k} (hq : q ≠ 0)
    (hqn : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1) (hn : 1 ≤ n) :
    qLefschetzL k n q ≠ 0 ∧
      qLefschetzLam k n q ≠ 0 ∧
      qLefschetzK k n q ≠ qLefschetzKi k n q := by
  let i0 : Fin n := ⟨0, hn⟩
  let s0 : Fin n → Fin 4 := fun _ => 0
  let s3 : Fin n → Fin 4 := fun _ => 3
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let v : QExt k n := fun s => if s = s0 then 1 else 0
    have h0 := congrFun (LinearMap.congr_fun h v) (Function.update s0 i0 3)
    simp only [qLefschetzL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Pi.zero_apply] at h0
    rw [Finset.sum_eq_single i0] at h0
    · have hupd : Function.update (Function.update s0 i0 3) i0 0 = s0 := by
        ext j; by_cases hj : j = i0
        · subst hj; simp [s0]
        · simp [Function.update_of_ne hj]
      simp only [Function.update_self, ↓reduceIte, hupd, v, mul_one] at h0
      have hne : ∏ j ∈ Finset.univ.filter (i0 < ·), qWeight1 k q (Function.update s0 i0 3 j) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        have hji : j ≠ i0 := ne_of_gt (Finset.mem_filter.mp hj).2
        simp [Function.update_of_ne hji, s0, qWeight1, hq]
      exact hne h0
    · intro j _ hji
      simp [Function.update_of_ne hji, s0]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  · intro h
    let v : QExt k n := fun s => if s = s3 then 1 else 0
    have h0 := congrFun (LinearMap.congr_fun h v) (Function.update s3 i0 0)
    simp only [qLefschetzLam, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Pi.zero_apply] at h0
    rw [Finset.sum_eq_single i0] at h0
    · have hupd : Function.update (Function.update s3 i0 0) i0 3 = s3 := by
        ext j; by_cases hj : j = i0
        · subst hj; simp [s3]
        · simp [Function.update_of_ne hj]
      have hempty : Finset.univ.filter (· < i0) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        exact Nat.zero_le j.1
      simp [Function.update_self, hupd, v, hempty] at h0
    · intro j _ hji
      simp [Function.update_of_ne hji, s3]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  · intro h
    let v : QExt k n := fun _ => 1
    have h0 := congrFun (LinearMap.congr_fun h v) s3
    simp only [qLefschetzK, qLefschetzKi, LinearMap.coe_mk, AddHom.coe_mk, v, mul_one] at h0
    have hdeg3 : qDeg s3 = 2 * n := by
      unfold qDeg
      simp [s3, qDeg1, mul_comm]
    rw [qWeight_eq_zpow hq s3, qWeight_eq_zpow (inv_ne_zero hq) s3, hdeg3] at h0
    have hexp : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by omega
    rw [hexp, inv_zpow, zpow_natCast] at h0
    have h2n : q ^ (2 * n) = 1 := by
      calc q ^ (2 * n) = q ^ n * q ^ n := by rw [two_mul, pow_add]
        _ = q ^ n * (q ^ n)⁻¹ := by rw [← h0]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero n hq)
    exact hqn n hn le_rfl h2n

end SymplecticCommutantAndNontriviality

end OMA.P_mo_34260

theorem OMA.solution : type_of% @OMA.S_mo_34260.main := by
  intro k _ n q hq hq2 hqn
  open OMA.S_mo_34260 OMA.P_mo_34260 in
  refine ⟨⟨uqRep hq hq2, ?_, ?_, ?_, ?_⟩,
    fun p v hv => qLefschetzL_deg n q p v hv,
    fun p v hv => qLefschetzLam_deg n q p v hv,
    fun p v hv => qLefschetzK_deg hq p v hv,
    fun p hp x hx => ⟨fun r hr => lam_L_pow_primitive hq hq2 hx r hr,
      L_pow_primitive_zero hq hq2 hqn hp hx⟩,
    fun p hp => ⟨fun v hv hL => hard_lefschetz_inj hq hq2 hqn hp hv hL,
      fun w hw => hard_lefschetz_surj hq hq2 hqn hp hw⟩,
    fun p hp v hv => decomp_exists_all hq hq2 hqn hp hv,
    fun i g => ⟨symp_comm_L n q i g, symp_comm_Lam n q i g,
      symp_comm_K n q i g, symp_comm_Ki n q i g⟩,
    fun hn => nontrivial_ops hq hqn hn⟩
  · simp [uqRep, uqE]
  · simp [uqRep, uqF]
  · simp [uqRep, uqK]
  · simp [uqRep, uqKi]
