import OMAStatements.S_mo_122015
import Mathlib

theorem OMA.coprime_trivial {Q : Type*} [Group Q] (x y : Q) (m n : ℕ)
    (hxy : x * y = 1) (hx : orderOf x ∣ m) (hy : orderOf y ∣ n) (hmn : Nat.Coprime m n) :
    x = 1 ∧ y = 1 := by
  have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hy' : orderOf x ∣ n := by rw [hyx, orderOf_inv] at hy; exact hy
  have h1 : orderOf x ∣ Nat.gcd m n := Nat.dvd_gcd hx hy'
  rw [hmn] at h1
  have hx1 : x = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  refine ⟨hx1, ?_⟩
  rw [hyx, hx1, inv_one]

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ H N _ hN x g hg hgx
  by_contra hne
  obtain ⟨t, i, k, hk0, hkp, hgeq⟩ := H.stabilizer x g hgx hne
  let π := QuotientGroup.mk' N
  let q : Fin 3 → G ⧸ N := fun j => π (H.inertia j)
  have hdiv : ∀ j, orderOf (q j) ∣ OMA.S_mo_122015.branchOrder j := by
    intro j
    rw [← H.inertia_order j]
    exact orderOf_map_dvd π (H.inertia j)
  have hmem : H.inertia i ^ k ∈ N := by
    have := ‹N.Normal›.conj_mem g hg t⁻¹
    rw [hgeq] at this
    simpa [mul_assoc] using this
  have hqk : q i ^ k = 1 := by
    show π (H.inertia i) ^ k = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hmem
  have hprime : (OMA.S_mo_122015.branchOrder i).Prime := by
    fin_cases i <;> norm_num [OMA.S_mo_122015.branchOrder]
  have hqi : q i = 1 := by
    have hdk : orderOf (q i) ∣ k := orderOf_dvd_of_pow_eq_one hqk
    rcases hprime.eq_one_or_self_of_dvd _ (hdiv i) with h | h
    · exact orderOf_eq_one_iff.mp h
    · have := Nat.le_of_dvd hk0 hdk
      omega
  have hprod : q 0 * q 1 * q 2 = 1 := by
    show π (H.inertia 0) * π (H.inertia 1) * π (H.inertia 2) = 1
    rw [← map_mul, ← map_mul, H.inertia_product, map_one]
  have hall : ∀ j, q j = 1 := by
    have d0 := hdiv 0
    have d1 := hdiv 1
    have d2 := hdiv 2
    simp only [OMA.S_mo_122015.branchOrder] at d0 d1 d2
    norm_num at d0 d1 d2
    fin_cases i
    · simp at hqi
      rw [hqi, one_mul] at hprod
      obtain ⟨a, b⟩ := OMA.coprime_trivial _ _ 3 7 hprod d1 d2 (by norm_num)
      intro j; fin_cases j <;> simp [hqi, a, b]
    · simp at hqi
      rw [hqi, mul_one] at hprod
      obtain ⟨a, b⟩ := OMA.coprime_trivial _ _ 2 7 hprod d0 d2 (by norm_num)
      intro j; fin_cases j <;> simp [hqi, a, b]
    · simp at hqi
      rw [hqi, mul_one] at hprod
      obtain ⟨a, b⟩ := OMA.coprime_trivial _ _ 2 3 hprod d0 d1 (by norm_num)
      intro j; fin_cases j <;> simp [hqi, a, b]
  have hin : ∀ j, H.inertia j ∈ N := fun j => (QuotientGroup.eq_one_iff _).mp (hall j)
  apply hN
  rw [eq_top_iff, ← H.generates, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact hin j
