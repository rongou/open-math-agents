import OMAStatements.S_mo_221091
import Mathlib
open OMA.S_mo_221091

theorem OMA.S_mo_221091.powlaw {G : Type*} [Group G] (x y : G) (h : x * y * x⁻¹ = y ^ 2)
    (k : ℕ) : x ^ k * y * (x ^ k)⁻¹ = y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ = x * (x ^ k * y * (x ^ k)⁻¹) * x⁻¹ := by group
      _ = x * y ^ (2 ^ k) * x⁻¹ := by rw [ih]
      _ = (x * y * x⁻¹) ^ (2 ^ k) := by rw [conj_pow]
      _ = y ^ (2 ^ (k + 1)) := by
        rw [h, ← pow_mul]
        congr 1
        ring

theorem OMA.S_mo_221091.key {G : Type*} [Group G] [Finite G] (x y : G)
    (h : x * y * x⁻¹ = y ^ 2) (hy : orderOf y ≠ 1) :
    orderOf x ≠ 1 ∧ (orderOf x).minFac < (orderOf y).minFac := by
  have h1 : 1 ≤ 2 ^ orderOf x := Nat.one_le_two_pow
  have hdvd : orderOf y ∣ 2 ^ orderOf x - 1 := by
    have hp := OMA.S_mo_221091.powlaw x y h (orderOf x)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hp
    apply orderOf_dvd_of_pow_eq_one
    have e : y ^ (2 ^ orderOf x - 1) * y = 1 * y := by
      rw [← pow_succ, Nat.sub_add_cancel h1, one_mul]
      exact hp.symm
    exact mul_right_cancel e
  have hx1 : orderOf x ≠ 1 := by
    intro hx
    rw [hx] at hdvd
    exact hy (Nat.dvd_one.mp (by simpa using hdvd))
  refine ⟨hx1, ?_⟩
  have hxpos : 0 < orderOf x := orderOf_pos x
  have hpp : (orderOf y).minFac.Prime := Nat.minFac_prime hy
  have hpd : (orderOf y).minFac ∣ 2 ^ orderOf x - 1 := (Nat.minFac_dvd _).trans hdvd
  set p := (orderOf y).minFac with hpdef
  have hp2 : 2 ≤ p := hpp.two_le
  have hpne2 : p ≠ 2 := by
    intro hp
    rw [hp] at hpd
    have h2 : 2 ∣ 2 ^ orderOf x := dvd_pow_self 2 hxpos.ne'
    obtain ⟨c, hc⟩ := h2
    obtain ⟨d, hd⟩ := hpd
    omega
  have : Fact p.Prime := ⟨hpp⟩
  have hz : ((2 ^ orderOf x - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  have h2m : (2 : ZMod p) ^ orderOf x = 1 := by
    rw [Nat.cast_sub h1] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have ho1 : orderOf (2 : ZMod p) ≠ 1 := by
    intro ho
    rw [orderOf_eq_one_iff] at ho
    have : ((1 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination ho
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hom : orderOf (2 : ZMod p) ∣ orderOf x := orderOf_dvd_of_pow_eq_one h2m
  have hop : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h20
  have hopos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hom hxpos
  have s1 : (orderOf x).minFac ≤ (orderOf (2 : ZMod p)).minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime ho1).two_le ((Nat.minFac_dvd _).trans hom)
  have s2 : (orderOf (2 : ZMod p)).minFac ≤ orderOf (2 : ZMod p) := Nat.minFac_le hopos
  have s3 : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hop
  omega

/-- The relators give g_i g_{i+1} g_i⁻¹ = g_{i+1}², hence g_i^k g_{i+1} g_i^{−k} = g_{i+1}^{2^k}. If
some generator dies in a quotient, the relation forces the next one to satisfy y = y², so all die;
in an abelian quotient y = y² directly. In a finite quotient, with n_i the orders, n_{i+1} divides
2^{n_i} − 1, so the least prime p of n_{i+1} is odd and the order of 2 mod p (> 1, dividing both
n_i and p − 1) shows minFac n_i < minFac n_{i+1}; going around the 4-cycle is impossible unless all
orders are 1. A hom killing all generators is trivial. -/
theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  have rel : ∀ i : Fin 4,
      higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
    intro i
    have h := PresentedGroup.one_of_mem (rels := Set.range higmanRel) (Set.mem_range_self i)
    simp only [higmanRel, map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_one.mp h
  have trivial : ∀ (K : Type) [Group K] (φ : HigmanGroup →* K),
      (∀ j, φ (higmanGen j) = 1) → ∀ g, φ g = 1 := by
    intro K _ φ hall g
    have : φ = 1 := PresentedGroup.ext (fun x => (hall x).trans (MonoidHom.one_apply _).symm)
    rw [this]
    rfl
  have relφ : ∀ (K : Type) [Group K] (φ : HigmanGroup →* K) (j : Fin 4),
      φ (higmanGen (j - 1)) * φ (higmanGen j) * (φ (higmanGen (j - 1)))⁻¹ =
        φ (higmanGen j) ^ 2 := by
    intro K _ φ j
    have := congrArg φ (rel (j - 1))
    rw [map_mul, map_mul, map_inv, map_pow, sub_add_cancel] at this
    exact this
  refine ⟨rel, fun i k => OMA.S_mo_221091.powlaw _ _ (rel i) k, ?_, ?_, ?_⟩
  · intro K _ φ ⟨i, hi⟩
    apply trivial K φ
    have step : ∀ j : Fin 4, φ (higmanGen (j - 1)) = 1 → φ (higmanGen j) = 1 := by
      intro j hj
      have := relφ K φ j
      rw [hj, one_mul, inv_one, mul_one, pow_two] at this
      exact (mul_eq_left.mp this.symm)
    have e1 := step (i + 1) (by rw [add_sub_cancel_right]; exact hi)
    have e2 := step (i + 1 + 1) (by rw [add_sub_cancel_right]; exact e1)
    have e3 := step (i + 1 + 1 + 1) (by rw [add_sub_cancel_right]; exact e2)
    intro j
    fin_cases i <;> fin_cases j <;> first | exact hi | exact e1 | exact e2 | exact e3
  · intro A _ φ g
    apply trivial A φ
    intro j
    have := relφ A φ j
    rw [mul_inv_cancel_comm, pow_two] at this
    exact mul_eq_left.mp this.symm
  · intro H _ _ φ g
    apply trivial H φ
    have hall : ∀ j : Fin 4, orderOf (φ (higmanGen j)) = 1 := by
      by_contra hc
      push_neg at hc
      obtain ⟨j, hj⟩ := hc
      have k1 := OMA.S_mo_221091.key _ _ (relφ H φ j) hj
      have k2 := OMA.S_mo_221091.key _ _ (relφ H φ (j - 1)) k1.1
      have k3 := OMA.S_mo_221091.key _ _ (relφ H φ (j - 1 - 1)) k2.1
      have k4 := OMA.S_mo_221091.key _ _ (relφ H φ (j - 1 - 1 - 1)) k3.1
      have hj4 : j - 1 - 1 - 1 - 1 = j := by fin_cases j <;> decide
      rw [hj4] at k4
      omega
    exact fun j => orderOf_eq_one_iff.mp (hall j)
