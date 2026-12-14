import OMAStatements.S_mo_343823
import Mathlib
-- Credit: @pankajarm

open Polynomial OMA.S_mo_343823

theorem OMA.x196w3_hyp2 {R : Type} [CommRing R] (d : ℕ) :
    (X : R[X]) ^ 2 ∣ (1 - (1 - X) ^ d) - (d : R) • X := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(1 - X) * u - C (d : R), ?_⟩
    have e : (1 - (1 - X) ^ (d + 1)) - ((d + 1 : ℕ) : R) • (X : R[X])
        = (1 - X) * ((1 - (1 - X) ^ d) - (d : R) • X) - C (d : R) * X ^ 2 := by
      simp only [smul_eq_C_mul, Nat.cast_succ, C_add, C_1]; ring
    rw [e, hu]; ring

theorem OMA.x196w3_prod {R : Type} [CommRing R] (r : ℕ) (a : Fin r → R[X]) (c : Fin r → R)
    (h : ∀ i, (X : R[X]) ^ 2 ∣ a i - c i • X) :
    (X : R[X]) ^ (r + 1) ∣ (∏ i, a i) - (∏ i, c i) • X ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => a i.succ) (fun i => c i.succ) (fun i => h _)
    have h0 := h 0
    have hX : (X : R[X]) ∣ a 0 := by
      have : (X : R[X]) ∣ a 0 - c 0 • X := dvd_trans (dvd_pow_self X two_ne_zero) h0
      have h2 : a 0 = (a 0 - c 0 • X) + c 0 • X := by ring
      rw [h2]; exact dvd_add this (by rw [smul_eq_C_mul]; exact dvd_mul_left _ _)
    have e : a 0 * (∏ i : Fin r, a i.succ) - (c 0 * ∏ i : Fin r, c i.succ) • X ^ (r + 1)
        = a 0 * ((∏ i : Fin r, a i.succ) - (∏ i : Fin r, c i.succ) • X ^ r)
          + (∏ i : Fin r, c i.succ) • X ^ r * (a 0 - c 0 • X) := by
      simp only [smul_eq_C_mul, C_mul]; ring
    rw [e]
    apply dvd_add
    · rw [pow_succ, mul_comm (X ^ (r + 1))]; exact mul_dvd_mul hX h1
    · rw [show r + 1 + 1 = r + 2 by ring, pow_add]
      exact mul_dvd_mul (by rw [smul_eq_C_mul]; exact dvd_mul_left _ _) h0

theorem OMA.x196w3_bez {R : Type} [CommRing R] (r : ℕ) (d : Fin r → ℕ) :
    k0Eq r (∏ i : Fin r, hypClass (R := R) (d i)) ((∏ i : Fin r, (d i : R)) • X ^ r) :=
  OMA.x196w3_prod r _ _ (fun i => OMA.x196w3_hyp2 (d i))

theorem OMA.x196w3_euler_eq (n : ℕ) (p q : Polynomial ℤ) (h : k0Eq n p q) :
    eulerChar n p = eulerChar n q := by
  unfold eulerChar
  rw [k0Eq, X_pow_dvd_iff] at h
  apply Finset.sum_congr rfl
  intro k hk
  have := h k (Finset.mem_range.mp hk)
  rw [coeff_sub] at this; linarith

theorem OMA.x196w3_euler_mon (n : ℕ) (c : ℤ) : eulerChar n (c • (X : ℤ[X]) ^ n) = c := by
  unfold eulerChar
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro k hk
    have : k ≠ n := by have := Finset.mem_range.mp hk; omega
    simp [coeff_X_pow, this]

theorem OMA.x196w3_coeff (m k : ℕ) :
    ((1 - X : ℤ[X]) ^ m).coeff k = (-1) ^ k * (m.choose k : ℤ) := by
  induction m generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k => rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ]; push_cast; ring

theorem OMA.x196w3_euler_pow (n m : ℕ) (hm : 1 ≤ m) :
    eulerChar n ((1 - X : ℤ[X]) ^ m) = (-1) ^ n * ((m - 1).choose n : ℤ) := by
  unfold eulerChar
  simp only [OMA.x196w3_coeff]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Int.alternating_sum_range_choose_eq_choose]; simp

theorem OMA.x196w3_euler_one (n : ℕ) : eulerChar n (1 : ℤ[X]) = 1 := by
  have := OMA.x196w3_euler_mon 0 1
  unfold eulerChar at *
  rw [Finset.sum_range_succ']
  simp [coeff_one]

theorem OMA.x196w3_euler_sub (n : ℕ) (p q : ℤ[X]) :
    eulerChar n (p - q) = eulerChar n p - eulerChar n q := by
  unfold eulerChar; simp [coeff_sub, Finset.sum_sub_distrib]

theorem OMA.x196w3_phi {G : Type} [AddCommGroup G] (φ : ℕ × List ℕ → G)
    (hadd : ∀ r₁ r₂ ms₁ ms₂, φ (r₁ + r₂, ms₁ ++ ms₂) = φ (r₁, ms₁) + φ (r₂, ms₂))
    (hm : ∀ m : ℕ, 0 < m → φ (1, []) = φ (1, []) + φ (0, [m]))
    (r : ℕ) (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) : φ (r, ms) = φ (r, []) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have h1 : φ (0, [m]) = 0 := by
      have := hm m (hpos m (by simp))
      simpa using this
    have h2 := hadd 0 r [m] ms
    simp only [zero_add, List.singleton_append] at h2
    rw [h2, h1, zero_add]
    exact ih (fun x hx => hpos x (by simp [hx]))

theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨fun d => OMA.x196w3_hyp2 d, fun r d => OMA.x196w3_bez r d⟩, ?_, ?_, ?_⟩
  · intro R _ n p q hpq y z rY rZ degY degZ hy hY hz hZ
    obtain ⟨u, hu⟩ := hY
    obtain ⟨v, hv⟩ := hZ
    subst hy hz hpq
    refine ⟨degY • v + u * degZ • (1 : R[X]) + X * u * v, ?_⟩
    rw [hu, hv]
    simp only [smul_eq_C_mul, C_mul]; ring
  · refine ⟨OMA.x196w3_euler_eq, ?_, ?_, ?_, ?_⟩
    · intro n d
      rw [OMA.x196w3_euler_eq n _ _ (OMA.x196w3_bez n d), OMA.x196w3_euler_mon]
    · intro n m h1 h2
      rw [OMA.x196w3_euler_pow n m h1, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro n
      rw [OMA.x196w3_euler_pow n (n + 1) (by omega)]; simp
    · intro n d hd
      rw [hypClass, OMA.x196w3_euler_sub, OMA.x196w3_euler_one, OMA.x196w3_euler_pow n d hd]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro n d hd h
      have h2 := dvd_sub h (OMA.x196w3_bez (R := ℤ) n d)
      rw [sub_zero, sub_sub_cancel] at h2
      rw [X_pow_dvd_iff] at h2
      have h3 := h2 n (by omega)
      simp only [coeff_smul, coeff_X_pow_self, smul_eq_mul, mul_one] at h3
      exact (Finset.prod_ne_zero_iff.mpr (fun i _ => by have := hd i; positivity)) h3
    · intro m hm
      refine ⟨?_, ZMod.intCast_surjective, ?_⟩
      · intro x y hxy
        simp only at hxy
        exact mul_left_cancel₀ (by exact_mod_cast hm.ne') hxy
      · intro x
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    · intro m hm
      have : Fact (1 < m) := ⟨hm⟩
      exact zero_ne_one
    · intro G _ φ hadd hm r ms hpos
      exact OMA.x196w3_phi φ hadd hm r ms hpos
