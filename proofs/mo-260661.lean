import OMAStatements.S_mo_260661

open OMA.S_mo_260661

namespace OMA.P_mo_260661

lemma frob_inj (n : ℕ) {a b : L} (h : a ^ 2 ^ n = b ^ 2 ^ n) : a = b :=
  iterateFrobenius_inj L 2 n h

lemma deg_pow (k : K) (hk : k ≠ 0) (n : ℕ) :
    RatFunc.intDegree (k ^ n) = (n : ℤ) * RatFunc.intDegree k := by
  induction n with
  | zero => simp [RatFunc.intDegree_one]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hk) hk, ih]
    push_cast; ring

lemma root (n : ℕ) : ∃ z : L, z ^ 2 ^ n = algebraMap K L RatFunc.X :=
  IsAlgClosed.exists_pow_nat_eq _ (by positivity)

noncomputable def x (n : ℕ) : L := (root n).choose

lemma x_spec (n : ℕ) : x n ^ 2 ^ n = algebraMap K L RatFunc.X := (root n).choose_spec

lemma X_ne : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero

lemma x_ne (n : ℕ) : x n ≠ 0 := by
  intro h
  have := x_spec n
  rw [h, zero_pow (by positivity)] at this
  exact X_ne ((map_eq_zero (algebraMap K L)).mp this.symm)

lemma x_fixed (n : ℕ) (σ : L ≃ₐ[K] L) : σ (x n) = x n := by
  apply frob_inj n
  rw [← map_pow, x_spec, σ.commutes]

noncomputable def u (n : ℕ) : fixedUnits :=
  ⟨Units.mk0 (x n) (x_ne n), fun σ => x_fixed n σ⟩

lemma core (m j : ℕ) (k : K) (hk : k ≠ 0)
    (h : algebraMap K L k * x (m + j + 1) = x m) : False := by
  have h2 := congrArg (fun z => z ^ 2 ^ (m + j + 1)) h
  simp only [mul_pow, x_spec] at h2
  have e : x m ^ 2 ^ (m + j + 1) = (x m ^ 2 ^ m) ^ 2 ^ (j + 1) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [e, x_spec, ← map_pow, ← map_pow, ← map_mul] at h2
  have h3 := (algebraMap K L).injective h2
  have h4 := congrArg RatFunc.intDegree h3
  rw [RatFunc.intDegree_mul (pow_ne_zero _ hk) X_ne, deg_pow _ hk, deg_pow _ X_ne,
    RatFunc.intDegree_X] at h4
  have p1 : ((2 ^ (m + j + 1) : ℕ) : ℤ) = 2 * (2 ^ (m + j) : ℕ) := by
    rw [pow_succ]; push_cast; ring
  have p2 : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * (2 ^ j : ℕ) := by
    rw [pow_succ]; push_cast; ring
  rw [p1, p2] at h4
  have h5 : (1 : ℤ) = 2 * (((2 ^ j : ℕ) : ℤ) - ((2 ^ (m + j) : ℕ) : ℤ) * RatFunc.intDegree k) := by
    linear_combination h4
  generalize ((2 ^ j : ℕ) : ℤ) - ((2 ^ (m + j) : ℕ) : ℤ) * RatFunc.intDegree k = c at h5
  omega

lemma val (a : K) (k : Kˣ) (hk : (k : K) = a) :
    (((restriction k : fixedUnits) : Lˣ) : L) = algebraMap K L a := by
  rw [← hk]; rfl

lemma ne_lt (m n : ℕ) (hmn : m < n) :
    (QuotientGroup.mk (u m) : fixedUnits ⧸ restriction.range) ≠ QuotientGroup.mk (u n) := by
  intro h
  rw [QuotientGroup.eq] at h
  obtain ⟨k, hk⟩ := MonoidHom.mem_range.mp h
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j + 1 := ⟨n - m - 1, by omega⟩
  have e := congrArg (fun v : fixedUnits => ((v : Lˣ) : L)) hk
  rw [val _ k rfl] at e
  -- e : algebraMap k = (u m)⁻¹ * u n  as elements of L
  have e2 : algebraMap K L ((k⁻¹ : Kˣ) : K) * x (m + j + 1) = x m := by
    have : (((u m)⁻¹ * u (m + j + 1) : fixedUnits) : Lˣ) = (Units.mk0 (x m) (x_ne m))⁻¹ *
        Units.mk0 (x (m + j + 1)) (x_ne _) := rfl
    rw [this] at e
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at e
    rw [Units.val_inv_eq_inv_val, map_inv₀, e]
    field_simp [x_ne m, x_ne (m + j + 1)]
  exact core m j _ (Units.ne_zero _) e2

end OMA.P_mo_260661

open OMA.P_mo_260661 in
theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  apply Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk (u n) : fixedUnits ⧸ restriction.range))
  intro m n h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact absurd h (ne_lt m n hmn)
  · exact hmn
  · exact absurd h.symm (ne_lt n m hmn)
