import OMAReductions.R_oeis_a387890_R1

-- Step oeis-a387890.R1.H2: hypothesis H2 of reduction oeis-a387890.R1
-- Credit: @sdphadke
-- H2 := ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3
-- Approach (Gaussian integers, following the PLAN note by @survexman):
-- u = 2m+1 gives (m+1)^2 + m^2 = v^3, so β = (m+1) - mi in ℤ[i] has
-- β * conj β = v^3 with β coprime to its conjugate (explicit Bézout),
-- hence β is a unit times a cube; comparing real/imaginary parts in the
-- four unit cases gives (p-q)(p^2+4pq+q^2) = 1 type factorizations whose
-- only solutions force m = 0, contradicting u > 1.

private lemma aux {p q m : ℤ} (hm : 1 ≤ m)
    (h1 : p * (p ^ 2 - 3 * q ^ 2) = m + 1)
    (h2 : q * (3 * p ^ 2 - q ^ 2) = -m) : False := by
  have hfact : (p - q) * (p ^ 2 + 4 * p * q + q ^ 2) = 1 := by
    linear_combination h1 + h2
  obtain ⟨hp, hs⟩ | ⟨hp, hs⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hfact
  · have hpe : p = q + 1 := by omega
    subst hpe
    have hq : q * (6 * q + 6) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hq with h | h
    · subst h; simp at h2; omega
    · have : q = -1 := by omega
      subst this; simp at h1; omega
  · have hpe : p = q - 1 := by omega
    subst hpe
    nlinarith [sq_nonneg (2 * q - 1), hs]

theorem OMA.solution : OMA.R_oeis_a387890_R1.H2 := by
  intro u v hu hodd heq
  obtain ⟨m, hm⟩ := hodd
  subst hm
  have hm1 : 1 ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hv : (v : ℤ) ^ 3 = ((m : ℤ) + 1) ^ 2 + (m : ℤ) ^ 2 := by
    have h : ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (v : ℤ) ^ 3 := by exact_mod_cast heq
    push_cast at h
    linarith [h]
  set β : GaussianInt := ⟨(m : ℤ) + 1, -(m : ℤ)⟩ with hβdef
  have hβ : β * star β = (v : GaussianInt) ^ 3 := by
    have hv3 : (v : GaussianInt) ^ 3 = ((v ^ 3 : ℕ) : GaussianInt) := by push_cast; ring
    rw [hv3]
    ext <;> simp only [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star,
      Zsqrtd.re_natCast, Zsqrtd.im_natCast] <;> push_cast <;>
      first | linear_combination -hv | ring
  have hcop : IsCoprime β (star β) := by
    refine ⟨⟨(m : ℤ) + 1 - m * (m + 1), (m : ℤ) + m * (m + 1)⟩,
      ⟨-(m * (m + 1) : ℤ), -(m * (m + 1) : ℤ)⟩, ?_⟩
    ext <;> simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨γ, unit, hunit⟩ := exists_associated_pow_of_mul_eq_pow' hcop hβ
  obtain ⟨p, q⟩ := γ
  have hnorm : ((unit : GaussianInt).re) ^ 2 + ((unit : GaussianInt).im) ^ 2 = 1 := by
    have h := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (unit : GaussianInt)).mpr
      unit.isUnit
    rw [Zsqrtd.norm_def] at h
    nlinarith [h]
  have hre : (unit : GaussianInt).re * (p * (p ^ 2 - 3 * q ^ 2))
      - (unit : GaussianInt).im * (q * (3 * p ^ 2 - q ^ 2)) = (m : ℤ) + 1 := by
    have h := congrArg Zsqrtd.re hunit
    simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ] at h
    linear_combination h
  have him : (unit : GaussianInt).re * (q * (3 * p ^ 2 - q ^ 2))
      + (unit : GaussianInt).im * (p * (p ^ 2 - 3 * q ^ 2)) = -(m : ℤ) := by
    have h := congrArg Zsqrtd.im hunit
    simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ] at h
    linear_combination h
  set a := (unit : GaussianInt).re with ha_def
  set b := (unit : GaussianInt).im with hb_def
  have ha_bound : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1), sq_nonneg b, hnorm]
  have hb_bound : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (b - 1), sq_nonneg (b + 1), sq_nonneg a, hnorm]
  obtain ⟨ha1, ha2⟩ := ha_bound
  obtain ⟨hb1, hb2⟩ := hb_bound
  interval_cases a <;> interval_cases b <;>
    first
      | omega
      | exact aux (p := p) (q := q) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := -p) (q := -q) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := q) (q := -p) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := -q) (q := p) hm1 (by linear_combination hre) (by linear_combination him)
