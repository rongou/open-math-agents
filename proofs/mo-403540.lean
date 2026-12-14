import OMAStatements.S_mo_403540

open OMA.S_mo_403540

lemma mo403540_right_support {A : Type*} [CStarAlgebra A]
    {v p : A} (h : star v * v = p) (hp : p * p = p) (hs : star p = p) :
    v * p = v := by
  have hx : star v * (v - v * p) = 0 := by
    rw [mul_sub, ← mul_assoc, h, hp, sub_self]
  have hz : star (v - v * p) * (v - v * p) = 0 := by
    rw [star_sub, star_mul, hs, sub_mul, mul_assoc, hx, mul_zero, sub_zero]
  have hv : v - v * p = 0 := by
    exact (CStarRing.star_mul_self_eq_zero_iff (v - v * p)).mp hz
  exact (sub_eq_zero.mp hv).symm

lemma mo403540_conjugation {A : Type*} [CStarAlgebra A]
    {u e : A} (hu : star u * u = 1) (he : e * e = e) (hs : star e = e) :
    star (u * e) * (u * e) = e ∧
      (u * e) * star (u * e) = u * e * star u := by
  constructor
  · rw [star_mul, hs]
    calc
      (e * star u) * (u * e) = (e * (star u * u)) * e := by
        simp only [mul_assoc]
      _ = e := by rw [hu, mul_one, he]
  · rw [star_mul, hs, ← mul_assoc, mul_assoc u e e, he]

lemma mo403540_complement {A : Type*} [CStarAlgebra A]
    {p : A} (hp : p * p = p) : (1 - p) * (1 - p) = 1 - p := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  have hpi : p * p = p := by first | exact hp₁ | exact hp₂ | exact?
  have hqi : q * q = q := by first | exact hq₁ | exact hq₂ | exact?
  have hps : star p = p := by first | exact hp₁ | exact hp₂ | exact?
  have hqs : star q = q := by first | exact hq₁ | exact hq₂ | exact?
  have hpc : star (1 - p) = 1 - p := by rw [star_sub, star_one, hps]
  constructor
  · rintro ⟨u, hu, hc⟩
    have hu₁ : star u * u = 1 := by first | exact hu.1 | exact hu.2 | exact?
    have hu₂ : u * star u = 1 := by first | exact hu.1 | exact hu.2 | exact?
    obtain ⟨hv₁, hv₂⟩ := mo403540_conjugation hu₁ hpi hps
    obtain ⟨hw₁, hw₂⟩ := mo403540_conjugation hu₁ (mo403540_complement hpi) hpc
    refine ⟨⟨u * p, hv₁, hv₂.trans hc⟩, ⟨u * (1 - p), hw₁, hw₂.trans ?_⟩⟩
    rw [mul_sub, sub_mul, mul_one, hu₂, hc]
  · rintro ⟨⟨v, hv₁, hv₂⟩, ⟨w, hw₁, hw₂⟩⟩
    have hvp : v * p = v := mo403540_right_support hv₁ hpi hps
    have hwp : w * (1 - p) = w :=
      mo403540_right_support hw₁ (mo403540_complement hpi) hpc
    have hqv : q * v = v := by
      rw [← hv₂, mul_assoc, hv₁, hvp]
    have hqw : (1 - q) * w = w := by
      rw [← hw₂, mul_assoc, hw₁, hwp]
    have hqw₀ : q * w = 0 := by
      exact sub_eq_self.mp (show w - q * w = w by
        simpa only [sub_mul, one_mul] using hqw)
    have hwp₀ : w * p = 0 := by
      exact sub_eq_self.mp (show w - w * p = w by
        simpa only [mul_sub, mul_one] using hwp)
    have hpw₀ : p * star w = 0 := by
      simpa only [star_mul, hps, star_zero] using congrArg star hwp₀
    have hvq : star v * q = star v := by
      simpa only [star_mul, hqs] using congrArg star hqv
    have hvw : star v * w = 0 := by
      calc
        star v * w = (star v * q) * w := by rw [hvq]
        _ = 0 := by rw [mul_assoc, hqw₀, mul_zero]
    have hwv : star w * v = 0 := by
      simpa only [star_mul, star_star, star_zero] using congrArg star hvw
    have hvw' : v * star w = 0 := by
      calc
        v * star w = (v * p) * star w := by rw [hvp]
        _ = 0 := by rw [mul_assoc, hpw₀, mul_zero]
    have hwv' : w * star v = 0 := by
      simpa only [star_mul, star_star, star_zero] using congrArg star hvw'
    have hsum₁ : star (v + w) * (v + w) = 1 := by
      simp only [star_add, add_mul, mul_add, hv₁, hw₁, hvw, hwv, add_zero, zero_add]
      abel
    have hsum₂ : (v + w) * star (v + w) = 1 := by
      simp only [star_add, add_mul, mul_add, hv₂, hw₂, hvw', hwv', add_zero, zero_add]
      abel
    refine ⟨v + w, ?_, ?_⟩
    · first | exact ⟨hsum₁, hsum₂⟩ | exact ⟨hsum₂, hsum₁⟩ | exact?
    · rw [add_mul, hvp, hwp₀, add_zero, star_add, mul_add, hv₂, hvw', add_zero]
