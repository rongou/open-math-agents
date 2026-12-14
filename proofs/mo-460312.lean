import OMAStatements.S_mo_460312

open OMA.S_mo_460312
open Polynomial (C X)

abbrev MoRing := MvPolynomial (Fin 4) ℤ

noncomputable def mo_x : MoRing := MvPolynomial.X (0 : Fin 3).castSucc
noncomputable def mo_v : MoRing := MvPolynomial.X (1 : Fin 3).castSucc
noncomputable def mo_t : MoRing := MvPolynomial.X (2 : Fin 3).castSucc
noncomputable def mo_y : MoRing := MvPolynomial.X (Fin.last 3)

noncomputable def mo_p : Fin 3 → MoRing :=
  ![mo_x * mo_y - mo_t, mo_v * (mo_v * mo_y + mo_x - 1),
    mo_y * (mo_v * mo_y + mo_x - 1)]

noncomputable def mo_shift : MoRing →+* Polynomial MoRing :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => if i = (2 : Fin 4) then X else C (MvPolynomial.X i))

lemma mo_global (q : MoRing) (h : ∀ i, q ∣ mo_p i) : IsUnit q := by
  classical
  have hx : mo_shift mo_x = C mo_x := by simp [mo_shift, mo_x]
  have hy : mo_shift mo_y = C mo_y := by simp [mo_shift, mo_y]
  have hv : mo_shift mo_v = C mo_v := by simp [mo_shift, mo_v]
  have ht : mo_shift mo_t = X := by simp [mo_shift, mo_t]
  have h0 : mo_shift q ∣ C (mo_x * mo_y) - X := by
    simpa [mo_p, hx, hy, ht] using map_dvd mo_shift (h 0)
  have h2 : mo_shift q ∣ C (mo_y * (mo_v * mo_y + mo_x - 1)) := by
    simpa [mo_p, hx, hy, hv] using map_dvd mo_shift (h 2)
  have hne : mo_y * (mo_v * mo_y + mo_x - 1) ≠ 0 := by
    intro he
    have hh := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = Fin.last 3 then (1 : ℤ) else 0)) he
    simp [mo_y, mo_v, mo_x] at hh
  have hn := Polynomial.natDegree_le_of_dvd h2 (Polynomial.C_ne_zero.mpr hne)
  rw [Polynomial.natDegree_C] at hn
  have hc := (Polynomial.eq_C_of_natDegree_le_zero hn).symm
  rw [← hc] at h0
  obtain ⟨f, hf⟩ := h0
  have hh := congrArg (fun p : Polynomial MoRing => p.coeff 1) hf
  simp at hh
  have hl : (mo_shift q).coeff 0 ∣ (-1 : MoRing) := ⟨f.coeff 1, hh⟩
  have hq : (Polynomial.evalRingHom mo_t).comp mo_shift = RingHom.id MoRing := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [mo_shift]
    · intro i
      by_cases hi : i = (2 : Fin 4)
      · subst i; simp [mo_shift, mo_t]
      · simp [mo_shift, hi]
  have hq' : Polynomial.eval mo_t (mo_shift q) = q := DFunLike.congr_fun hq q
  have hd := congrArg (Polynomial.eval mo_t) hc
  rw [Polynomial.eval_C, hq'] at hd
  apply isUnit_of_dvd_one
  rw [← hd]
  simpa using hl

lemma mo_spec_cast (a : Fin 3 → ℤ) (i : Fin 3) :
    spec a (MvPolynomial.X i.castSucc) = C (a i) := by
  simp only [spec, MvPolynomial.aeval_X, Fin.lastCases_castSucc]

lemma mo_spec_last (a : Fin 3 → ℤ) : spec a (MvPolynomial.X (Fin.last 3)) = X := by
  simp only [spec, MvPolynomial.aeval_X, Fin.lastCases_last]

lemma mo_spec0 (a : Fin 3 → ℤ) : spec a (mo_p 0) = C (a 0) * X - C (a 2) := by
  change spec a (mo_x * mo_y - mo_t) = _
  simp only [map_mul, map_sub, mo_x, mo_y, mo_t, mo_spec_cast, mo_spec_last]

lemma mo_spec1 (a : Fin 3 → ℤ) : spec a (mo_p 1) =
    C (a 1) * (C (a 1) * X + C (a 0) - 1) := by
  change spec a (mo_v * (mo_v * mo_y + mo_x - 1)) = _
  simp only [map_mul, map_sub, map_add, map_one, mo_x, mo_y, mo_v, mo_spec_cast, mo_spec_last]

lemma mo_spec2 (a : Fin 3 → ℤ) : spec a (mo_p 2) =
    X * (C (a 1) * X + C (a 0) - 1) := by
  change spec a (mo_y * (mo_v * mo_y + mo_x - 1)) = _
  simp only [map_mul, map_sub, map_add, map_one, mo_x, mo_y, mo_v, mo_spec_cast, mo_spec_last]

lemma mo_coeff (c d : ℤ) : (C c * X - C d).coeff 1 = c := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_of_ne_zero (by decide)]
  simp

lemma mo_lin {c d : ℤ} (hc : c ≠ 0) :
    C c * X - C d ≠ 0 ∧ (C c * X - C d).natDegree ≤ 1 := by
  constructor
  · intro hz
    exact hc (by simpa only [mo_coeff, Polynomial.coeff_zero] using congrArg (fun f : Polynomial ℤ => f.coeff 1) hz)
  · calc
      _ ≤ max (C c * X).natDegree (C d).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := max_le_iff.mpr ⟨(Polynomial.natDegree_C_mul_le c X).trans (by simp), by rw [Polynomial.natDegree_C]; omega⟩

lemma mo_local (a : Fin 3 → ℤ) : ∃ c d : ℤ, Int.gcd c d = 1 ∧
    (∀ i, C c * X + C d ∣ spec a (mo_p i)) ∧
    ∀ g : Polynomial ℤ, (∀ i, g ∣ spec a (mo_p i)) → g ∣ C c * X + C d := by
  classical
  let g := Finset.univ.gcd (fun i : Fin 3 => spec a (mo_p i))
  have hg (q : Polynomial ℤ) : q ∣ g ↔ ∀ i, q ∣ spec a (mo_p i) := by
    simp [g, Finset.dvd_gcd_iff]
  have hd (i : Fin 3) : g ∣ spec a (mo_p i) := (hg g).mp dvd_rfl i
  have hsmall : ∃ i : Fin 3, spec a (mo_p i) ≠ 0 ∧ (spec a (mo_p i)).natDegree ≤ 1 := by
    by_cases hx : a 0 = 0
    · by_cases hv : a 1 = 0
      · refine ⟨2, ?_⟩
        simp [mo_spec2, hx, hv]
      · have he : spec a (mo_p 1) = C (a 1 * a 1) * X - C (a 1) := by
          rw [mo_spec1]; simp [hx, mul_sub, ← mul_assoc]
        exact ⟨1, he ▸ mo_lin (d := a 1) (mul_ne_zero hv hv)⟩
    · exact ⟨0, mo_spec0 a ▸ mo_lin (d := a 2) hx⟩
  obtain ⟨i, hi, hi'⟩ := hsmall
  have hn := (Polynomial.natDegree_le_of_dvd (hd i) hi).trans hi'
  let c := g.coeff 1
  let d := g.coeff 0
  have he : g = C c * X + C d := by
    ext j
    rcases j with _ | _ | j
    · simp [c, d]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by decide)]
      simp [c]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show g.natDegree < j + 2 by omega)]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_X]
      simp
  refine ⟨c, d, ?_, ?_⟩
  · let m : ℤ := Int.gcd c d
    have hm : C m ∣ g := by
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left (map_dvd C (Int.gcd_dvd_left c d)) _) (map_dvd C (Int.gcd_dvd_right c d))
    have ha (i : Fin 3) (j : ℕ) : m ∣ (spec a (mo_p i)).coeff j := by
      obtain ⟨f, hf⟩ := (hg _).mp hm i
      rw [hf, Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    have h1 : m ∣ a 0 := by simpa only [mo_spec0, mo_coeff] using ha 0 1
    have h2 : m ∣ a 0 - 1 := by
      simpa [mo_spec2, Polynomial.coeff_X_mul, Polynomial.coeff_C] using ha 2 1
    have hu : m ∣ (1 : ℤ) := by simpa using dvd_sub h1 h2
    change (↑(Int.gcd c d) : ℤ) ∣ (↑(1 : ℕ) : ℤ) at hu
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hu)
  · rw [← he]
    exact ⟨hd, fun q => (hg q).mpr⟩

def mo_curve {R : Type*} [Ring R] (v b : R) : Fin 3 → R := ![1 - v * b, v, (1 - v * b) * b]
def mo_axis {R : Type*} [Zero R] (v : R) : Fin 3 → R := ![0, v, 0]

lemma mo_eval (P : MvPolynomial (Fin 3) ℚ) (f : Fin 3 → Polynomial ℚ) (x : ℚ) :
    (MvPolynomial.eval₂Hom C f P).eval x = MvPolynomial.eval (fun i => (f i).eval x) P := by
  have he : (Polynomial.evalRingHom x).comp (MvPolynomial.eval₂Hom C f) =
      MvPolynomial.eval (fun i => (f i).eval x) := by
    apply MvPolynomial.ringHom_ext <;> intro z <;> simp
  exact DFunLike.congr_fun he P

lemma mo_zero (P : Polynomial ℚ) (h : ∀ n : ℤ, n ≠ 0 → P.eval (n : ℚ) = 0) : P = 0 := by
  apply P.eq_zero_of_infinite_isRoot
  let f : ℕ → ℚ := fun n => ((n + 1 : ℕ) : ℚ)
  have hf : Function.Injective f := by
    intro m n he
    change ((m + 1 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) at he
    have hh : m + 1 = n + 1 := by exact_mod_cast he
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n, rfl⟩
  change P.eval ((n + 1 : ℕ) : ℚ) = 0
  simpa using h ((n + 1 : ℕ) : ℤ) (by positivity)

lemma mo_impossible (r s : MvPolynomial (Fin 3) ℤ)
    (h : ∀ v b : ℤ, MvPolynomial.eval (mo_curve v b) r = MvPolynomial.eval (mo_curve v b) s * b) :
    MvPolynomial.eval (0 : Fin 3 → ℤ) s = 0 := by
  let R := MvPolynomial.map (Int.castRingHom ℚ) r
  let S := MvPolynomial.map (Int.castRingHom ℚ) s
  have hr (v b : ℤ) : MvPolynomial.eval (mo_curve (v : ℚ) (b : ℚ)) R =
      MvPolynomial.eval (mo_curve (v : ℚ) (b : ℚ)) S * (b : ℚ) := by
    have h' := congrArg (Int.castRingHom ℚ) (h v b)
    rw [map_mul, MvPolynomial.map_eval, MvPolynomial.map_eval] at h'
    have ht : (Int.castRingHom ℚ) ∘ mo_curve v b = mo_curve (v : ℚ) (b : ℚ) := by
      funext i
      fin_cases i <;> simp [mo_curve]
    rwa [ht] at h'
  have hext (v : ℤ) (b : ℚ) : MvPolynomial.eval (mo_curve (v : ℚ) b) R =
      MvPolynomial.eval (mo_curve (v : ℚ) b) S * b := by
    let f := mo_curve (C (v : ℚ)) X
    let F := MvPolynomial.eval₂Hom C f R - MvPolynomial.eval₂Hom C f S * X
    have hf (z : ℚ) : F.eval z = MvPolynomial.eval (mo_curve (v : ℚ) z) R -
        MvPolynomial.eval (mo_curve (v : ℚ) z) S * z := by
      have ht : (fun i => (f i).eval z) = mo_curve (v : ℚ) z := by
        funext i
        fin_cases i <;> simp [f, mo_curve]
      simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, mo_eval, ht]
    have hF : F = 0 := mo_zero F (by intro n _; rw [hf, hr, sub_self])
    exact sub_eq_zero.mp (by rw [← hf, hF, Polynomial.eval_zero])
  have haxis (v : ℤ) (hv : v ≠ 0) : (v : ℚ) * MvPolynomial.eval (mo_axis (v : ℚ)) R =
      MvPolynomial.eval (mo_axis (v : ℚ)) S := by
    have hq : (v : ℚ) ≠ 0 := by exact_mod_cast hv
    have ht : mo_curve (v : ℚ) (v : ℚ)⁻¹ = mo_axis (v : ℚ) := by
      funext i
      fin_cases i <;> simp [mo_curve, mo_axis, hq]
    have hh := hext v (v : ℚ)⁻¹
    rw [ht] at hh
    calc
      _ = (v : ℚ) * (MvPolynomial.eval (mo_axis (v : ℚ)) S * (v : ℚ)⁻¹) := congrArg ((v : ℚ) * ·) hh
      _ = MvPolynomial.eval (mo_axis (v : ℚ)) S * ((v : ℚ) * (v : ℚ)⁻¹) := by ring
      _ = _ := by simp [hq]
  let f := mo_axis (X : Polynomial ℚ)
  let F := X * MvPolynomial.eval₂Hom C f R - MvPolynomial.eval₂Hom C f S
  have hf (z : ℚ) : F.eval z = z * MvPolynomial.eval (mo_axis z) R - MvPolynomial.eval (mo_axis z) S := by
    have ht : (fun i => (f i).eval z) = mo_axis z := by
      funext i
      fin_cases i <;> simp [f, mo_axis]
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, mo_eval, ht]
  have hF : F = 0 := mo_zero F (by intro n hn; rw [hf, haxis n hn, sub_self])
  have h0 := hf 0
  have ht : mo_axis (0 : ℚ) = 0 := by
    funext i
    fin_cases i <;> simp [mo_axis]
  have hz : MvPolynomial.eval (0 : Fin 3 → ℚ) S = 0 := by simpa [hF, ht] using h0
  have hh := MvPolynomial.map_eval (Int.castRingHom ℚ) (0 : Fin 3 → ℤ) s
  have hc : (Int.castRingHom ℚ) ∘ (0 : Fin 3 → ℤ) = (0 : Fin 3 → ℚ) := by ext i; simp
  rw [hc, hz] at hh
  change ((MvPolynomial.eval (0 : Fin 3 → ℤ) s : ℤ) : ℚ) = 0 at hh
  exact_mod_cast hh

lemma mo_bridge (a : Fin 3 → ℤ) (b : ℤ) (q : MoRing) :
    MvPolynomial.eval (Fin.snoc a b) q = (spec a q).eval b := by
  have h : MvPolynomial.eval (Fin.snoc a b) =
      (Polynomial.evalRingHom b).comp (spec a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [spec]
    · intro i
      rw [MvPolynomial.eval_X, RingHom.comp_apply]
      change (Fin.snoc a b : Fin 4 → ℤ) i = (spec a (MvPolynomial.X i)).eval b
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, mo_spec_last, Polynomial.eval_X]
      · rw [Fin.snoc_castSucc, mo_spec_cast, Polynomial.eval_C]
  exact DFunLike.congr_fun h q

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460312.main) := by
  intro h
  obtain ⟨r, s, hs, he⟩ := h 3 3 mo_p mo_global mo_local
  apply hs 0
  · refine ⟨0, fun i => ?_⟩
    rw [mo_bridge]
    fin_cases i <;> simp [mo_spec0, mo_spec1, mo_spec2]
  · apply mo_impossible r s
    intro v b
    have hb (i : Fin 3) : MvPolynomial.eval (Fin.snoc (mo_curve v b) b) (mo_p i) = 0 := by
      rw [mo_bridge]
      fin_cases i <;> simp [mo_spec0, mo_spec1, mo_spec2, mo_curve]
    exact ((he _ _).mp hb).2.symm