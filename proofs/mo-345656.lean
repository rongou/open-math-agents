import OMAStatements.S_mo_345656
import Mathlib

open OMA.S_mo_345656

namespace OMA.P_mo_345656

private theorem clearDen {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * f i := by
  classical
  refine ⟨∏ i, (f i).den, Finset.prod_ne_zero_iff.mpr fun i _ => (f i).den_ne_zero, ?_⟩
  intro i
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨t * (f i).num, ?_⟩
  rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have hden : ((f i).den : ℚ) ≠ 0 := by exact_mod_cast (f i).den_ne_zero
  have hnum := Rat.num_div_den (f i)
  field_simp at hnum
  rw [hnum]
  ring

private theorem positive (g v : Matrix (Fin 2) (Fin 2) ℚ)
    (hgv : g * v = 1) (hvg : v * g = 1) : IsCommensurableSL2Z g v := by
  classical
  obtain ⟨d, hd, hz⟩ := clearDen (fun p : Bool × Fin 2 × Fin 2 =>
    (if p.1 then g else v) p.2.1 p.2.2)
  letI : NeZero (d * d) := ⟨mul_ne_zero hd hd⟩
  let F : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  let G : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (hz (true, i, j)).choose
  let V : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (hz (false, i, j)).choose
  have hg : F G = (d : ℚ) • g := by
    ext i j
    exact (hz (true, i, j)).choose_spec
  have hv : F V = (d : ℚ) • v := by
    ext i j
    exact (hz (false, i, j)).choose_spec
  let Z (a : {h : Matrix (Fin 2) (Fin 2) ℚ // IsSL2Z h}) := a.2.1.choose
  have hZ (a) : F (Z a) = a.1 := by
    ext i j
    exact a.2.1.choose_spec i j
  refine ⟨_, fun a => Fintype.equivFin (Matrix (Fin 2) (Fin 2) (ZMod (d * d)))
    (fun i j => (Z a i j : ZMod (d * d))), ?_⟩
  intro a b hab
  have hdiv (i j : Fin 2) : ((d * d : ℕ) : ℤ) ∣ Z b i j - Z a i j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
      (congrFun (congrFun ((Fintype.equivFin _).injective hab) i) j)
  let D : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (hdiv i j).choose
  have hD : b.1 - a.1 = ((d : ℚ) * d) • F D := by
    ext i j
    rw [← hZ a, ← hZ b]
    change (Z b i j : ℚ) - (Z a i j : ℚ) = (d : ℚ) * d * (D i j : ℚ)
    exact_mod_cast (hdiv i j).choose_spec
  let u := Matrix.adjugate a.1
  have ha : a.1.det = 1 := by rw [Matrix.det_fin_two]; exact a.2.2
  have hb : b.1.det = 1 := by rw [Matrix.det_fin_two]; exact b.2.2
  have hau : a.1 * u = 1 := by simp [u, Matrix.mul_adjugate, ha]
  have hua : u * a.1 = 1 := by simp [u, Matrix.adjugate_mul, ha]
  have hu : u.det = 1 := by
    simpa [Matrix.det_mul, ha] using congrArg Matrix.det hau
  have hU : F (Z a).adjugate = u := by
    change (Int.castRingHom ℚ).mapMatrix (Z a).adjugate = u
    rw [RingHom.map_adjugate]
    change (F (Z a)).adjugate = u
    rw [hZ]
  have hc : u * b.1 = 1 + ((d : ℚ) * d) • (u * F D) := by
    have h := congrArg (u * ·) hD
    rw [mul_sub, hua, mul_smul_comm] at h
    exact sub_eq_iff_eq_add'.mp h
  refine ⟨u * b.1, ⟨⟨(Z a).adjugate * Z b, fun i j => ?_⟩, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · change F ((Z a).adjugate * Z b) i j = _
    rw [map_mul, hU, hZ]
  · unfold det2
    rw [← Matrix.det_fin_two, Matrix.det_mul, hu, hb, mul_one]
  · rw [← mul_assoc, hau, one_mul]
  · refine ⟨1 + V * (Z a).adjugate * D * G, fun i j => ?_⟩
    change F (1 + V * (Z a).adjugate * D * G) i j = _
    simp only [map_add, map_one, map_mul, hv, hU, hg, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hc, mul_add, mul_one, add_mul, hvg, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  · have hvd : v.det * g.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det hvg
    unfold det2
    rw [← Matrix.det_fin_two, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hu, hb]
    simpa using hvd

private theorem negative {K : Type} [Field K] (α : K)
    (hirr : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : K) * α ≠ (k : K)) :
    let g : Matrix (Fin 2) (Fin 2) K := fun i j =>
      if i = 0 ∧ j = 1 then α else if i = j then 1 else 0
    let v : Matrix (Fin 2) (Fin 2) K := fun i j =>
      if i = 0 ∧ j = 1 then -α else if i = j then 1 else 0
    det2 g = 1 ∧ g * v = 1 ∧ v * g = 1 ∧ ¬ IsCommensurableSL2Z g v := by
  let g : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then α else if i = j then 1 else 0
  let v : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then -α else if i = j then 1 else 0
  change det2 g = 1 ∧ g * v = 1 ∧ v * g = 1 ∧ ¬ IsCommensurableSL2Z g v
  refine ⟨by simp [det2, g], ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [g, v, Matrix.one_apply]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [g, v, Matrix.one_apply]
  · rintro ⟨N, φ, hφ⟩
    let L (m : ℤ) : Matrix (Fin 2) (Fin 2) K := !![1, 0; (m : K), 1]
    have hL (m : ℤ) : IsSL2Z (L m) := by
      refine ⟨⟨!![1, 0; m, 1], fun i j => ?_⟩, by simp [L, det2]⟩
      fin_cases i <;> fin_cases j <;> simp [L]
    let f (i : Fin (N + 1)) := φ ⟨L (i.val : ℤ), hL _⟩
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    obtain ⟨c, _, hc, hconj, _⟩ := hφ _ _ heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hc
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hc
    simp [L, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
    rw [h00, mul_one] at h10
    obtain ⟨B, hB⟩ := hconj
    have h := hB 0 0
    change (B 0 0 : K) = (v * c * g) 0 0 at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    simp [g, v, h00] at h
    have hneq : (j.val : ℤ) - i.val ≠ 0 := by
      intro hz
      exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp hz).symm))
    apply hirr _ hneq (1 - B 0 0)
    push_cast
    linear_combination h - α * h10

private theorem algebraic {K A : Type} [Field K] [Ring A] [Algebra K A]
    (q : K) (hq : q + 1 ≠ 0) (t₀ t w : A)
    (ht : (t - q • (1 : A)) * (t + 1) = 0)
    (hw : w * w = 1) (ht₀ : t₀ = w * t * w) :
    let e := sphericalIdem q t
    let p := heckeOpP q t w
    ((t₀ - q • (1 : A)) * (t₀ + 1) = 0 ∧ e * e = e ∧
      t * e = q • e ∧ e * t = q • e ∧
      p * p = (heckeOpPrimP2 q t₀ t + e) + q • e ∧
      heckeOpPow q t w 2 = heckeOpPrimP2 q t₀ t + e ∧
      (∀ k : ℕ, e * heckeOpPow q t w k = heckeOpPow q t w k ∧
        heckeOpPow q t w k * e = heckeOpPow q t w k ∧
        p * heckeOpPow q t w k = heckeOpPow q t w k * p) ∧
      (∀ (ε : A →+* K), (∀ (c : K) (a : A), ε (c • a) = c * ε a) →
        ε t = q → ε w = 1 → ε t₀ = q ∧ ε e = 1 ∧
        ∀ k : ℕ, ε (heckeOpPow q t w k) = ∑ j ∈ Finset.range (k + 1), q ^ j)) := by
  dsimp only
  let e := sphericalIdem q t
  let p := heckeOpP q t w
  have scale : (q + 1) • e = 1 + t := by simp [e, sphericalIdem, smul_smul, hq]
  have quad : t * t = q • t + q • (1 : A) - t := by
    rw [sub_mul, mul_add, mul_add, mul_one, smul_mul_assoc, one_mul, mul_one] at ht
    exact (eq_sub_iff_add_eq).mpr (sub_eq_zero.mp ht)
  have l : t * e = q • e := by
    dsimp [e, sphericalIdem]
    rw [mul_smul_comm, mul_add, mul_one, quad, smul_smul, mul_comm q ((q + 1)⁻¹), ← smul_smul]
    congr 1
    rw [smul_add]
    abel
  have r : e * t = q • e := by
    dsimp [e, sphericalIdem]
    rw [smul_mul_assoc, add_mul, one_mul, quad, smul_smul, mul_comm q ((q + 1)⁻¹), ← smul_smul]
    congr 1
    rw [smul_add]
    abel
  have ee : e * e = e := by
    calc
      e * e = (q + 1)⁻¹ • ((1 + t) * e) := by rw [← smul_mul_assoc]; rfl
      _ = (q + 1)⁻¹ • ((q + 1) • e) := by
        rw [add_mul, one_mul, l, add_smul, one_smul, add_comm e]
      _ = e := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  have conj (x y : A) : (w * x * w) * (w * y * w) = w * (x * y) * w := by
    simp only [mul_assoc]
    rw [← mul_assoc w w, hw, one_mul]
  have cw : w * (1 : A) * w = 1 := by simpa using hw
  have ht₀' : (t₀ - q • (1 : A)) * (t₀ + 1) = 0 := by
    have hsub : w * (t - q • (1 : A)) * w = t₀ - q • (1 : A) := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, cw, ht₀]
    have hadd : w * (t + 1) * w = t₀ + 1 := by rw [mul_add, add_mul, cw, ht₀]
    rw [← hsub, ← hadd, conj, ht, mul_zero, zero_mul]
  have hpL : e * p = p := by
    dsimp [p, heckeOpP]
    change e * ((q + 1) • (e * w * e)) = _
    rw [mul_smul_comm, ← mul_assoc e (e * w), ← mul_assoc e e w, ee]
  have hpR : p * e = p := by
    change ((q + 1) • (e * w * e)) * e = _
    rw [smul_mul_assoc, mul_assoc (e * w), ee]
    rfl
  have hww : w * ((q + 1) • e) * w = 1 + t₀ := by
    rw [scale, mul_add, add_mul, cw, ← ht₀]
  have hpp : p * p = (heckeOpPrimP2 q t₀ t + e) + q • e := by
    calc
      p * p = (q + 1) • (e * (w * ((q + 1) • e) * w) * e) := by
        change ((q + 1) • (e * w * e)) * ((q + 1) • (e * w * e)) = _
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [← mul_assoc e e (w * e), ee]
      _ = _ := by
        rw [hww, mul_add, mul_one, add_mul, ee, smul_add, add_smul, one_smul]
        unfold heckeOpPrimP2
        change q • e + e + (q + 1) • (e * t₀ * e) = _
        abel
  refine ⟨ht₀', ee, l, r, hpp, ?_, ?_, ?_⟩
  · change p * p - q • e = _
    rw [hpp, add_sub_cancel_right]
  · intro k
    induction k using Nat.twoStepInduction with
    | zero => exact ⟨ee, ee, hpR.trans hpL.symm⟩
    | one => exact ⟨hpL, hpR, rfl⟩
    | more k ih ih' =>
      simp only [heckeOpPow]
      change (e * (p * _ - q • _) = _) ∧ ( (p * _ - q • _) * e = _) ∧
        (p * (p * _ - q • _) = (p * _ - q • _) * p)
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_sub, ← mul_assoc, hpL, mul_smul_comm, ih.1]
      · rw [sub_mul, mul_assoc, ih'.2.1, smul_mul_assoc, ih.2.1]
      · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ih.2.2,
            mul_assoc, ih'.2.2]
  · intro ε hε hεt hεw
    have hεe : ε e = 1 := by
      change ε ((q + 1)⁻¹ • (1 + t)) = 1
      rw [hε, map_add, map_one, hεt, add_comm (1 : K) q, inv_mul_cancel₀ hq]
    have hεp : ε p = q + 1 := by
      change ε ((q + 1) • (e * w * e)) = _
      simp [hε, hεe, hεw]
    refine ⟨by simp [ht₀, hεw, hεt], hεe, ?_⟩
    have hs (n : ℕ) :
        (∑ j ∈ Finset.range (n + 1), q ^ j) = q * (∑ j ∈ Finset.range n, q ^ j) + 1 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', Finset.mul_sum]
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa [heckeOpPow] using hεe
    | one => simpa [heckeOpPow, Fin.sum_univ_two, Finset.sum_range_succ, add_comm] using hεp
    | more k ih ih' =>
      rw [heckeOpPow, map_sub, map_mul, hε, hεp, ih, ih']
      rw [hs (k + 2), hs (k + 1)]
      ring

end OMA.P_mo_345656

open OMA.P_mo_345656

theorem OMA.solution : type_of% @OMA.S_mo_345656.main := by
  exact ⟨positive, negative, algebraic⟩
