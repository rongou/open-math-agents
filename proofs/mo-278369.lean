import OMAStatements.S_mo_278369
import Mathlib

-- Problem: mo-278369
-- Upstream: https://mathoverflow.net/questions/278369
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_278369
open OMA.S_mo_278369

variable {F : Type*} [Field F] (D : DiscreteValField F)

theorem vone : D.v 1 = 0 := by
  have h := D.v_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem vpow (x : F) (hx : x ≠ 0) (n : ℕ) : D.v (x ^ n) = (n : ℤ) * D.v x := by
  induction n with
  | zero => simp [vone D]
  | succ n ih =>
    rw [pow_succ, D.v_mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ]
    ring

theorem vt (n : ℕ) : D.v (D.t ^ n) = (n : ℤ) := by
  rw [vpow D _ D.t_ne_zero, D.v_t, mul_one]

theorem vinv (x : F) (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have h := D.v_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, vone D] at h
  omega

theorem i_zero : isInt D (0 : F) := Or.inl rfl
theorem i_one : isInt D (1 : F) := Or.inr (by rw [vone D])
theorem i_add {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x+y) := by
  rcases hx with hx | hx
  · simpa [hx] using hy
  rcases hy with hy | hy
  · rw [hy, add_zero]
    exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hxn : x = 0
  · exact Or.inr (by simpa [hxn] using hy)
  by_cases hyn : y = 0
  · exact Or.inr (by simpa [hyn] using hx)
  exact Or.inr (le_trans (le_min hx hy) (D.v_add_ge _ _ hxn hyn hxy))

theorem i_mul {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x*y) := by
  by_cases hxn : x = 0
  · simp [isInt, hxn]
  by_cases hyn : y = 0
  · simp [isInt, hyn]
  have hx' := hx.resolve_left hxn
  have hy' := hy.resolve_left hyn
  exact Or.inr (by rw [D.v_mul _ _ hxn hyn]; omega)

theorem i_neg {x : F} (hx : isInt D x) : isInt D (-x) := by
  by_cases hn : x = 0
  · simp [hn, isInt]
  exact Or.inr (by rw [D.v_neg _ hn]; exact hx.resolve_left hn)

theorem i_sub {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x-y) := by
  rw [sub_eq_add_neg]
  exact i_add D hx (i_neg D hy)

theorem i_t (n : ℕ) : isInt D (D.t ^ n) := Or.inr (by rw [vt D]; exact Int.natCast_nonneg _)

theorem i_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, isInt D (f i)) :
    isInt D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using i_zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact i_add D (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem i_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, isInt D (f i)) :
    isInt D (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using i_one D
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact i_mul D (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem vprod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, f i ≠ 0) :
    D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vone D]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      D.v_mul _ _ (h a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

theorem i_det {r : ℕ} (U : Matrix (Fin r) (Fin r) F) (h : isIntMat D U) :
    isInt D U.det := by
  classical
  rw [Matrix.det_apply]
  apply i_sum
  intro s hs
  have h' := i_prod D Finset.univ (fun i => U (s i) i) (fun i _ => h (s i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hsg | hsg
  · simpa [hsg] using h'
  · simpa [hsg] using i_neg D h'

theorem unit_det {r : ℕ} (U W : Matrix (Fin r) (Fin r) F) (hU : isIntMat D U)
    (hW : isIntMat D W) (he : U * W = 1) : U.det ≠ 0 ∧ D.v U.det = 0 := by
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hh
  have hn : U.det ≠ 0 := by
    intro h
    simp [h] at hh
  have hw : W.det ≠ 0 := by
    intro h
    simp [h] at hh
  have hval := D.v_mul _ _ hn hw
  rw [hh, vone D] at hval
  have h1 := (i_det D U hU).resolve_left hn
  have h2 := (i_det D W hW).resolve_left hw
  exact ⟨hn, by omega⟩

theorem gram {r : ℕ} (G A : Matrix (Fin r) (Fin r) F)
    (hG : G.det ≠ 0) (hA : A.det ≠ 0) :
    (A.transpose * G * A).det = A.det ^ 2 * G.det ∧
    (A.transpose * G * A).det ≠ 0 ∧
    D.v (A.transpose * G * A).det - D.v G.det = 2 * D.v A.det := by
  have h : (A.transpose * G * A).det = A.det ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hp := pow_ne_zero 2 hA
  refine ⟨h, h ▸ mul_ne_zero hp hG, ?_⟩
  rw [h, D.v_mul _ _ hp hG, vpow D _ hA]
  simp

theorem part1 : Part1 := by
  intro F _ D r G hG
  refine ⟨fun A hA => gram D G A hG hA, ?_, ?_, ?_⟩
  · intro U W hU hW he
    obtain ⟨hn, hv⟩ := unit_det D U W hU hW he
    have hg := (gram D G U hG hn).2.2
    exact ⟨hn, hv, by omega⟩
  · intro A U W V Z a hU hW hUW hV hZ hVZ hA
    obtain ⟨hu, hvu⟩ := unit_det D U W hU hW hUW
    obtain ⟨hv, hvv⟩ := unit_det D V Z hV hZ hVZ
    have hdiag : (Matrix.diagonal (fun i => D.t ^ a i)).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ D.t_ne_zero)
    have hd : D.v (Matrix.diagonal (fun i => D.t ^ a i)).det = ∑ i : Fin r, (a i : ℤ) := by
      rw [Matrix.det_diagonal, vprod D _ _ (fun i _ => pow_ne_zero _ D.t_ne_zero)]
      simp_rw [vt D]
    subst A
    have hn : (U * Matrix.diagonal (fun i => D.t ^ a i) * V).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hu hdiag) hv
    refine ⟨hn, ?_⟩
    rw [(gram D G _ hG hn).2.2, Matrix.det_mul, Matrix.det_mul,
      D.v_mul _ _ (mul_ne_zero hu hdiag) hv, D.v_mul _ _ hu hdiag, hvu, hvv, hd]
    simp
  · intros
    ring


theorem vadd_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : D.v x < D.v y) :
    x + y ≠ 0 ∧ D.v (x + y) = D.v x := by
  have hy' := D.v_neg y hy
  have hn : x + y ≠ 0 := by
    intro he
    have he' : x = -y := eq_neg_of_add_eq_zero_left he
    have hh : D.v x = D.v y := by rw [he', hy']
    omega
  have hge := D.v_add_ge x y hx hy hn
  rw [min_eq_left (le_of_lt hlt)] at hge
  have he : x + y + -y = x := by ring
  have hle := D.v_add_ge (x+y) (-y) hn (neg_ne_zero.mpr hy) (he.symm ▸ hx)
  rw [he, hy'] at hle
  refine ⟨hn, ?_⟩
  by_contra hc
  have hab : D.v x < D.v (x+y) := by omega
  have hh := lt_min hab hlt
  omega

theorem vsub_min {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hne : D.v x ≠ D.v y) :
    D.v (x-y) = min (D.v x) (D.v y) := by
  have hn := D.v_neg y hy
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sub_eq_add_neg, (vadd_lt D hx (neg_ne_zero.mpr hy) (by rw [hn]; exact h)).2,
      min_eq_left (le_of_lt h)]
  · rw [sub_eq_add_neg, add_comm, (vadd_lt D (neg_ne_zero.mpr hy) hx (by rw [hn]; exact h)).2,
      hn, min_eq_right (le_of_lt h)]

theorem comm_form (d : ℕ) (X : Mat2 F) :
    mul2 X (regElem D d) = mul2 (regElem D d) X ↔
      ∃ x z : F, X = ⟨x, z * D.t ^ d, z, x⟩ := by
  constructor
  · intro h
    have hb := congrArg Mat2.a h
    have hd := congrArg Mat2.c h
    simp [mul2, regElem] at hb hd
    refine ⟨X.a, X.c, ?_⟩
    cases X
    simp_all [mul_comm]
  · rintro ⟨x,z,rfl⟩
    simp [mul2, regElem, mul_comm]

theorem trace_comm (h2 : (2 : F) ≠ 0) (d : ℕ) (X : Mat2 F) :
    (tr2 X = 0 ∧ mul2 X (regElem D d) = mul2 (regElem D d) X) ↔
      ∃ c : F, X = smul2 c (regElem D d) := by
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨x,z,rfl⟩ := (comm_form D d X).mp hc
    have hh : 2 * x = 0 := by simpa [tr2, two_mul] using ht
    have hx := (mul_eq_zero.mp hh).resolve_left h2
    exact ⟨z, by simp [hx, smul2, regElem]⟩
  · rintro ⟨c,rfl⟩
    refine ⟨by simp [tr2, smul2, regElem], ?_⟩
    apply (comm_form D d _).mpr
    exact ⟨0,c,by simp [smul2, regElem]⟩

theorem det_smul (d : ℕ) (c : F) :
    -det2 (smul2 c (regElem D d)) = c^2 * D.t^d := by
  simp [det2, smul2, regElem]
  ring

theorem val_det_smul (d : ℕ) (c : F) :
    isInt D (-det2 (smul2 c (regElem D d))) ↔
      (c = 0 ∨ -(↑(d/2) : ℤ) ≤ D.v c) := by
  rw [det_smul]
  by_cases hc : c = 0
  · simp [hc, isInt]
  · have htn := pow_ne_zero d D.t_ne_zero
    have hpn := pow_ne_zero 2 hc
    simp only [isInt, mul_ne_zero hpn htn, hc, false_or]
    rw [D.v_mul _ _ hpn htn, vpow D _ hc, vt D]
    push_cast
    omega

theorem int_smul (d : ℕ) (c : F) :
    isIntMat2 D (smul2 c (regElem D d)) ↔ isInt D c := by
  simp only [isIntMat2, smul2, regElem, mul_zero, mul_one]
  exact ⟨fun h => h.2.2.1, fun h => ⟨i_zero D, i_mul D h (i_t D d), h, i_zero D⟩⟩

theorem kill_smul (d : ℕ) (c : F) :
    sl2Killing (smul2 c (regElem D d)) (smul2 c (regElem D d)) =
      (2 : F)^3 * (c^2 * D.t^d) := by
  simp [sl2Killing, tr2, mul2, regElem, smul2]
  ring

theorem kill_N (d : ℕ) :
    sl2Killing (regElem D d) (regElem D d) = (2 : F)^3 * D.t^d := by
  simp [sl2Killing, tr2, mul2, regElem]
  ring

theorem kill_form (h2 : (2 : F) ≠ 0) (hv2 : D.v 2 = 0) (d : ℕ) :
    let m := d/2
    let N := regElem D d
    let eM := smul2 (D.t ^ m)⁻¹ N
    sl2Killing N N ≠ 0 ∧
    sl2Killing eM eM ≠ 0 ∧
    D.v (sl2Killing N N) = (d : ℤ) ∧
    D.v (sl2Killing eM eM) = (d : ℤ) - 2 * (m : ℤ) ∧
    D.v (sl2Killing N N) - D.v (sl2Killing eM eM) = 2 * (m : ℤ) := by
  dsimp
  rw [kill_N, kill_smul]
  have h8 := pow_ne_zero 3 h2
  have ht := pow_ne_zero d D.t_ne_zero
  have hm := pow_ne_zero (d/2) D.t_ne_zero
  have hc := inv_ne_zero hm
  have hcp := pow_ne_zero 2 hc
  refine ⟨mul_ne_zero h8 ht, mul_ne_zero h8 (mul_ne_zero hcp ht), ?_⟩
  rw [D.v_mul _ _ h8 ht, D.v_mul _ _ h8 (mul_ne_zero hcp ht),
    D.v_mul _ _ hcp ht, vpow D _ h2, hv2, vt D, vpow D _ hc, vinv D _ hm, vt D]
  omega

theorem det_comm (d : ℕ) (g : Mat2 F) :
    (det2 g = 1 ∧ mul2 g (regElem D d) = mul2 (regElem D d) g) ↔
      ∃ x z : F, g = ⟨x, z * D.t ^ d, z, x⟩ ∧ x ^ 2 - z ^ 2 * D.t ^ d = 1 := by
  have hv (x z : F) : det2 (⟨x,z*D.t^d,z,x⟩ : Mat2 F) = x^2-z^2*D.t^d := by
    simp [det2]
    ring
  constructor
  · rintro ⟨hd,hc⟩
    obtain ⟨x,z,rfl⟩ := (comm_form D d g).mp hc
    exact ⟨x,z,rfl,by rwa [hv] at hd⟩
  · rintro ⟨x,z,rfl,h⟩
    exact ⟨(hv x z).trans h,(comm_form D d _).mpr ⟨x,z,rfl⟩⟩

theorem int_form (d : ℕ) (x z : F) :
    isIntMat2 D ⟨x,z*D.t^d,z,x⟩ ↔ isInt D x ∧ isInt D z := by
  exact ⟨fun h => ⟨h.1,h.2.2.1⟩,
    fun h => ⟨h.1,i_mul D h.2 (i_t D d),h.2,h.1⟩⟩

theorem odd_case (m : ℕ) (x z : F) (h : x^2-z^2*D.t^(2*m+1) = 1) :
    x ≠ 0 ∧ D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) ∧
    (isIntMat2 D ⟨x,z*D.t^(2*m+1),z,x⟩ ↔ isInt D z) := by
  have ht := pow_ne_zero (2*m+1) D.t_ne_zero
  have hx : x ≠ 0 := by
    intro he
    have hz : z ≠ 0 := by
      intro hz
      simp [he,hz] at h
    have hzp := pow_ne_zero 2 hz
    simp only [he, zero_pow (by decide : 2 ≠ 0), zero_sub] at h
    have hv := congrArg D.v h
    rw [D.v_neg _ (mul_ne_zero hzp ht), D.v_mul _ _ hzp ht, vpow D _ hz,
      vt D, vone D] at hv
    push_cast at hv
    omega
  have hv : D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) := by
    by_cases hz : z = 0
    · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at h
      have hv := congrArg D.v h
      rw [vpow D _ hx, vone D] at hv
      exact ⟨by omega, Or.inl hz⟩
    · have hzp := pow_ne_zero 2 hz
      have hxp := pow_ne_zero 2 hx
      have h1 : D.v (x^2) = 2 * D.v x := by
        simpa using vpow D x hx 2
      have h2 : D.v (z^2*D.t^(2*m+1)) = 2 * D.v z + (2*(m : ℤ)+1) := by
        rw [D.v_mul _ _ hzp ht, vpow D _ hz, vt D]
        push_cast
        ring
      have hne : D.v (x^2) ≠ D.v (z^2*D.t^(2*m+1)) := by
        rw [h1,h2]
        omega
      have hv := vsub_min D hxp (mul_ne_zero hzp ht) hne
      rw [h, vone D, h1, h2] at hv
      rcases le_total (2 * D.v x) (2 * D.v z + (2*(m : ℤ)+1)) with hle | hle
      · rw [min_eq_left hle] at hv
        exact ⟨by omega, Or.inr (by omega)⟩
      · rw [min_eq_right hle] at hv
        omega
  exact ⟨hx,hv.1,hv.2,by rw [int_form]; exact and_iff_right (Or.inr (by omega : 0 ≤ D.v x))⟩

theorem split_case (h2 : (2 : F) ≠ 0) (hv2 : D.v 2 = 0) (m : ℕ) (x z : F)
    (h : x^2 - z^2 * D.t^(2*m) = 1) :
    let lam := x + z * D.t ^ m
    lam ≠ 0 ∧
    x - z * D.t ^ m = lam⁻¹ ∧
    x = (lam + lam⁻¹) / 2 ∧
    z * D.t ^ m = (lam - lam⁻¹) / 2 ∧
    (isIntMat2 D ⟨x,z*D.t^(2*m),z,x⟩ ↔
      D.v lam = 0 ∧ isInt D ((lam - lam⁻¹) / (2 * D.t ^ m))) := by
  let t := D.t ^ m
  let l := x + z * t
  change l ≠ 0 ∧ x-z*t = l⁻¹ ∧ x = (l+l⁻¹)/2 ∧ z*t = (l-l⁻¹)/2 ∧ _
  have ht : t ≠ 0 := pow_ne_zero _ D.t_ne_zero
  have hl : l * (x-z*t) = 1 := by
    dsimp [l,t]
    rw [pow_mul] at h
    convert h using 1
    ring
  have hln : l ≠ 0 := by
    intro he
    simp [he] at hl
  have hinv : x-z*t = l⁻¹ := by
    calc
      x-z*t = l⁻¹ * (l*(x-z*t)) := by rw [← mul_assoc, inv_mul_cancel₀ hln, one_mul]
      _ = l⁻¹ := by rw [hl, mul_one]
  have hx : x = (l+l⁻¹)/2 := by
    rw [← hinv]
    dsimp [l]
    field_simp
    ring
  have hz : z*t = (l-l⁻¹)/2 := by
    rw [← hinv]
    dsimp [l]
    field_simp
    ring
  have hz' : (l-l⁻¹)/(2*t) = z := by
    rw [← hinv]
    dsimp [l]
    field_simp
    ring
  refine ⟨hln,hinv,hx,hz,?_⟩
  change isIntMat2 D ⟨x,z*D.t^(2*m),z,x⟩ ↔ D.v l = 0 ∧ isInt D ((l-l⁻¹)/(2*t))
  rw [int_form, hz']
  constructor
  · rintro ⟨hxi,hzi⟩
    have hzt := i_mul D hzi (i_t D m)
    have hl' : isInt D l := i_add D hxi hzt
    have hli : isInt D (l⁻¹) := by rw [← hinv]; exact i_sub D hxi hzt
    have hv := hl'.resolve_left hln
    have hvi := hli.resolve_left (inv_ne_zero hln)
    rw [vinv D _ hln] at hvi
    exact ⟨by omega,hzi⟩
  · rintro ⟨hv,hzi⟩
    have hl' : isInt D l := Or.inr (by omega)
    have hli : isInt D (l⁻¹) := Or.inr (by rw [vinv D _ hln,hv]; simp)
    have htwo : isInt D ((2:F)⁻¹) := Or.inr (by rw [vinv D _ h2,hv2]; simp)
    refine ⟨?_,hzi⟩
    rw [hx, div_eq_mul_inv]
    exact i_mul D (i_add D hl' hli) htwo

theorem part2 : Part2 := by
  intro F _ D h2 hv2
  refine ⟨?_, ?_, odd_case D, split_case D h2 hv2⟩
  · intro d hd
    dsimp
    exact ⟨trace_comm D h2 d, val_det_smul D d, int_smul D d, kill_form D h2 hv2 d⟩
  · intro d g hd
    exact det_comm D d g

end OMA.Aux_mo_278369

theorem OMA.solution : type_of% @OMA.S_mo_278369.main := by
  exact ⟨OMA.Aux_mo_278369.part1, OMA.Aux_mo_278369.part2⟩
