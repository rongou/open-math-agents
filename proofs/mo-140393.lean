import OMAStatements.S_mo_140393

namespace OMA.S_mo_140393

noncomputable def mon (k : ℤ) (a : ℝ) : Series := HahnSeries.single (-k) (fun _ _ => a)

lemma cmul (k : ℤ) (a : ℝ) (s : Series) (n : ℤ) :
    rCoeff (mon k a * s) n = a • rCoeff s (n-k) := by
  unfold rCoeff mon
  rw [HahnSeries.coeff_single_mul, show -n - -k = -(n-k) by omega]
  rfl

lemma cr (s : Series) (n : ℤ) :
    rCoeff (dRadial s) n = ((n+1 : ℤ) : ℝ) • rCoeff s (n+1) := by
  unfold dRadial rCoeff
  rw [HahnSeries.coeff_single_mul]
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, Nat.cast_one]
  rw [show -n - 2 + 1 = -(n+1) by omega]
  funext t φ
  simp [zsmul_eq_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma constmap {A B : Type} [Zero A] [Zero B] (f : A → B) (hf : f 0 = 0)
    (s : LaurentSeries A) (i : ℤ) : (mapCoeffs f hf s).coeff i = f (s.coeff i) := by
  rfl

lemma topCancel (s : Series) (b : ℤ)
    (h : ∀ k, b < k → FallsOff k s → rCoeff s k = 0) : FallsOff b s := by
  intro n hn
  by_contra hz
  have ho : s.order ≤ -n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hs : rCoeff s (-s.order) = 0 := h (-s.order) (by omega)
    (fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  have hs' : s = 0 := HahnSeries.coeff_order_eq_zero.mp (by simpa [rCoeff] using hs)
  exact hz (by simp [hs', rCoeff])

noncomputable def liftReal : ℝ →+* Coeff where
  toFun a := fun _ _ => a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma liftMul (s t : LaurentSeries ℝ) : constantCoeffs (s*t) = constantCoeffs s * constantCoeffs t := by
  exact HahnSeries.map_mul liftReal.toNonUnitalRingHom (x := s) (y := t)

lemma liftAdd (s t : LaurentSeries ℝ) : constantCoeffs (s+t) = constantCoeffs s + constantCoeffs t := by
  apply HahnSeries.ext
  funext n
  simp only [constantCoeffs, constmap, HahnSeries.coeff_add]
  rfl

lemma liftNeg (s : LaurentSeries ℝ) : constantCoeffs (-s) = -constantCoeffs s := by
  apply HahnSeries.ext
  funext n
  simp only [constantCoeffs, constmap, HahnSeries.coeff_neg]
  rfl

lemma liftSingle (k : ℤ) (a : ℝ) : constantCoeffs (HahnSeries.single (-k) a) = mon k a := by
  exact HahnSeries.map_single (⟨fun a => fun _ _ => a, rfl⟩ : ZeroHom ℝ Coeff)

lemma mon_mul (j k : ℤ) (a b : ℝ) : mon j a * mon k b = mon (j+k) (a*b) := by
  unfold mon
  rw [HahnSeries.single_mul_single, show -j + -k = -(j+k) by omega]
  rfl

lemma mon_zero (k : ℤ) : mon k 0 = 0 := HahnSeries.single_eq_zero

lemma mon_neg (k : ℤ) (a : ℝ) : mon k (-a) = -mon k a := by
  apply eq_neg_of_add_eq_zero_left
  have he : mon k (-a) + mon k a = mon k (-a+a) := by
    apply HahnSeries.ext
    funext n
    by_cases h : n = -k
    · rw [h]
      simp only [mon, HahnSeries.coeff_add, HahnSeries.coeff_single_same]
      rfl
    · simp [mon,h]
  rw [he, neg_add_cancel, mon_zero]

lemma extR {s t : Series} (h : ∀ n, rCoeff s n = rCoeff t n) : s = t := by
  apply HahnSeries.ext
  funext i
  simpa [rCoeff] using h (-i)

lemma ca (s t : Series) (n : ℤ) : rCoeff (s+t) n = rCoeff s n + rCoeff t n := rfl
lemma cs (s t : Series) (n : ℤ) : rCoeff (s-t) n = rCoeff s n - rCoeff t n := rfl
lemma ct (s : Series) (n : ℤ) : rCoeff (dTime s) n = timeDeriv (rCoeff s n) := rfl
lemma cp (s : Series) (n : ℤ) : rCoeff (dAngle s) n = angleDeriv (rCoeff s n) := rfl

lemma dr_add (s t : Series) : dRadial (s+t) = dRadial s + dRadial t := by
  apply extR
  intro n
  simp only [cr, ca, smul_add]

lemma dr_neg (s : Series) : dRadial (-s) = -dRadial s := by
  apply extR
  intro n
  simp only [cr, show ∀ (v : Series) (i : ℤ), rCoeff (-v) i = -rCoeff v i from fun _ _ => rfl, smul_neg]

lemma dr_mon (k : ℤ) (a : ℝ) : dRadial (mon k a) = mon (k-1) ((k : ℝ)*a) := by
  unfold dRadial mon
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
    Ring.choose_one_right, HahnSeries.single_mul_single, Nat.cast_one]
  rw [show 2 + (-k - 1) = -(k-1) by omega]
  congr 1
  funext t φ
  simp [zsmul_eq_mul, Pi.mul_apply]

lemma dr_prod_mon (k : ℤ) (a : ℝ) (s : Series) :
    dRadial (mon k a * s) = mon k a * dRadial s + dRadial (mon k a) * s := by
  apply extR
  intro n
  simp only [cr, cmul, ca, dr_mon,
    show n+1-k=n-k+1 by omega, show n-(k-1)=n-k+1 by omega]
  funext t φ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_one]
  ring

noncomputable def quad (L : ℝ) : Series := mon 0 L + mon 2 1

lemma dr_quad (L : ℝ) : dRadial (quad L) = mon 1 2 := by
  norm_num [quad, dr_add, dr_mon, mon_zero]

lemma dr_prod_quad (L : ℝ) (s : Series) :
    dRadial (quad L * s) = quad L * dRadial s + dRadial (quad L) * s := by
  simp only [quad, add_mul, dr_add, dr_prod_mon]
  abel

lemma fmon (k p : ℤ) (a : ℝ) (h : a ≠ 0) (s : Series) :
    FallsOff (p+k) (mon k a * s) ↔ FallsOff p s := by
  constructor
  · intro hs n hn
    have hh := hs (n+k) (by omega)
    rw [cmul, add_sub_cancel_right] at hh
    exact (smul_eq_zero.mp hh).resolve_left h
  · intro hs n hn
    rw [cmul, hs _ (by omega), smul_zero]

lemma fquad (L : ℝ) (p : ℤ) (s : Series) :
    FallsOff (p+2) (quad L * s) ↔ FallsOff p s := by
  constructor
  · intro h
    apply topCancel s p
    intro k hk hs
    have hh := h (k+2) (by omega)
    simpa [quad, add_mul, ca, cmul, hs (k+2) (by omega)] using hh
  · intro h n hn
    simp [quad, add_mul, ca, cmul, h n (by omega), h (n-2) (by omega)]

def Cleared (L : ℝ) (T R P : Series) : Prop :=
  FallsOff 1 (mon 1 1 * R + quad L * dTime T) ∧
  FallsOff 2 (mon 0 (L^2) * dTime R - (quad L)^2 * dRadial T) ∧
  FallsOff 0 (mon 2 L * dTime P - quad L * dAngle T) ∧
  FallsOff 1 (quad L * dRadial R - mon 1 1 * R) ∧
  FallsOff 2 (mon 0 L * dAngle R + quad L * mon 2 1 * dRadial P) ∧
  FallsOff 1 (mon 1 1 * R + mon 2 1 * dAngle P)

lemma fall_congr (p : ℤ) (s : Series) (f : ℤ → Coeff)
    (h : ∀ n, rCoeff s n = f n) :
    FallsOff p s ↔ ∀ n : ℤ, p+1 ≤ n → f n = 0 := by
  constructor <;> intro h' n hn
  · rw [← h]; exact h' n (by omega)
  · rw [h]; exact h' n (by omega)

set_option maxHeartbeats 800000 in
lemma clearedRec (ℓ : ℝ) (T R P : Series) :
    Cleared (ℓ^2) T R P ↔ Recurrences ℓ T R P := by
  unfold Cleared Recurrences
  dsimp only
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  all_goals
    apply fall_congr
    intro n
    simp only [quad, pow_two, add_mul, mul_add, mon_mul, ca, cs, cmul, cr, ct, cp,
      one_smul, sub_zero]
  all_goals norm_num
  all_goals try simp only [show n-2+1=n-1 by omega, show n-4+1=n-3 by omega]
  all_goals try rfl
  all_goals
    funext t φ
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring

set_option maxHeartbeats 1200000 in
lemma solvesCleared (ℓ : ℝ) (hℓ : ℓ ≠ 0) (T R P : Series) :
    Solves ℓ T R P ↔ Cleared (ℓ^2) T R P := by
  let L := ℓ^2
  have hL : L ≠ 0 := pow_ne_zero _ hℓ
  let m : LaurentSeries ℝ := 1 + HahnSeries.single (-2 : ℤ) (1/L)
  let M := constantCoeffs m
  let N := constantCoeffs m⁻¹
  let C := mon 0 L
  let Q := quad L
  let X := mon 1 1
  let Y := mon 2 1
  have hone : constantCoeffs (1 : LaurentSeries ℝ) = mon 0 1 := liftSingle 0 1
  have hq : C * M = Q := by
    change mon 0 L * constantCoeffs (1 + HahnSeries.single (-2 : ℤ) (1/L)) = quad L
    rw [liftAdd, hone, liftSingle 2, mul_add, mon_mul, mon_mul, quad]
    simp [one_div, hL]
  have hm : m ≠ 0 := by
    intro hz
    have hc := congrArg (fun s : LaurentSeries ℝ => s.coeff (-2)) hz
    have hh : 1/L = 0 := by simpa [m, HahnSeries.coeff_add] using hc
    exact (div_ne_zero one_ne_zero hL) hh
  have hn : Q * N = C := by
    rw [← hq, mul_assoc]
    change C * (constantCoeffs m * constantCoeffs m⁻¹) = C
    rw [← liftMul, mul_inv_cancel₀ hm, hone]
    exact mul_one _
  have hdC : dRadial C = 0 := by norm_num [C, dr_mon, mon_zero]
  have hD : C * dRadial M = mon 1 2 := by
    have hh := congrArg dRadial hq
    rw [dr_prod_mon, ← show dRadial C = dRadial (mon 0 L) from rfl, hdC,
      zero_mul, add_zero, dr_quad] at hh
    exact hh
  have hDN : Q * dRadial N = -(mon 1 2 * N) := by
    have hh := congrArg dRadial hn
    change dRadial (quad L * N) = dRadial C at hh
    rw [dr_prod_quad, dr_quad, hdC] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have h2 : mon 0 2 = (2 : Series) := rfl
  have hx : mon 1 2 = (2 : Series) * X := by rw [← h2]; simp [X, mon_mul]
  have hy : dRadial Y = (2 : Series) * X := by norm_num [Y, dr_mon, hx]
  have hcY : C * Y = mon 2 L := by simp [C, Y, mon_mul]
  have hcc : C*C = mon 0 (L^2) := by simp [C, mon_mul, pow_two]
  have h2c : (2 : Series) * C = mon 0 (2*L) := by rw [← h2]; simp [C, mon_mul]
  let E1 := R*dRadial (-M) + 2*(-M)*dTime T
  let E2 := (-M)*dRadial T + N*dTime R
  let E3 := (-M)*dAngle T + Y*dTime P
  let E4 := R*dRadial N + 2*N*dRadial R
  let E5 := N*dAngle R + Y*dRadial P
  let E6 := R*dRadial Y + 2*Y*dAngle P
  have e1 : C*E1 = mon 0 (-2) * (X*R + Q*dTime T) := by
    dsimp only [E1]
    rw [mon_neg, h2, dr_neg]
    calc
      _ = -(R*(C*dRadial M) + 2*(C*M)*dTime T) := by ring
      _ = _ := by rw [hD, hq, hx]; ring
  have e2 : C*(Q*E2) = mon 0 (L^2)*dTime R - Q^2*dRadial T := by
    dsimp only [E2]
    calc
      _ = C*(Q*N)*dTime R - Q*(C*M)*dRadial T := by ring
      _ = _ := by rw [hn, hq, hcc, pow_two Q]
  have e3 : C*E3 = mon 2 L*dTime P - Q*dAngle T := by
    dsimp only [E3]
    calc
      _ = (C*Y)*dTime P - (C*M)*dAngle T := by ring
      _ = _ := by rw [hcY, hq]
  have e4 : Q*(Q*E4) = mon 0 (2*L)*(Q*dRadial R - X*R) := by
    dsimp only [E4]
    calc
      _ = Q*(R*(Q*dRadial N) + 2*(Q*N)*dRadial R) := by ring
      _ = 2*C*(Q*dRadial R) - 2*(Q*N)*X*R := by
        rw [hDN, hx, hn]
        have hh : Q * N = C := hn
        calc
          _ = 2*C*(Q*dRadial R) - 2*(Q*N)*X*R := by ring
          _ = _ := by rw [hh]
      _ = _ := by rw [hn, ← h2c]; ring
  have e5 : Q*E5 = C*dAngle R + Q*Y*dRadial P := by
    dsimp only [E5]
    rw [mul_add, ← mul_assoc, hn, ← mul_assoc]
  have e6 : E6 = mon 0 2*(X*R + Y*dAngle P) := by
    dsimp only [E6]
    rw [hy, h2]
    ring
  unfold Solves
  dsimp only
  rw [liftNeg]
  change (FallsOff 1 E1 ∧ FallsOff 0 E2 ∧ FallsOff 0 E3 ∧ FallsOff (-3) E4 ∧
    FallsOff 0 E5 ∧ FallsOff 1 E6) ↔ Cleared L T R P
  unfold Cleared
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · calc
      _ ↔ FallsOff 1 (C*E1) := (fmon 0 1 L hL E1).symm
      _ ↔ _ := by rw [e1]; exact fmon 0 1 (-2) (by norm_num) _
  · calc
      _ ↔ FallsOff 2 (Q*E2) := (fquad L 0 E2).symm
      _ ↔ FallsOff 2 (C*(Q*E2)) := (fmon 0 2 L hL (Q*E2)).symm
      _ ↔ _ := by rw [e2]
  · calc
      _ ↔ FallsOff 0 (C*E3) := (fmon 0 0 L hL E3).symm
      _ ↔ _ := by rw [e3]
  · calc
      _ ↔ FallsOff (-1) (Q*E4) := (fquad L (-3) E4).symm
      _ ↔ FallsOff 1 (Q*(Q*E4)) := (fquad L (-1) (Q*E4)).symm
      _ ↔ _ := by rw [e4]; exact fmon 0 1 (2*L) (mul_ne_zero (by norm_num) hL) _
  · calc
      _ ↔ FallsOff 2 (Q*E5) := (fquad L 0 E5).symm
      _ ↔ _ := by rw [e5]
  · rw [e6]
    exact fmon 0 1 2 (by norm_num) _

@[local simp] lemma tz : timeDeriv 0 = 0 := by
  funext t φ
  simp [timeDeriv]

@[local simp] lemma az : angleDeriv 0 = 0 := by
  funext t φ
  simp [angleDeriv]

lemma icastNZ (n : ℤ) (h : n ≠ 0) : (n : ℝ) ≠ 0 := by exact_mod_cast h

lemma recurrenceSolution (ℓ : ℝ) (T R P : Series) :
    Recurrences ℓ T R P ↔ SolutionCoeffs ℓ T R P := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    have hr : FallsOff 1 R := topCancel R 1 (by
      intro k hk h
      have hc := h4 (k+1) (by omega)
      rw [h (k+1+1) (by omega), smul_zero, add_zero,
        show k+1-1 = k by omega] at hc
      exact (smul_eq_zero.mp hc).resolve_left (icastNZ _ (by omega)))
    have ht : FallsOff 0 T := topCancel T 0 (by
      intro k hk h
      have hc := h2 (k+3) (by omega)
      rw [hr (k+3) (by omega), h (k+3+1) (by omega), h (k+3-1) (by omega),
        show k+3-3 = k by omega] at hc
      simp only [tz, smul_zero, sub_zero, zero_sub, neg_eq_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_left (icastNZ _ (by omega)))
    have hp : FallsOff 0 P := topCancel P 0 (by
      intro k hk h
      have hc := h5 (k+3) (by omega)
      rw [hr (k+3) (by omega), h (k+3-1) (by omega), show k+3-3=k by omega] at hc
      simp only [az, smul_zero, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_left (icastNZ _ (by omega)))
    refine ⟨ht,hr,hp,?_,?_,?_,?_⟩
    · simpa [ht 2 (by omega)] using h1 2 (by omega)
    · exact h6 2 (by omega)
    · have h := h3 2 (by omega)
      simpa [ht 2 (by omega), sub_eq_zero, eq_comm] using h
    · have h := h3 1 (by omega)
      simpa [ht 1 (by omega), sub_eq_zero, eq_comm] using h
  · rintro ⟨ht,hr,hp,ht0,hp0,h0,hneg⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro n hn
      obtain rfl | h := eq_or_ne n 2
      · simpa [ht 2 (by omega)] using ht0
      · simp [hr (n-1) (by omega), ht n (by omega), ht (n-2) (by omega)]
    · intro n hn
      rw [hr n (by omega), ht (n+1) (by omega), ht (n-1) (by omega)]
      obtain rfl | h := eq_or_ne n 3
      · norm_num [tz]
      · simp [ht (n-3) (by omega)]
    · intro n hn
      rw [ht n (by omega)]
      obtain rfl | h := eq_or_ne n 1
      · simpa [sub_eq_zero, eq_comm] using hneg
      obtain rfl | h' := eq_or_ne n 2
      · simpa [sub_eq_zero, eq_comm] using h0
      · simp [ht (n-2) (by omega), hp (n-2) (by omega)]
    · intro n hn
      rw [hr (n+1) (by omega)]
      obtain rfl | h := eq_or_ne n 2
      · norm_num
      · simp [hr (n-1) (by omega)]
    · intro n hn
      rw [hr n (by omega), hp (n-1) (by omega)]
      obtain rfl | h := eq_or_ne n 3
      · norm_num [az]
      · simp [hp (n-3) (by omega)]
    · intro n hn
      obtain rfl | h := eq_or_ne n 2
      · exact hp0
      · simp [hr (n-1) (by omega), hp (n-2) (by omega)]

end OMA.S_mo_140393

theorem OMA.solution : type_of% @OMA.S_mo_140393.main := by
  intro ℓ h T R P _ _ _
  exact ⟨(S_mo_140393.solvesCleared ℓ h T R P).trans (S_mo_140393.clearedRec ℓ T R P),
    S_mo_140393.recurrenceSolution ℓ T R P⟩
