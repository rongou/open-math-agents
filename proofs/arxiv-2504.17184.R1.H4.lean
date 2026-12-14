import OMAReductions.R_arxiv_2504_17184_R1


open Polynomial
noncomputable section

namespace StiffArithmetic

variable {K : Type*} [CommRing K]

/-- Polynomial numerator of successive derivatives of a two-factor power. -/
def companion (s l : K[X]) : ℕ → K[X]
  | 0 => 1
  | j+1 => s * derivative (companion s l j) + (l - (j : K[X]) * derivative s) * companion s l j

/-- The usual iterates of formal differentiation. -/
def jet (P : K[X]) : ℕ → K[X]
  | 0 => P
  | j+1 => derivative (jet P j)

theorem companion_derivative (s l : K[X]) (N : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N) (j : ℕ) :
    derivative (companion s l (j+1)) =
      ((j : K[X])+1) * (C N - (j : K[X])) * companion s l j := by
  induction j with
  | zero => simp [companion, hl]
  | succ j ih =>
    change derivative (s * derivative (companion s l (j+1)) +
      (l - ((j+1:ℕ):K[X]) * derivative s) * companion s l (j+1)) = _
    rw [ih]
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, Nat.cast_add, Nat.cast_one, hl, hs, ih, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero]
    change _ = (((j:K[X])+1)+1) * (C N - ((j:K[X])+1)) *
      (s * derivative (companion s l j) + (l - (j:K[X]) * derivative s) * companion s l j)
    conv_lhs => rw [show companion s l (j+1) = s * derivative (companion s l j) +
      (l - (j:K[X])*derivative s) * companion s l j from rfl]
    ring

/-- Differentiating the affine first-order equation gives all its second-order consequences. -/
theorem jet_equation (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    s * jet P (j+2) = (l - ((j:K[X])+1)*derivative s) * jet P (j+1) +
      (((j:K[X])+1) * (C N-(j:K[X]))) * jet P j := by
  induction j with
  | zero =>
    have h := congrArg (fun T : K[X] => derivative T) hP
    simp only [map_sub, derivative_mul, derivative_C, hl] at h
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul, jet]
    linear_combination h
  | succ j ih =>
    have h := congrArg (fun T : K[X] => derivative T) ih
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, hl, hs, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h
    change s * derivative (jet P (j+2)) = (l - (((j+1:ℕ):K[X])+1)*derivative s) *
      jet P (j+2) + ((((j+1:ℕ):K[X])+1)*(C N-((j+1:ℕ):K[X]))) * jet P (j+1)
    simp only [Nat.cast_add, Nat.cast_one]
    change derivative s * jet P (j+2) + s * derivative (jet P (j+2)) =
      (C N - (j+1:K[X])*2) * jet P (j+1) +
      (l-(j+1:K[X])*derivative s) * jet P (j+2) +
      ((j+1:K[X])*(C N-(j:K[X]))) * jet P (j+1) at h
    linear_combination h

/-- The normalized derivatives have a constant nonzero first-order remainder whenever
the scalar product below is nonzero. -/
def remainderScalar (N : K) : ℕ → K
  | 0 => 1
  | j+1 => -(((j:K)+1) * (N-(j:K))) * remainderScalar N j

theorem jet_remainder (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar N j * c) := by
  induction j with
  | zero => simpa [companion, jet, remainderScalar] using hP
  | succ j ih =>
    have hh := jet_equation s l P N c hs hl hP j
    have hr := companion_derivative s l N hs hl j
    change (s * companion s l (j+1)) * jet P (j+2) -
      (s * derivative (companion s l (j+1)) + (l-((j+1:ℕ):K[X])*derivative s)*companion s l (j+1)) *
        jet P (j+1) = _
    rw [hr]
    simp only [remainderScalar, map_mul, map_neg, map_add, map_sub, map_one, C_eq_natCast,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    linear_combination (companion s l (j+1)) * hh -
      (((j:K[X])+1)*(C N-(j:K[X]))) * ih

/-- At a root of the companion the numerator in the first-order equation agrees with the
derivative of its leading polynomial. -/
theorem companion_root {s l : K[X]} {j : ℕ} {a : K}
    (h : (companion s l j).eval a = 0) :
    (companion s l (j+1)).eval a = (derivative (s * companion s l j)).eval a := by
  simp [companion, derivative_mul, h]


/-- Signed coefficients of the expansion at infinity of X^(N-i)(X-1)^i. -/
def signedBinom (i r : ℕ) : K := (-1)^r * (i.choose r : K)

/-- Horner form of the polynomial part of X^(N-i)(X-1)^i. -/
def truncBinom (i : ℕ) : ℕ → K[X]
  | 0 => 1
  | N+1 => X * truncBinom i N + C (signedBinom i (N+1))

theorem signedBinom_step {i r : ℕ} (hr : r ≤ i) :
    ((r:K)+1) * signedBinom i (r+1) = ((r:K) - (i:K)) * signedBinom i r := by
  have h := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq i r)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at h
  simp only [signedBinom, pow_succ]
  linear_combination -((-1:K)^r) * h

theorem truncBinom_equation {i N : ℕ} (hN : N ≤ i) :
    (X*(X-1)) * derivative (truncBinom i N : K[X]) -
      ((N:K[X])*X + ((i:K[X])-(N:K[X]))) * truncBinom i N =
      C (((N:K) - (i:K))*signedBinom i N) := by
  induction N with
  | zero => simp [truncBinom, signedBinom]
  | succ N ih =>
    have h := ih (by omega)
    have hb := congrArg (fun t : K => C t) (signedBinom_step (K:=K) (i:=i) (r:=N) (by omega))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at h hb ⊢
    simp only [truncBinom, derivative_add, derivative_mul, derivative_X, derivative_C,
      one_mul, add_zero, Nat.cast_succ]
    linear_combination X * h - X * hb

theorem companion_natDegree_le [Nontrivial K] (s l : K[X]) (hs : s.natDegree ≤ 2)
    (hl : l.natDegree ≤ 1) (j : ℕ) : (companion s l j).natDegree ≤ j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa [companion] using hl
    have ha : (s * derivative (companion s l j)).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=s) (q:=derivative (companion s l j))
      have hd := natDegree_derivative_le (companion s l j)
      omega
    have hv : ((j:K[X])*derivative s).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=(j:K[X])) (q:=derivative s)
      rw [natDegree_natCast] at h
      have hd := natDegree_derivative_le s
      omega
    have hm : (l-(j:K[X])*derivative s).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le hl hv)
    have hn : ((l-(j:K[X])*derivative s)*companion s l j).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=l-(j:K[X])*derivative s) (q:=companion s l j)
      omega
    exact (natDegree_add_le _ _).trans (max_le ha hn)

/-- The explicit truncated binomial and its derivatives have the required constant remainder. -/
theorem truncBinom_jet_remainder {i N : ℕ} (hN : N ≤ i) (j : ℕ) :
    let s : K[X] := X*(X-1)
    let l : K[X] := (N:K[X])*X + ((i:K[X])-(N:K[X]))
    let P : K[X] := truncBinom i N
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar (N:K) j * (((N:K) - (i:K))*signedBinom i N)) := by
  dsimp only
  apply jet_remainder _ _ _ _ _
  · simp [derivative_mul]
    norm_num
  · simp [derivative_mul]
  · exact truncBinom_equation hN

section PositiveCharacteristic

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

private theorem cast_diff_ne_zero {a b : ℕ} (hab : a < b) (hbp : b < p) :
    (a:F) - (b:F) ≠ 0 := by
  intro hz
  exact hab.ne (CharP.natCast_injOn_Iio F p (lt_trans hab hbp) hbp (sub_eq_zero.mp hz))

private theorem stepScalar_ne_zero {N j : ℕ} (hj : j < N) (hN : N < p) :
    (((j:F)+1)*((N:F)-(j:F))) ≠ 0 := by
  apply mul_ne_zero
  · rw [← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff F p (j+1)).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  · intro hh
    exact cast_diff_ne_zero (F:=F) hj hN (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)

theorem remainderScalar_ne_zero {N j : ℕ} (hj : j ≤ N) (hN : N < p) :
    remainderScalar (N:F) j ≠ 0 := by
  induction j with
  | zero => simp [remainderScalar]
  | succ j ih =>
    exact mul_ne_zero (neg_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)) (ih (by omega))

theorem signedBinom_ne_zero {i N : ℕ} (hNi : N ≤ i) (hip : i < p) :
    (signedBinom i N : F) ≠ 0 := by
  induction N with
  | zero => simp [signedBinom]
  | succ N ih =>
    intro hz
    have h := signedBinom_step (K:=F) (i:=i) (r:=N) (by omega)
    rw [hz, mul_zero] at h
    exact mul_ne_zero (cast_diff_ne_zero (by omega) hip) (ih (by omega)) h.symm

theorem genericScalar_ne_zero {i N j : ℕ} (hNi : N < i) (hip : i < p) (hj : j ≤ N) :
    (remainderScalar (N:F) j * (((N:F)-(i:F))*signedBinom i N)) ≠ 0 :=
  mul_ne_zero (remainderScalar_ne_zero hj (lt_trans hNi hip))
    (mul_ne_zero (cast_diff_ne_zero hNi hip) (signedBinom_ne_zero hNi.le hip))

theorem companion_ne_zero {N j : ℕ} (s l : F[X]) (hs : derivative (derivative s) = 2)
    (hl : derivative l = C (N:F)) (hN : N < p) (hj : j ≤ N) :
    companion s l j ≠ 0 := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    intro hz
    have hd := companion_derivative s l (N:F) hs hl j
    rw [hz, derivative_zero] at hd
    have hn : (C (((j:F)+1)*((N:F)-(j:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (ih (by omega)) hd.symm

/-- Positive companion index gives an algebraic root with the two local values used by
the finite-field obstruction. This theorem can be applied in an algebraic closure. -/
theorem generic_eval_witness [IsAlgClosed F] {i N j : ℕ}
    (hNi : N < i) (hip : i < p) (hpos : 0 < j) (hj : j ≤ N) :
    let s : F[X] := X*(X-1)
    let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
    let A := s * companion s l j
    let B := companion s l (j+1)
    ∃ a : F, A.eval a = 0 ∧ B.eval a = (derivative A).eval a ∧ B.eval a ≠ 0 := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hd : derivative (companion s l j) ≠ 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [companion_derivative s l (N:F) hs hl t]
    have hn : (C (((t:F)+1)*((N:F)-(t:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) (lt_trans hNi hip))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (companion_ne_zero s l hs hl (lt_trans hNi hip) (by omega))
  have hdeg : (companion s l j).degree ≠ 0 := fun he =>
    hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (companion s l j) hdeg
  change (companion s l j).eval a = 0 at ha
  refine ⟨a, by simp [s,l] at ha ⊢; exact Or.inr ha, companion_root ha, ?_⟩
  intro hzero
  have hrem := congrArg (fun T : F[X] => T.eval a)
    (truncBinom_jet_remainder (K:=F) hNi.le j)
  change ((s * companion s l j) * jet (truncBinom i N) (j+1) -
    companion s l (j+1) * jet (truncBinom i N) j).eval a = _ at hrem
  change (companion s l (j+1)).eval a = 0 at hzero
  simp only [eval_sub, eval_mul, eval_C, ha, hzero, mul_zero, zero_mul, sub_zero] at hrem
  exact genericScalar_ne_zero hNi hip hj hrem.symm


/-- A nonconstant common divisor of A and A'-B detects the obstruction over the base field. -/
theorem divisor_pole_obstruction (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)

theorem companion_dvd_difference (s l : F[X]) (j : ℕ) :
    companion s l j ∣ derivative (s*companion s l j)-companion s l (j+1) := by
  refine ⟨((j:F[X])+1)*derivative s-l, ?_⟩
  change derivative (s*companion s l j) -
    (s*derivative (companion s l j)+(l-(j:F[X])*derivative s)*companion s l j) = _
  rw [derivative_mul]
  ring

theorem companion_natDegree_eq {N j : ℕ} (s l : F[X])
    (hds : derivative (derivative s) = 2) (hdl : derivative l = C (N:F))
    (hs : s.natDegree ≤ 2) (hl : l.natDegree ≤ 1) (hNp : N < p) (hj : j ≤ N) :
    (companion s l j).natDegree = j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    have hn := stepScalar_ne_zero (F:=F) (j:=j) (by omega) hNp
    have hh : derivative (companion s l (j+1)) =
        C (((j:F)+1)*((N:F)-(j:F))) * companion s l j := by
      simpa only [map_mul,map_sub,map_add,map_one,C_eq_natCast] using
        companion_derivative s l (N:F) hds hdl j
    have dh : (derivative (companion s l (j+1))).natDegree = j := by
      rw [hh,natDegree_C_mul hn,ih (by omega)]
    have hpos : (companion s l (j+1)).natDegree ≠ 0 := by
      intro hz
      have t := derivative_of_natDegree_zero hz
      rw [hh] at t
      exact mul_ne_zero (C_ne_zero.mpr hn) (companion_ne_zero s l hds hdl hNp (by omega)) t
    have upper := companion_natDegree_le s l hs hl (j+1)
    have lower := natDegree_derivative_le (companion s l (j+1))
    omega

theorem truncBinom_natDegree (i N : ℕ) :
    (truncBinom i N : F[X]) ≠ 0 ∧ (truncBinom i N : F[X]).natDegree = N := by
  induction N with
  | zero => simp [truncBinom]
  | succ N ih =>
    have hh : (X*(truncBinom i N : F[X])).natDegree = N+1 := by
      rw [natDegree_mul X_ne_zero ih.1,natDegree_X,ih.2]
      omega
    have d : (truncBinom i (N+1) : F[X]).natDegree = N+1 := by
      change (_+C _).natDegree = _
      rw [natDegree_add_eq_left_of_natDegree_lt,hh]
      rw [natDegree_C,hh]
      omega
    exact ⟨fun hz => by rw [hz,natDegree_zero] at d; omega,d⟩

theorem jet_natDegree_of_lt {P : F[X]} {N j : ℕ} (hP : P.natDegree = N)
    (hNp : N < p) (hj : j ≤ N) : (jet P j).natDegree = N-j := by
  induction j with
  | zero => simpa [jet] using hP
  | succ j ih =>
    let Q := jet P j
    have hd : Q.natDegree = N-j := ih (by omega)
    have hp : 0 < Q.natDegree := by omega
    have he : Q.natDegree-1+1 = Q.natDegree := by omega
    have hn : (Q.natDegree:F) ≠ 0 :=
      (CharP.cast_eq_zero_iff F p _).not.mpr (Nat.not_dvd_of_pos_of_lt hp (by omega))
    have hc : (derivative Q).coeff (Q.natDegree-1) ≠ 0 := by
      rw [coeff_derivative, he, ← Nat.cast_add_one, he, coeff_natDegree]
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr _) hn
      intro hz
      simp [hz] at hp
    have hl := le_natDegree_of_ne_zero hc
    have hu := natDegree_derivative_le Q
    change (derivative Q).natDegree = _
    omega

/-- Concrete polynomial data for the generic prime obstruction. The input polynomial is
the unnormalized derivative of the truncation, a nonzero scalar multiple of the node polynomial. -/
theorem generic_polynomial_data {i N j : ℕ} (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := jet (truncBinom i N : F[X]) j
    f.natDegree = N-j ∧ f ≠ 0 ∧
    ∃ (A B R : F[X]) (c : F), c ≠ 0 ∧ A ≠ 0 ∧
      A.natDegree+B.natDegree < f.natDegree ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f = C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  let f := jet (truncBinom i N : F[X]) j
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hns : s.natDegree ≤ 2 := by
    dsimp [s]
    compute_degree
  have hnl : l.natDegree ≤ 1 := by
    dsimp [l]
    compute_degree
  have hn := lt_trans hNi hip
  have dr := companion_natDegree_eq s l hs hl hns hnl hn (j:=j) (by omega)
  have db := companion_natDegree_eq s l hs hl hns hnl hn hj
  have df : f.natDegree = N-j := jet_natDegree_of_lt (truncBinom_natDegree i N).2 hn (by omega)
  refine ⟨df, fun hz => by change f=0 at hz; rw [hz,natDegree_zero] at df; omega, ?_⟩
  refine ⟨s*companion s l j, companion s l (j+1), companion s l j, _,
    genericScalar_ne_zero hNi hip (by omega : j ≤ N), ?_, ?_, ?_,
    truncBinom_jet_remainder hNi.le j, by omega, dvd_mul_left _ _, companion_dvd_difference _ _ _⟩
  · apply mul_ne_zero
    · exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:F))
    · exact companion_ne_zero s l hs hl hn (by omega)
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    change _ < f.natDegree
    omega
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    have dd := natDegree_derivative_le (s*companion s l j)
    omega
end PositiveCharacteristic

theorem truncBinom_coeff {i N r : ℕ} (hr : r ≤ N) :
    (truncBinom i N : K[X]).coeff (N-r) = signedBinom i r := by
  induction N with
  | zero =>
    obtain rfl : r=0 := by omega
    simp [truncBinom,signedBinom]
  | succ N ih =>
    by_cases hb : r ≤ N
    · have he : N+1-r = (N-r)+1 := by omega
      simp [truncBinom,he,coeff_X_mul,ih hb]
    · obtain rfl : r=N+1 := by omega
      simp [truncBinom]

theorem jet_eq_iterate (P : K[X]) (j : ℕ) : jet P j = derivative^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jet,Function.iterate_succ_apply',ih]

theorem descFactorial_choose_swap (N j r : ℕ) :
    (N-r).descFactorial j * N.choose r = N.descFactorial j * (N-j).choose r := by
  have hr := Nat.choose_mul (n:=N) (k:=r+j) (s:=r) (by omega)
  have hj := Nat.choose_mul (n:=N) (k:=r+j) (s:=j) (by omega)
  rw [Nat.choose_symm_add (a:=r) (b:=j)] at hr
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  nlinarith only [congrArg (fun x : ℕ => j.factorial*x) (hr.symm.trans hj)]

theorem jet_coeff_cross {i N j r : ℕ} (hj : j ≤ N) (hr : r ≤ N-j) :
    (jet (truncBinom i N : K[X]) j).coeff (N-j-r) * (N.choose r:K) =
      (N.descFactorial j:K) * signedBinom i r * ((N-j).choose r:K) := by
  rw [jet_eq_iterate,coeff_iterate_derivative,show N-j-r+j=N-r by omega,truncBinom_coeff (by omega),
    nsmul_eq_mul]
  have h := congrArg (fun x : ℕ => (x:K)) (descFactorial_choose_swap N j r)
  simp only [Nat.cast_mul] at h
  linear_combination signedBinom i r * h

/-- Polynomial used in the public reduction, including its Fermat-power inverse. -/
def nodePolynomial (p n N i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (n+1), C ((-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) *
      (N.choose r:ZMod p)^(p-2)) * X^(n-r)

theorem nodePolynomial_coeff {p n N i r : ℕ} (hr : r ≤ n) :
    (nodePolynomial p n N i).coeff (n-r) =
      (-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) * (N.choose r:ZMod p)^(p-2) := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hbr
    have hb' := Finset.mem_range.mp hb
    simp [show n-r ≠ n-b by omega]
  · simp [Finset.mem_range,hr]

theorem nodePolynomial_coeff_gt {p n N i t : ℕ} (ht : n < t) :
    (nodePolynomial p n N i).coeff t = 0 := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b _
  simp [show t ≠ n-b by omega]

theorem jet_eq_scaled_node {p i N j : ℕ} [Fact p.Prime] (hNp : N < p) (hj : j ≤ N) :
    jet (truncBinom i N : (ZMod p)[X]) j =
      C (N.descFactorial j : ZMod p) * nodePolynomial p (N-j) N i := by
  ext t
  rw [coeff_C_mul]
  by_cases ht : t ≤ N-j
  · let r := N-j-t
    have hr : r ≤ N-j := by dsimp [r]; omega
    have he : N-j-r=t := by dsimp [r]; omega
    rw [← he,nodePolynomial_coeff hr]
    have h := jet_coeff_cross (K:=ZMod p) (i:=i) hj hr
    have hn : (N.choose r : ZMod p) ≠ 0 := by
      have hh := signedBinom_ne_zero (F:=ZMod p) (by omega : r ≤ N) hNp
      exact right_ne_zero_of_mul hh
    have hp : p.Prime := Fact.out
    have hinv : (N.choose r:ZMod p)*(N.choose r:ZMod p)^(p-2) = 1 := by
      rw [← pow_succ',show p-2+1=p-1 by have := hp.two_le; omega]
      exact ZMod.pow_card_sub_one_eq_one hn
    simp only [signedBinom] at h
    linear_combination (N.choose r:ZMod p)^(p-2)*h -
      (jet (truncBinom i N : (ZMod p)[X]) j).coeff (N-j-r)*hinv
  · have hd := jet_natDegree_of_lt (F:=ZMod p) (truncBinom_natDegree i N).2 hNp hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),nodePolynomial_coeff_gt (by omega),mul_zero]

theorem node_polynomial_data {p i N j : ℕ} [Fact p.Prime] (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := nodePolynomial p (N-j) N i
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ f.natDegree=N-j ∧
      A.natDegree+B.natDegree < N-j ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let f := nodePolynomial p (N-j) N i
  let z : ZMod p := N.descFactorial j
  have hscale : jet (truncBinom i N : (ZMod p)[X]) j = C z*f :=
    jet_eq_scaled_node (lt_trans hNi hip) (by omega)
  obtain ⟨hd, hne, A, B, R, c, hc, hA, hsum, hdA, heq, hR, hRA, hRB⟩ :=
    generic_polynomial_data (F:=ZMod p) hNi hip hpos hj hsmall
  have hz : z ≠ 0 := by
    intro h
    apply hne
    rw [hscale,h,map_zero,zero_mul]
  have hd' : f.natDegree = N-j := by simpa only [hscale,natDegree_C_mul hz] using hd
  refine ⟨A,B,R,c/z,div_ne_zero hc hz,hA,hd',by simpa only [hd] using hsum,hdA,?_,hR,hRA,hRB⟩
  rw [hscale,derivative_C_mul] at heq
  change A*derivative f-B*f = C (c/z)
  apply mul_left_cancel₀ (C_ne_zero.mpr hz)
  have hc' : C z*C (c/z) = C c := by rw [← C_mul,mul_div_cancel₀ c hz]
  rw [hc']
  linear_combination heq

/-- The fourth bridge in the proposed reduction, on its literal Fermat-normalized polynomial. -/
theorem normalized_H4 (m p : ℕ) (_hm : 11 ≤ m) (hp : p.Prime) (_hp3 : 3 < p) :
    let n := m/2
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun i => nodePolynomial p n N i
    1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧
      A.natDegree+B.natDegree < n ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative (f i)-B*(f i)=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro hk hsmall i hNi hip
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  change 1 ≤ k at hk
  change 2*k+3 < n at hsmall
  change N < i at hNi
  have hkn : k = N-n := rfl
  have e : N-k=n := by omega
  simpa only [e] using node_polynomial_data (p:=p) hNi hip (j:=k) hk (by omega) (by omega)
end StiffArithmetic










theorem OMA.solution : OMA.R_arxiv_2504_17184_R1.H4 := StiffArithmetic.normalized_H4
