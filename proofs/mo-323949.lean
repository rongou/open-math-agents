import OMAStatements.S_mo_323949
import Mathlib

-- Problem: mo-323949
-- Upstream: https://mathoverflow.net/questions/323949
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_323949

open OMA.S_mo_323949 MonoidAlgebra

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {K : Type} [Field K] [CharZero K]

lemma mem_class (g z : G) : z ∈ conjClass g ↔ ∃ h : G, h * g * h⁻¹ = z := by
  simp [conjClass]

lemma class_self (g : G) : g ∈ conjClass g :=
  (mem_class g g).2 ⟨1, by simp⟩

lemma class_conj (g z h : G) : h * z * h⁻¹ ∈ conjClass g ↔ z ∈ conjClass g := by
  rw [mem_class, mem_class]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨h⁻¹ * a, ?_⟩
    calc
      _ = h⁻¹ * (a * g * a⁻¹) * h := by group
      _ = z := by rw [ha]; group
  · rintro ⟨a, rfl⟩
    exact ⟨h * a, by group⟩

lemma class_inv (g z : G) : z⁻¹ ∈ conjClass g⁻¹ ↔ z ∈ conjClass g := by
  rw [mem_class, mem_class]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hh := congrArg (fun x : G => x⁻¹) ha
    simpa [mul_inv_rev, mul_assoc] using hh
  · rintro ⟨a, rfl⟩
    exact ⟨a, by group⟩

lemma card_class_inv (g : G) : (conjClass g⁻¹).card = (conjClass g).card := by
  symm
  apply Finset.card_equiv (Equiv.inv G)
  intro z
  exact (class_inv g z).symm

lemma class_card_ne (g : G) : ((conjClass g).card : K) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.mpr ⟨g, class_self g⟩).ne'

omit [Fintype G] [CharZero K] in
lemma coeff_classSum (C : Finset G) (z : G) :
    (classSum K C).coeff z = if z ∈ C then 1 else 0 := by
  simp [classSum, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

omit [Fintype G] [DecidableEq G] [CharZero K] in
lemma central_class (x : MonoidAlgebra K G)
    (H : ∀ g h : G, x.coeff (h * g * h⁻¹) = x.coeff g) :
    ∀ y : MonoidAlgebra K G, x * y = y * x := by
  intro y
  rw [← sum_coeff_single y, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  ext z
  simp only [coeff_mul_single_apply, coeff_single_mul_apply]
  rw [mul_comm (y.coeff h)]
  congr 1
  have he := H (h⁻¹ * z) h
  simpa [mul_assoc] using he

omit [Fintype G] [DecidableEq G] [CharZero K] in
lemma class_central (x : MonoidAlgebra K G)
    (H : ∀ y : MonoidAlgebra K G, x * y = y * x) (g h : G) :
    x.coeff (h * g * h⁻¹) = x.coeff g := by
  have he := congrArg (fun y : MonoidAlgebra K G => y.coeff (h * g)) (H (single h 1))
  simpa using he

omit [CharZero K] in
lemma classSum_central (g : G) (x : MonoidAlgebra K G) :
    classSum K (conjClass g) * x = x * classSum K (conjClass g) := by
  apply central_class
  intro a b
  simp only [coeff_classSum, class_conj]

omit [CharZero K] in
lemma class_coeff_eq (x : MonoidAlgebra K G)
    (H : ∀ y : MonoidAlgebra K G, x * y = y * x) {g z : G} (hz : z ∈ conjClass g) :
    x.coeff z = x.coeff g := by
  obtain ⟨h, rfl⟩ := (mem_class g z).1 hz
  exact class_central x H g h

omit [CharZero K] in
lemma coeff_mul_class (x : MonoidAlgebra K G) (H : ∀ y : MonoidAlgebra K G, x * y = y * x)
    (g : G) : (x * classSum K (conjClass g)).coeff 1 =
      x.coeff g⁻¹ * ((conjClass g).card : K) := by
  simp only [classSum, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply,
    coeff_mul_single_apply, one_mul, mul_one]
  rw [Finset.sum_congr rfl (fun z hz => class_coeff_eq x H ((class_inv g z).2 hz))]
  simp [mul_comm]

omit [CharZero K] in
lemma tuple_expansion {k : ℕ} (C : Fin k → Finset G) :
    (List.ofFn (fun i => classSum K (C i))).prod =
      ∑ t : Fin k → G, if (∀ i, t i ∈ C i) then single (List.ofFn t).prod (1 : K) else 0 := by
  classical
  induction k with
  | zero =>
    simp [List.ofFn_zero, one_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => C i.succ)]
    rw [show classSum K (C 0) = ∑ g : G, if g ∈ C 0 then single g (1 : K) else 0 by
      simp [classSum]]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    trans ∑ p : G × (Fin k → G), if (∀ i, Fin.cons (α := fun _ => G) p.1 p.2 i ∈ C i) then
      single (List.ofFn (Fin.cons (α := fun _ => G) p.1 p.2)).prod (1 : K) else 0
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.prod_cons]
      split_ifs <;> simp_all [single_mul_single]
    · apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => G))
      intro p
      rfl

lemma count_expansion {k : ℕ} (C : Fin k → Finset G) :
    (frobeniusCount C : K) = ((List.ofFn (fun i => classSum K (C i))).prod).coeff 1 := by
  classical
  rw [tuple_expansion, coeff_sum, Finsupp.finsetSum_apply]
  simp only [frobeniusCount, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp_all

lemma count_three (g₁ g₂ z : G) :
    (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff z *
        ((conjClass z).card : K) =
      (frobeniusCount ![conjClass g₁, conjClass g₂, conjClass z⁻¹] : K) := by
  rw [count_expansion]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  rw [← mul_assoc]
  rw [coeff_mul_class]
  · simp [card_class_inv]
  · intro y
    rw [mul_assoc, classSum_central g₂ y, ← mul_assoc, classSum_central g₁ y, mul_assoc]


lemma eigen_coeff (e : MonoidAlgebra K G) (ω : G → K)
    (H : ∀ x, e * x = x * e)
    (He : ∀ g, classSum K (conjClass g) * e = ω g • e) (g : G) :
    e.coeff g⁻¹ = e.coeff 1 * ω g / ((conjClass g).card : K) := by
  have hh := congrArg (fun y : MonoidAlgebra K G => y.coeff 1) (He g)
  rw [← H, coeff_mul_class e H, coeff_smul_apply, smul_eq_mul] at hh
  apply (eq_div_iff (class_card_ne (K := K) g)).2
  rw [hh, mul_comm]

lemma eigen_norm (e : MonoidAlgebra K G) (ω : G → K)
    (H : ∀ x, e * x = x * e) (Hi : e * e = e) (Hn : e.coeff 1 ≠ 0)
    (He : ∀ g, classSum K (conjClass g) * e = ω g • e) :
    e.coeff 1 * (∑ g : G, ω g⁻¹ * ω g / (((conjClass g).card : K) ^ 2)) = 1 := by
  have hh := congrArg (fun y : MonoidAlgebra K G => y.coeff 1) Hi
  rw [coeff_mul_apply_left, Finsupp.sum_fintype] at hh
  · simp only [mul_one] at hh
    have eco := eigen_coeff e ω H He
    have eco' (g : G) : e.coeff g = e.coeff 1 * ω g⁻¹ / ((conjClass g).card : K) := by
      simpa [card_class_inv] using eco g⁻¹
    apply mul_left_cancel₀ Hn
    rw [mul_one]
    conv_rhs => rw [← hh]
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [eco' g, eco g]
    ring
  · simp

omit [CharZero K] in
lemma eigen_product (e : MonoidAlgebra K G) (ω : G → K)
    (He : ∀ g, classSum K (conjClass g) * e = ω g • e)
    {k : ℕ} (rep : Fin k → G) :
    (List.ofFn (fun i => classSum K (conjClass (rep i)))).prod * e =
      (∏ r : Fin k, ω (rep r)) • e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih, mul_smul_comm, He,
      smul_smul, Fin.prod_univ_succ, mul_comm]

lemma eigen_formula {ι : Type} [Fintype ι]
    (e : ι → MonoidAlgebra K G) (ω : ι → G → K)
    (Hs : ∑ i, e i = 1)
    (He : ∀ i g, classSum K (conjClass g) * e i = ω i g • e i)
    (d : ι → K) (Hd : ∀ i, d i ≠ 0)
    (Hd2 : ∀ i, d i ^ 2 = (Fintype.card G : K) * (e i).coeff 1)
    (k : ℕ) (rep : Fin k → G) :
    (frobeniusCount (fun r => conjClass (rep r)) : K) =
      ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
        ∑ i : ι, (d i) ^ (2 - (k : ℤ)) *
          ∏ r : Fin k, (d i * ω i (rep r) / ((conjClass (rep r)).card : K)) := by
  have hn : (Fintype.card G : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (∏ r : Fin k, ((conjClass (rep r)).card : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => class_card_ne (rep i))
  rw [count_expansion]
  let P := (List.ofFn (fun i => classSum K (conjClass (rep i)))).prod
  change P.coeff 1 = _
  calc
    P.coeff 1 = (P * ∑ i, e i).coeff 1 := by rw [Hs, mul_one]
    _ = ∑ i, (∏ r : Fin k, ω i (rep r)) * (e i).coeff 1 := by
      simp only [Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply, P, eigen_product (e _) (ω _) (He _),
        coeff_smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [zpow_sub₀ (Hd i), zpow_natCast, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
        Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Hd2]
      field_simp [hn, hc, Hd i]


def s3Type (g : Equiv.Perm (Fin 3)) : Fin 3 :=
  if g = 1 then 0 else if g * g = 1 then 1 else 2

def s3Degree : Fin 3 → ℚ := ![1, 2, 1]

def s3Char : Fin 3 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![2, 0, -1], ![1, -1, 1]]

def s3Val (i : Fin 3) (g : Equiv.Perm (Fin 3)) : ℚ :=
  s3Degree i / 6 * s3Char i (s3Type g)

def s3Omega (i : Fin 3) (g : Equiv.Perm (Fin 3)) : ℚ :=
  (![1, 3, 2] : Fin 3 → ℚ) (s3Type g) * s3Char i (s3Type g) / s3Degree i

noncomputable def s3Idem (i : Fin 3) : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  ofCoeff (Finsupp.equivFunOnFinite.symm (s3Val i))

lemma s3Idem_coeff (i : Fin 3) (g : Equiv.Perm (Fin 3)) :
    (s3Idem i).coeff g = s3Val i g := by
  simp [s3Idem]

lemma s3Idem_central (i : Fin 3) (x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) :
    s3Idem i * x = x * s3Idem i := by
  apply central_class
  simp only [s3Idem_coeff]
  exact (by decide +kernel : ∀ i : Fin 3, ∀ g h : Equiv.Perm (Fin 3),
    s3Val i (h * g * h⁻¹) = s3Val i g) i

lemma s3Idem_ortho (i j : Fin 3) :
    s3Idem i * s3Idem j = if i = j then s3Idem i else 0 := by
  ext g
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp only [s3Idem_coeff]
    have hh : ∀ (i j : Fin 3) (g : Equiv.Perm (Fin 3)),
      (∑ h : Equiv.Perm (Fin 3), s3Val i h * s3Val j (h⁻¹ * g)) =
        if i = j then s3Val i g else 0 := by decide +kernel
    rw [hh]
    split_ifs <;> simp [s3Idem_coeff]
  · simp

lemma s3Idem_complete : ∑ i : Fin 3, s3Idem i = 1 := by
  ext g
  rw [coeff_sum, Finsupp.finsetSum_apply, one_def, coeff_single]
  simp only [s3Idem_coeff, Finsupp.single_apply]
  exact (by decide +kernel : ∀ g : Equiv.Perm (Fin 3),
    (∑ i : Fin 3, s3Val i g) = if 1 = g then 1 else 0) g

lemma s3Idem_degree (i : Fin 3) :
    s3Degree i ^ 2 = (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) * (s3Idem i).coeff 1 := by
  rw [s3Idem_coeff]
  exact (by decide +kernel : ∀ i : Fin 3, s3Degree i ^ 2 =
    (Fintype.card (Equiv.Perm (Fin 3)) : ℚ) * s3Val i 1) i

lemma s3Idem_eigen (i : Fin 3) (g : Equiv.Perm (Fin 3)) :
    classSum ℚ (conjClass g) * s3Idem i = s3Omega i g • s3Idem i := by
  ext z
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp only [coeff_classSum, s3Idem_coeff, coeff_smul_apply, smul_eq_mul]
    exact (by decide +kernel : ∀ (i : Fin 3) (g z : Equiv.Perm (Fin 3)),
      (∑ h : Equiv.Perm (Fin 3), (if h ∈ conjClass g then (1 : ℚ) else 0) *
        s3Val i (h⁻¹ * z)) = s3Omega i g * s3Val i z) i g z
  · simp

lemma s3Char_rec (i j : Fin 3) :
    s3Degree i * s3Omega i (s3ClassReps j) / ((conjClass (s3ClassReps j)).card : ℚ) =
      s3Char i j := by
  exact (by decide +kernel : ∀ i j : Fin 3,
    s3Degree i * s3Omega i (s3ClassReps j) / ((conjClass (s3ClassReps j)).card : ℚ) =
      s3Char i j) i j


open MvPolynomial in
lemma s3Poly (i j : Fin 3) :
    s3Char i j = frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j) := by
  fin_cases i <;> fin_cases j <;>
    simp [s3Char, frobeniusPolyChar3, s3Partitions, s3CycleTypes, powerSum3, vandermonde3] <;>
    ring_nf
  all_goals
    try rw [show (2 : MvPolynomial (Fin 3) ℚ) = C 2 by exact (map_ofNat C 2).symm]
    simp only [X_pow_eq_monomial]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, X, ← monomial_zero', monomial_mul,
      coeff_monomial, Finsupp.ext_iff, Finsupp.add_apply, Finsupp.single_apply,
      Fin.forall_fin_succ]
    decide +kernel

end OMA.Aux_mo_323949

theorem OMA.solution : type_of% @OMA.S_mo_323949.main := by
  classical
  open OMA.Aux_mo_323949 in
  refine ⟨?_, ?_⟩
  · intro G _ _ _ K _ _
    refine ⟨classSum_central, count_three, ?_⟩
    intro ι _ _ e ω H Ho Hs Hn He
    refine ⟨?_, ?_, ?_⟩
    · intro i g
      exact eigen_coeff (e i) (ω i) (H i) (He i) g
    · intro i
      apply eigen_norm (e i) (ω i) (H i) _ (Hn i) (He i)
      simpa using Ho i i
    · exact eigen_formula e ω Hs He
  · refine ⟨s3Idem, s3Omega, s3Idem_central, s3Idem_ortho, s3Idem_complete,
      s3Idem_degree, s3Idem_eigen, ?_⟩
    intro i j
    change s3Degree i * s3Omega i (OMA.S_mo_323949.s3ClassReps j) / _ = _
    exact (s3Char_rec i j).trans (s3Poly i j)
