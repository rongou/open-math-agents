import OMAStatements.S_mo_248438
import Mathlib

-- Problem: mo-248438
-- Upstream: https://mathoverflow.net/questions/248438
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_248438
open OMA.S_mo_248438 LaurentPolynomial

variable {R : Type*} [CommRing R]

lemma d_add (a b : LaurentPolynomial R) :
    laurentDeriv (a + b) = laurentDeriv a + laurentDeriv b := by
  unfold laurentDeriv
  change (a.coeff + b.coeff).sum _ = _
  rw [Finsupp.sum_add_index] <;> intros <;> simp [mul_add, add_mul]

lemma d_monomial (k : ℤ) (c : R) :
    laurentDeriv (C c * T k) = C ((k : R) * c) * T (k - 1) := by
  unfold laurentDeriv
  rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index]
  simp

lemma d_one : laurentDeriv (1 : LaurentPolynomial R) = 0 := by
  simpa using (d_monomial (R := R) 0 1)

lemma mono_mul (m n : ℤ) (c e : R) :
    (C c * T m) * (C e * T n) = C (c * e) * T (m+n) := by
  rw [map_mul, T_add]
  ring

lemma d_mul (a b : LaurentPolynomial R) :
    laurentDeriv (a * b) = laurentDeriv a * b + a * laurentDeriv b := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_mul, d_add, hp, hq]
    abel
  | C_mul_T m c =>
    induction b using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [mul_add, d_add, hp, hq]
      abel
    | C_mul_T n e =>
      rw [mono_mul, d_monomial, d_monomial, d_monomial, mono_mul, mono_mul]
      rw [show m-1+n = m+n-1 by omega, show m+(n-1) = m+n-1 by omega]
      rw [← add_mul, ← map_add]
      congr 2
      push_cast
      ring

lemma d_zero : laurentDeriv (0 : LaurentPolynomial R) = 0 := by
  simpa using (d_monomial (R := R) 0 0)

lemma d_coeff (f : LaurentPolynomial R) (k : ℤ) :
    (laurentDeriv f).coeff (k-1) = (k : R) * f.coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [d_add]
    change (laurentDeriv p).coeff (k-1) + (laurentDeriv q).coeff (k-1) = _
    rw [hp, hq]
    change _ = (k : R) * (p.coeff k + q.coeff k)
    ring
  | C_mul_T m c =>
    rw [d_monomial]
    simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = k
    · subst m
      simp
    · have hn : m-1 ≠ k-1 := by omega
      simp [h, hn]

variable {n : ℕ}

lemma md_one : matDeriv (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) = 0 := by
  ext i j
  simp only [matDeriv, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
  split <;> simp [d_zero, d_one]

lemma d_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) :
    laurentDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, laurentDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert i s hi ih => simp [hi, d_add, ih]

lemma md_mul (a b : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    matDeriv (a*b) = matDeriv a * b + a * matDeriv b := by
  ext i j
  simp only [matDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, d_sum, d_mul,
    Finset.sum_add_distrib]


abbrev Mat (R : Type*) [CommRing R] (n : ℕ) := Matrix (Fin n) (Fin n) (LaurentPolynomial R)

lemma gauge_one (A : Mat R n) : gaugeAct 1 A = A := by
  simp [gaugeAct, md_one]

lemma gauge_eq (A B : Mat R n) (g : (Mat R n)ˣ) :
    gaugeAct g A = B ↔ matDeriv (g : Mat R n) + B * g = (g : Mat R n) * A := by
  constructor
  · intro h
    have hh := congrArg (fun M : Mat R n => M * (g : Mat R n)) h
    simp only [gaugeAct, sub_mul, mul_assoc, Units.inv_mul, mul_one] at hh
    rw [← hh]
    abel
  · intro h
    have hh := congrArg (fun M : Mat R n => M * ((g⁻¹ : (Mat R n)ˣ) : Mat R n)) h
    simp only [add_mul, mul_assoc, Units.mul_inv, mul_one] at hh
    unfold gaugeAct
    rw [mul_assoc, ← hh]
    abel

lemma gauge_mul (A : Mat R n) (g h : (Mat R n)ˣ) :
    gaugeAct (g*h) A = gaugeAct g (gaugeAct h A) := by
  have hg := (gauge_eq (gaugeAct h A) (gaugeAct g (gaugeAct h A)) g).mp rfl
  have hh := (gauge_eq A (gaugeAct h A) h).mp rfl
  apply (gauge_eq _ _ _).mpr
  simp only [Units.val_mul, md_mul]
  calc
    _ = (matDeriv (g : Mat R n) + gaugeAct g (gaugeAct h A) * g) * h +
        (g : Mat R n) * matDeriv (h : Mat R n) := by noncomm_ring
    _ = (g : Mat R n) * (matDeriv (h : Mat R n) + gaugeAct h A * h) := by
      rw [hg]
      noncomm_ring
    _ = _ := by rw [hh, mul_assoc]

lemma gauge_inv (A B : Mat R n) (g : (Mat R n)ˣ) (hg : gaugeAct g A = B) :
    gaugeAct g⁻¹ B = A := by
  rw [← hg, ← gauge_mul, inv_mul_cancel, gauge_one]

lemma reg_product (q : ℤ → Prop) (hq : ∀ a b, q (a+b) → q a ∨ q b)
    (a b : LaurentPolynomial R) (ha : ∀ k, q k → a.coeff k = 0)
    (hb : ∀ k, q k → b.coeff k = 0) :
    ∀ k, q k → (a*b).coeff k = 0 := by
  classical
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  change (if i+j = k then a.coeff i * b.coeff j else 0) = 0
  split
  · rename_i hij
    have hh := hq i j (hij ▸ hk)
    rcases hh with h | h
    · rw [ha i h, zero_mul]
    · rw [hb j h, mul_zero]
  · rfl

def RegM (q : ℤ → Prop) (a : Mat R n) : Prop :=
  ∀ i j k, q k → (a i j).coeff k = 0

def RegU (q : ℤ → Prop) (a : (Mat R n)ˣ) : Prop :=
  RegM q (a : Mat R n) ∧ RegM q ((a⁻¹ : (Mat R n)ˣ) : Mat R n)

lemma regM_one (q : ℤ → Prop) (hq : ¬ q 0) : RegM q (1 : Mat R n) := by
  intro i j k hk
  have hn : k ≠ 0 := by rintro rfl; exact hq hk
  simp only [Matrix.one_apply]
  split
  · have h := C_apply (R := R) (1 : R) k
    rw [if_neg hn] at h
    exact h
  · rfl

lemma regM_mul (q : ℤ → Prop) (hq : ∀ a b, q (a+b) → q a ∨ q b)
    (a b : Mat R n) (ha : RegM q a) (hb : RegM q b) : RegM q (a*b) := by
  intro i j k hk
  rw [Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun l _ => reg_product q hq _ _ (ha i l) (hb l j) k hk

lemma regU_one (q : ℤ → Prop) (hq : ¬ q 0) : RegU q (1 : (Mat R n)ˣ) := by
  simp only [RegU, inv_one, Units.val_one]
  exact ⟨regM_one q hq, regM_one q hq⟩

lemma regU_inv (q : ℤ → Prop) (a : (Mat R n)ˣ) (ha : RegU q a) : RegU q a⁻¹ := by
  exact ⟨ha.2, by simpa only [inv_inv] using ha.1⟩

lemma regU_mul (q : ℤ → Prop) (hq : ∀ a b, q (a+b) → q a ∨ q b)
    (a b : (Mat R n)ˣ) (ha : RegU q a) (hb : RegU q b) : RegU q (a*b) := by
  refine ⟨regM_mul q hq _ _ ha.1 hb.1, ?_⟩
  rw [mul_inv_rev]
  exact regM_mul q hq _ _ hb.2 ha.2

lemma reg1_one : IsRegUnitU1 (1 : (Mat R n)ˣ) :=
  regU_one (· < 0) (by omega)

lemma reg2_one : IsRegUnitU2 (1 : (Mat R n)ˣ) :=
  regU_one (0 < ·) (by omega)

lemma reg1_inv (a : (Mat R n)ˣ) (ha : IsRegUnitU1 a) : IsRegUnitU1 a⁻¹ :=
  regU_inv (· < 0) a ha

lemma reg2_inv (a : (Mat R n)ˣ) (ha : IsRegUnitU2 a) : IsRegUnitU2 a⁻¹ :=
  regU_inv (0 < ·) a ha

lemma reg1_mul (a b : (Mat R n)ˣ) (ha : IsRegUnitU1 a) (hb : IsRegUnitU1 b) :
    IsRegUnitU1 (a*b) :=
  regU_mul (· < 0) (by intro x y h; omega) a b ha hb

lemma reg2_mul (a b : (Mat R n)ˣ) (ha : IsRegUnitU2 a) (hb : IsRegUnitU2 b) :
    IsRegUnitU2 (a*b) :=
  regU_mul (0 < ·) (by intro x y h; omega) a b ha hb


lemma gluing_equiv (A B : Mat R n) : Equivalence (GluingIso A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact ⟨1, 1, reg1_one, gauge_one A, reg2_one, gauge_one B, by simp⟩
  · intro g g' h
    rcases h with ⟨u, v, hu, huA, hv, hvB, he⟩
    refine ⟨u⁻¹, v⁻¹, reg1_inv u hu, gauge_inv A A u huA,
      reg2_inv v hv, gauge_inv B B v hvB, ?_⟩
    rw [he]
    group
  · intro g g' g'' h h'
    rcases h with ⟨u, v, hu, huA, hv, hvB, he⟩
    rcases h' with ⟨u', v', hu', huA', hv', hvB', he'⟩
    refine ⟨u'*u, v'*v, reg1_mul u' u hu' hu, ?_,
      reg2_mul v' v hv' hv, ?_, ?_⟩
    · rw [gauge_mul, huA, huA']
    · rw [gauge_mul, hvB, hvB']
    · rw [he', he]
      group

noncomputable def glueEquiv (A B : Mat R n) (g₀ : Gluing A B) : Gluing A B ≃ Aut12 A where
  toFun g := ⟨g₀.val⁻¹ * g.val, by rw [gauge_mul, g.property]; exact gauge_inv A B _ g₀.property⟩
  invFun γ := ⟨g₀.val * γ.val, by rw [gauge_mul, γ.property]; exact g₀.property⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv γ := by apply Subtype.ext; simp

lemma glue_rel (A B : Mat R n) (g₀ : Gluing A B) (g g' : Gluing A B) :
    GluingIso A B g g' ↔ DoubleCosetRel A B g₀ (glueEquiv A B g₀ g) (glueEquiv A B g₀ g') := by
  constructor
  · rintro ⟨u, v, hu, huA, hv, hvB, he⟩
    refine ⟨u, v, hu, huA, hv, hvB, ?_⟩
    change g₀.val⁻¹ * g'.val =
      (g₀.val⁻¹ * v * g₀.val) * (g₀.val⁻¹ * g.val) * u⁻¹
    rw [he]
    group
  · rintro ⟨u, v, hu, huA, hv, hvB, he⟩
    refine ⟨u, v, hu, huA, hv, hvB, ?_⟩
    change g₀.val⁻¹ * g'.val =
      (g₀.val⁻¹ * v * g₀.val) * (g₀.val⁻¹ * g.val) * u⁻¹ at he
    calc
      g'.val = g₀.val * (g₀.val⁻¹ * g'.val) := by group
      _ = v * g.val * u⁻¹ := by rw [he]; group

lemma double_equiv (A B : Mat R n) (g₀ : Gluing A B) :
    Equivalence (DoubleCosetRel A B g₀) := by
  let e := glueEquiv A B g₀
  have h (a b : Aut12 A) : DoubleCosetRel A B g₀ a b ↔ GluingIso A B (e.symm a) (e.symm b) := by
    have hh := (glue_rel A B g₀ (e.symm a) (e.symm b)).symm
    change DoubleCosetRel A B g₀ (e (e.symm a)) (e (e.symm b)) ↔ _ at hh
    simpa only [Equiv.apply_symm_apply] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (h a a).mpr ((gluing_equiv A B).refl _)
  · intro a b hab
    exact (h b a).mpr ((gluing_equiv A B).symm ((h a b).mp hab))
  · intro a b c hab hbc
    exact (h a c).mpr ((gluing_equiv A B).trans ((h a b).mp hab) ((h b c).mp hbc))

variable {K : Type*} [Field K] [CharZero K]

lemma horiz_const (g : (Mat K n)ˣ) (hg : gaugeAct g 0 = 0) :
    ∀ i j (k : ℤ), k ≠ 0 → ((g : Mat K n) i j).coeff k = 0 := by
  have h := (gauge_eq 0 0 g).mp hg
  simp only [zero_mul, mul_zero, add_zero] at h
  intro i j k hk
  have hh := congrArg (fun M : Mat K n => (M i j).coeff (k-1)) h
  change (laurentDeriv ((g : Mat K n) i j)).coeff (k-1) = 0 at hh
  rw [d_coeff] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr hk)

lemma horiz_reg (g : (Mat K n)ˣ) (hg : gaugeAct g 0 = 0) :
    IsRegUnitU1 g ∧ IsRegUnitU2 g := by
  have h := horiz_const g hg
  have hi := horiz_const g⁻¹ (gauge_inv 0 0 g hg)
  exact ⟨⟨fun i j k hk => h i j k (by omega), fun i j k hk => hi i j k (by omega)⟩,
    ⟨fun i j k hk => h i j k (by omega), fun i j k hk => hi i j k (by omega)⟩⟩

lemma trivial_unique : Subsingleton (Quot (GluingIso (0 : Mat K n) 0)) := by
  constructor
  intro x y
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      apply Quot.sound
      have hyx : gaugeAct (y.val * x.val⁻¹) 0 = 0 := by
        rw [gauge_mul, gauge_inv 0 0 x.val x.property, y.property]
      exact ⟨1, y.val * x.val⁻¹, reg1_one, gauge_one _, (horiz_reg _ hyx).2, hyx, by simp⟩

end OMA.Aux_mo_248438

open OMA.S_mo_248438 OMA.Aux_mo_248438 in
theorem OMA.solution : type_of% @OMA.S_mo_248438.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n A B g g₁ g₂
    exact ⟨gauge_one A, gauge_mul A g₁ g₂, gauge_eq A B g⟩
  · intro R _ n A B g₀
    exact ⟨gluing_equiv A B, double_equiv A B g₀, ⟨Quot.congr (glueEquiv A B g₀) (glue_rel A B g₀)⟩⟩
  · intro K _ _ n
    refine ⟨?_, ?_, trivial_unique⟩
    · intro γ
      exact ⟨horiz_const γ.val γ.property, horiz_reg γ.val γ.property⟩
    · exact ⟨Quot.mk _ ⟨1, gauge_one _⟩⟩
