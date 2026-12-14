import OMAStatements.S_mo_509753

namespace OMA.S_mo_509753

open scoped BigOperators Classical

variable {n : ℕ} {c : Fin (n + 1) →₀ ℕ}

/-- The cyclic first moment records the center of a word of total weight n. -/
private noncomputable def moment (w : Word n c) : Position n :=
  ∑ i, i * ((w.val i).val : Position n)

private theorem sum_letters (w : Word n c) :
    (∑ i, (w.val i).val) = ∑ j : Fin (n + 1), j.val * c j := by
  classical
  calc
    (∑ i, (w.val i).val) =
        ∑ i, ∑ j : Fin (n + 1),
          j.val * (Finsupp.single (w.val i) (1 : ℕ)) j := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finsupp.single_apply, mul_ite, eq_comm]
    _ = ∑ j : Fin (n + 1), j.val * content n w.val j := by
      rw [Finset.sum_comm]
      simp only [content, Finsupp.finsetSum_apply, Finset.mul_sum]
    _ = ∑ j : Fin (n + 1), j.val * c j :=
      congrArg (fun d : Fin (n + 1) →₀ ℕ => ∑ j, j.val * d j) w.property

private theorem rotate_zero (w : Word n c) : rotate n c 0 w = w := by
  apply Subtype.ext
  funext i
  change w.val (i + 0) = w.val i
  rw [add_zero]

private theorem rotate_rotate (a b : Position n) (w : Word n c) :
    rotate n c a (rotate n c b w) = rotate n c (a + b) w := by
  apply Subtype.ext
  funext i
  change w.val ((i + a) + b) = w.val (i + (a + b))
  rw [add_assoc]

private theorem moment_rotate (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (k : Position n) (w : Word n c) :
    moment (rotate n c k w) = moment w + k := by
  have hs : (∑ i, ((w.val i).val : Position n)) = (n : Position n) := by
    rw [← Nat.cast_sum]
    exact congrArg (fun k : ℕ => (k : Position n)) ((sum_letters w).trans hc)
  have hs' : (n : Position n) + 1 = 0 := ZMod.natCast_self' n
  have hr := Equiv.sum_comp (Equiv.addRight k)
    (fun i => i * ((w.val i).val : Position n))
  have hr' := Equiv.sum_comp (Equiv.addRight k) (fun i => ((w.val i).val : Position n))
  change (∑ i, (i + k) * ((w.val (i + k)).val : Position n)) = moment w at hr
  change (∑ i, ((w.val (i + k)).val : Position n)) = _ at hr'
  change (∑ i, i * ((w.val (i + k)).val : Position n)) = moment w + k
  calc
    _ = (∑ i, (i + k) * ((w.val (i + k)).val : Position n)) -
          k * (∑ i, ((w.val (i + k)).val : Position n)) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, add_sub_cancel_right]
    _ = moment w + k := by
      rw [hr, hr', hs, eq_neg_of_add_eq_zero_left hs']
      ring

private abbrev Centered (n : ℕ) (c : Fin (n + 1) →₀ ℕ) :=
  {w : Word n c // moment w = 0}

private noncomputable def center (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (w : Word n c) : Centered n c :=
  ⟨rotate n c (-moment w) w, by rw [moment_rotate hc, add_neg_cancel]⟩

private theorem center_rotate (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (k : Position n) (w : Word n c) :
    center hc (rotate n c k w) = center hc w := by
  apply Subtype.ext
  change rotate n c (-moment (rotate n c k w)) (rotate n c k w) =
    rotate n c (-moment w) w
  rw [rotate_rotate, moment_rotate hc]
  congr 1
  abel

private theorem center_of_centered (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (w : Centered n c) : center hc w.val = w := by
  apply Subtype.ext
  change rotate n c (-moment w.val) w.val = w.val
  rw [w.property, neg_zero, rotate_zero]

private theorem rotate_center (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (w : Word n c) : rotate n c (moment w) (center hc w).val = w := by
  change rotate n c (moment w) (rotate n c (-moment w) w) = w
  rw [rotate_rotate, add_neg_cancel, rotate_zero]

/-- The moment and the centered word give coordinates for the free cyclic action. -/
private noncomputable def wordEquiv (hc : (∑ j : Fin (n + 1), j.val * c j) = n) :
    Word n c ≃ Position n × Centered n c where
  toFun w := (moment w, center hc w)
  invFun p := rotate n c p.1 p.2.val
  left_inv := rotate_center hc
  right_inv := by
    rintro ⟨k, w⟩
    apply Prod.ext
    · change moment (rotate n c k w.val) = k
      rw [moment_rotate hc, w.property, zero_add]
    · change center hc (rotate n c k w.val) = w
      rw [center_rotate, center_of_centered]

private theorem characterValue_zero (χ : Multiplicative (Position n) →* ℂˣ) :
    characterValue χ 0 = 1 := by
  change (↑(χ 1) : ℂ) = 1
  simp

private theorem characterValue_add (χ : Multiplicative (Position n) →* ℂˣ)
    (a b : Position n) :
    characterValue χ (a + b) = characterValue χ a * characterValue χ b := by
  change (↑(χ (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) : ℂ) = _
  simp [characterValue]

/-- A character vector is uniquely determined by its values on centered words. -/
private noncomputable def characterEquiv
    (hc : (∑ j : Fin (n + 1), j.val * c j) = n)
    (χ : Multiplicative (Position n) →* ℂˣ) :
    characterSpace n c χ ≃ₗ[ℂ] (Centered n c → ℂ) where
  toFun f w := f.val w.val
  invFun g := ⟨fun w => characterValue χ (moment w) * g (center hc w), by
    intro k w
    change characterValue χ (moment (rotate n c k w)) * g (center hc (rotate n c k w)) =
      characterValue χ k * (characterValue χ (moment w) * g (center hc w))
    rw [moment_rotate hc, center_rotate, characterValue_add]
    ring⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext w
    change characterValue χ (moment w) * f.val (center hc w).val = f.val w
    have hf := f.property (moment w) (center hc w).val
    rw [rotate_center] at hf
    exact hf.symm
  right_inv := by
    intro g
    funext w
    change characterValue χ (moment w.val) * g (center hc w.val) = g w
    rw [w.property, characterValue_zero, one_mul, center_of_centered]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem product_variables (w : Position n → Fin (n + 1))
    (s : Finset (Position n)) :
    (∏ i ∈ s, MvPolynomial.X (w i) : MvPolynomial (Fin (n + 1)) ℕ) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (w i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, MvPolynomial.one_def]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    change MvPolynomial.monomial (Finsupp.single (w i) 1) 1 * _ = _
    rw [MvPolynomial.monomial_mul, one_mul]

private theorem chernCoefficient_card :
    chernCoefficient n c = Fintype.card (Word n c) := by
  classical
  have hpow :
      ((∑ j : Fin (n + 1), MvPolynomial.X j) ^ (n + 1) :
          MvPolynomial (Fin (n + 1)) ℕ) =
        ∏ _ : Position n, ∑ j : Fin (n + 1), MvPolynomial.X j := by
    simp [ZMod.card]
  rw [chernCoefficient, hpow, Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [product_variables, MvPolynomial.coeff_monomial]
  change (∑ w : Position n → Fin (n + 1), if content n w = c then 1 else 0) =
    Fintype.card (Word n c)
  rw [Fintype.card_subtype (fun w => content n w = c), ← Finset.sum_filter]
  simp

end OMA.S_mo_509753

open OMA.S_mo_509753

theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  classical
  intro n c hc χ
  rw [chernCoefficient_card, Fintype.card_congr (wordEquiv hc), Fintype.card_prod,
    ZMod.card, (characterEquiv hc χ).finrank_eq, Module.finrank_pi]
