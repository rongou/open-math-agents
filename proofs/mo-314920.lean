import OMAStatements.S_mo_314920
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_314920

private lemma sgn_sq {k : Type} [CommRing k] {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    sgn (k := k) i S * sgn (k := k) i S = (1 : k) := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma sgn_insert_self {k : Type} [Ring k] {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    sgn (k := k) i (insert i S) = sgn (k := k) i S := by
  unfold sgn
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

private lemma sgn_erase_self {k : Type} [Ring k] {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    sgn (k := k) i (S.erase i) = sgn (k := k) i S := by
  unfold sgn
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩
    exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

private lemma sgn_insert_lt {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} (hij : i < j)
    {S : Finset (Fin n)} (hi : i ∉ S) :
    sgn (k := k) j (insert i S) = - sgn (k := k) j S := by
  unfold sgn
  have hfilt : (insert i S).filter (· < j) = insert i (S.filter (· < j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hx, hlt⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
  ring

private lemma sgn_insert_gt {k : Type} [Ring k] {n : ℕ} {i j : Fin n} (hji : j < i)
    (S : Finset (Fin n)) :
    sgn (k := k) j (insert i S) = sgn (k := k) j S := by
  unfold sgn
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_asymm hji hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

private lemma sgn_erase_lt {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} (hij : i < j)
    {S : Finset (Fin n)} (hi : i ∈ S) :
    sgn (k := k) j (S.erase i) = - sgn (k := k) j S := by
  have h := sgn_insert_lt (k := k) hij (S := S.erase i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma sgn_erase_gt {k : Type} [Ring k] {n : ℕ} {i j : Fin n} (hji : j < i)
    (S : Finset (Fin n)) :
    sgn (k := k) j (S.erase i) = sgn (k := k) j S := by
  unfold sgn
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩
    exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨⟨ne_of_lt (lt_trans hlt hji), hx⟩, hlt⟩

private lemma annihilate_linear_add {k : Type} [CommRing k] {n : ℕ} (i : Fin n)
    (φ ψ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (fun T => φ T + ψ T) S = annihilate i φ S + annihilate i ψ S := by
  unfold annihilate
  split_ifs <;> ring

private lemma annihilate_linear_smul {k : Type} [CommRing k] {n : ℕ} (i : Fin n) (r : k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (fun T => r * φ T) S = r * annihilate i φ S := by
  unfold annihilate
  split_ifs <;> ring

private lemma annihilate_linear_sum {k : Type} [CommRing k] {n : ℕ} {ι : Type}
    (s : Finset ι) (i : Fin n) (f : ι → Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (fun T => ∑ x ∈ s, f x T) S = ∑ x ∈ s, annihilate i (f x) S := by
  unfold annihilate
  split_ifs
  · simp
  · rw [Finset.mul_sum]

private lemma create_linear_add {k : Type} [CommRing k] {n : ℕ} (i : Fin n)
    (φ ψ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    create i (fun T => φ T + ψ T) S = create i φ S + create i ψ S := by
  unfold create
  split_ifs <;> ring

private lemma create_linear_smul {k : Type} [CommRing k] {n : ℕ} (i : Fin n) (r : k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    create i (fun T => r * φ T) S = r * create i φ S := by
  unfold create
  split_ifs <;> ring

private lemma create_linear_sum {k : Type} [CommRing k] {n : ℕ} {ι : Type}
    (s : Finset ι) (i : Fin n) (f : ι → Finset (Fin n) → k) (S : Finset (Fin n)) :
    create i (fun T => ∑ x ∈ s, f x T) S = ∑ x ∈ s, create i (f x) S := by
  unfold create
  split_ifs
  · rw [Finset.mul_sum]
  · simp

private lemma car_aa {k : Type} [CommRing k] {n : ℕ} (i j : Fin n)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (annihilate j φ) S + annihilate j (annihilate i φ) S = 0 := by
  unfold annihilate
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, not_false_eq_true, ↓reduceIte, Finset.mem_insert, hij,
        Ne.symm hij, false_or]
      rw [Finset.insert_comm]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [sgn_insert_lt (k := k) hlt hi, sgn_insert_gt (k := k) hlt S]; ring
      · rw [sgn_insert_gt (k := k) hgt S, sgn_insert_lt (k := k) hgt hj]; ring

private lemma car_cc {k : Type} [CommRing k] {n : ℕ} (i j : Fin n)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    create i (create j φ) S + create j (create i φ) S = 0 := by
  unfold create
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceIte, Finset.mem_erase, ne_eq, hij, Ne.symm hij,
        not_false_eq_true, and_self]
      rw [Finset.erase_right_comm]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [sgn_erase_lt (k := k) hlt hi, sgn_erase_gt (k := k) hlt S]; ring
      · rw [sgn_erase_gt (k := k) hgt S, sgn_erase_lt (k := k) hgt hj]; ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

private lemma car_ac {k : Type} [CommRing k] {n : ℕ} (i j : Fin n)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (create j φ) S + create j (annihilate i φ) S =
      if i = j then φ S else 0 := by
  unfold annihilate create
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, ↓reduceIte, Finset.mem_erase, ne_eq,
        not_false_eq_true, false_and, Finset.insert_erase hi, zero_add]
      rw [sgn_erase_self (k := k), ← mul_assoc, sgn_sq (k := k), one_mul]
    · simp only [hi, not_false_eq_true, ↓reduceIte, Finset.mem_insert, true_or,
        Finset.erase_insert hi, add_zero]
      rw [sgn_insert_self (k := k), ← mul_assoc, sgn_sq (k := k), one_mul]
  · simp only [hij, ↓reduceIte]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj, hij]
    · simp [hi, hj]
    · simp only [hi, hj, not_false_eq_true, ↓reduceIte, Finset.mem_insert,
        Ne.symm hij, false_or, Finset.mem_erase, and_false]
      rw [Finset.erase_insert_of_ne hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [sgn_insert_lt (k := k) hlt hi, sgn_erase_gt (k := k) hlt S]; ring
      · rw [sgn_insert_gt (k := k) hgt S, sgn_erase_lt (k := k) hgt hj]; ring
    · simp [hi, hj, Ne.symm hij]

private lemma eq_zero_of_add_self_eq_zero {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {x : k}
    (hx : x + x = 0) : x = 0 := by
  have : (2 : k) * x = 0 := by linear_combination hx
  exact (mul_eq_zero.mp this).resolve_left h2

private lemma annihilate_cliffAct {k : Type} [CommRing k] {n : ℕ} (i : Fin n)
    (v ξ : Fin n → k) (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    annihilate i (cliffAct v ξ φ) S =
      (∑ m : Fin n, v m * annihilate i (annihilate m φ) S) +
      (∑ m : Fin n, ξ m * annihilate i (create m φ) S) := by
  have h1 : cliffAct v ξ φ = fun T =>
      (∑ m : Fin n, v m * annihilate m φ T) + (∑ m : Fin n, ξ m * create m φ T) :=
    funext fun _ => rfl
  rw [h1, annihilate_linear_add,
    annihilate_linear_sum Finset.univ i (fun m T => v m * annihilate m φ T) S,
    annihilate_linear_sum Finset.univ i (fun m T => ξ m * create m φ T) S]
  congr 1 <;> (apply Finset.sum_congr rfl; intro m _; exact annihilate_linear_smul ..)

private lemma create_cliffAct {k : Type} [CommRing k] {n : ℕ} (j : Fin n)
    (v ξ : Fin n → k) (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    create j (cliffAct v ξ φ) S =
      (∑ m : Fin n, v m * create j (annihilate m φ) S) +
      (∑ m : Fin n, ξ m * create j (create m φ) S) := by
  have h1 : cliffAct v ξ φ = fun T =>
      (∑ m : Fin n, v m * annihilate m φ T) + (∑ m : Fin n, ξ m * create m φ T) :=
    funext fun _ => rfl
  rw [h1, create_linear_add,
    create_linear_sum Finset.univ j (fun m T => v m * annihilate m φ T) S,
    create_linear_sum Finset.univ j (fun m T => ξ m * create m φ T) S]
  congr 1 <;> (apply Finset.sum_congr rfl; intro m _; exact create_linear_smul ..)

private lemma create_annihilate_cliffAct {k : Type} [CommRing k] {n : ℕ} (i j : Fin n)
    (v ξ : Fin n → k) (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    create j (annihilate i (cliffAct v ξ φ)) S =
      (∑ m : Fin n, v m * create j (annihilate i (annihilate m φ)) S) +
      (∑ m : Fin n, ξ m * create j (annihilate i (create m φ)) S) := by
  have h1 : annihilate i (cliffAct v ξ φ) = fun T =>
      (∑ m : Fin n, v m * annihilate i (annihilate m φ) T) +
      (∑ m : Fin n, ξ m * annihilate i (create m φ) T) :=
    funext fun T => annihilate_cliffAct i v ξ φ T
  rw [h1, create_linear_add,
    create_linear_sum Finset.univ j (fun m T => v m * annihilate i (annihilate m φ) T) S,
    create_linear_sum Finset.univ j (fun m T => ξ m * annihilate i (create m φ) T) S]
  congr 1 <;> (apply Finset.sum_congr rfl; intro m _; exact create_linear_smul ..)

private lemma cliffAct_sq {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ} (v ξ : Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    cliffAct v ξ (cliffAct v ξ φ) S = (∑ i : Fin n, v i * ξ i) * φ S := by
  rw [cliffAct]
  simp_rw [annihilate_cliffAct, create_cliffAct, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    ← mul_assoc]
  have haa : ∑ i : Fin n, ∑ j : Fin n, v i * v j * annihilate i (annihilate j φ) S = 0 := by
    apply eq_zero_of_add_self_eq_zero h2
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have := car_aa i j φ S
    calc v i * v j * annihilate i (annihilate j φ) S +
          v j * v i * annihilate j (annihilate i φ) S
        = v i * v j * (annihilate i (annihilate j φ) S + annihilate j (annihilate i φ) S) := by ring
      _ = 0 := by rw [this, mul_zero]
  have hcc : ∑ i : Fin n, ∑ j : Fin n, ξ i * ξ j * create i (create j φ) S = 0 := by
    apply eq_zero_of_add_self_eq_zero h2
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have := car_cc i j φ S
    calc ξ i * ξ j * create i (create j φ) S +
          ξ j * ξ i * create j (create i φ) S
        = ξ i * ξ j * (create i (create j φ) S + create j (create i φ) S) := by ring
      _ = 0 := by rw [this, mul_zero]
  have hac : (∑ i : Fin n, ∑ j : Fin n, v i * ξ j * annihilate i (create j φ) S) +
      (∑ j : Fin n, ∑ i : Fin n, ξ j * v i * create j (annihilate i φ) S) =
      (∑ i : Fin n, v i * ξ i) * φ S := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ j : Fin n,
        v i * ξ j * annihilate i (create j φ) S + ξ j * v i * create j (annihilate i φ) S =
        if j = i then v i * ξ i * φ S else 0 := by
      intro j
      have h := car_ac i j φ S
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at h ⊢
        calc v i * ξ i * annihilate i (create i φ) S + ξ i * v i * create i (annihilate i φ) S
            = v i * ξ i * (annihilate i (create i φ) S + create i (annihilate i φ) S) := by ring
          _ = v i * ξ i * φ S := by rw [h]
      · simp only [hij, Ne.symm hij, ↓reduceIte] at h ⊢
        calc v i * ξ j * annihilate i (create j φ) S + ξ j * v i * create j (annihilate i φ) S
            = v i * ξ j * (annihilate i (create j φ) S + create j (annihilate i φ) S) := by ring
          _ = 0 := by rw [h, mul_zero]
    simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linear_combination haa + hcc + hac

private lemma spinAct_eq_extAct_add_trace {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (A : Fin n → Fin n → k) (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    spinAct A φ S = extAct A φ S + (2 : k)⁻¹ * (∑ i : Fin n, A i i) * φ S := by
  unfold spinAct extAct
  have hinner : ∀ i j : Fin n,
      A i j * (annihilate i (create j φ) S - create j (annihilate i φ) S) =
      (if j = i then A i i * φ S else 0) - 2 * (A i j * create j (annihilate i φ) S) := by
    intro i j
    have h := car_ac i j φ S
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at h ⊢
      linear_combination A i i * h
    · simp only [hij, Ne.symm hij, ↓reduceIte] at h ⊢
      linear_combination A i j * h
  simp only [hinner, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ h2, one_mul, ← Finset.sum_mul]
  ring

private lemma comm_ca_a {k : Type} [CommRing k] {n : ℕ} (i j m : Fin n)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    -(create j (annihilate i (annihilate m φ)) S) +
      annihilate m (create j (annihilate i φ)) S =
      if m = j then annihilate i φ S else 0 := by
  have h1 := car_aa i m φ
  have h1' : create j (annihilate i (annihilate m φ)) S +
      create j (annihilate m (annihilate i φ)) S = 0 := by
    rw [← create_linear_add]
    have : (fun T => annihilate i (annihilate m φ) T + annihilate m (annihilate i φ) T) =
        fun _ => 0 := funext fun T => h1 T
    rw [this]
    unfold create
    split_ifs <;> ring
  have h2 := car_ac m j (annihilate i φ) S
  linear_combination h2 - h1'

private lemma comm_ca_c {k : Type} [CommRing k] {n : ℕ} (i j m : Fin n)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    -(create j (annihilate i (create m φ)) S) +
      create m (create j (annihilate i φ)) S =
      if i = m then -(create j φ S) else 0 := by
  have h1 := car_ac i m φ
  have h1' : create j (annihilate i (create m φ)) S +
      create j (create m (annihilate i φ)) S =
      if i = m then create j φ S else 0 := by
    rw [← create_linear_add]
    by_cases him : i = m
    · subst him
      have : (fun T => annihilate i (create i φ) T + create i (annihilate i φ) T) = φ :=
        funext fun T => by simpa using h1 T
      rw [this]; simp
    · have : (fun T => annihilate i (create m φ) T + create m (annihilate i φ) T) =
          fun _ => 0 := funext fun T => by simpa [him] using h1 T
      rw [this]; simp [him, create]
  have h2 := car_cc m j (annihilate i φ) S
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte] at h1' ⊢
    linear_combination h2 - h1'
  · simp only [him, ↓reduceIte] at h1' ⊢
    linear_combination h2 - h1'

private lemma cliffAct_linear_add {k : Type} [CommRing k] {n : ℕ} (v ξ : Fin n → k)
    (φ ψ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    cliffAct v ξ (fun T => φ T + ψ T) S = cliffAct v ξ φ S + cliffAct v ξ ψ S := by
  unfold cliffAct
  simp only [annihilate_linear_add, create_linear_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma cliffAct_linear_smul {k : Type} [CommRing k] {n : ℕ} (v ξ : Fin n → k) (r : k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    cliffAct v ξ (fun T => r * φ T) S = r * cliffAct v ξ φ S := by
  unfold cliffAct
  simp only [annihilate_linear_smul, create_linear_smul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

private lemma spinAct_comm_cliffAct {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (A : Fin n → Fin n → k) (v ξ : Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    spinAct A (cliffAct v ξ φ) S - cliffAct v ξ (spinAct A φ) S =
      cliffAct (fun i => ∑ j : Fin n, A i j * v j)
               (fun j => - ∑ i : Fin n, A i j * ξ i) φ S := by
  have hsp : spinAct A φ = fun T => extAct A φ T + ((2 : k)⁻¹ * (∑ i : Fin n, A i i)) * φ T :=
    funext fun T => spinAct_eq_extAct_add_trace h2 A φ T
  rw [spinAct_eq_extAct_add_trace h2 A (cliffAct v ξ φ) S, hsp,
    cliffAct_linear_add, cliffAct_linear_smul]
  have hcancel : extAct A (cliffAct v ξ φ) S +
      (2 : k)⁻¹ * (∑ i : Fin n, A i i) * cliffAct v ξ φ S -
      (cliffAct v ξ (extAct A φ) S + (2 : k)⁻¹ * (∑ i : Fin n, A i i) * cliffAct v ξ φ S) =
      extAct A (cliffAct v ξ φ) S - cliffAct v ξ (extAct A φ) S := by ring
  rw [hcancel, extAct]
  simp_rw [create_annihilate_cliffAct]
  unfold cliffAct
  have hneg_a : ∀ m : Fin n,
      annihilate m (extAct A φ) S =
      - ∑ i : Fin n, ∑ j : Fin n, A i j * annihilate m (create j (annihilate i φ)) S := by
    intro m
    have he : extAct A φ = fun T =>
        (-1 : k) * ∑ i : Fin n, ∑ j : Fin n, A i j * create j (annihilate i φ) T :=
      funext fun T => by unfold extAct; ring
    rw [he, annihilate_linear_smul, neg_one_mul, annihilate_linear_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [annihilate_linear_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact annihilate_linear_smul ..
  have hneg_c : ∀ m : Fin n,
      create m (extAct A φ) S =
      - ∑ i : Fin n, ∑ j : Fin n, A i j * create m (create j (annihilate i φ)) S := by
    intro m
    have he : extAct A φ = fun T =>
        (-1 : k) * ∑ i : Fin n, ∑ j : Fin n, A i j * create j (annihilate i φ) T :=
      funext fun T => by unfold extAct; ring
    rw [he, create_linear_smul, neg_one_mul, create_linear_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [create_linear_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact create_linear_smul ..
  simp_rw [hneg_a, hneg_c, mul_neg, Finset.sum_neg_distrib]
  have hpart1 :
      -(∑ i : Fin n, ∑ j : Fin n, A i j * ∑ m : Fin n, v m * create j (annihilate i (annihilate m φ)) S) +
      (∑ m : Fin n, v m * ∑ i : Fin n, ∑ j : Fin n, A i j * annihilate m (create j (annihilate i φ)) S) =
      ∑ i : Fin n, (∑ j : Fin n, A i j * v j) * annihilate i φ S := by
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have hstep : ∀ m : Fin n,
        -(A i j * (v m * create j (annihilate i (annihilate m φ)) S)) +
          v m * (A i j * annihilate m (create j (annihilate i φ)) S) =
        if m = j then A i j * v j * annihilate i φ S else 0 := by
      intro m
      have h := comm_ca_a i j m φ S
      by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte] at h ⊢
        linear_combination A i m * v m * h
      · simp only [hmj, ↓reduceIte] at h ⊢
        linear_combination A i j * v m * h
    simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpart2 :
      -(∑ i : Fin n, ∑ j : Fin n, A i j * ∑ m : Fin n, ξ m * create j (annihilate i (create m φ)) S) +
      (∑ m : Fin n, ξ m * ∑ i : Fin n, ∑ j : Fin n, A i j * create m (create j (annihilate i φ)) S) =
      ∑ j : Fin n, (- ∑ i : Fin n, A i j * ξ i) * create j φ S := by
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n,
        (-(∑ j : Fin n, ∑ m : Fin n, A i j * (ξ m * create j (annihilate i (create m φ)) S)) +
          ∑ j : Fin n, ∑ m : Fin n, ξ m * (A i j * create m (create j (annihilate i φ)) S)) =
        ∑ i : Fin n, ∑ j : Fin n, -(A i j * ξ i) * create j φ S := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      have hstep : ∀ m : Fin n,
          -(A i j * (ξ m * create j (annihilate i (create m φ)) S)) +
            ξ m * (A i j * create m (create j (annihilate i φ)) S) =
          if m = i then -(A i j * ξ i) * create j φ S else 0 := by
        intro m
        have h := comm_ca_c i j m φ S
        by_cases hmi : m = i
        · subst hmi
          simp only [↓reduceIte] at h ⊢
          linear_combination A m j * ξ m * h
        · simp only [hmi, Ne.symm hmi, ↓reduceIte] at h ⊢
          linear_combination A i j * ξ m * h
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hswap, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  calc -(∑ i : Fin n, ∑ j : Fin n, A i j *
          ((∑ m : Fin n, v m * create j (annihilate i (annihilate m φ)) S) +
           (∑ m : Fin n, ξ m * create j (annihilate i (create m φ)) S))) -
        (-(∑ m : Fin n, v m * ∑ i : Fin n, ∑ j : Fin n, A i j * annihilate m (create j (annihilate i φ)) S) +
         -(∑ m : Fin n, ξ m * ∑ i : Fin n, ∑ j : Fin n, A i j * create m (create j (annihilate i φ)) S))
      = (-(∑ i : Fin n, ∑ j : Fin n, A i j * ∑ m : Fin n, v m * create j (annihilate i (annihilate m φ)) S) +
          ∑ m : Fin n, v m * ∑ i : Fin n, ∑ j : Fin n, A i j * annihilate m (create j (annihilate i φ)) S) +
        (-(∑ i : Fin n, ∑ j : Fin n, A i j * ∑ m : Fin n, ξ m * create j (annihilate i (create m φ)) S) +
          ∑ m : Fin n, ξ m * ∑ i : Fin n, ∑ j : Fin n, A i j * create m (create j (annihilate i φ)) S) := by
        simp_rw [mul_add, Finset.sum_add_distrib]; ring
    _ = (∑ i : Fin n, (∑ j : Fin n, A i j * v j) * annihilate i φ S) +
        (∑ j : Fin n, (- ∑ i : Fin n, A i j * ξ i) * create j φ S) := by
        rw [hpart1, hpart2]

theorem OMA.solution : type_of% @OMA.S_mo_314920.main := by
  intro k _ h2 n v ξ A φ S
  exact ⟨cliffAct_sq h2 v ξ φ S,
    spinAct_eq_extAct_add_trace h2 A φ S,
    spinAct_comm_cliffAct h2 A v ξ φ S⟩
