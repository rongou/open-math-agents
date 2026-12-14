import OMAStatements.S_mo_446769
import Mathlib

namespace LabS
open OMA.S_mo_446769
/-- the first generator -/
abbrev gx (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
/-- the second generator -/
abbrev gy (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
/-- the two-sided ideal of the statement -/
abbrev I (K : Type) [Field K] : TwoSidedIdeal (FreeAlgebra K (Fin 2)) :=
  TwoSidedIdeal.span {gx K * gy K - (-1 : K) • (gy K * gx K), gy K * gy K + gx K * gx K * gx K}
/-- the nine monomials: index a below 6 is the a-th power of the first generator, index 6 + a is that power times
the second generator (a = 0, 1, 2) -/
def mon (K : Type) [Field K] (i : Fin 9) : FreeAlgebra K (Fin 2) :=
  if i.val < 6 then gx K ^ i.val else gx K ^ (i.val - 6) * gy K
end LabS

namespace LabW
open OMA.S_mo_446769

/-- W0: the word of a concatenation is the product of the words -/
theorem word_append (K : Type) [Field K] (l l' : List (Fin 2)) :
    word K (l ++ l') = word K l * word K l' := by
  simp only [word, List.map_append, List.prod_append]

/-- a word of length at least m lies in the m-th power -/
theorem word_mem (K : Type) [Field K] (m : ℕ) (l : List (Fin 2)) (h : m ≤ l.length) :
    word K l ∈ Jpow K m :=
  Submodule.subset_span ⟨l, h, rfl⟩

/-- the powers multiply: J^m J^n lies in J^(m+n) -/
theorem Jpow_mul (K : Type) [Field K] (m n : ℕ) (a b : FreeAlgebra K (Fin 2))
    (ha : a ∈ Jpow K m) (hb : b ∈ Jpow K n) : a * b ∈ Jpow K (m + n) := by
  have h : Jpow K m * Jpow K n ≤ Jpow K (m + n) := by
    unfold Jpow
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨a, ⟨l, hl, rfl⟩, b, ⟨l', hl', rfl⟩, rfl⟩
    refine ⟨l ++ l', ?_, ?_⟩
    · rw [List.length_append]; omega
    · exact (word_append K l l').symm
  exact h (Submodule.mul_mem_mul ha hb)

/-- W1: every element is a combination of words -/
theorem Jpow_zero (K : Type) [Field K] (a : FreeAlgebra K (Fin 2)) : a ∈ Jpow K 0 := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    have h : algebraMap K (FreeAlgebra K (Fin 2)) r = r • word K [] := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [word, List.map_nil, List.prod_nil]
    rw [h]
    exact Submodule.smul_mem _ r (word_mem K 0 [] (Nat.zero_le _))
  | grade1 i =>
    have h : FreeAlgebra.ι K i = word K [i] := by
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h]
    exact word_mem K 0 [i] (Nat.zero_le _)
  | mul a b ha hb => exact Jpow_mul K 0 0 a b ha hb
  | add a b ha hb => exact Submodule.add_mem _ ha hb

/-- W2, left: J^m absorbs multiplication on the left -/
theorem Jpow_mul_left (K : Type) [Field K] (m : ℕ) (a j : FreeAlgebra K (Fin 2))
    (hj : j ∈ Jpow K m) : a * j ∈ Jpow K m := by
  have h := Jpow_mul K 0 m a j (Jpow_zero K a) hj
  rwa [Nat.zero_add] at h

/-- W2, right: J^m absorbs multiplication on the right -/
theorem Jpow_mul_right (K : Type) [Field K] (m : ℕ) (a j : FreeAlgebra K (Fin 2))
    (hj : j ∈ Jpow K m) : j * a ∈ Jpow K m := by
  have h := Jpow_mul K m 0 j a hj (Jpow_zero K a)
  rwa [Nat.add_zero] at h

theorem gens :
    ∀ (K : Type) [Field K], LabS.gx K ∈ Jpow K 1 ∧ LabS.gy K ∈ Jpow K 1 := by
  intro K _
  constructor
  · have h : LabS.gx K = word K [0] := by
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h]
    exact word_mem K 1 [0] (le_refl _)
  · have h : LabS.gy K = word K [1] := by
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h]
    exact word_mem K 1 [1] (le_refl _)

/-- the fifth power of the first generator is a word of length five -/
theorem gx5 (K : Type) [Field K] : LabS.gx K ^ 5 ∈ Jpow K 5 := by
  have h : LabS.gx K ^ 5 = word K (List.replicate 5 0) := by
    simp only [word, List.map_replicate, List.prod_replicate]
  rw [h]
  exact word_mem K 5 _ (by simp only [List.length_replicate, le_refl])

theorem mulJ :
    ∀ (K : Type) [Field K] (j : FreeAlgebra K (Fin 2)), j ∈ Jpow K 1 →
      j * LabS.gx K ^ 5 ∈ Jpow K 6 ∧ LabS.gx K ^ 5 * j ∈ Jpow K 6 := by
  intro K _ j hj
  exact ⟨Jpow_mul K 1 5 _ _ hj (gx5 K), Jpow_mul K 5 1 _ _ (gx5 K) hj⟩

theorem sub :
    ∀ (K : Type) [Field K], ∀ a ∈ LabS.I K, a ∈ Jpow K 2 := by
  intro K _ a ha
  have hx1 : LabS.gx K ∈ Jpow K 1 := (gens K).1
  have hy1 : LabS.gy K ∈ Jpow K 1 := (gens K).2
  have hxy : LabS.gx K * LabS.gy K ∈ Jpow K 2 := Jpow_mul K 1 1 _ _ hx1 hy1
  have hyx : LabS.gy K * LabS.gx K ∈ Jpow K 2 := Jpow_mul K 1 1 _ _ hy1 hx1
  have hyy : LabS.gy K * LabS.gy K ∈ Jpow K 2 := Jpow_mul K 1 1 _ _ hy1 hy1
  have hxx : LabS.gx K * LabS.gx K ∈ Jpow K 2 := Jpow_mul K 1 1 _ _ hx1 hx1
  have hxxx : LabS.gx K * LabS.gx K * LabS.gx K ∈ Jpow K 2 := Jpow_mul_right K 2 _ _ hxx
  refine TwoSidedIdeal.span_induction (p := fun x _ => x ∈ Jpow K 2) ?_ ?_ ?_ ?_ ?_ ?_ ha
  · intro x hx
    rcases hx with rfl | rfl
    · exact Submodule.sub_mem _ hxy (Submodule.smul_mem _ _ hyx)
    · exact Submodule.add_mem _ hyy hxxx
  · exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy
    exact Submodule.add_mem _ ihx ihy
  · intro x _ ih
    exact Submodule.neg_mem _ ih
  · intro b x _ ih
    exact Jpow_mul_left K 2 b x ih
  · intro b x _ ih
    exact Jpow_mul_right K 2 b x ih

end LabW

namespace LabQ
open OMA.S_mo_446769

/-- moving the second generator past a power of the first one costs at most a sign -/
theorem yx_pow {A : Type} [Ring A] (X Y : A) (h1 : X * Y + Y * X = 0) (a : ℕ) :
    Y * X ^ a = X ^ a * Y ∨ Y * X ^ a = -(X ^ a * Y) := by
  have hyx : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_right h1
  induction a with
  | zero => left; rw [pow_zero, mul_one, one_mul]
  | succ n ih =>
    have e : Y * X ^ (n + 1) = -(X * (Y * X ^ n)) := by
      rw [pow_succ', ← mul_assoc, hyx, neg_mul, mul_assoc]
    rcases ih with ih | ih
    · right; rw [e, ih, pow_succ', mul_assoc]
    · left; rw [e, ih, mul_neg, neg_neg, pow_succ', mul_assoc]

/-- relation R3: the cube of X times Y vanishes (the only use of the invertibility of 2) -/
theorem r3 {A : Type} [Ring A] (X Y : A) (h1 : X * Y + Y * X = 0)
    (h2 : Y * Y + X * X * X = 0) (two : ∀ u : A, u + u = 0 → u = 0) :
    X * X * X * Y = 0 := by
  apply two
  have key : X * X * X * Y + X * X * X * Y
      = (Y * Y + X * X * X) * Y - Y * (Y * Y + X * X * X)
        + (X * Y + Y * X) * X * X - X * (X * Y + Y * X) * X + X * X * (X * Y + Y * X) := by
    noncomm_ring
  rw [key, h1, h2]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]

/-- relation R4: the sixth power of X vanishes -/
theorem r4 {A : Type} [Ring A] (X Y : A) (h2 : Y * Y + X * X * X = 0)
    (h3 : X * X * X * Y = 0) : X * X * X * (X * X * X) = 0 := by
  have key : X * X * X * (X * X * X)
      = X * X * X * (Y * Y + X * X * X) - X * X * X * Y * Y := by
    noncomm_ring
  rw [key, h2, h3]
  simp only [zero_mul, mul_zero, sub_zero]

/-- the fourth power of Y vanishes -/
theorem y4 {A : Type} [Ring A] (X Y : A) (h2 : Y * Y + X * X * X = 0)
    (h6 : X * X * X * (X * X * X) = 0) : Y * Y * (Y * Y) = 0 := by
  have key : Y * Y * (Y * Y)
      = (Y * Y + X * X * X) * (Y * Y) - X * X * X * (Y * Y + X * X * X)
        + X * X * X * (X * X * X) := by
    noncomm_ring
  rw [key, h2, h6]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]

/-- the vanishing lemma: a sorted monomial of total degree at least six is zero -/
theorem vanish {A : Type} [Ring A] (X Y : A) (h1 : X * Y + Y * X = 0)
    (h2 : Y * Y + X * X * X = 0) (two : ∀ u : A, u + u = 0 → u = 0) (a b : ℕ)
    (h : 6 ≤ a + b) : X ^ a * Y ^ b = 0 := by
  have q3 : X * X * X * Y = 0 := r3 X Y h1 h2 two
  have q6 : X * X * X * (X * X * X) = 0 := r4 X Y h2 q3
  have q4 : Y * Y * (Y * Y) = 0 := y4 X Y h2 q6
  have p3 : X ^ 3 = X * X * X := by rw [pow_succ, pow_succ, pow_one]
  have h3 : X ^ 3 * Y = 0 := by rw [p3]; exact q3
  have h6 : X ^ 6 = 0 := by
    rw [show X ^ 6 = X ^ 3 * X ^ 3 from pow_add X 3 3, p3]; exact q6
  have h4 : Y ^ 4 = 0 := by
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 from pow_add Y 2 2, pow_two]; exact q4
  by_cases hb : 4 ≤ b
  · have e : b = 4 + (b - 4) := by omega
    rw [e, pow_add, h4, zero_mul, mul_zero]
  · by_cases hb0 : b = 0
    · have e : a = 6 + (a - 6) := by omega
      rw [e, pow_add, h6, zero_mul, zero_mul]
    · have ea : a = (a - 3) + 3 := by omega
      have eb : b = 1 + (b - 1) := by omega
      rw [ea, eb, pow_add, pow_add, pow_one, mul_assoc, ← mul_assoc (X ^ 3), h3, zero_mul,
        mul_zero]

/-- relation R5 (sorting): the product of the images of the letters of a word is, up to sign,
a power of X times a power of Y, the exponents adding up to the length -/
theorem sorted {A : Type} [Ring A] (X Y : A) (h1 : X * Y + Y * X = 0) (g : Fin 2 → A)
    (g0 : g 0 = X) (g1 : g 1 = Y) (l : List (Fin 2)) :
    ∃ a b : ℕ, a + b = l.length ∧
      ((l.map g).prod = X ^ a * Y ^ b ∨ (l.map g).prod = -(X ^ a * Y ^ b)) := by
  induction l with
  | nil =>
    exact ⟨0, 0, rfl, Or.inl (by rw [List.map_nil, List.prod_nil, pow_zero, pow_zero, mul_one])⟩
  | cons i l ih =>
    obtain ⟨a, b, hab, h⟩ := ih
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hi i with rfl | rfl
    · refine ⟨a + 1, b, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · rw [List.map_cons, List.prod_cons, g0]
        rcases h with h | h
        · left; rw [h, pow_succ', mul_assoc]
        · right; rw [h, mul_neg, pow_succ', mul_assoc]
    · refine ⟨a, b + 1, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · rw [List.map_cons, List.prod_cons, g1]
        have c := yx_pow X Y h1 a
        rcases h with h | h <;> rcases c with c | c
        · left; rw [h, ← mul_assoc, c, mul_assoc, ← pow_succ']
        · right; rw [h, ← mul_assoc, c, neg_mul, mul_assoc, ← pow_succ']
        · right; rw [h, mul_neg, ← mul_assoc, c, mul_assoc, ← pow_succ']
        · left; rw [h, mul_neg, ← mul_assoc, c, neg_mul, neg_neg, mul_assoc, ← pow_succ']

/-- a product of at least six letters is zero -/
theorem list_zero {A : Type} [Ring A] (X Y : A) (h1 : X * Y + Y * X = 0)
    (h2 : Y * Y + X * X * X = 0) (two : ∀ u : A, u + u = 0 → u = 0) (g : Fin 2 → A)
    (g0 : g 0 = X) (g1 : g 1 = Y) (l : List (Fin 2)) (hl : 6 ≤ l.length) :
    (l.map g).prod = 0 := by
  obtain ⟨a, b, hab, h⟩ := sorted X Y h1 g g0 g1 l
  have z : X ^ a * Y ^ b = 0 := vanish X Y h1 h2 two a b (by omega)
  rcases h with h | h
  · rw [h, z]
  · rw [h, z, neg_zero]

/-- membership in the ideal is vanishing in the quotient ring -/
theorem mem_iff_mk (K : Type) [Field K] (a : FreeAlgebra K (Fin 2)) :
    a ∈ LabS.I K ↔ (LabS.I K).ringCon.mk' a = 0 := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']

/-- a ring homomorphism killing the ideal kills every word of length at least six -/
theorem word_zero (K : Type) [Field K] (h2 : (2 : K) ≠ 0) {A : Type} [Ring A]
    (p : FreeAlgebra K (Fin 2) →+* A) (hp : ∀ a, a ∈ LabS.I K → p a = 0)
    (l : List (Fin 2)) (hl : 6 ≤ l.length) : p (word K l) = 0 := by
  have g1 : LabS.gx K * LabS.gy K + LabS.gy K * LabS.gx K ∈ LabS.I K := by
    have h : LabS.gx K * LabS.gy K - (-1 : K) • (LabS.gy K * LabS.gx K) ∈ LabS.I K :=
      TwoSidedIdeal.subset_span (Set.mem_insert _ _)
    rwa [neg_one_smul, sub_neg_eq_add] at h
  have g2 : LabS.gy K * LabS.gy K + LabS.gx K * LabS.gx K * LabS.gx K ∈ LabS.I K :=
    TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have e1 : p (LabS.gx K) * p (LabS.gy K) + p (LabS.gy K) * p (LabS.gx K) = 0 := by
    have t := hp _ g1
    rw [map_add, map_mul, map_mul] at t
    exact t
  have e2 : p (LabS.gy K) * p (LabS.gy K)
      + p (LabS.gx K) * p (LabS.gx K) * p (LabS.gx K) = 0 := by
    have t := hp _ g2
    rw [map_add, map_mul, map_mul, map_mul] at t
    exact t
  have two : ∀ u : A, u + u = 0 → u = 0 := by
    intro u hu
    have hK : (2⁻¹ : K) * (1 + 1) = 1 := by
      rw [one_add_one_eq_two]; exact inv_mul_cancel₀ h2
    have hF : algebraMap K (FreeAlgebra K (Fin 2)) (2⁻¹ * (1 + 1)) = 1 := by
      rw [hK, map_one]
    calc u = p (algebraMap K (FreeAlgebra K (Fin 2)) (2⁻¹ * (1 + 1))) * u := by
          rw [hF, map_one, one_mul]
      _ = p (algebraMap K (FreeAlgebra K (Fin 2)) (2⁻¹)) * (u + u) := by
          simp only [map_mul, map_add, map_one, mul_assoc, add_mul, one_mul]
      _ = 0 := by rw [hu, mul_zero]
  have hw : p (word K l) = (l.map (⇑p ∘ FreeAlgebra.ι K)).prod := by
    unfold word
    rw [map_list_prod, List.map_map]
  rw [hw]
  exact list_zero (p (LabS.gx K)) (p (LabS.gy K)) e1 e2 two _ rfl rfl l hl

theorem top :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a ∈ Jpow K 6, a ∈ LabS.I K := by
  intro K _ h2 a ha
  unfold Jpow at ha
  refine Submodule.span_induction (p := fun x _ => x ∈ LabS.I K) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨l, hl, rfl⟩
    exact (mem_iff_mk K _).2
      (word_zero K h2 _ (fun a ha => (mem_iff_mk K a).1 ha) l hl)
  · exact (LabS.I K).zero_mem
  · intro x y _ _ hx hy
    exact (LabS.I K).add_mem hx hy
  · intro c x _ hx
    rw [Algebra.smul_def]
    exact (LabS.I K).mul_mem_left _ _ hx
end LabQ

namespace LabR
open OMA.S_mo_446769

/-- the quotient algebra of the free algebra by the ideal -/
abbrev Q (K : Type) [Field K] : Type := (LabS.I K).ringCon.Quotient

/-- the quotient map, as a map of algebras -/
abbrev pr (K : Type) [Field K] : FreeAlgebra K (Fin 2) →ₐ[K] Q K :=
  RingCon.mkₐ K (LabS.I K).ringCon

theorem pr_zero_of_mem (K : Type) [Field K] {a : FreeAlgebra K (Fin 2)} (h : a ∈ LabS.I K) :
    pr K a = 0 := by
  have h2 : a ∈ TwoSidedIdeal.ker (LabS.I K).ringCon.mk' := by
    rw [TwoSidedIdeal.ker_ringCon_mk']; exact h
  exact (TwoSidedIdeal.mem_ker _).1 h2

theorem mem_of_pr_zero (K : Type) [Field K] {a : FreeAlgebra K (Fin 2)} (h : pr K a = 0) :
    a ∈ LabS.I K := by
  have h2 : a ∈ TwoSidedIdeal.ker (LabS.I K).ringCon.mk' := (TwoSidedIdeal.mem_ker _).2 h
  rwa [TwoSidedIdeal.ker_ringCon_mk'] at h2

/-- the class of the first generator -/
def X (K : Type) [Field K] : Q K := pr K (LabS.gx K)

/-- the class of the second generator -/
def Y (K : Type) [Field K] : Q K := pr K (LabS.gy K)

theorem pr_gx (K : Type) [Field K] : pr K (LabS.gx K) = X K := rfl

theorem pr_gy (K : Type) [Field K] : pr K (LabS.gy K) = Y K := rfl

/-- relation R1 -/
theorem r1 (K : Type) [Field K] : X K * Y K = -(Y K * X K) := by
  have h : pr K (LabS.gx K * LabS.gy K - (-1 : K) • (LabS.gy K * LabS.gx K)) = 0 :=
    pr_zero_of_mem K (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
  rw [map_sub, map_smul, map_mul, map_mul, neg_smul, one_smul, sub_neg_eq_add, pr_gx, pr_gy] at h
  exact eq_neg_of_add_eq_zero_left h

/-- relation R2 -/
theorem r2 (K : Type) [Field K] : Y K * Y K = -(X K * X K * X K) := by
  have h : pr K (LabS.gy K * LabS.gy K + LabS.gx K * LabS.gx K * LabS.gx K) = 0 :=
    pr_zero_of_mem K (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [map_add, map_mul, map_mul, map_mul, pr_gx, pr_gy] at h
  exact eq_neg_of_add_eq_zero_left h

theorem yx (K : Type) [Field K] : Y K * X K = -(X K * Y K) := by
  rw [r1, neg_neg]

theorem yx' (K : Type) [Field K] (a : Q K) : Y K * (X K * a) = -(X K * (Y K * a)) := by
  rw [← mul_assoc, yx, neg_mul, mul_assoc]

theorem yy (K : Type) [Field K] : Y K * Y K = -(X K * (X K * X K)) := by
  rw [r2, mul_assoc]

theorem yy' (K : Type) [Field K] (a : Q K) :
    Y K * (Y K * a) = -(X K * (X K * (X K * a))) := by
  rw [← mul_assoc, yy, neg_mul, mul_assoc, mul_assoc]

/-- relation R3 -/
theorem r3 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) : X K * (X K * (X K * Y K)) = 0 := by
  have e : (Y K * Y K) * Y K = Y K * (Y K * Y K) := mul_assoc _ _ _
  rw [yy] at e
  simp only [mul_assoc, neg_mul, mul_neg, yx, yx', neg_neg] at e
  have hW : (2 : K) • (X K * (X K * (X K * Y K))) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e]
    exact neg_add_cancel _
  calc X K * (X K * (X K * Y K))
      = ((2 : K)⁻¹ * 2) • (X K * (X K * (X K * Y K))) := by rw [inv_mul_cancel₀ h2, one_smul]
    _ = (2 : K)⁻¹ • ((2 : K) • (X K * (X K * (X K * Y K)))) := by rw [mul_smul]
    _ = 0 := by rw [hW, smul_zero]

theorem r3' (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : Q K) :
    X K * (X K * (X K * (Y K * a))) = 0 := by
  have e : X K * (X K * (X K * (Y K * a))) = (X K * (X K * (X K * Y K))) * a := by
    simp only [mul_assoc]
  rw [e, r3 K h2, zero_mul]

/-- relation R4 -/
theorem r4 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    X K * (X K * (X K * (X K * (X K * X K)))) = 0 := by
  have h : X K * (X K * X K) = -(Y K * Y K) := by rw [yy, neg_neg]
  rw [h, mul_neg, mul_neg, mul_neg, r3' K h2, neg_zero]

theorem r4' (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : Q K) :
    X K * (X K * (X K * (X K * (X K * (X K * a))))) = 0 := by
  have e : X K * (X K * (X K * (X K * (X K * (X K * a))))) =
      (X K * (X K * (X K * (X K * (X K * X K))))) * a := by
    simp only [mul_assoc]
  rw [e, r4 K h2, zero_mul]

/-- the span of the classes of the nine monomials -/
def T (K : Type) [Field K] : Submodule K (Q K) :=
  Submodule.span K (Set.range fun i : Fin 9 => pr K (LabS.mon K i))

theorem xpow_mem (K : Type) [Field K] (n : ℕ) (hn : n < 6) : X K ^ n ∈ T K := by
  have h : LabS.mon K ⟨n, by omega⟩ = LabS.gx K ^ n := by
    simp only [LabS.mon, hn, ↓reduceIte]
  have h' : pr K (LabS.mon K ⟨n, by omega⟩) = X K ^ n := by
    rw [h, map_pow, pr_gx]
  rw [← h']
  exact Submodule.subset_span (Set.mem_range_self _)

theorem xpowy_mem (K : Type) [Field K] (n : ℕ) (hn : n < 3) : X K ^ n * Y K ∈ T K := by
  have h : LabS.mon K ⟨6 + n, by omega⟩ = LabS.gx K ^ n * LabS.gy K := by
    simp only [LabS.mon, add_lt_iff_neg_left, not_lt_zero, ↓reduceIte, add_tsub_cancel_left]
  have h' : pr K (LabS.mon K ⟨6 + n, by omega⟩) = X K ^ n * Y K := by
    rw [h, map_mul, map_pow, pr_gx, pr_gy]
  rw [← h']
  exact Submodule.subset_span (Set.mem_range_self _)

theorem T_induction (K : Type) [Field K] (P : Q K → Prop)
    (h0 : ∀ n, n < 6 → P (X K ^ n)) (h1 : ∀ n, n < 3 → P (X K ^ n * Y K))
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (r : K) (a : Q K), P a → P (r • a)) :
    ∀ t ∈ T K, P t := by
  intro t ht
  refine Submodule.span_induction (p := fun x _ => P x) ?_ hz
    (fun x y _ _ hx hy => ha x y hx hy) (fun r x _ hx => hs r x hx) ht
  rintro x ⟨j, rfl⟩
  show P (pr K (LabS.mon K j))
  have hj := j.isLt
  unfold LabS.mon
  split_ifs with h
  · rw [map_pow, pr_gx]
    exact h0 _ h
  · rw [map_mul, map_pow, pr_gx, pr_gy]
    exact h1 _ (by omega)

theorem X_mul_mem (K : Type) [Field K] (h2 : (2 : K) ≠ 0) : ∀ t ∈ T K, X K * t ∈ T K := by
  refine T_induction K (fun t => X K * t ∈ T K) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    show X K * X K ^ n ∈ T K
    rw [← pow_succ']
    by_cases h : n + 1 < 6
    · exact xpow_mem K _ h
    · have e : n + 1 = 6 := by omega
      have e6 : X K ^ 6 = 0 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        exact r4 K h2
      rw [e, e6]
      exact Submodule.zero_mem _
  · intro n hn
    show X K * (X K ^ n * Y K) ∈ T K
    rw [← mul_assoc, ← pow_succ']
    by_cases h : n + 1 < 3
    · exact xpowy_mem K _ h
    · have e : n + 1 = 3 := by omega
      have e3 : X K ^ 3 * Y K = 0 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        exact r3 K h2
      rw [e, e3]
      exact Submodule.zero_mem _
  · show X K * 0 ∈ T K
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    show X K * (a + b) ∈ T K
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro r a ha
    show X K * (r • a) ∈ T K
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r ha

theorem Y_mul_mem (K : Type) [Field K] (h2 : (2 : K) ≠ 0) : ∀ t ∈ T K, Y K * t ∈ T K := by
  refine T_induction K (fun t => Y K * t ∈ T K) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    show Y K * X K ^ n ∈ T K
    interval_cases n
    · have e : Y K * X K ^ 0 = X K ^ 0 * Y K := by
        simp only [pow_zero, one_mul, mul_one]
      rw [e]
      exact xpowy_mem K 0 (by norm_num)
    · have e : Y K * X K ^ 1 = -(X K ^ 1 * Y K) := by
        simp only [pow_one, yx]
      rw [e]
      exact Submodule.neg_mem _ (xpowy_mem K 1 (by norm_num))
    · have e : Y K * X K ^ 2 = X K ^ 2 * Y K := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx, yx', neg_neg, mul_neg]
      rw [e]
      exact xpowy_mem K 2 (by norm_num)
    · have e : Y K * X K ^ 3 = 0 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx, yx', neg_neg, mul_neg,
          r3 K h2, neg_zero]
      rw [e]
      exact Submodule.zero_mem _
    · have e : Y K * X K ^ 4 = 0 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx, yx', neg_neg, mul_neg,
          r3 K h2, neg_zero, mul_zero]
      rw [e]
      exact Submodule.zero_mem _
    · have e : Y K * X K ^ 5 = 0 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx, yx', neg_neg, mul_neg,
          r3 K h2, neg_zero, mul_zero]
      rw [e]
      exact Submodule.zero_mem _
  · intro n hn
    show Y K * (X K ^ n * Y K) ∈ T K
    interval_cases n
    · have e : Y K * (X K ^ 0 * Y K) = -(X K ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yy]
      rw [e]
      exact Submodule.neg_mem _ (xpow_mem K 3 (by norm_num))
    · have e : Y K * (X K ^ 1 * Y K) = X K ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx', yy, neg_neg, mul_neg]
      rw [e]
      exact xpow_mem K 4 (by norm_num)
    · have e : Y K * (X K ^ 2 * Y K) = -(X K ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, yx', yy, neg_neg, mul_neg]
      rw [e]
      exact Submodule.neg_mem _ (xpow_mem K 5 (by norm_num))
  · show Y K * 0 ∈ T K
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    show Y K * (a + b) ∈ T K
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro r a ha
    show Y K * (r • a) ∈ T K
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r ha

theorem pr_mul_mem (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : FreeAlgebra K (Fin 2)) :
    ∀ t ∈ T K, pr K a * t ∈ T K := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro t ht
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r ht
  | grade1 i =>
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨X_mul_mem K h2, Y_mul_mem K h2⟩
  | mul a b ha hb =>
    intro t ht
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ ht)
  | add a b ha hb =>
    intro t ht
    rw [map_add, add_mul]
    exact Submodule.add_mem _ (ha _ ht) (hb _ ht)

theorem spanning :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a : FreeAlgebra K (Fin 2),
      ∃ c : Fin 9 → K, a - ∑ i, c i • LabS.mon K i ∈ LabS.I K := by
  intro K _ h2 a
  have h1 : (1 : Q K) ∈ T K := by
    have h := xpow_mem K 0 (by norm_num)
    rwa [pow_zero] at h
  have ha : pr K a ∈ T K := by
    have h := pr_mul_mem K h2 a 1 h1
    rwa [mul_one] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ha
  refine ⟨c, mem_of_pr_zero K ?_⟩
  rw [map_sub, map_sum, sub_eq_zero, ← hc]
  exact Finset.sum_congr rfl fun i _ => (map_smul (pr K) (c i) (LabS.mon K i)).symm
end LabR

namespace LabM
open OMA.S_mo_446769

/-- integer matrix of left multiplication by the first generator on the nine monomials
(column j is the image of the j-th monomial) -/
def X9 : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j => if i.val = j.val + 1 ∧ j.val ≠ 5 then 1 else 0

/-- integer matrix of left multiplication by the second generator on the nine monomials
(column j is the image of the j-th monomial) -/
def Y9 : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j =>
    if i.val = j.val + 6 then (if j.val = 1 then -1 else 1)
    else if j.val = i.val + 3 ∧ 6 ≤ j.val then (if j.val = 7 then 1 else -1)
    else 0

/-- the first relation holds for the integer matrices -/
theorem rel1 : X9 * Y9 + Y9 * X9 = 0 := by decide +kernel

/-- the second relation holds for the integer matrices -/
theorem rel2 : Y9 * Y9 + X9 * X9 * X9 = 0 := by decide +kernel

/-- entrywise cast of integer matrices to matrices over the field -/
def cst (K : Type) [Field K] : Matrix (Fin 9) (Fin 9) ℤ →+* Matrix (Fin 9) (Fin 9) K :=
  (Int.castRingHom K).mapMatrix

theorem cst_apply (K : Type) [Field K] (A : Matrix (Fin 9) (Fin 9) ℤ) (i j : Fin 9) :
    cst K A i j = ((A i j : ℤ) : K) := rfl

/-- the algebra map from the free algebra to the nine by nine matrices -/
def phi (K : Type) [Field K] : FreeAlgebra K (Fin 2) →ₐ[K] Matrix (Fin 9) (Fin 9) K :=
  FreeAlgebra.lift K (fun i : Fin 2 => if i = 0 then cst K X9 else cst K Y9)

theorem phi_gx (K : Type) [Field K] : phi K (LabS.gx K) = cst K X9 := by
  unfold phi
  rw [FreeAlgebra.lift_ι_apply, if_pos rfl]

theorem phi_gy (K : Type) [Field K] : phi K (LabS.gy K) = cst K Y9 := by
  unfold phi
  rw [FreeAlgebra.lift_ι_apply, if_neg (by decide)]

/-- the ideal lies in the kernel of the algebra map -/
theorem phi_I (K : Type) [Field K] (a : FreeAlgebra K (Fin 2)) (ha : a ∈ LabS.I K) :
    phi K a = 0 := by
  have hle : LabS.I K ≤ TwoSidedIdeal.ker (phi K) := by
    refine TwoSidedIdeal.span_le.mpr ?_
    intro g hg
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases hg with rfl | rfl
    · rw [map_sub, map_smul, map_mul, map_mul, phi_gx, phi_gy, neg_smul, one_smul,
        sub_neg_eq_add, ← map_mul, ← map_mul, ← map_add, rel1, map_zero]
    · rw [map_add, map_mul, map_mul, map_mul, phi_gx, phi_gy, ← map_mul, ← map_mul, ← map_mul,
        ← map_add, rel2, map_zero]
  exact (TwoSidedIdeal.mem_ker _).mp (hle ha)

/-- the integer matrix of the i-th monomial -/
def M (i : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  if i.val < 6 then X9 ^ i.val else X9 ^ (i.val - 6) * Y9

theorem phi_mon (K : Type) [Field K] (i : Fin 9) : phi K (LabS.mon K i) = cst K (M i) := by
  unfold LabS.mon M
  split_ifs
  · simp only [map_pow, phi_gx]
  · simp only [map_mul, map_pow, phi_gx, phi_gy]

/-- a left multiple of the combination of the nine monomials in the ideal gives a matrix identity -/
theorem eqL (K : Type) [Field K] (c : Fin 9 → K) (g : FreeAlgebra K (Fin 2))
    (G : Matrix (Fin 9) (Fin 9) ℤ) (hg : phi K g = cst K G)
    (h : g * (∑ i, c i • LabS.mon K i) ∈ LabS.I K) :
    ∑ i, c i • cst K (G * M i) = 0 := by
  have h1 := phi_I K _ h
  rw [map_mul, map_sum, hg, Finset.mul_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_smul, phi_mon, mul_smul_comm, map_mul]

/-- a right multiple of the combination of the nine monomials in the ideal gives a matrix identity -/
theorem eqR (K : Type) [Field K] (c : Fin 9 → K) (g : FreeAlgebra K (Fin 2))
    (G : Matrix (Fin 9) (Fin 9) ℤ) (hg : phi K g = cst K G)
    (h : (∑ i, c i • LabS.mon K i) * g ∈ LabS.I K) :
    ∑ i, c i • cst K (M i * G) = 0 := by
  have h1 := phi_I K _ h
  rw [map_mul, map_sum, hg, Finset.sum_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_smul, phi_mon, smul_mul_assoc, map_mul]

/-- if one entry position of the nine integer matrices is a unit at one index and zero at the others,
a vanishing combination has a vanishing coefficient at that index -/
theorem key (K : Type) [Field K] (c : Fin 9 → K) (N : Fin 9 → Matrix (Fin 9) (Fin 9) ℤ)
    (h : ∑ i, c i • cst K (N i) = 0) (r i0 : Fin 9) (u : ℤ) (hu : u = 1 ∨ u = -1)
    (hN : ∀ i, N i r 0 = if i = i0 then u else 0) : c i0 = 0 := by
  have h1 : (∑ i, c i • cst K (N i)) r 0 = 0 := by rw [h]; rfl
  rw [Matrix.sum_apply, Finset.sum_eq_single i0] at h1
  · rw [Matrix.smul_apply, cst_apply, hN, if_pos rfl, smul_eq_mul] at h1
    rcases hu with rfl | rfl
    · rw [Int.cast_one, mul_one] at h1
      exact h1
    · rw [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_eq_zero] at h1
      exact h1
  · intro i _ hi
    rw [Matrix.smul_apply, cst_apply, hN, if_neg hi, Int.cast_zero, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i0) hi

theorem notin :
    ∀ (K : Type) [Field K], LabS.mon K 5 ∉ LabS.I K := by
  intro K _ h
  have h1 := phi_I K _ h
  rw [phi_mon] at h1
  have h2 : cst K (M 5) 5 0 = 0 := by rw [h1]; rfl
  have h3 : M 5 5 0 = 1 := by decide +kernel
  rw [cst_apply, h3, Int.cast_one] at h2
  exact one_ne_zero h2

theorem left :
    ∀ (K : Type) [Field K] (c : Fin 9 → K),
      LabS.gx K * (∑ i, c i • LabS.mon K i) ∈ LabS.I K →
      LabS.gy K * (∑ i, c i • LabS.mon K i) ∈ LabS.I K →
      ∀ i : Fin 9, i ≠ 5 → c i = 0 := by
  intro K _ c h1 h2
  have e1 := eqL K c (LabS.gx K) X9 (phi_gx K) h1
  have e2 := eqL K c (LabS.gy K) Y9 (phi_gy K) h2
  have c0 : c 0 = 0 := key K c _ e1 1 0 1 (Or.inl rfl) (by decide +kernel)
  have c1 : c 1 = 0 := key K c _ e1 2 1 1 (Or.inl rfl) (by decide +kernel)
  have c2 : c 2 = 0 := key K c _ e1 3 2 1 (Or.inl rfl) (by decide +kernel)
  have c3 : c 3 = 0 := key K c _ e1 4 3 1 (Or.inl rfl) (by decide +kernel)
  have c4 : c 4 = 0 := key K c _ e1 5 4 1 (Or.inl rfl) (by decide +kernel)
  have c6 : c 6 = 0 := key K c _ e1 7 6 1 (Or.inl rfl) (by decide +kernel)
  have c7 : c 7 = 0 := key K c _ e1 8 7 1 (Or.inl rfl) (by decide +kernel)
  have c8 : c 8 = 0 := key K c _ e2 5 8 (-1) (Or.inr rfl) (by decide +kernel)
  intro i hi
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact absurd rfl hi
  · exact c6
  · exact c7
  · exact c8

theorem right :
    ∀ (K : Type) [Field K] (c : Fin 9 → K),
      (∑ i, c i • LabS.mon K i) * LabS.gx K ∈ LabS.I K →
      (∑ i, c i • LabS.mon K i) * LabS.gy K ∈ LabS.I K →
      ∀ i : Fin 9, i ≠ 5 → c i = 0 := by
  intro K _ c h1 h2
  have e1 := eqR K c (LabS.gx K) X9 (phi_gx K) h1
  have e2 := eqR K c (LabS.gy K) Y9 (phi_gy K) h2
  have c0 : c 0 = 0 := key K c _ e1 1 0 1 (Or.inl rfl) (by decide +kernel)
  have c1 : c 1 = 0 := key K c _ e1 2 1 1 (Or.inl rfl) (by decide +kernel)
  have c2 : c 2 = 0 := key K c _ e1 3 2 1 (Or.inl rfl) (by decide +kernel)
  have c3 : c 3 = 0 := key K c _ e1 4 3 1 (Or.inl rfl) (by decide +kernel)
  have c4 : c 4 = 0 := key K c _ e1 5 4 1 (Or.inl rfl) (by decide +kernel)
  have c6 : c 6 = 0 := key K c _ e1 7 6 (-1) (Or.inr rfl) (by decide +kernel)
  have c7 : c 7 = 0 := key K c _ e1 8 7 (-1) (Or.inr rfl) (by decide +kernel)
  have c8 : c 8 = 0 := key K c _ e2 5 8 (-1) (Or.inr rfl) (by decide +kernel)
  intro i hi
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact absurd rfl hi
  · exact c6
  · exact c7
  · exact c8

end LabM

namespace LabC
open OMA.S_mo_446769

/-- the sixth monomial is the fifth power of the first generator -/
theorem mon5 (K : Type) [Field K] : LabS.mon K 5 = LabS.gx K ^ 5 := by
  unfold LabS.mon
  exact if_pos (by decide)

/-- the ideal is closed under scalar multiples -/
theorem smulI (K : Type) [Field K] (t : K) (a : FreeAlgebra K (Fin 2)) (ha : a ∈ LabS.I K) :
    t • a ∈ LabS.I K := by
  rw [Algebra.smul_def]
  exact (LabS.I K).mul_mem_left _ _ ha

/-- when all coefficients other than the sixth vanish, the sum is one term -/
theorem sumOne (K : Type) [Field K] (c : Fin 9 → K) (hz : ∀ i : Fin 9, i ≠ 5 → c i = 0) :
    ∑ i, c i • LabS.mon K i = c 5 • LabS.mon K 5 := by
  refine Fintype.sum_eq_single (5 : Fin 9) ?_
  intro i hi
  rw [hz i hi, zero_smul]

/-- left multiples of an element congruent to a multiple of the top monomial -/
theorem backL (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (c : FreeAlgebra K (Fin 2)) (t : K)
    (ht : c - t • LabS.mon K 5 ∈ LabS.I K) (j : FreeAlgebra K (Fin 2)) (hj : j ∈ Jpow K 1) :
    j * c ∈ LabS.I K := by
  have e : j * c = j * (c - t • LabS.mon K 5) + t • (j * LabS.gx K ^ 5) := by
    rw [mon5, mul_sub, mul_smul_comm, sub_add_cancel]
  rw [e]
  exact (LabS.I K).add_mem ((LabS.I K).mul_mem_left _ _ ht)
    (smulI K t _ (LabQ.top K h2 _ (LabW.mulJ K j hj).1))

/-- right multiples of an element congruent to a multiple of the top monomial -/
theorem backR (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (c : FreeAlgebra K (Fin 2)) (t : K)
    (ht : c - t • LabS.mon K 5 ∈ LabS.I K) (j : FreeAlgebra K (Fin 2)) (hj : j ∈ Jpow K 1) :
    c * j ∈ LabS.I K := by
  have e : c * j = (c - t • LabS.mon K 5) * j + t • (LabS.gx K ^ 5 * j) := by
    rw [mon5, sub_mul, smul_mul_assoc, sub_add_cancel]
  rw [e]
  exact (LabS.I K).add_mem ((LabS.I K).mul_mem_right _ _ ht)
    (smulI K t _ (LabQ.top K h2 _ (LabW.mulJ K j hj).2))

/-- a left multiple of the representative lies in the ideal when the multiple of the element does -/
theorem fwdL (K : Type) [Field K] (c s g : FreeAlgebra K (Fin 2))
    (hs : c - s ∈ LabS.I K) (hg : g * c ∈ LabS.I K) : g * s ∈ LabS.I K := by
  have e : g * s = g * c - g * (c - s) := by
    rw [mul_sub, sub_sub_cancel]
  rw [e]
  exact (LabS.I K).sub_mem hg ((LabS.I K).mul_mem_left _ _ hs)

/-- a right multiple of the representative lies in the ideal when the multiple of the element does -/
theorem fwdR (K : Type) [Field K] (c s g : FreeAlgebra K (Fin 2))
    (hs : c - s ∈ LabS.I K) (hg : c * g ∈ LabS.I K) : s * g ∈ LabS.I K := by
  have e : s * g = c * g - (c - s) * g := by
    rw [sub_mul, sub_sub_cancel]
  rw [e]
  exact (LabS.I K).sub_mem hg ((LabS.I K).mul_mem_right _ _ hs)

theorem left :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ c : FreeAlgebra K (Fin 2),
      (∀ j ∈ Jpow K 1, j * c ∈ LabS.I K) ↔ ∃ t : K, c - t • LabS.mon K 5 ∈ LabS.I K := by
  intro K _ h2 c
  constructor
  · intro h
    obtain ⟨c', hc'⟩ := LabR.spanning K h2 c
    have hx := fwdL K c _ (LabS.gx K) hc' (h _ (LabW.gens K).1)
    have hy := fwdL K c _ (LabS.gy K) hc' (h _ (LabW.gens K).2)
    have hz := LabM.left K c' hx hy
    refine ⟨c' 5, ?_⟩
    rw [← sumOne K c' hz]
    exact hc'
  · intro h j hj
    obtain ⟨t, ht⟩ := h
    exact backL K h2 c t ht j hj

theorem right :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ c : FreeAlgebra K (Fin 2),
      (∀ j ∈ Jpow K 1, c * j ∈ LabS.I K) ↔ ∃ t : K, c - t • LabS.mon K 5 ∈ LabS.I K := by
  intro K _ h2 c
  constructor
  · intro h
    obtain ⟨c', hc'⟩ := LabR.spanning K h2 c
    have hx := fwdR K c _ (LabS.gx K) hc' (h _ (LabW.gens K).1)
    have hy := fwdR K c _ (LabS.gy K) hc' (h _ (LabW.gens K).2)
    have hz := LabM.right K c' hx hy
    refine ⟨c' 5, ?_⟩
    rw [← sumOne K c' hz]
    exact hc'
  · intro h j hj
    obtain ⟨t, ht⟩ := h
    exact backR K h2 c t ht j hj
end LabC

namespace LabA
open OMA.S_mo_446769
theorem result : type_of% @OMA.S_mo_446769.main := by
  intro K _ h2
  exact ⟨LabW.sub K, LabQ.top K h2, LabS.mon K 5, LabM.notin K, LabC.left K h2, LabC.right K h2⟩
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_446769.main := LabA.result
