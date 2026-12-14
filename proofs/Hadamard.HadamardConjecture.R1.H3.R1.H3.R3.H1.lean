import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3

/-! Hadamard matrices of square order from twin prime powers. -/

-- Character sums and integer matrix transport adapted from the merged
-- proofs/Hadamard.HadamardConjecture.R1.H2.lean by @Dugongue, Apache-2.0.
-- The core is the sign matrix of the Stanton–Sprott twin-field difference set.

namespace TwinFields

open Matrix Finset

section CharSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The basic character sum: `∑_c χ(c) χ(c + d) = -1` for `d ≠ 0`. -/
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

lemma sum_chi_sub (hF : ringChar F ≠ 2) (a : F) : ∑ x : F, quadraticChar F (a - x) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun x => quadraticChar F (a - x))
    (fun c => quadraticChar F c) (fun _ => rfl)]
  exact quadraticChar_sum_zero hF

lemma sum_chi_sub_mul_ne (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) = -1 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a)
    (fun x => quadraticChar F (a - x) * quadraticChar F (b - x))
    (fun c => quadraticChar F c * quadraticChar F (c + (b - a))) (fun x => by
      simp only [Equiv.subLeft_apply]; congr 2; ring)]
  exact sum_chi_mul_chi_add hF (sub_ne_zero.mpr (Ne.symm hab))

lemma sum_chi_sub_sq (a : F) :
    ∑ x : F, quadraticChar F (a - x) * quadraticChar F (a - x) = (Fintype.card F : ℤ) - 1 := by
  have h : ∀ x : F, quadraticChar F (a - x) * quadraticChar F (a - x) =
      1 - (if x = a then 1 else 0) := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · rw [if_neg hx, sub_zero, ← sq]
      exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm hx))
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp

end CharSums

lemma pack {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (entries : ∀ i j, M i j = 1 ∨ M i j = -1)
    (gram : Mᵀ * M = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ W, Hadamard.IsHadamard' (n := n) W := by
  refine ⟨Matrix.of fun i j => (M (e i) (e j) : ℝ), ?_, ?_⟩
  · intro i j
    rcases entries (e i) (e j) with h | h <;> simp [h, Matrix.of_apply]
  · ext i j
    have hg := congrFun (congrFun gram (e i)) (e j)
    rw [mul_apply] at hg
    simp only [transpose_apply, Matrix.smul_apply, one_apply, EmbeddingLike.apply_eq_iff_eq,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hg
    rw [mul_apply, Matrix.natCast_apply]
    simp only [transpose_apply, Matrix.of_apply]
    have : (∑ k : Fin n, (M (e k) (e i) : ℝ) * (M (e k) (e j) : ℝ)) =
        ((∑ k : ι, M k (e i) * M k (e j) : ℤ) : ℝ) := by
      push_cast
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this, hg]
    split_ifs <;> simp

section
variable {A B : Type} [Fintype A] [Fintype B]

def tensorCol (f : A → ℤ) (g : B → ℤ) (x : A × B) : ℤ := f x.1 * g x.2

lemma tensor_dot (f h : A → ℤ) (g k : B → ℤ) :
    tensorCol f g ⬝ᵥ tensorCol h k = (f ⬝ᵥ h) * (g ⬝ᵥ k) := by
  simp only [dotProduct, tensorCol, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end

section
variable {F G : Type} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G]

def charCol (a x : F) : ℤ := quadraticChar F (a - x)

lemma char_dot (h : ringChar F ≠ 2) (a b : F) :
    charCol a ⬝ᵥ charCol b = (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    exact sum_chi_sub_sq a
  · simpa only [if_neg hab, zero_sub, dotProduct, charCol] using sum_chi_sub_mul_ne h hab

lemma char_one (h : ringChar F ≠ 2) (a : F) : charCol a ⬝ᵥ 1 = 0 := by
  rw [dotProduct_one]
  exact sum_chi_sub h a

lemma one_char (h : ringChar F ≠ 2) (a : F) : 1 ⬝ᵥ charCol a = 0 := by
  rw [dotProduct_comm, char_one h]

lemma char_flip (a b : F) : charCol b a = quadraticChar F (-1) * charCol a b := by
  unfold charCol
  rw [← map_mul, show (-1 : F) * (a - b) = b - a by ring]

def core (i : F × G) : F × G → ℤ :=
  tensorCol (charCol i.1) (charCol i.2) + tensorCol 1 (Pi.single i.2 1) -
    tensorCol (Pi.single i.1 1) (1 - Pi.single i.2 1)

lemma core_entries (i x : F × G) : core i x = 1 ∨ core i x = -1 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨u,v⟩ := x
  by_cases h : u = a
  · subst u
    by_cases k : v = b <;> simp [core, tensorCol, charCol, k, eq_comm]
  · by_cases k : v = b
    · subst v
      simp [core, tensorCol, charCol, h]
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm h)) with hf | hf <;>
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm k)) with hg | hg <;>
        simp [core, tensorCol, charCol, h, k, hf, hg]

lemma core_sum (hF : ringChar F ≠ 2) (hc : Fintype.card G = Fintype.card F + 2)
    (i : F × G) : ∑ x, core i x = -1 := by
  have hone : (1 : F × G → ℤ) = tensorCol 1 1 := by ext; simp [tensorCol]
  rw [← dotProduct_one, hone]
  simp only [core, sub_dotProduct, add_dotProduct, tensor_dot, char_one hF, zero_mul,
    one_dotProduct_one, single_one_dotProduct, Pi.one_apply, hc, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma core_gram (hF : ringChar F ≠ 2) (hG : ringChar G ≠ 2)
    (sF : quadraticChar F (-1) = 1) (sG : quadraticChar G (-1) = -1)
    (hc : Fintype.card G = Fintype.card F + 2) (i j : F × G) :
    core i ⬝ᵥ core j = (if i = j then (Fintype.card F : ℤ) * Fintype.card G + 1 else 0) - 1 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  simp only [core, sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add, tensor_dot,
    char_dot hF, char_dot hG, char_one hF, one_char hF, char_one hG, one_char hG,
    dotProduct_single_one, single_one_dotProduct, one_dotProduct_one, Pi.one_apply]
  rw [char_flip c a, char_flip d b, sF, sG]
  by_cases h : a = c <;> by_cases k : b = d <;>
    simp [h, k, hc, Prod.ext_iff, eq_comm] <;> ring

def bordered : Matrix (Option (F × G)) (Option (F × G)) ℤ
  | none, _ => 1
  | some _, none => 1
  | some x, some i => core i x

theorem twin (q : ℕ) (h1 : q % 4 = 1) (hf : Fintype.card F = q)
    (hg : Fintype.card G = q + 2) :
    ∃ M, Hadamard.IsHadamard' (n := (q + 1) ^ 2) M := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have hG : ringChar G ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have sF : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one hF, hf]
    exact ZMod.χ₄_nat_one_mod_four h1
  have sG : quadraticChar G (-1) = -1 := by
    rw [quadraticChar_neg_one hG, hg]
    exact ZMod.χ₄_nat_three_mod_four (by omega)
  have hc : Fintype.card G = Fintype.card F + 2 := by omega
  let e : Fin ((q + 1)^2) ≃ Option (F × G) :=
    (Fintype.equivFinOfCardEq (by simp [hf, hg]; ring)).symm
  apply pack e bordered
  · intro i j
    cases i <;> cases j <;> first | exact Or.inl rfl | exact core_entries _ _
  · ext i j
    rw [mul_apply, Fintype.sum_option]
    simp only [transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    cases i with
    | none =>
      cases j with
      | none => simp [bordered, hf, hg]; ring
      | some j => simp [bordered, core_sum hF hc]
    | some i =>
      cases j with
      | none => simp [bordered, core_sum hF hc]
      | some j =>
        change 1 * 1 + (core i ⬝ᵥ core j) = _
        rw [core_gram hF hG sF sG hc]
        by_cases h : i = j
        · simp [h, hf, hg]
          ring
        · simp [h]

end

end TwinFields

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3.H1 := by
  intro q hq ht h1
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp hq
  obtain ⟨r,l,hr,hl,hrl⟩ := (isPrimePow_nat_iff _).mp ht
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  let _ : Fintype (GaloisField r l) := Fintype.ofFinite _
  apply TwinFields.twin (F := GaloisField p k) (G := GaloisField r l) q h1
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  · rw [← Nat.card_eq_fintype_card, GaloisField.card r l hl.ne', hrl]
