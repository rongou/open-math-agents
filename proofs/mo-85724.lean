import OMAStatements.S_mo_85724

namespace Mo85724

open Matrix Subgroup

/-! ### Section 0: Computable arithmetic checks -/

private lemma mem_divs_63 {n : ℕ} (h : n ∣ 63) : n ∈ [1, 3, 7, 9, 21, 63] :=
  (by decide : ∀ m ≤ 63, m ∣ 63 → m ∈ [1, 3, 7, 9, 21, 63]) n (Nat.le_of_dvd (by decide) h) h

private lemma mem_divs_63_or_65 {n : ℕ} (h : (n ∣ 63 ∨ n ∣ 65) ∧ 3 ≤ n) :
    n ∈ [3, 7, 9, 21, 63, 5, 13, 65] :=
  (by decide : ∀ m ≤ 65, (m ∣ 63 ∨ m ∣ 65) ∧ 3 ≤ m → m ∈ [3, 7, 9, 21, 63, 5, 13, 65]) n
    (h.1.elim (fun h1 => (Nat.le_of_dvd (by decide) h1).trans (by decide)) (Nat.le_of_dvd (by decide))) h

private def l7LeB (i j : Fin 7) : Bool :=
  i == j || i == 0 || j == 6 || (i == 1 && j == 3) || (i == 2 && (j == 3 || j == 4))

private lemma l7Le_iff_B (i j : Fin 7) : OMA.S_mo_85724.l7Le i j ↔ l7LeB i j = true := by
  simp [OMA.S_mo_85724.l7Le, l7LeB, or_assoc]

private def fL7Card : Fin 7 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 42
  | ⟨2, _⟩ => 18
  | ⟨3, _⟩ => 126
  | ⟨4, _⟩ => 504
  | ⟨5, _⟩ => 60
  | ⟨6, _⟩ => 262080

private lemma l7LeB_dvd : ∀ i j : Fin 7, l7LeB i j = true → fL7Card i ∣ fL7Card j := by decide

private lemma l7_remaining_cases :
    ∀ i j : Fin 7, i ≠ j → i ≠ 0 → j ≠ 6 → fL7Card i ∣ fL7Card j →
      (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
  decide

private def okOrbits (a1 n1 a2 a3 n3 : ℕ) : Bool :=
  let den := n1 * a1 * (2 * a2) * (n3 * a3)
  let num := (a1 - 1) * (2 * a2) * (n3 * a3) + (a2 - 1) * (n1 * a1) * (n3 * a3) +
             (a3 - 1) * (n1 * a1) * (2 * a2)
  let gap := den - num
  let K := den / gap
  if (a1 - 1) % n1 == 0 && decide (num < den) && den % gap == 0 &&
     K % 6 == 0 && 262080 % K == 0 && K % a1 == 0 && K % (2 * a1) != 0 &&
     decide (a1 * n1 < K) && K % (a1 * n1) == 0 && K % (2 * a2) == 0 && K % (n3 * a3) == 0 then
    (a3 == 1 && ((K == 6 && a2 == 3) || (K == 18 && a2 == 9) || (K == 42 && a2 == 21) || (K == 126 && a2 == 63))) ||
    (a3 != 1 && ((K == 60 && a2 == 3 && a3 == 5) || (K == 504 && a2 == 9 && a3 == 7) || K == 262080))
  else true

private lemma okOrbits_all :
    ([2, 4, 8, 16, 32, 64].all fun a1 =>
     [1, 3, 7, 9, 21, 63].all fun n1 =>
     [3, 9, 21, 63].all fun a2 =>
     [1, 3, 7, 9, 21, 63, 5, 13, 65].all fun a3 =>
     [1, 2].all fun n3 => okOrbits a1 n1 a2 a3 n3) = true := by decide

private lemma arith_orbits {K a1 n1 a2 a3 n3 : ℕ}
    (hK6 : 6 ∣ K) (hKG : K ∣ 262080)
    (ha1 : a1 ∈ [2, 4, 8, 16, 32, 64]) (ha1K : a1 ∣ K) (h2a1K : ¬ (2 * a1 ∣ K))
    (hn1 : n1 ∣ 63) (hn1a1 : n1 ∣ a1 - 1) (ha1n1lt : a1 * n1 < K) (ha1n1K : a1 * n1 ∣ K)
    (ha2 : a2 ∈ [3, 9, 21, 63]) (ha2K : 2 * a2 ∣ K)
    (ha3 : a3 ∈ [1, 3, 7, 9, 21, 63, 5, 13, 65]) (hn3 : n3 ∈ [1, 2]) (ha3K : n3 * a3 ∣ K)
    (heq : K - 1 = K / (n1 * a1) * (a1 - 1) + K / (2 * a2) * (a2 - 1) + K / (n3 * a3) * (a3 - 1)) :
    (a3 = 1 ∧ ((K = 6 ∧ a2 = 3) ∨ (K = 18 ∧ a2 = 9) ∨ (K = 42 ∧ a2 = 21) ∨ (K = 126 ∧ a2 = 63))) ∨
    (a3 ≠ 1 ∧ ((K = 60 ∧ a2 = 3 ∧ a3 = 5) ∨ (K = 504 ∧ a2 = 9 ∧ a3 = 7) ∨ K = 262080)) := by
  have hKpos : 0 < K := Nat.pos_of_dvd_of_pos hKG (by norm_num)
  have ha1pos : 0 < a1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1; rcases ha1 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hn1pos : 0 < n1 := Nat.pos_of_dvd_of_pos hn1 (by norm_num)
  have ha2pos : 0 < a2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2; rcases ha2 with rfl|rfl|rfl|rfl <;> omega
  have ha3pos : 0 < a3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha3; rcases ha3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hn3pos : 0 < n3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn3; rcases hn3 with rfl|rfl <;> omega
  let den := n1 * a1 * (2 * a2) * (n3 * a3)
  let num := (a1 - 1) * (2 * a2) * (n3 * a3) + (a2 - 1) * (n1 * a1) * (n3 * a3) +
             (a3 - 1) * (n1 * a1) * (2 * a2)
  have hden_pos : 0 < den := by positivity
  have h1d : n1 * a1 ∣ K := by rwa [mul_comm]
  have hnat : (K - 1) * den = K * num := by
    have hmul := congrArg (· * den) heq
    have ht1 : K / (n1 * a1) * (a1 - 1) * den = K * ((a1 - 1) * (2 * a2) * (n3 * a3)) := by
      calc K / (n1 * a1) * (a1 - 1) * den
          = (K / (n1 * a1) * (n1 * a1)) * ((a1 - 1) * (2 * a2) * (n3 * a3)) := by dsimp [den]; ring
        _ = K * ((a1 - 1) * (2 * a2) * (n3 * a3)) := by rw [Nat.div_mul_cancel h1d]
    have ht2 : K / (2 * a2) * (a2 - 1) * den = K * ((a2 - 1) * (n1 * a1) * (n3 * a3)) := by
      calc K / (2 * a2) * (a2 - 1) * den
          = (K / (2 * a2) * (2 * a2)) * ((a2 - 1) * (n1 * a1) * (n3 * a3)) := by dsimp [den]; ring
        _ = K * ((a2 - 1) * (n1 * a1) * (n3 * a3)) := by rw [Nat.div_mul_cancel ha2K]
    have ht3 : K / (n3 * a3) * (a3 - 1) * den = K * ((a3 - 1) * (n1 * a1) * (2 * a2)) := by
      calc K / (n3 * a3) * (a3 - 1) * den
          = (K / (n3 * a3) * (n3 * a3)) * ((a3 - 1) * (n1 * a1) * (2 * a2)) := by dsimp [den]; ring
        _ = K * ((a3 - 1) * (n1 * a1) * (2 * a2)) := by rw [Nat.div_mul_cancel ha3K]
    rw [add_mul, add_mul, ht1, ht2, ht3, ← mul_add, ← mul_add] at hmul
    exact hmul
  have hnum_lt : num < den :=
    Nat.lt_of_mul_lt_mul_left (hnat ▸ Nat.mul_lt_mul_of_pos_right (show K - 1 < K by omega) hden_pos)
  have hKgap : K * (den - num) = den := by
    rw [Nat.sub_mul, one_mul] at hnat
    zify [show num ≤ den by omega, show den ≤ K * den by nlinarith] at hnat ⊢
    linarith
  have hdiv : den % (den - num) = 0 := Nat.mod_eq_zero_of_dvd ⟨K, by linarith⟩
  have hKeq : den / (den - num) = K :=
    calc den / (den - num) = K * (den - num) / (den - num) := by rw [hKgap]
      _ = K := Nat.mul_div_cancel K (by omega)
  have hall := okOrbits_all
  simp only [List.all_eq_true] at hall
  have hok := hall a1 ha1 n1 (mem_divs_63 hn1) a2 ha2 a3 ha3 n3 hn3
  dsimp only [okOrbits] at hok
  have h2a1mod : K % (2 * a1) ≠ 0 := fun h => h2a1K (Nat.dvd_of_mod_eq_zero h)
  change (if ((a1 - 1) % n1 == 0 && decide (num < den) && den % (den - num) == 0 &&
      den / (den - num) % 6 == 0 && 262080 % (den / (den - num)) == 0 &&
      den / (den - num) % a1 == 0 && den / (den - num) % (2 * a1) != 0 &&
      decide (a1 * n1 < den / (den - num)) && den / (den - num) % (a1 * n1) == 0 &&
      den / (den - num) % (2 * a2) == 0 && den / (den - num) % (n3 * a3) == 0) then _ else true) = true at hok
  rw [hKeq] at hok
  simp only [Nat.mod_eq_zero_of_dvd hn1a1, decide_eq_true hnum_lt, hdiv,
    Nat.mod_eq_zero_of_dvd hK6, Nat.mod_eq_zero_of_dvd hKG, Nat.mod_eq_zero_of_dvd ha1K,
    bne_iff_ne.mpr h2a1mod, decide_eq_true ha1n1lt, Nat.mod_eq_zero_of_dvd ha1n1K,
    Nat.mod_eq_zero_of_dvd ha2K, Nat.mod_eq_zero_of_dvd ha3K,
    beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  simpa [and_assoc, or_assoc] using hok

open scoped Classical

noncomputable section

abbrev F64 := GaloisField 2 6
abbrev G := Matrix.SpecialLinearGroup (Fin 2) F64
abbrev normG (A : Subgroup G) : Subgroup G := Subgroup.normalizer (A : Set G)

/-! ### Section 1: Finite field `F64`, multiplicative subgroups, and subfields -/

lemma card_F64 : Nat.card F64 = 64 := by simpa using GaloisField.card 2 6 (by norm_num)

lemma card_F64_units : Nat.card F64ˣ = 63 := by
  let _ : Fintype F64 := Fintype.ofFinite F64
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, card_F64]

lemma two_eq_zero_F64 : (2 : F64) = 0 := CharP.cast_eq_zero F64 2

lemma eq_of_add_eq_zero_F64 {x y : F64} (h : x + y = 0) : x = y := by
  simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h

lemma add_sq_F64 (x y : F64) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  simpa using add_pow_char_pow x y 2 1

lemma add_pow_four_F64 (x y : F64) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  simpa using add_pow_char_pow x y 2 2

lemma add_pow_eight_F64 (x y : F64) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  simpa using add_pow_char_pow x y 2 3

lemma pow_64_F64 (x : F64) : x ^ 64 = x := by
  let _ : Fintype F64 := Fintype.ofFinite F64
  simpa [← Nat.card_eq_fintype_card, card_F64] using FiniteField.pow_card x

lemma exists_gen_F64 : ∃ ζ : F64ˣ, orderOf ζ = 63 := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := F64ˣ)
  exact ⟨ζ, by rw [orderOf_eq_card_of_forall_mem_zpowers hζ, card_F64_units]⟩

def ζ : F64ˣ := exists_gen_F64.choose
lemma orderOf_ζ : orderOf ζ = 63 := exists_gen_F64.choose_spec

lemma pow_eq_one_iff_dvd_63 (k : ℕ) : ζ ^ k = 1 ↔ 63 ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one.symm, orderOf_ζ]

lemma mem_powers_ζ (u : F64ˣ) : ∃ k : ℕ, ζ ^ k = u := by
  have hz : Subgroup.zpowers ζ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, orderOf_ζ, card_F64_units])
  obtain ⟨m, rfl⟩ : u ∈ Subgroup.zpowers ζ := hz ▸ Subgroup.mem_top u
  refine ⟨(m % (63 : ℕ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num)), ← orderOf_ζ, zpow_mod_orderOf]

def unitSubgroup (d : ℕ) : Subgroup F64ˣ where
  carrier := {u : F64ˣ | u ^ d = 1}
  mul_mem' := fun {a b} ha hb => by show (a * b) ^ d = 1; rw [mul_pow, ha, hb, mul_one]
  one_mem' := one_pow d
  inv_mem' := fun {a} ha => by show a⁻¹ ^ d = 1; rw [inv_pow, ha, inv_one]

lemma card_unitSubgroup {d : ℕ} (hd : d ∣ 63) : Nat.card (unitSubgroup d) = d := by
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by norm_num)
  have heq : unitSubgroup d = Subgroup.zpowers (ζ ^ q) := by
    ext u
    constructor
    · intro hu
      obtain ⟨k, rfl⟩ := mem_powers_ζ u
      have hdvd : d * q ∣ d * k := by
        rw [← hq, mul_comm d k, ← pow_eq_one_iff_dvd_63, pow_mul]; exact hu
      obtain ⟨j, hj⟩ := (mul_dvd_mul_iff_left hpos.ne').mp hdvd
      exact ⟨(j : ℤ), by show (ζ ^ q) ^ (j : ℤ) = ζ ^ k; rw [zpow_natCast, ← pow_mul, hj]⟩
    · rintro ⟨m, rfl⟩
      show ((ζ ^ q) ^ m) ^ d = 1
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm m (d : ℤ), _root_.zpow_mul, zpow_natCast,
        ← pow_mul, show q * d = 63 by linarith, (pow_eq_one_iff_dvd_63 63).mpr dvd_rfl, _root_.one_zpow]
  rw [heq, Nat.card_zpowers, orderOf_pow, orderOf_ζ,
    Nat.gcd_eq_right ⟨d, by linarith⟩, hq, mul_comm d q, Nat.mul_div_cancel_left d (by nlinarith)]

def ω : F64ˣ := ζ ^ 21

lemma ω_pow_three : ω ^ 3 = 1 := by
  rw [ω, ← pow_mul, pow_eq_one_iff_dvd_63]

lemma ω_ne_one : ω ≠ 1 := fun h => by
  have := (pow_eq_one_iff_dvd_63 21).mp h; omega

lemma ω_sq_add_ω_add_one : (ω : F64) ^ 2 + (ω : F64) + 1 = 0 := by
  have h3val : (ω : F64) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, ω_pow_three, Units.val_one]
  have h3 : ((ω : F64) - 1) * ((ω : F64) ^ 2 + (ω : F64) + 1) = 0 := by linear_combination h3val
  exact (mul_eq_zero.mp h3).resolve_left fun h => ω_ne_one (Units.ext (sub_eq_zero.mp h))

lemma ω_add_ω_inv : (ω : F64) + ((ω⁻¹ : F64ˣ) : F64) = 1 := by
  have h1 : ω⁻¹ = ω ^ 2 := mul_left_cancel (a := ω) (by rw [mul_inv_cancel, ← pow_succ', ω_pow_three])
  rw [h1, Units.val_pow_eq_pow_val]
  linear_combination ω_sq_add_ω_add_one - two_eq_zero_F64

def η : F64ˣ := ζ ^ 7

lemma η_pow_nine : η ^ 9 = 1 := by
  rw [η, ← pow_mul, pow_eq_one_iff_dvd_63]

lemma η_add_η_inv_ne_zero : (η : F64) + ((η⁻¹ : F64ˣ) : F64) ≠ 0 := by
  intro h
  have h2 : η * η = 1 := Units.ext (by
    calc (η : F64) * (η : F64) = ((η⁻¹ : F64ˣ) : F64) * (η : F64) := by rw [eq_of_add_eq_zero_F64 h]
      _ = 1 := Units.inv_mul η)
  have := (pow_eq_one_iff_dvd_63 14).mp (by simpa [η, ← pow_add] using h2)
  omega

def fixedSubfield (k : ℕ) : Subfield F64 where
  carrier := {x : F64 | x ^ (2 ^ k) = x}
  zero_mem' := zero_pow (by positivity)
  one_mem' := one_pow _
  add_mem' := fun {a b} ha hb => by dsimp at ha hb ⊢; rw [add_pow_char_pow, ha, hb]
  neg_mem' := fun {a} ha => by simpa [CharTwo.neg_eq] using ha
  mul_mem' := fun {a b} ha hb => by dsimp at ha hb ⊢; rw [mul_pow, ha, hb]
  inv_mem' := fun {a} ha => by dsimp at ha ⊢; rw [inv_pow, ha]

lemma card_fixedSubfield {k : ℕ} (hd : 2 ^ k - 1 ∣ 63) :
    Nat.card (fixedSubfield k) = 2 ^ k := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel h2k
  let e : Option (unitSubgroup (2 ^ k - 1)) ≃ fixedSubfield k :=
    { toFun := fun o => match o with
        | none => ⟨0, (fixedSubfield k).zero_mem⟩
        | some u => ⟨u.val, by
            show (u.val : F64) ^ (2 ^ k) = u.val
            calc (u.val : F64) ^ (2 ^ k) = (u.val : F64) ^ (2 ^ k - 1 + 1) := by rw [hsucc]
              _ = (u.val : F64) ^ (2 ^ k - 1) * u.val := pow_succ _ _
              _ = u.val := by rw [← Units.val_pow_eq_pow_val, u.prop, Units.val_one, one_mul]⟩
      invFun := fun x => if h0 : x.val = 0 then none else some ⟨Units.mk0 x.val h0, by
        show Units.mk0 x.val h0 ^ (2 ^ k - 1) = 1
        ext; simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        exact mul_right_cancel₀ h0 (by rw [← pow_succ, hsucc, x.prop, one_mul])⟩
      left_inv := fun o => by cases o with | none => simp | some u => simp [Units.ne_zero]
      right_inv := fun x => by
        by_cases h0 : x.val = 0
        · simp [h0]; exact Subtype.ext h0.symm
        · simp [h0] }
  rw [← Nat.card_congr e]
  let _ : Fintype (unitSubgroup (2 ^ k - 1)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    card_unitSubgroup hd, hsucc]

/-! ### Section 2: `G = SL(2, F64)`, basic matrix identities, and the 7 subgroups -/

lemma det_eq_one_char2 (M : G) : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
  have h := M.prop; rw [Matrix.det_fin_two, CharTwo.sub_eq_add] at h; exact h

lemma inv_entry_00 (M : G) : (M⁻¹ : G) 0 0 = M 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

lemma inv_entry_01 (M : G) : (M⁻¹ : G) 0 1 = M 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [CharTwo.neg_eq]

lemma inv_entry_10 (M : G) : (M⁻¹ : G) 1 0 = M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [CharTwo.neg_eq]

lemma inv_entry_11 (M : G) : (M⁻¹ : G) 1 1 = M 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

def tr (M : G) : F64 := M 0 0 + M 1 1

lemma tr_one : tr 1 = 0 := CharTwo.add_self_eq_zero 1

lemma tr_conj (X M : G) : tr (X * M * X⁻¹) = tr M := by
  have htr : ∀ A : G, tr A = Matrix.trace (A : Matrix (Fin 2) (Fin 2) F64) :=
    fun A => by simp [tr, Matrix.trace, Fin.sum_univ_two]
  rw [htr, htr, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
  simp

lemma cayley_hamilton (M : G) :
    (M : Matrix (Fin 2) (Fin 2) F64) ^ 2 =
      tr M • (M : Matrix (Fin 2) (Fin 2) F64) + (1 : Matrix (Fin 2) (Fin 2) F64) := by
  have hdet := det_eq_one_char2 M
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, tr]
  · linear_combination hdet - (M 0 0 * M 1 1) * two_eq_zero_F64
  · ring
  · ring
  · linear_combination hdet - (M 0 0 * M 1 1) * two_eq_zero_F64

lemma eq_one_of_scalar {M : G} {r : F64}
    (h : (M : Matrix (Fin 2) (Fin 2) F64) = r • (1 : Matrix (Fin 2) (Fin 2) F64)) : M = 1 := by
  have hr2 : r ^ 2 = 1 := by
    have hd := det_eq_one_char2 M
    have h00 : M 0 0 = r := by simpa using congrFun (congrFun h 0) 0
    have h01 : M 0 1 = 0 := by simpa using congrFun (congrFun h 0) 1
    have h10 : M 1 0 = 0 := by simpa using congrFun (congrFun h 1) 0
    have h11 : M 1 1 = r := by simpa using congrFun (congrFun h 1) 1
    rw [h00, h01, h10, h11] at hd; linear_combination hd
  have hr : r = 1 := eq_of_add_eq_zero_F64 (eq_zero_of_pow_eq_zero (by
    rw [add_sq_F64, hr2, one_pow, CharTwo.add_self_eq_zero]))
  exact Subtype.ext (by rw [h, hr, one_smul]; rfl)

lemma linear_indep_one_M {M : G} (hM : M ≠ 1) {r s : F64}
    (h : r • (1 : Matrix (Fin 2) (Fin 2) F64) + s • (M : Matrix (Fin 2) (Fin 2) F64) = 0) :
    r = 0 ∧ s = 0 := by
  by_cases hs : s = 0
  · subst hs; simp only [zero_smul, add_zero] at h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, rfl⟩
  · exfalso; apply hM; apply eq_one_of_scalar (r := s⁻¹ * r)
    have hsm : s • (M : Matrix (Fin 2) (Fin 2) F64) = r • (1 : Matrix (Fin 2) (Fin 2) F64) := by
      ext i j; exact (eq_of_add_eq_zero_F64 (by simpa using congrFun (congrFun h i) j)).symm
    rw [← inv_smul_smul₀ hs (M : Matrix (Fin 2) (Fin 2) F64), hsm, smul_smul]

lemma sq_eq_one_iff_tr_eq_zero (M : G) : M * M = 1 ↔ tr M = 0 := by
  constructor
  · intro h
    by_cases hM : M = 1
    · rw [hM, tr_one]
    · have hsq : (M : Matrix (Fin 2) (Fin 2) F64) ^ 2 = 1 := by
        rw [sq, ← Matrix.SpecialLinearGroup.coe_mul, h]; rfl
      refine (linear_indep_one_M hM (r := 0) (s := tr M) ?_).2
      ext i j
      have hij := congrFun (congrFun (hsq.symm.trans (cayley_hamilton M)) i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, zero_mul,
        zero_add] at hij ⊢
      linear_combination -hij
  · intro ht
    exact Subtype.ext (by rw [Matrix.SpecialLinearGroup.coe_mul, ← sq, cayley_hamilton, ht, zero_smul, zero_add]; rfl)

def SL2Sub (S : Subfield F64) : Subgroup G where
  carrier := {M : G | ∀ i j, M i j ∈ S}
  one_mem' := fun i j => by by_cases h : i = j <;> simp [h, S.one_mem, S.zero_mem]
  mul_mem' := fun {A B} hA hB i j => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact S.add_mem (S.mul_mem (hA i 0) (hB 0 j)) (S.mul_mem (hA i 1) (hB 1 j))
  inv_mem' := fun {A} hA i j => by
    match i, j with
    | 0, 0 => rw [inv_entry_00]; exact hA 1 1
    | 0, 1 => rw [inv_entry_01]; exact hA 0 1
    | 1, 0 => rw [inv_entry_10]; exact hA 1 0
    | 1, 1 => rw [inv_entry_11]; exact hA 0 0

lemma card_SL2Sub (S : Subfield F64) :
    Nat.card (SL2Sub S) = (Nat.card S - 1) * Nat.card S * (Nat.card S + 1) := by
  let NZ := {x : F64 // x ∈ S ∧ x ≠ 0}
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype NZ := Fintype.ofFinite NZ
  have hNZ : Nat.card NZ = Nat.card S - 1 := by
    let e : Option NZ ≃ S :=
      { toFun := fun o => match o with | none => ⟨0, S.zero_mem⟩ | some x => ⟨x.val, x.prop.1⟩
        invFun := fun x => if h : x.val = 0 then none else some ⟨x.val, x.prop, h⟩
        left_inv := fun o => by cases o with | none => simp | some x => simp [x.prop.2]
        right_inv := fun x => by by_cases h : x.val = 0; simp [h]; exact Subtype.ext h.symm; simp [h] }
    have hc := Fintype.card_congr e
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
    omega
  have hdet_inr : ∀ {a b c : F64}, a ≠ 0 → Matrix.det !![a, b; c, (1 + b * c) * a⁻¹] = 1 :=
    fun {a b c} ha => by
      rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 + b * c) * mul_inv_cancel₀ ha + b * c * two_eq_zero_F64
  let f : (NZ × S) ⊕ (NZ × S × S) → SL2Sub S := fun s =>
    match s with
    | Sum.inl (b, d) =>
      ⟨⟨!![(0 : F64), b.val; b.val⁻¹, d.val], by
          rw [Matrix.det_fin_two, CharTwo.sub_eq_add]; simp [mul_inv_cancel₀ b.prop.2]⟩,
        fun i j => by fin_cases i <;> fin_cases j <;>
          simp [S.zero_mem, b.prop.1, S.inv_mem b.prop.1, d.prop]⟩
    | Sum.inr (a, b, c) =>
      ⟨⟨!![a.val, b.val; c.val, (1 + b.val * c.val) * a.val⁻¹], hdet_inr a.prop.2⟩,
        fun i j => by
          match i, j with
          | 0, 0 => exact a.prop.1
          | 0, 1 => exact b.prop
          | 1, 0 => exact c.prop
          | 1, 1 => exact S.mul_mem (S.add_mem S.one_mem (S.mul_mem b.prop c.prop)) (S.inv_mem a.prop.1)⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hM : (f x).val.val = (f y).val.val := congrArg (fun z => z.val.val) hxy
      rcases x with ⟨b1, d1⟩ | ⟨a1, b1, c1⟩ <;> rcases y with ⟨b2, d2⟩ | ⟨a2, b2, c2⟩
      · have h01 : b1.val = b2.val := by simpa [f] using congrFun (congrFun hM 0) 1
        have h11 : d1.val = d2.val := by simpa [f] using congrFun (congrFun hM 1) 1
        exact congrArg Sum.inl (Prod.ext (Subtype.ext h01) (Subtype.ext h11))
      · exact absurd (by simpa [f] using congrFun (congrFun hM 0) 0 : (0 : F64) = a2.val).symm a2.prop.2
      · exact absurd (by simpa [f] using congrFun (congrFun hM 0) 0 : a1.val = 0) a1.prop.2
      · have h00 : a1.val = a2.val := by simpa [f] using congrFun (congrFun hM 0) 0
        have h01 : b1.val = b2.val := by simpa [f] using congrFun (congrFun hM 0) 1
        have h10 : c1.val = c2.val := by simpa [f] using congrFun (congrFun hM 1) 0
        exact congrArg Sum.inr (Prod.ext (Subtype.ext h00) (Prod.ext (Subtype.ext h01) (Subtype.ext h10)))
    · rintro ⟨M, hM⟩
      have hd := det_eq_one_char2 M
      by_cases ha : M 0 0 = 0
      · have hb : M 0 1 ≠ 0 := fun hb0 => by
          rw [ha, hb0, zero_mul, zero_mul, add_zero] at hd; exact zero_ne_one hd
        have h10 : (M 0 1)⁻¹ = M 1 0 := by
          rw [ha, zero_mul, zero_add] at hd
          exact mul_left_cancel₀ hb ((mul_inv_cancel₀ hb).trans hd.symm)
        refine ⟨Sum.inl (⟨M 0 1, hM 0 1, hb⟩, ⟨M 1 1, hM 1 1⟩), ?_⟩
        apply Subtype.ext; apply Subtype.ext
        show !![(0 : F64), M 0 1; (M 0 1)⁻¹, M 1 1] = (M : Matrix (Fin 2) (Fin 2) F64)
        rw [← ha, h10]; exact (Matrix.eta_fin_two _).symm
      · have h11 : (1 + M 0 1 * M 1 0) * (M 0 0)⁻¹ = M 1 1 := by
          apply mul_left_cancel₀ ha
          have hinv := mul_inv_cancel₀ ha
          linear_combination (1 + M 0 1 * M 1 0) * hinv - hd + (M 0 1 * M 1 0) * two_eq_zero_F64
        refine ⟨Sum.inr (⟨M 0 0, hM 0 0, ha⟩, ⟨M 0 1, hM 0 1⟩, ⟨M 1 0, hM 1 0⟩), ?_⟩
        apply Subtype.ext; apply Subtype.ext
        show !![M 0 0, M 0 1; M 1 0, (1 + M 0 1 * M 1 0) * (M 0 0)⁻¹] = (M : Matrix (Fin 2) (Fin 2) F64)
        rw [h11]; exact (Matrix.eta_fin_two _).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, hNZ]
  ring

lemma card_G : Nat.card G = 262080 := by
  have heq : SL2Sub ⊤ = ⊤ := le_antisymm le_top fun _ _ _ _ => trivial
  have hcard : Nat.card (⊤ : Subfield F64) = 64 := by
    rw [← card_F64]; exact Nat.card_congr Subfield.topEquiv.toEquiv
  rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, ← heq, card_SL2Sub, hcard]

def diagHom : F64ˣ →* G where
  toFun u := ⟨!![(u : F64), 0; 0, (u⁻¹ : F64ˣ)], by rw [Matrix.det_fin_two]; simp⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' u v := Subtype.ext (by
    change !![((u * v : F64ˣ) : F64), 0; 0, (((u * v)⁻¹ : F64ˣ) : F64)] =
      !![(u : F64), 0; 0, (u⁻¹ : F64ˣ)] * !![(v : F64), 0; 0, (v⁻¹ : F64ˣ)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

lemma diagHom_val (u : F64ˣ) :
    (diagHom u : Matrix (Fin 2) (Fin 2) F64) = !![(u : F64), 0; 0, (u⁻¹ : F64ˣ)] := rfl

def τ : G := ⟨!![(0 : F64), 1; 1, 0], by rw [Matrix.det_fin_two]; simp [CharTwo.neg_eq]⟩

def antiMat (u : F64ˣ) : G := diagHom u * τ

lemma τ_sq : τ * τ = 1 := Subtype.ext (by
  rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
  fin_cases i <;> fin_cases j <;> simp [τ, Matrix.mul_apply, Fin.sum_univ_two])

lemma τ_inv : τ⁻¹ = τ := mul_left_cancel (a := τ) (by rw [mul_inv_cancel, τ_sq])

lemma τ_mul_diagHom (u : F64ˣ) : τ * diagHom u = diagHom u⁻¹ * τ := Subtype.ext (by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, diagHom_val, diagHom_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [τ, Matrix.mul_apply, Fin.sum_univ_two])

lemma antiMat_entry (u : F64ˣ) :
    (antiMat u : Matrix (Fin 2) (Fin 2) F64) = !![0, (u : F64); (u⁻¹ : F64ˣ), 0] := by
  rw [antiMat, Matrix.SpecialLinearGroup.coe_mul, diagHom_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [τ, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagHom_ne_antiMat (u v : F64ˣ) : diagHom u ≠ antiMat v := fun h => by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [diagHom_val, antiMat_entry] at h00; simp at h00

lemma diagHom_inj : Function.Injective diagHom := fun u v h => by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [diagHom_val, diagHom_val] at h00; exact Units.ext (by simpa using h00)

def monomialSubgroup (U : Subgroup F64ˣ) : Subgroup G where
  carrier := {M : G | ∃ u ∈ U, M = diagHom u ∨ M = antiMat u}
  one_mem' := ⟨1, U.one_mem, Or.inl (map_one diagHom).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl | rfl⟩ ⟨v, hv, rfl | rfl⟩
    · exact ⟨u * v, U.mul_mem hu hv, Or.inl (map_mul diagHom u v).symm⟩
    · exact ⟨u * v, U.mul_mem hu hv, Or.inr (by simp [antiMat, ← mul_assoc, ← map_mul])⟩
    · exact ⟨u * v⁻¹, U.mul_mem hu (U.inv_mem hv),
        Or.inr (by rw [antiMat, antiMat, mul_assoc, τ_mul_diagHom, ← mul_assoc, ← map_mul])⟩
    · exact ⟨u * v⁻¹, U.mul_mem hu (U.inv_mem hv), Or.inl (by
        rw [antiMat, antiMat, mul_assoc, ← mul_assoc τ (diagHom v), τ_mul_diagHom,
          mul_assoc (diagHom v⁻¹), τ_sq, mul_one, ← map_mul])⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl | rfl⟩
    · exact ⟨u⁻¹, U.inv_mem hu, Or.inl (map_inv diagHom u).symm⟩
    · exact ⟨u, hu, Or.inr (by rw [antiMat, _root_.mul_inv_rev, τ_inv, ← map_inv, τ_mul_diagHom, inv_inv])⟩

lemma card_monomialSubgroup (U : Subgroup F64ˣ) :
    Nat.card (monomialSubgroup U) = 2 * Nat.card U := by
  let f : Bool × U → monomialSubgroup U := fun p => match p with
    | (false, u) => ⟨diagHom u.val, u.val, u.prop, Or.inl rfl⟩
    | (true, u) => ⟨antiMat u.val, u.val, u.prop, Or.inr rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b1, u1⟩ ⟨b2, u2⟩ h
      have hv : (f (b1, u1)).val = (f (b2, u2)).val := congrArg Subtype.val h
      cases b1 <;> cases b2 <;> simp only [f] at hv
      · exact Prod.ext rfl (Subtype.ext (diagHom_inj hv))
      · exact absurd hv (diagHom_ne_antiMat _ _)
      · exact absurd hv.symm (diagHom_ne_antiMat _ _)
      · exact Prod.ext rfl (Subtype.ext (diagHom_inj (mul_right_cancel hv)))
    · rintro ⟨M, u, hu, rfl | rfl⟩
      · exact ⟨(false, ⟨u, hu⟩), rfl⟩
      · exact ⟨(true, ⟨u, hu⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  let _ : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card]

def H : Subgroup G := monomialSubgroup (unitSubgroup 3)
def D18 : Subgroup G := monomialSubgroup (unitSubgroup 9)
def D42 : Subgroup G := monomialSubgroup (unitSubgroup 21)
def D126 : Subgroup G := monomialSubgroup ⊤
def SL2F4 : Subgroup G := SL2Sub (fixedSubfield 2)

lemma card_H : Nat.card H = 6 := by rw [H, card_monomialSubgroup, card_unitSubgroup (by norm_num)]
lemma card_D18 : Nat.card D18 = 18 := by rw [D18, card_monomialSubgroup, card_unitSubgroup (by norm_num)]
lemma card_D42 : Nat.card D42 = 42 := by rw [D42, card_monomialSubgroup, card_unitSubgroup (by norm_num)]
lemma card_D126 : Nat.card D126 = 126 := by
  rw [D126, card_monomialSubgroup, Nat.card_congr Subgroup.topEquiv.toEquiv, card_F64_units]
lemma card_SL2F4 : Nat.card SL2F4 = 60 := by
  rw [SL2F4, card_SL2Sub, card_fixedSubfield (by norm_num)]; norm_num

def frob8Hom : G →* G where
  toFun M := ⟨Matrix.of fun i j => (M i j) ^ 8, by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]
    have h := congrArg (· ^ 8) (det_eq_one_char2 M)
    rw [add_pow_eight_F64, mul_pow, mul_pow, one_pow] at h
    exact h⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' A B := Subtype.ext (by
    change Matrix.of (fun i j => ((A * B : G) i j) ^ 8) =
      Matrix.of (fun i j => (A i j) ^ 8) * Matrix.of (fun i j => (B i j) ^ 8)
    ext i j; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      add_pow_eight_F64, mul_pow])

lemma frob8Hom_apply (M : G) (i j : Fin 2) : (frob8Hom M) i j = (M i j) ^ 8 := rfl

def SU2F8 : Subgroup G where
  carrier := {M : G | M 1 1 = M 0 0 ^ 8 ∧ M 1 0 = M 0 1 ^ 8}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩ <;> (
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ha1, ha2, hb1, hb2, add_pow_eight_F64, mul_pow, ← pow_mul]
      rw [show 8 * 8 = 64 by norm_num, pow_64_F64]; ring)
  inv_mem' := by
    rintro A ⟨ha1, ha2⟩
    exact ⟨by rw [inv_entry_11, inv_entry_00, ha1, ← pow_mul, pow_64_F64],
           by rw [inv_entry_10, inv_entry_01, ha2]⟩

lemma mem_SU2F8_iff_frob8 (M : G) : M ∈ SU2F8 ↔ frob8Hom M = τ * M * τ := by
  have hτMτ : ∀ i j, (τ * M * τ) i j = M (1 - i) (1 - j) := fun i j => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [τ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  constructor
  · rintro ⟨h1, h2⟩
    apply Subtype.ext; ext i j
    change (frob8Hom M) i j = (τ * M * τ) i j
    rw [frob8Hom_apply, hτMτ]
    fin_cases i <;> fin_cases j <;> simp [h1, h2, ← pow_mul, pow_64_F64]
  · intro h
    have h00 : (frob8Hom M) 0 0 = (τ * M * τ) 0 0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    have h01 : (frob8Hom M) 0 1 = (τ * M * τ) 0 1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    rw [frob8Hom_apply, hτMτ] at h00 h01
    exact ⟨h00.symm, h01.symm⟩

lemma card_SU2F8 : Nat.card SU2F8 = 504 := by
  let Q : G := ⟨!![(ω : F64) ^ 2, 1; (ω : F64), 1], by
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add]; simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul]
    linear_combination ω_sq_add_ω_add_one - two_eq_zero_F64⟩
  have hω3 : (ω : F64) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, ω_pow_three, Units.val_one]
  have hfQ : frob8Hom Q = τ * Q := Subtype.ext (by
    ext i j; change (frob8Hom Q) i j = (τ * Q) i j
    rw [frob8Hom_apply, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [Q, τ, Matrix.mul_apply, Fin.sum_univ_two]
    · calc ((ω : F64) ^ 2) ^ 8 = ((ω : F64) ^ 3) ^ 5 * (ω : F64) := by ring
        _ = (ω : F64) := by rw [hω3, one_pow, one_mul]
    · calc (ω : F64) ^ 8 = ((ω : F64) ^ 3) ^ 2 * (ω : F64) ^ 2 := by ring
        _ = (ω : F64) ^ 2 := by rw [hω3, one_pow, one_mul])
  have hconj : (SL2Sub (fixedSubfield 3)).map (MulAut.conj Q).toMonoidHom = SU2F8 := by
    ext X
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨M, hM, rfl⟩
      have hfM : frob8Hom M = M := Subtype.ext (by ext i j; exact hM i j)
      rw [mem_SU2F8_iff_frob8, map_mul, map_mul, map_inv, hfQ, hfM, _root_.mul_inv_rev, τ_inv]
      group
    · intro hX
      refine ⟨Q⁻¹ * X * Q, ?_, by group⟩
      have hfX : frob8Hom X = τ * X * τ := (mem_SU2F8_iff_frob8 X).mp hX
      have hfM : frob8Hom (Q⁻¹ * X * Q) = Q⁻¹ * X * Q := by
        rw [map_mul, map_mul, map_inv, hfQ, hfX, _root_.mul_inv_rev, τ_inv]
        calc Q⁻¹ * τ * (τ * X * τ) * (τ * Q) = Q⁻¹ * (τ * τ) * X * (τ * τ) * Q := by group
          _ = Q⁻¹ * X * Q := by rw [τ_sq]; group
      intro i j; exact congrFun (congrFun (congrArg Subtype.val hfM) i) j
  have e : SL2Sub (fixedSubfield 3) ≃ SU2F8 :=
    { toFun := fun M => ⟨Q * M.val * Q⁻¹, by rw [← hconj]; exact ⟨M.val, M.prop, rfl⟩⟩
      invFun := fun X => ⟨Q⁻¹ * X.val * Q, by
        have hX' : X.val ∈ (SL2Sub (fixedSubfield 3)).map (MulAut.conj Q).toMonoidHom := by
          rw [hconj]; exact X.prop
        rcases hX' with ⟨M, hM, hMX⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hMX
        have : M = Q⁻¹ * X.val * Q := by rw [← hMX]; group
        rwa [← this]⟩
      left_inv := fun M => Subtype.ext (by group)
      right_inv := fun X => Subtype.ext (by group) }
  rw [← Nat.card_congr e, card_SL2Sub, card_fixedSubfield (by norm_num)]; norm_num

/-! ### Section 3: Centralizers, T.I. property, and Normalizer bounds -/

def C (M : G) : Subgroup G where
  carrier := {X : G | X * M = M * X}
  one_mem' := by simp
  mul_mem' := fun {A B} hA hB => by
    show A * B * M = M * (A * B)
    rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
  inv_mem' := fun {A} hA => by
    show A⁻¹ * M = M * A⁻¹
    calc A⁻¹ * M = A⁻¹ * (M * A) * A⁻¹ := by group
      _ = A⁻¹ * (A * M) * A⁻¹ := by rw [← hA]
      _ = M * A⁻¹ := by group

lemma mem_C_iff_linear {M X : G} (hM : M ≠ 1) :
    X ∈ C M ↔ ∃ r s : F64,
      (X : Matrix (Fin 2) (Fin 2) F64) =
        r • (1 : Matrix (Fin 2) (Fin 2) F64) + s • (M : Matrix (Fin 2) (Fin 2) F64) := by
  constructor
  · intro hX
    have hcomm : (X : Matrix (Fin 2) (Fin 2) F64) * M = M * X := by
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val hX
    have h00 : X 0 1 * M 1 0 = M 0 1 * X 1 0 := by
      have := congrFun (congrFun hcomm 0) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this
    have h01 : X 0 0 * M 0 1 + X 0 1 * M 1 1 = M 0 0 * X 0 1 + M 0 1 * X 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 1
    have h10 : X 1 0 * M 0 0 + X 1 1 * M 1 0 = M 1 0 * X 0 0 + M 1 1 * X 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 1) 0
    by_cases hb : M 0 1 ≠ 0
    · refine ⟨X 0 0 + X 0 1 * (M 0 1)⁻¹ * M 0 0, X 0 1 * (M 0 1)⁻¹, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · linear_combination -(X 0 1 * (M 0 1)⁻¹ * M 0 0) * two_eq_zero_F64
      · rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      · apply mul_left_cancel₀ hb
        have hinv := mul_inv_cancel₀ hb
        linear_combination -h00 - X 0 1 * M 1 0 * hinv
      · apply mul_left_cancel₀ hb
        have hinv := mul_inv_cancel₀ hb
        linear_combination -h01 - X 0 1 * (M 0 0 + M 1 1) * hinv - (X 0 1 * M 0 0) * two_eq_zero_F64
    · push Not at hb
      by_cases hc : M 1 0 ≠ 0
      · refine ⟨X 0 0 + X 1 0 * (M 1 0)⁻¹ * M 0 0, X 1 0 * (M 1 0)⁻¹, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb]
        · linear_combination -(X 1 0 * (M 1 0)⁻¹ * M 0 0) * two_eq_zero_F64
        · rw [hb, zero_mul] at h00; exact (mul_eq_zero.mp h00).resolve_right hc
        · rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
        · apply mul_left_cancel₀ hc
          have hinv := mul_inv_cancel₀ hc
          linear_combination h10 - X 1 0 * (M 0 0 + M 1 1) * hinv - (X 1 0 * M 0 0) * two_eq_zero_F64
      · push Not at hc
        have ht : M 0 0 + M 1 1 ≠ 0 := fun ht0 => hM (eq_one_of_scalar (r := M 0 0) (by
          have h11 := (eq_of_add_eq_zero_F64 ht0).symm
          ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, h11]))
        have hx01 : X 0 1 = 0 := by
          rw [hb, mul_zero, zero_mul, zero_add, add_zero] at h01
          exact (mul_eq_zero.mp (by linear_combination -h01 + X 0 1 * M 1 1 * two_eq_zero_F64 :
            X 0 1 * (M 0 0 + M 1 1) = 0)).resolve_right ht
        have hx10 : X 1 0 = 0 := by
          rw [hc, mul_zero, zero_mul, zero_add, add_zero] at h10
          exact (mul_eq_zero.mp (by linear_combination h10 + M 1 1 * X 1 0 * two_eq_zero_F64 :
            X 1 0 * (M 0 0 + M 1 1) = 0)).resolve_right ht
        let s := (X 0 0 + X 1 1) * (M 0 0 + M 1 1)⁻¹
        refine ⟨X 0 0 + s * M 0 0, s, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hx01, hx10]
        · linear_combination -(s * M 0 0) * two_eq_zero_F64
        · have hinv : s * (M 0 0 + M 1 1) = X 0 0 + X 1 1 := by
            simp only [s, mul_assoc, inv_mul_cancel₀ ht, mul_one]
          linear_combination -hinv - X 0 0 * two_eq_zero_F64
  · rintro ⟨r, s, hX⟩
    exact Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul, hX, add_mul, mul_add])

lemma C_comm {M : G} (hM : M ≠ 1) {X Y : G} (hX : X ∈ C M) (hY : Y ∈ C M) : X * Y = Y * X := by
  obtain ⟨r1, s1, h1⟩ := (mem_C_iff_linear hM).mp hX
  obtain ⟨r2, s2, h2⟩ := (mem_C_iff_linear hM).mp hY
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h1, h2]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
  rw [mul_comm r1 r2, mul_comm s1 s2, mul_comm r1 s2, mul_comm s1 r2]; abel

lemma C_eq_of_mem {M N : G} (hM : M ≠ 1) (hN : N ≠ 1) (hNM : N ∈ C M) : C N = C M := by
  ext X; exact ⟨fun hX => C_comm hN hX hNM.symm, fun hX => C_comm hM hX hNM⟩

lemma det_linear_F64 (M : G) (r s : F64) :
    Matrix.det (r • (1 : Matrix (Fin 2) (Fin 2) F64) + s • (M : Matrix (Fin 2) (Fin 2) F64)) =
      r ^ 2 + tr M * r * s + s ^ 2 := by
  rw [Matrix.det_fin_two, CharTwo.sub_eq_add]; simp [tr]
  linear_combination s ^ 2 * det_eq_one_char2 M

def C_equiv_quad {M : G} (hM : M ≠ 1) :
    C M ≃ {p : F64 × F64 // p.1 ^ 2 + tr M * p.1 * p.2 + p.2 ^ 2 = 1} := by
  let invF : {p : F64 × F64 // p.1 ^ 2 + tr M * p.1 * p.2 + p.2 ^ 2 = 1} → C M := fun p =>
    ⟨⟨p.val.1 • (1 : Matrix (Fin 2) (Fin 2) F64) + p.val.2 • (M : Matrix (Fin 2) (Fin 2) F64), by
        rw [det_linear_F64]; exact p.prop⟩,
      (mem_C_iff_linear hM).mpr ⟨p.val.1, p.val.2, rfl⟩⟩
  have hbij : Function.Bijective invF := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r1, s1⟩, _⟩ ⟨⟨r2, s2⟩, _⟩ h
      have h' : r1 • (1 : Matrix (Fin 2) (Fin 2) F64) + s1 • (M : Matrix (Fin 2) (Fin 2) F64) =
                r2 • (1 : Matrix (Fin 2) (Fin 2) F64) + s2 • (M : Matrix (Fin 2) (Fin 2) F64) :=
        congrArg (fun x => (x.val : Matrix (Fin 2) (Fin 2) F64)) h
      have hmat : (r1 + r2) • (1 : Matrix (Fin 2) (Fin 2) F64) +
          (s1 + s2) • (M : Matrix (Fin 2) (Fin 2) F64) = 0 := by
        ext i j; have hij := congrFun (congrFun h' i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        linear_combination hij + (r2 * (1 : Matrix (Fin 2) (Fin 2) F64) i j +
          s2 * (M : Matrix (Fin 2) (Fin 2) F64) i j) * two_eq_zero_F64
      obtain ⟨hr, hs⟩ := linear_indep_one_M hM hmat
      exact Subtype.ext (Prod.ext (eq_of_add_eq_zero_F64 hr) (eq_of_add_eq_zero_F64 hs))
    · rintro ⟨X, hX⟩
      obtain ⟨r, s, hrs⟩ := (mem_C_iff_linear hM).mp hX
      exact ⟨⟨(r, s), by rw [← det_linear_F64 M r s, ← hrs]; exact X.prop⟩,
        Subtype.ext (Subtype.ext hrs.symm)⟩
  exact (Equiv.ofBijective invF hbij).symm

lemma card_roots_add_card_C_eq_65 {M : G} (hM : M ≠ 1) :
    Nat.card {u : F64 // u ^ 2 + tr M * u + 1 = 0} + Nat.card (C M) = 65 := by
  rw [Nat.card_congr (C_equiv_quad hM)]
  let Q : F64 × F64 → F64 := fun p => p.1 ^ 2 + tr M * p.1 * p.2 + p.2 ^ 2
  let P0 := {p : F64 × F64 // p ≠ (0, 0)}
  let R := {u : F64 // u ^ 2 + tr M * u + 1 = 0}
  let S := {p : F64 × F64 // Q p = 1}
  have hQscale : ∀ (l : F64) (p : F64 × F64), Q (l * p.1, l * p.2) = l ^ 2 * Q p := fun l p => by
    simp only [Q]; ring
  have hsqrt_sq : ∀ x : F64, (x ^ 32) ^ 2 = x := fun x => by
    rw [← pow_mul, show 32 * 2 = 64 by norm_num, pow_64_F64]
  let e : P0 ≃ (R ⊕ S) × F64ˣ :=
    { toFun := fun ⟨p, hp⟩ =>
        if hq : Q p = 0 then
          have hs : p.2 ≠ 0 := fun hs0 => by
            have hr2 : p.1 ^ 2 = 0 := by simpa [Q, hs0] using hq
            exact hp (Prod.ext (eq_zero_of_pow_eq_zero hr2) hs0)
          (Sum.inl ⟨p.1 * p.2⁻¹, by
            have : (p.1 * p.2⁻¹) ^ 2 + tr M * (p.1 * p.2⁻¹) + 1 = Q p * (p.2⁻¹) ^ 2 := by
              simp only [Q]; field_simp [hs]
            rw [this, hq, zero_mul]⟩, Units.mk0 p.2 hs)
        else
          let l := Units.mk0 ((Q p) ^ 32) (pow_ne_zero 32 hq)
          (Sum.inr ⟨((l⁻¹ : F64ˣ) * p.1, (l⁻¹ : F64ˣ) * p.2), by
            rw [hQscale, ← hsqrt_sq (Q p), show (Q p ^ 32) = (l : F64) from rfl,
              ← mul_pow, Units.inv_mul, one_pow]⟩, l)
      invFun := fun ⟨x, l⟩ => match x with
        | Sum.inl u => ⟨(u.val * l, l), fun h => Units.ne_zero l (congrArg Prod.snd h)⟩
        | Sum.inr p => ⟨(l * p.val.1, l * p.val.2), fun h => by
            have h1 := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (Units.ne_zero l)
            have h2 := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left (Units.ne_zero l)
            have := p.prop; simp [Q, h1, h2] at this⟩
      left_inv := fun ⟨⟨r, s⟩, hp⟩ => by
        by_cases hq : Q (r, s) = 0
        · have hs : s ≠ 0 := fun hs0 => by
            have hr2 : r ^ 2 = 0 := by
              dsimp only [Q] at hq
              rw [hs0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, add_zero] at hq
              exact hq
            exact hp (Prod.ext (eq_zero_of_pow_eq_zero hr2) hs0)
          simp only [hq, dite_true, Units.val_mk0, inv_mul_cancel_right₀ hs]
        · simp only [hq, dite_false, Units.val_inv_eq_inv_val, Units.val_mk0]
          have hl : Q (r, s) ^ 32 ≠ 0 := pow_ne_zero 32 hq
          apply Subtype.ext; apply Prod.ext <;> simp [← mul_assoc, mul_inv_cancel₀ hl]
      right_inv := fun ⟨x, l⟩ => by
        rcases x with ⟨u, hu⟩ | ⟨⟨r, s⟩, hp⟩
        · have hq0 : Q (u * l, l) = 0 := by
            have : Q (u * l, l) = (l : F64) ^ 2 * (u ^ 2 + tr M * u + 1) := by simp only [Q]; ring
            rw [this, hu, mul_zero]
          simp only [hq0, dite_true, mul_inv_cancel_right₀ (Units.ne_zero l), Units.mk0_val]
        · have hQl : Q ((l : F64) * r, (l : F64) * s) = (l : F64) ^ 2 := by
            rw [hQscale (l : F64) (r, s), hp, mul_one]
          have hqne : Q ((l : F64) * r, (l : F64) * s) ≠ 0 := by rw [hQl]; exact pow_ne_zero 2 (Units.ne_zero l)
          have hl32 : Q ((l : F64) * r, (l : F64) * s) ^ 32 = (l : F64) := by
            rw [hQl, ← pow_mul, show 2 * 32 = 64 by norm_num, pow_64_F64]
          simp only [hqne, dite_false]
          apply Prod.ext
          · apply congrArg Sum.inr; apply Subtype.ext; apply Prod.ext <;>
              simp only [Units.val_inv_eq_inv_val, Units.val_mk0, hl32, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero l), one_mul]
          · exact Units.ext hl32 }
  have hP0 : Nat.card P0 = 4095 := by
    let _ : Fintype F64 := Fintype.ofFinite F64
    let _ : Fintype P0 := Fintype.ofFinite P0
    have eopt : Option P0 ≃ F64 × F64 :=
      { toFun := fun o => match o with | none => (0, 0) | some x => x.val
        invFun := fun p => if h : p = (0, 0) then none else some ⟨p, h⟩
        left_inv := fun o => by cases o with | none => simp | some x => simp [x.prop]
        right_inv := fun p => by by_cases h : p = (0, 0) <;> simp [h] }
    have hc := Fintype.card_congr eopt
    rw [Fintype.card_option, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, card_F64] at hc
    omega
  have hprod : Nat.card P0 = (Nat.card R + Nat.card S) * 63 := by
    rw [Nat.card_congr e]
    let _ : Fintype R := Fintype.ofFinite R
    let _ : Fintype S := Fintype.ofFinite S
    let _ : Fintype F64ˣ := Fintype.ofFinite F64ˣ
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_F64_units]
  change Nat.card R + Nat.card S = 65
  omega

lemma card_C_unipotent {M : G} (hM : M ≠ 1) (ht : tr M = 0) : Nat.card (C M) = 64 := by
  have hsum := card_roots_add_card_C_eq_65 hM
  have hR : Nat.card {u : F64 // u ^ 2 + tr M * u + 1 = 0} = 1 := by
    have e : {u : F64 // u ^ 2 + tr M * u + 1 = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨1, by rw [ht, zero_mul, add_zero, one_pow, CharTwo.add_self_eq_zero]⟩
        left_inv := fun ⟨u, hu⟩ => Subtype.ext (by
          rw [ht, zero_mul, add_zero] at hu
          exact (eq_of_add_eq_zero_F64 (eq_zero_of_pow_eq_zero (by rwa [add_sq_F64, one_pow]))).symm)
        right_inv := fun () => rfl }
    rw [Nat.card_congr e]; simp
  omega

lemma card_C_cases {M : G} (hM : M ≠ 1) :
    (tr M = 0 ∧ Nat.card (C M) = 64) ∨
    (tr M ≠ 0 ∧ (Nat.card (C M) = 63 ∨ Nat.card (C M) = 65)) := by
  by_cases ht : tr M = 0
  · exact Or.inl ⟨ht, card_C_unipotent hM ht⟩
  · right; refine ⟨ht, ?_⟩
    have hsum := card_roots_add_card_C_eq_65 hM
    by_cases hs : ∃ u : F64, u ^ 2 + tr M * u + 1 = 0
    · obtain ⟨u, hu⟩ := hs
      have hu0 : u ≠ 0 := fun h0 => by rw [h0] at hu; norm_num at hu
      have huinv : u + u⁻¹ = tr M := mul_left_cancel₀ hu0 (by
        have hinv := mul_inv_cancel₀ hu0
        linear_combination hu + hinv - u * tr M * two_eq_zero_F64)
      have hne : u ≠ u⁻¹ := fun h => ht (by rw [← huinv, ← h, CharTwo.add_self_eq_zero])
      have hfac : ∀ x : F64, x ^ 2 + tr M * x + 1 = (x + u) * (x + u⁻¹) := fun x => by
        rw [← huinv]; have hinv := mul_inv_cancel₀ hu0; linear_combination -hinv
      have hR : Nat.card {x : F64 // x ^ 2 + tr M * x + 1 = 0} = 2 := by
        let e : Bool ≃ {x : F64 // x ^ 2 + tr M * x + 1 = 0} :=
          { toFun := fun b => if b then ⟨u⁻¹, by rw [hfac, CharTwo.add_self_eq_zero, mul_zero]⟩
              else ⟨u, hu⟩
            invFun := fun x => x.val != u
            left_inv := fun b => by cases b <;> simp [hne.symm]
            right_inv := fun ⟨x, hx⟩ => by
              rw [hfac] at hx
              rcases mul_eq_zero.mp hx with h1 | h2
              · have hx1 := eq_of_add_eq_zero_F64 h1; simp [hx1]
              · have hx2 := eq_of_add_eq_zero_F64 h2; simp [hx2, hne.symm] }
        rw [← Nat.card_congr e]; simp
      left; omega
    · push Not at hs
      have _ : IsEmpty {x : F64 // x ^ 2 + tr M * x + 1 = 0} := ⟨fun ⟨x, hx⟩ => hs x hx⟩
      simp only [Nat.card_of_isEmpty, zero_add] at hsum
      right; omega

lemma tr_eq_zero_of_mem_C_unipotent {M X : G} (hM : M ≠ 1) (ht : tr M = 0) (hX : X ∈ C M) :
    tr X = 0 := by
  obtain ⟨r, s, hX⟩ := (mem_C_iff_linear hM).mp hX
  have h00 : X 0 0 = r + s * M 0 0 := by simpa using congrFun (congrFun hX 0) 0
  have h11 : X 1 1 = r + s * M 1 1 := by simpa using congrFun (congrFun hX 1) 1
  simp only [tr, h00, h11]
  have htrM : M 0 0 + M 1 1 = 0 := ht
  linear_combination s * htrM + r * two_eq_zero_F64

lemma conj_C (X M : G) : (C M).map (MulAut.conj X).toMonoidHom = C (X * M * X⁻¹) := by
  ext Y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    show X * Z * X⁻¹ * (X * M * X⁻¹) = X * M * X⁻¹ * (X * Z * X⁻¹)
    calc X * Z * X⁻¹ * (X * M * X⁻¹) = X * (Z * M) * X⁻¹ := by group
      _ = X * (M * Z) * X⁻¹ := by rw [show Z * M = M * Z from hZ]
      _ = X * M * X⁻¹ * (X * Z * X⁻¹) := by group
  · intro hY
    refine ⟨X⁻¹ * Y * X, ?_, by group⟩
    show X⁻¹ * Y * X * M = M * (X⁻¹ * Y * X)
    calc X⁻¹ * Y * X * M = X⁻¹ * (Y * (X * M * X⁻¹)) * X := by group
      _ = X⁻¹ * (X * M * X⁻¹ * Y) * X := by rw [show Y * (X * M * X⁻¹) = X * M * X⁻¹ * Y from hY]
      _ = M * (X⁻¹ * Y * X) := by group

lemma mem_normalizer_C_of_mem_normalizer_inf {K : Subgroup G} {M X : G}
    (hM : M ≠ 1) (hMK : M ∈ K) (hX : X ∈ normG (K ⊓ C M)) : X ∈ normG (C M) := by
  have hconjM : X * M * X⁻¹ ∈ K ⊓ C M := (Subgroup.mem_normalizer_iff.mp hX M).mp ⟨hMK, rfl⟩
  have hne : X * M * X⁻¹ ≠ 1 := fun h0 => hM (by
    calc M = X⁻¹ * (X * M * X⁻¹) * X := by group
      _ = 1 := by rw [h0]; group)
  have hCeq : C (X * M * X⁻¹) = C M := C_eq_of_mem hM hne hconjM.2
  rw [Subgroup.mem_normalizer_iff]
  intro Y
  have h1 : X * Y * X⁻¹ ∈ C (X * M * X⁻¹) ↔ Y ∈ C M := by
    rw [← conj_C]; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨Z, hZ, hZY⟩ => by
      have : Z = Y := by
        calc Z = X⁻¹ * (X * Z * X⁻¹) * X := by group
          _ = X⁻¹ * (X * Y * X⁻¹) * X := by rw [hZY]
          _ = Y := by group
      rwa [← this], fun hY => ⟨Y, hY, rfl⟩⟩
  rw [hCeq] at h1; exact h1.symm

lemma conj_mem_pair_of_tr_ne_zero {M X : G} (hM : M ≠ 1) (ht : tr M ≠ 0)
    (hX : X ∈ normG (C M)) : X * M * X⁻¹ = M ∨ X * M * X⁻¹ = M⁻¹ := by
  have hmem : X * M * X⁻¹ ∈ C M := (Subgroup.mem_normalizer_iff.mp hX M).mp rfl
  obtain ⟨r, s, hrs⟩ := (mem_C_iff_linear hM).mp hmem
  have htr : tr (X * M * X⁻¹) = s * tr M := by
    have h00 : (X * M * X⁻¹) 0 0 = r + s * M 0 0 := by simpa using congrFun (congrFun hrs 0) 0
    have h11 : (X * M * X⁻¹) 1 1 = r + s * M 1 1 := by simpa using congrFun (congrFun hrs 1) 1
    simp only [tr, h00, h11]; linear_combination r * two_eq_zero_F64
  rw [tr_conj] at htr
  have hs : s = 1 := mul_right_cancel₀ ht (by rw [← htr, one_mul])
  have hdet : r ^ 2 + tr M * r * s + s ^ 2 = 1 := by
    rw [← det_linear_F64 M r s, ← hrs]; exact (X * M * X⁻¹).prop
  rw [hs, mul_one, one_pow] at hdet
  rcases mul_eq_zero.mp (by linear_combination hdet : r * (r + tr M) = 0) with rfl | hrt
  · left; exact Subtype.ext (by rw [hrs, hs, zero_smul, one_smul, zero_add])
  · right
    have hr := eq_of_add_eq_zero_F64 hrt
    have hMinv : ((M⁻¹ : G) : Matrix (Fin 2) (Fin 2) F64) =
        tr M • (1 : Matrix (Fin 2) (Fin 2) F64) + (M : Matrix (Fin 2) (Fin 2) F64) := by
      ext i j
      match i, j with
      | 0, 0 => simp [tr, inv_entry_00]; linear_combination -M 0 0 * two_eq_zero_F64
      | 0, 1 => simp [inv_entry_01]
      | 1, 0 => simp [inv_entry_10]
      | 1, 1 => simp [tr, inv_entry_11]; linear_combination -M 1 1 * two_eq_zero_F64
    exact Subtype.ext (by rw [hrs, hr, hs, one_smul, hMinv])

lemma normalizer_inf_card_le_two_mul {K : Subgroup G} {M : G}
    (hM : M ≠ 1) (hMK : M ∈ K) (ht : tr M ≠ 0) :
    Nat.card (normG (K ⊓ C M) ⊓ K : Subgroup G) = Nat.card (K ⊓ C M : Subgroup G) ∨
    Nat.card (normG (K ⊓ C M) ⊓ K : Subgroup G) = 2 * Nat.card (K ⊓ C M : Subgroup G) := by
  let A : Subgroup G := K ⊓ C M
  let N : Subgroup G := normG A ⊓ K
  change Nat.card N = Nat.card A ∨ Nat.card N = 2 * Nat.card A
  have hAN : A ≤ N := fun x hx => ⟨Subgroup.le_normalizer hx, hx.1⟩
  have hdvd : Nat.card A ∣ Nat.card N := Subgroup.card_dvd_of_le hAN
  have hmemA : ∀ X : N, X.val ∈ A ↔ (X : G) * M * (X : G)⁻¹ = M := fun X =>
    ⟨fun h => by calc (X : G) * M * (X : G)⁻¹ = M * (X : G) * (X : G)⁻¹ := by rw [h.2]
                   _ = M := by group,
     fun h => ⟨X.prop.2, by
       show (X : G) * M = M * (X : G)
       calc (X : G) * M = (X : G) * M * (X : G)⁻¹ * (X : G) := by group
         _ = M * (X : G) := by rw [h]⟩⟩
  have hle2 : Nat.card N ≤ 2 * Nat.card A := by
    by_cases hex : ∃ Y : N, Y.val ∉ A
    · obtain ⟨Y, hYA⟩ := hex
      have hYinv : (Y : G) * M * (Y : G)⁻¹ = M⁻¹ :=
        (conj_mem_pair_of_tr_ne_zero hM ht (mem_normalizer_C_of_mem_normalizer_inf hM hMK Y.prop.1)).resolve_left
          (mt (hmemA Y).mpr hYA)
      let f : N → Bool × A := fun X =>
        if h : X.val ∈ A then (false, ⟨X.val, h⟩)
        else (true, ⟨(Y⁻¹ * X : N).val, (hmemA (Y⁻¹ * X)).mpr (by
          have hXinv : (X : G) * M * (X : G)⁻¹ = M⁻¹ :=
            (conj_mem_pair_of_tr_ne_zero hM ht (mem_normalizer_C_of_mem_normalizer_inf hM hMK X.prop.1)).resolve_left
              (mt (hmemA X).mpr h)
          have hYM : (Y : G) * M = M⁻¹ * (Y : G) := by
            calc (Y : G) * M = (Y : G) * M * (Y : G)⁻¹ * (Y : G) := by group
              _ = M⁻¹ * (Y : G) := by rw [hYinv]
          show ((Y : G)⁻¹ * (X : G)) * M * ((Y : G)⁻¹ * (X : G))⁻¹ = M
          calc (Y : G)⁻¹ * (X : G) * M * ((Y : G)⁻¹ * (X : G))⁻¹
              = (Y : G)⁻¹ * ((X : G) * M * (X : G)⁻¹) * (Y : G) := by group
            _ = (Y : G)⁻¹ * (M⁻¹ * (Y : G)) := by rw [hXinv, mul_assoc]
            _ = (Y : G)⁻¹ * ((Y : G) * M) := by rw [← hYM]
            _ = M := by group)⟩)
      have hinj : Function.Injective f := fun X1 X2 h => by
        by_cases h1 : X1.val ∈ A <;> by_cases h2 : X2.val ∈ A
        · simp only [f, h1, h2, dite_true, Prod.mk.injEq, true_and] at h
          exact Subtype.ext (Subtype.mk.inj h)
        · simp [f, h1, h2] at h
        · simp [f, h1, h2] at h
        · simp only [f, h1, h2, dite_false, Prod.mk.injEq, true_and] at h
          have hv : (Y : G)⁻¹ * (X1 : G) = (Y : G)⁻¹ * (X2 : G) := Subtype.mk.inj h
          exact Subtype.ext (mul_left_cancel hv)
      let _ : Fintype N := Fintype.ofFinite N
      let _ : Fintype A := Fintype.ofFinite A
      calc Nat.card N = Fintype.card N := Nat.card_eq_fintype_card
        _ ≤ Fintype.card (Bool × A) := Fintype.card_le_of_injective f hinj
        _ = 2 * Nat.card A := by rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card]
    · push Not at hex
      rw [le_antisymm (fun x hx => hex ⟨x, hx⟩) hAN]; omega
  obtain ⟨q, hq⟩ := hdvd
  have hApos : 0 < Nat.card A := Nat.card_pos
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hqle : q ≤ 2 := by nlinarith
  have hqpos : 0 < q := by nlinarith
  interval_cases q <;> omega

lemma card_filter_ne_one [Fintype G] (P : Subgroup G) :
    (Finset.univ.filter (fun x : G => x ∈ P ∧ x ≠ 1)).card = Nat.card P - 1 := by
  let _ : Fintype P := Fintype.ofFinite P
  have eP : {x : G // x ∈ P ∧ x ≠ 1} ≃ {x : P // x ≠ 1} :=
    { toFun := fun ⟨x, h1, h2⟩ => ⟨⟨x, h1⟩, fun h => h2 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, h1⟩, h2⟩ => ⟨x, h1, fun h => h2 (Subtype.ext h)⟩
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hopt : Option {x : P // x ≠ 1} ≃ P :=
    { toFun := fun o => match o with | none => 1 | some x => x.val
      invFun := fun x => if h : x = 1 then none else some ⟨x, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.prop]
      right_inv := fun x => by by_cases h : x = 1 <;> simp [h] }
  rw [← Fintype.card_subtype, Fintype.card_congr eP]
  have hc := Fintype.card_congr hopt
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card (α := P)] at hc
  omega

lemma normalizer_inf_unipotent_dvd {K : Subgroup G} {M : G}
    (hM : M ≠ 1) (hMK : M ∈ K) (ht : tr M = 0) :
    let A := K ⊓ C M
    let N := normG A ⊓ K
    (Nat.card N / Nat.card A) ∣ (Nat.card A - 1) ∧ (Nat.card N / Nat.card A) ∣ 63 := by
  intro A N
  have hAN : A ≤ N := fun x hx => ⟨Subgroup.le_normalizer hx, hx.1⟩
  have hAdvdN : Nat.card A ∣ Nat.card N := Subgroup.card_dvd_of_le hAN
  let q := Nat.card N / Nat.card A
  have hdvd_subset : ∀ (S : Finset G),
      (∀ x ∈ S, x ∈ C M ∧ x ≠ 1) →
      (∀ (g : N), ∀ x ∈ S, (g : G) * x * (g : G)⁻¹ ∈ S) → q ∣ S.card := by
    intro S hSC hScl
    let _ : MulAction N S :=
      { smul := fun g x => ⟨(g : G) * x.val * (g : G)⁻¹, hScl g x.val x.prop⟩
        one_smul := fun x => Subtype.ext (by show (1 : G) * x.val * (1 : G)⁻¹ = x.val; group)
        mul_smul := fun g1 g2 x => Subtype.ext (by
          show ((g1 : G) * (g2 : G)) * x.val * ((g1 : G) * (g2 : G))⁻¹ =
               (g1 : G) * ((g2 : G) * x.val * (g2 : G)⁻¹) * (g1 : G)⁻¹
          group) }
    have hstab : ∀ x : S, Nat.card (MulAction.stabilizer N x) = Nat.card A := fun x => by
      have hCx : C x.val = C M := C_eq_of_mem hM (hSC x.val x.prop).2 (hSC x.val x.prop).1
      exact Nat.card_congr
        { toFun := fun ⟨g, hg⟩ => ⟨g.val, g.prop.2, by
            rw [← hCx]
            have hgx : (g : G) * x.val * (g : G)⁻¹ = x.val := congrArg Subtype.val hg
            show (g : G) * x.val = x.val * (g : G)
            calc (g : G) * x.val = (g : G) * x.val * (g : G)⁻¹ * (g : G) := by group
              _ = x.val * (g : G) := by rw [hgx]⟩
          invFun := fun a => ⟨⟨a.val, hAN a.prop⟩, Subtype.ext (by
            have ha : a.val ∈ C x.val := by rw [hCx]; exact a.prop.2
            have ha' : a.val * x.val = x.val * a.val := ha
            show a.val * x.val * a.val⁻¹ = x.val
            rw [ha']; group)⟩
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    let _ : Fintype N := Fintype.ofFinite N
    let _ : Fintype S := Fintype.ofFinite S
    let _ : Fintype (Quotient (MulAction.orbitRel N S)) := Fintype.ofFinite _
    have horb : ∀ x : S, Nat.card (MulAction.orbit N x) = q := fun x => by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N x
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit N x),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer N x), hstab x,
        ← Nat.card_eq_fintype_card (α := N)] at hmul
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans (Nat.div_mul_cancel hAdvdN).symm)
    have hsum : S.card = ∑ o : Quotient (MulAction.orbitRel N S),
        (Finset.univ.filter (fun x : S => Quotient.mk (MulAction.orbitRel N S) x = o)).card := by
      rw [← Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hfib : ∀ o : Quotient (MulAction.orbitRel N S),
        (Finset.univ.filter (fun x : S => Quotient.mk (MulAction.orbitRel N S) x = o)).card = q := fun o => by
      induction o using Quotient.ind with
      | _ x =>
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact (Nat.card_congr
          { toFun := fun ⟨y, hy⟩ => ⟨y, Quotient.exact hy⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, Quotient.sound hy⟩
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }).trans (horb x)
    rw [hsum, Finset.sum_congr rfl (fun o _ => hfib o), Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left q _
  let _ : Fintype G := Fintype.ofFinite G
  have hconj_ne1 : ∀ (g x : G), x ≠ 1 → g * x * g⁻¹ ≠ 1 := fun g x hx h0 => hx (by
    calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = 1 := by rw [h0]; group)
  have h1 := hdvd_subset (Finset.univ.filter (fun x : G => x ∈ A ∧ x ≠ 1))
    (fun x hx => ⟨(Finset.mem_filter.mp hx).2.1.2, (Finset.mem_filter.mp hx).2.2⟩)
    (fun g x hx => by
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Subgroup.mem_normalizer_iff.mp g.prop.1 x).mp hx'.1, hconj_ne1 g x hx'.2⟩)
  have h2 := hdvd_subset (Finset.univ.filter (fun x : G => x ∈ C M ∧ x ≠ 1))
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun g x hx => by
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Subgroup.mem_normalizer_iff.mp (mem_normalizer_C_of_mem_normalizer_inf hM hMK g.prop.1) x).mp hx'.1,
        hconj_ne1 g x hx'.2⟩)
  rw [card_filter_ne_one A] at h1
  rw [card_filter_ne_one (C M), card_C_unipotent hM ht] at h2
  exact ⟨h1, h2⟩

def C3 : G := diagHom ω

lemma C3_ne_one : C3 ≠ 1 := fun h => ω_ne_one (diagHom_inj (h.trans (map_one diagHom).symm))
lemma tr_C3 : tr C3 = 1 := ω_add_ω_inv
lemma C3_mem_H : C3 ∈ H := ⟨ω, ω_pow_three, Or.inl rfl⟩
lemma τ_mem_H : τ ∈ H := ⟨1, one_pow 3, Or.inr (by simp [antiMat])⟩
lemma τ_ne_one : τ ≠ 1 := fun h => diagHom_ne_antiMat 1 1 (by simp [antiMat, h])
lemma tr_τ : tr τ = 0 := by simp [tr, τ]

lemma C_C3_eq_diag : ∀ X : G, X ∈ C C3 ↔ ∃ u : F64ˣ, X = diagHom u := fun X => by
  constructor
  · intro hX
    have hcomm : (X : Matrix (Fin 2) (Fin 2) F64) * C3 = C3 * X := by
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val hX
    have h01 : X 0 1 * ((ω⁻¹ : F64ˣ) : F64) = (ω : F64) * X 0 1 := by
      simpa [C3, diagHom_val, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 1
    have h10 : X 1 0 * (ω : F64) = ((ω⁻¹ : F64ˣ) : F64) * X 1 0 := by
      simpa [C3, diagHom_val, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 1) 0
    have hne : (ω : F64) + ((ω⁻¹ : F64ˣ) : F64) ≠ 0 := by rw [ω_add_ω_inv]; exact one_ne_zero
    have hx01 : X 0 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h01 + (ω : F64) * X 0 1 * two_eq_zero_F64 :
      X 0 1 * ((ω : F64) + ((ω⁻¹ : F64ˣ) : F64)) = 0)).resolve_right hne
    have hx10 : X 1 0 = 0 := (mul_eq_zero.mp (by
      linear_combination h10 + ((ω⁻¹ : F64ˣ) : F64) * X 1 0 * two_eq_zero_F64 :
      X 1 0 * ((ω : F64) + ((ω⁻¹ : F64ˣ) : F64)) = 0)).resolve_right hne
    have hd := det_eq_one_char2 X
    rw [hx01, hx10, mul_zero, add_zero] at hd
    have ha : X 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd
    refine ⟨Units.mk0 (X 0 0) ha, Subtype.ext (by
      rw [diagHom_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [hx01, hx10]
      exact mul_left_cancel₀ ha (hd.trans (mul_inv_cancel₀ ha).symm))⟩
  · rintro ⟨u, rfl⟩
    show diagHom u * diagHom ω = diagHom ω * diagHom u
    rw [← map_mul, ← map_mul, mul_comm]

lemma card_C_C3 : Nat.card (C C3) = 63 := by
  let f : F64ˣ → C C3 := fun u => ⟨diagHom u, (C_C3_eq_diag _).mpr ⟨u, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => diagHom_inj (congrArg Subtype.val h),
     fun ⟨X, hX⟩ => by obtain ⟨u, rfl⟩ := (C_C3_eq_diag X).mp hX; exact ⟨u, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), card_F64_units]

lemma normalizer_C_C3_eq_D126 : normG (C C3) = D126 := by
  ext X
  constructor
  · intro hX
    rcases conj_mem_pair_of_tr_ne_zero C3_ne_one (by rw [tr_C3]; exact one_ne_zero) hX with h | h
    · obtain ⟨u, rfl⟩ := (C_C3_eq_diag X).mp (by
        show X * C3 = C3 * X
        calc X * C3 = X * C3 * X⁻¹ * X := by group
          _ = C3 * X := by rw [h])
      exact ⟨u, trivial, Or.inl rfl⟩
    · have hτX : τ * X ∈ C C3 := by
        show (τ * X) * C3 = C3 * (τ * X)
        have hXC3 : X * C3 = C3⁻¹ * X := by
          calc X * C3 = X * C3 * X⁻¹ * X := by group
            _ = C3⁻¹ * X := by rw [h]
        have hτC3 : τ * C3⁻¹ = C3 * τ := by
          rw [C3, ← map_inv, τ_mul_diagHom, inv_inv]
        rw [mul_assoc, hXC3, ← mul_assoc, hτC3, mul_assoc]
      obtain ⟨u, hu⟩ := (C_C3_eq_diag (τ * X)).mp hτX
      have hXeq : X = antiMat u⁻¹ := by
        have h1 : τ * (τ * X) = τ * diagHom u := congrArg (τ * ·) hu
        rw [← mul_assoc, τ_sq, one_mul, τ_mul_diagHom] at h1
        exact h1
      exact ⟨u⁻¹, trivial, Or.inr hXeq⟩
  · rintro ⟨u, _, rfl | rfl⟩
    · rw [Subgroup.mem_normalizer_iff]; intro Y
      simp only [C_C3_eq_diag]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v, by rw [← map_inv, ← map_mul, ← map_mul, mul_comm u v, mul_assoc, mul_inv_cancel, mul_one]⟩
      · rintro ⟨v, hv⟩; refine ⟨v, ?_⟩
        calc Y = (diagHom u)⁻¹ * (diagHom u * Y * (diagHom u)⁻¹) * diagHom u := by group
          _ = diagHom u⁻¹ * diagHom v * diagHom u := by rw [hv, map_inv]
          _ = diagHom v := by rw [← map_mul, ← map_mul, mul_comm u⁻¹ v, mul_assoc, inv_mul_cancel, mul_one]
    · rw [Subgroup.mem_normalizer_iff]; intro Y
      simp only [C_C3_eq_diag]
      have hconj_anti : ∀ v : F64ˣ, antiMat u * diagHom v * (antiMat u)⁻¹ = diagHom v⁻¹ := fun v => by
        rw [antiMat, _root_.mul_inv_rev, τ_inv, ← map_inv]
        calc diagHom u * τ * diagHom v * (τ * diagHom u⁻¹)
            = diagHom u * (τ * diagHom v) * τ * diagHom u⁻¹ := by group
          _ = diagHom u * diagHom v⁻¹ * (τ * τ) * diagHom u⁻¹ := by rw [τ_mul_diagHom]; group
          _ = diagHom v⁻¹ := by rw [τ_sq, mul_one, ← map_mul, ← map_mul, mul_comm u v⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v⁻¹, hconj_anti v⟩
      · rintro ⟨v, hv⟩; refine ⟨v⁻¹, ?_⟩
        have hinv : (antiMat u)⁻¹ = antiMat u := by
          rw [antiMat, _root_.mul_inv_rev, τ_inv, ← map_inv, τ_mul_diagHom, inv_inv]
        calc Y = (antiMat u)⁻¹ * (antiMat u * Y * (antiMat u)⁻¹) * antiMat u := by group
          _ = antiMat u * diagHom v * (antiMat u)⁻¹ := by rw [hv, hinv]
          _ = diagHom v⁻¹ := hconj_anti v

/-! ### Section 4: Sylow-2 uniqueness -/

lemma C_unipotent_is_sylow2 {M : G} (hM : M ≠ 1) (ht : tr M = 0) :
    IsPGroup 2 (C M) ∧ ∀ Q : Sylow 2 G, C M ≤ Q → (Q : Subgroup G) = C M := by
  have hcard : Nat.card (C M) = 2 ^ 6 := by rw [card_C_unipotent hM ht]; norm_num
  refine ⟨IsPGroup.of_card hcard, fun Q hle => ?_⟩
  have hQcard : Nat.card (Q : Subgroup G) = 64 := by
    rw [Sylow.card_eq_multiplicity, card_G]
    have hfact : (262080 : ℕ).factorization 2 = 6 := by
      rw [show (262080 : ℕ) = 2 ^ 6 * 4095 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [hfact]; norm_num
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hQcard, card_C_unipotent hM ht])).symm

lemma unipotent_inf_is_sylow2 {K : Subgroup G} {M : G}
    (hM : M ≠ 1) (hMK : M ∈ K) (ht : tr M = 0) :
    ∃ P : Sylow 2 K, (P : Subgroup K).map K.subtype = K ⊓ C M := by
  let A := K ⊓ C M
  have hAcard : Nat.card A ∣ 64 := (card_C_unipotent hM ht) ▸ Subgroup.card_dvd_of_le inf_le_right
  have hAp : IsPGroup 2 (A.subgroupOf K) := by
    have hcard_eq : Nat.card (A.subgroupOf K) = Nat.card A := Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.prop⟩
        invFun := fun x => ⟨⟨x.val, x.prop.1⟩, x.prop⟩
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hcard_eq ▸ hAcard : Nat.card (A.subgroupOf K) ∣ 2 ^ 6)
    exact IsPGroup.of_card hk
  obtain ⟨P, hAP⟩ := hAp.exists_le_sylow
  refine ⟨P, le_antisymm ?_ (fun x hx => ⟨⟨x, hx.1⟩, hAP hx, rfl⟩)⟩
  obtain ⟨Q, hPQ⟩ := (P.isPGroup'.map K.subtype).exists_le_sylow
  obtain ⟨Q0, hCMQ0⟩ := (C_unipotent_is_sylow2 hM ht).1.exists_le_sylow
  have hQ0eq : (Q0 : Subgroup G) = C M := (C_unipotent_is_sylow2 hM ht).2 Q0 hCMQ0
  obtain ⟨g, hg⟩ : Q ∈ MulAction.orbit G Q0 := by rw [Sylow.orbit_eq_top Q0]; trivial
  have hQeq : (Q : Subgroup G) = C (g * M * g⁻¹) := by
    rw [← hg, Sylow.coe_subgroup_smul, ← conj_C, ← hQ0eq]; rfl
  have hMinQ : M ∈ C (g * M * g⁻¹) := hQeq ▸ hPQ ⟨⟨M, hMK⟩, hAP ⟨hMK, rfl⟩, rfl⟩
  have hgMne : g * M * g⁻¹ ≠ 1 := fun h0 => hM (by
    calc M = g⁻¹ * (g * M * g⁻¹) * g := by group
      _ = 1 := by rw [h0]; group)
  have hCeq : C (g * M * g⁻¹) = C M := (C_eq_of_mem hgMne hM hMinQ).symm
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y.prop, hCeq ▸ hQeq ▸ hPQ ⟨y, hy, rfl⟩⟩

lemma unipotent_conj_in_K {K : Subgroup G} {M1 M2 : G}
    (hM1 : M1 ≠ 1) (hM1K : M1 ∈ K) (ht1 : tr M1 = 0)
    (hM2 : M2 ≠ 1) (hM2K : M2 ∈ K) (ht2 : tr M2 = 0) :
    ∃ k : K, (K ⊓ C M1).map (MulAut.conj (k : G)).toMonoidHom = K ⊓ C M2 := by
  obtain ⟨P1, hP1⟩ := unipotent_inf_is_sylow2 hM1 hM1K ht1
  obtain ⟨P2, hP2⟩ := unipotent_inf_is_sylow2 hM2 hM2K ht2
  obtain ⟨k, hk⟩ : P2 ∈ MulAction.orbit K P1 := by rw [Sylow.orbit_eq_top P1]; trivial
  refine ⟨k, ?_⟩
  rw [← hP1, ← hP2, ← hk, Sylow.coe_subgroup_smul]
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype,
    Subgroup.pointwise_smul_def]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨k * z * k⁻¹, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩

/-! ### Section 5: Chebyshev trace polynomials and classification of all 7 overgroups -/

def cheb : ℕ → F64 → F64
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, t => t * cheb (n + 1) t + cheb n t

lemma pow_succ_matrix_eq_cheb (M : G) (n : ℕ) :
    (M : Matrix (Fin 2) (Fin 2) F64) ^ (n + 1) =
      cheb (n + 1) (tr M) • (M : Matrix (Fin 2) (Fin 2) F64) +
      cheb n (tr M) • (1 : Matrix (Fin 2) (Fin 2) F64) := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq, cayley_hamilton]
    simp only [cheb, smul_add, smul_smul, add_smul, mul_comm (tr M)]
    abel

lemma coe_pow_G (M : G) (n : ℕ) :
    ((M ^ n : G) : Matrix (Fin 2) (Fin 2) F64) = (M : Matrix (Fin 2) (Fin 2) F64) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]

lemma cheb_eq_of_pow_eq_one {M : G} (hM : M ≠ 1) {n : ℕ} (hn : M ^ (n + 1) = 1) :
    cheb (n + 1) (tr M) = 0 ∧ cheb n (tr M) = 1 := by
  have hm : (M : Matrix (Fin 2) (Fin 2) F64) ^ (n + 1) = 1 := by rw [← coe_pow_G, hn]; rfl
  have h0 : (cheb n (tr M) + 1) • (1 : Matrix (Fin 2) (Fin 2) F64) +
      cheb (n + 1) (tr M) • (M : Matrix (Fin 2) (Fin 2) F64) = 0 := by
    ext i j
    have hij := congrFun (congrFun (hm.symm.trans (pow_succ_matrix_eq_cheb M n)) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination -hij + (1 : Matrix (Fin 2) (Fin 2) F64) i j * two_eq_zero_F64
  obtain ⟨hq, hp⟩ := linear_indep_one_M hM h0
  exact ⟨hp, eq_of_add_eq_zero_F64 hq⟩

lemma tr_pow_four_of_pow_eq_one {M : G} (h : M ^ 2 = 1 ∨ M ^ 3 = 1 ∨ M ^ 5 = 1) :
    (tr M) ^ 4 = tr M := by
  by_cases hM : M = 1
  · rw [hM, tr_one]; norm_num
  rcases h with h2 | h3 | h5
  · rw [(sq_eq_one_iff_tr_eq_zero M).mp (by simpa [sq] using h2)]; norm_num
  · have hq := (cheb_eq_of_pow_eq_one hM h3).2
    have ht : tr M = 1 := by simp only [cheb, mul_one, add_zero] at hq; exact hq
    rw [ht]; norm_num
  · have hq := (cheb_eq_of_pow_eq_one hM h5).2
    have ht3 : (tr M) ^ 3 = 1 := by
      simp only [cheb, mul_one, add_zero] at hq
      linear_combination hq - tr M * two_eq_zero_F64
    calc (tr M) ^ 4 = (tr M) ^ 3 * tr M := by ring
      _ = tr M := by rw [ht3, one_mul]

lemma tr_pow_eight_of_pow_eq_one {M : G} (h : M ^ 2 = 1 ∨ M ^ 7 = 1 ∨ M ^ 9 = 1) :
    (tr M) ^ 8 = tr M := by
  by_cases hM : M = 1
  · rw [hM, tr_one]; norm_num
  rcases h with h2 | h7 | h9
  · rw [(sq_eq_one_iff_tr_eq_zero M).mp (by simpa [sq] using h2)]; norm_num
  · have hp := (cheb_eq_of_pow_eq_one hM h7).1
    have hp6 : (tr M) ^ 6 + (tr M) ^ 4 + 1 = 0 := by
      simp only [cheb, mul_one, add_zero] at hp
      linear_combination hp - (2 * (tr M) ^ 4 + 3 * (tr M) ^ 2) * two_eq_zero_F64
    have hg : (tr M) ^ 3 + (tr M) ^ 2 + 1 = 0 := eq_zero_of_pow_eq_zero (by
      rw [add_sq_F64, add_sq_F64, one_pow]; linear_combination hp6)
    exact eq_of_add_eq_zero_F64 (by
      linear_combination ((tr M) ^ 5 + (tr M) ^ 4 + (tr M) ^ 3 + tr M) * hg -
        ((tr M) ^ 7 + (tr M) ^ 6 + (tr M) ^ 5 + (tr M) ^ 4 + (tr M) ^ 3) * two_eq_zero_F64)
  · have hq := (cheb_eq_of_pow_eq_one hM h9).2
    have ht7 : (tr M) ^ 7 = 1 := by
      simp only [cheb, mul_one, add_zero] at hq
      linear_combination hq - (3 * (tr M) ^ 5 + 5 * (tr M) ^ 3 + 2 * tr M) * two_eq_zero_F64
    calc (tr M) ^ 8 = (tr M) ^ 7 * tr M := by ring
      _ = tr M := by rw [ht7, one_mul]

lemma tr_diagHom_mul (u : F64ˣ) (M : G) :
    tr (diagHom u * M) = (u : F64) * M 0 0 + ((u⁻¹ : F64ˣ) : F64) * M 1 1 := by
  simp [tr, Matrix.SpecialLinearGroup.coe_mul, diagHom_val, Matrix.mul_apply, Fin.sum_univ_two]

lemma τ_mul_00 (M : G) : (τ * M) 0 0 = M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [τ, Matrix.mul_apply, Fin.sum_univ_two]

lemma τ_mul_11 (M : G) : (τ * M) 1 1 = M 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [τ, Matrix.mul_apply, Fin.sum_univ_two]

lemma le_SL2F4_of_tr_pow_four {K : Subgroup G} (hHK : H ≤ K)
    (htr : ∀ M ∈ K, (tr M) ^ 4 = tr M) : K ≤ SL2F4 := by
  have hdiag : ∀ M ∈ K, M 0 0 ^ 4 = M 0 0 ∧ M 1 1 ^ 4 = M 1 1 := fun M hMK => by
    have h1 := htr M hMK
    have h2 := htr (C3 * M) (K.mul_mem (hHK C3_mem_H) hMK)
    rw [show tr M = M 0 0 + M 1 1 from rfl, add_pow_four_F64] at h1
    rw [C3, tr_diagHom_mul, add_pow_four_F64, mul_pow, mul_pow] at h2
    have hω4 : (ω : F64) ^ 4 = (ω : F64) := by
      rw [← Units.val_pow_eq_pow_val, pow_succ, ω_pow_three, one_mul]
    have hωi4 : ((ω⁻¹ : F64ˣ) : F64) ^ 4 = ((ω⁻¹ : F64ˣ) : F64) := by
      rw [← Units.val_pow_eq_pow_val, pow_succ, inv_pow, ω_pow_three, inv_one, one_mul]
    rw [hω4, hωi4] at h2
    have ha_eq_d : M 0 0 ^ 4 + M 0 0 = M 1 1 ^ 4 + M 1 1 := by
      linear_combination h1 + (M 0 0 - M 1 1 ^ 4) * two_eq_zero_F64
    have hsum : (ω : F64) * (M 0 0 ^ 4 + M 0 0) + ((ω⁻¹ : F64ˣ) : F64) * (M 1 1 ^ 4 + M 1 1) = 0 := by
      linear_combination h2 + ((ω : F64) * M 0 0 + ((ω⁻¹ : F64ˣ) : F64) * M 1 1) * two_eq_zero_F64
    rw [← ha_eq_d, ← add_mul, ω_add_ω_inv, one_mul] at hsum
    exact ⟨eq_of_add_eq_zero_F64 hsum, eq_of_add_eq_zero_F64 (by rw [← ha_eq_d, hsum])⟩
  intro M hMK i j
  obtain ⟨h00, h11⟩ := hdiag M hMK
  obtain ⟨h10, h01⟩ := hdiag (τ * M) (K.mul_mem (hHK τ_mem_H) hMK)
  rw [τ_mul_00] at h10; rw [τ_mul_11] at h01
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11

lemma le_SU2F8_of_tr_pow_eight {K : Subgroup G} (hHK : H ≤ K) (hη : diagHom η ∈ K)
    (htr : ∀ M ∈ K, (tr M) ^ 8 = tr M) : K ≤ SU2F8 := by
  have hdiag : ∀ M ∈ K, M 1 1 = M 0 0 ^ 8 := fun M hMK => by
    have h1 := htr M hMK
    have h2 := htr (diagHom η * M) (K.mul_mem hη hMK)
    rw [show tr M = M 0 0 + M 1 1 from rfl, add_pow_eight_F64] at h1
    rw [tr_diagHom_mul, add_pow_eight_F64, mul_pow, mul_pow] at h2
    have hη8 : (η : F64) ^ 8 = ((η⁻¹ : F64ˣ) : F64) := by
      have : η ^ 8 = η⁻¹ := mul_left_cancel (a := η) (by rw [mul_inv_cancel, ← pow_succ', η_pow_nine])
      rw [← Units.val_pow_eq_pow_val, this]
    have hηi8 : ((η⁻¹ : F64ˣ) : F64) ^ 8 = (η : F64) := by
      have : (η⁻¹) ^ 8 = η := mul_left_cancel (a := η⁻¹) (by rw [inv_mul_cancel, ← pow_succ', inv_pow, η_pow_nine, inv_one])
      rw [← Units.val_pow_eq_pow_val, this]
    rw [hη8, hηi8] at h2
    have heq : M 0 0 + M 1 1 ^ 8 = M 1 1 + M 0 0 ^ 8 := by
      linear_combination -h1 + (M 1 1 ^ 8 - M 1 1) * two_eq_zero_F64
    have hsum : (η : F64) * (M 0 0 + M 1 1 ^ 8) + ((η⁻¹ : F64ˣ) : F64) * (M 1 1 + M 0 0 ^ 8) = 0 := by
      linear_combination h2 + ((η : F64) * M 0 0 + ((η⁻¹ : F64ˣ) : F64) * M 1 1) * two_eq_zero_F64
    rw [heq, ← add_mul] at hsum
    exact eq_of_add_eq_zero_F64 ((mul_eq_zero.mp hsum).resolve_left η_add_η_inv_ne_zero)
  intro M hMK
  have h10 := hdiag (τ * M) (K.mul_mem (hHK τ_mem_H) hMK)
  rw [τ_mul_00, τ_mul_11] at h10
  exact ⟨hdiag M hMK, by calc M 1 0 = (M 1 0 ^ 8) ^ 8 := by rw [← pow_mul, pow_64_F64]
                             _ = M 0 1 ^ 8 := by rw [← h10]⟩

lemma eq_monomial_of_le_D126 {K : Subgroup G} (hHK : H ≤ K) (hKD : K ≤ D126)
    {d : ℕ} (hd : d ∣ 63) (hA2 : Nat.card (K ⊓ C C3 : Subgroup G) = d) (hcard : Nat.card K = 2 * d) :
    K = monomialSubgroup (unitSubgroup d) := by
  have hU : ∀ u : F64ˣ, diagHom u ∈ K → u ∈ unitSubgroup d := fun u huK => by
    let D : Subgroup G := K ⊓ C C3
    let _ : Fintype D := Fintype.ofFinite D
    have hpow : (⟨diagHom u, huK, (C_C3_eq_diag _).mpr ⟨u, rfl⟩⟩ : D) ^ Fintype.card D = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hA2] at hpow
    have hpowG : diagHom (u ^ d) = diagHom 1 := by
      rw [map_pow, map_one]; exact congrArg Subtype.val hpow
    exact diagHom_inj hpowG
  have hle : K ≤ monomialSubgroup (unitSubgroup d) := fun M hMK => by
    rcases hKD hMK with ⟨u, _, rfl | rfl⟩
    · exact ⟨u, hU u hMK, Or.inl rfl⟩
    · have hτM : τ * antiMat u = diagHom u⁻¹ := by
        rw [antiMat, ← mul_assoc, τ_mul_diagHom, mul_assoc, τ_sq, mul_one]
      have huinv := hU u⁻¹ (hτM ▸ K.mul_mem (hHK τ_mem_H) hMK)
      exact ⟨u, by simpa using (unitSubgroup d).inv_mem huinv, Or.inr rfl⟩
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_monomialSubgroup, card_unitSubgroup hd, hcard])

set_option maxHeartbeats 800000 in
lemma classify_overgroup (K : Subgroup G) (hHK : H ≤ K) :
    K = H ∨ K = D42 ∨ K = D18 ∨ K = D126 ∨ K = SU2F8 ∨ K = SL2F4 ∨ K = ⊤ := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype K := Fintype.ofFinite K
  let conjK : K → Subgroup G → Subgroup G := fun k A => A.map (MulAut.conj (k : G)).toMonoidHom
  have hconj_inf : ∀ (k : K) (M : G), conjK k (K ⊓ C M) = K ⊓ C ((k : G) * M * (k : G)⁻¹) := fun k M => by
    ext x; simp only [conjK, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.mem_inf, ← conj_C]
    exact ⟨fun ⟨y, ⟨hyK, hyC⟩, hyx⟩ => hyx ▸ ⟨K.mul_mem (K.mul_mem k.prop hyK) (K.inv_mem k.prop), ⟨y, hyC, rfl⟩⟩,
           fun ⟨hxK, ⟨y, hyC, hyx⟩⟩ => ⟨y, ⟨by
             have : y = (k : G)⁻¹ * x * (k : G) := by rw [← hyx]; group
             rw [this]; exact K.mul_mem (K.mul_mem (K.inv_mem k.prop) hxK) k.prop, hyC⟩, hyx⟩⟩
  let K_ne1 : Finset G := Finset.univ.filter (fun M : G => M ∈ K ∧ M ≠ 1)
  let TI : Finset (Subgroup G) := K_ne1.image (fun M => K ⊓ C M)
  have hTI_cl : ∀ (k : K), ∀ A ∈ TI, conjK k A ∈ TI := fun k A hA => by
    rcases Finset.mem_image.mp hA with ⟨M, hM, rfl⟩
    have hM' := (Finset.mem_filter.mp hM).2
    rw [hconj_inf]
    refine Finset.mem_image.mpr ⟨(k : G) * M * (k : G)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      K.mul_mem (K.mul_mem k.prop hM'.1) (K.inv_mem k.prop), fun h0 => hM'.2 (by
        calc M = (k : G)⁻¹ * ((k : G) * M * (k : G)⁻¹) * (k : G) := by group
          _ = 1 := by rw [h0]; group)⟩, rfl⟩
  let _ : MulAction K TI :=
    { smul := fun k A => ⟨conjK k A.val, hTI_cl k A.val A.prop⟩
      one_smul := fun A => Subtype.ext (by change conjK 1 A.val = A.val; ext x; simp [conjK])
      mul_smul := fun k1 k2 A => Subtype.ext (by
        change conjK (k1 * k2) A.val = conjK k1 (conjK k2 A.val)
        ext x; simp only [conjK, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨(k2 : G) * y * (k2 : G)⁻¹, ⟨y, hy, rfl⟩, by group⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩) }
  have hpart : Nat.card K - 1 = ∑ A ∈ TI, (Nat.card A - 1) := by
    rw [← card_filter_ne_one K]
    have hbi : K_ne1 = TI.biUnion (fun A => Finset.univ.filter (fun M : G => M ∈ A ∧ M ≠ 1)) := by
      ext M; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, K_ne1]
      exact ⟨fun ⟨hMK, hMne⟩ => ⟨K ⊓ C M, Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMK, hMne⟩, rfl⟩, ⟨hMK, rfl⟩, hMne⟩,
             fun ⟨A, hA, hMA, hMne⟩ => by rcases Finset.mem_image.mp hA with ⟨N, _, rfl⟩; exact ⟨hMA.1, hMne⟩⟩
    have hdisj : (TI : Set (Subgroup G)).PairwiseDisjoint
        (fun A => Finset.univ.filter (fun M : G => M ∈ A ∧ M ≠ 1)) := fun A1 hA1 A2 hA2 hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro M h1 h2
      rcases Finset.mem_image.mp hA1 with ⟨N1, hN1, rfl⟩
      rcases Finset.mem_image.mp hA2 with ⟨N2, hN2, rfl⟩
      have hC1 := C_eq_of_mem (Finset.mem_filter.mp hN1).2.2 (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h1).2.1.2
      have hC2 := C_eq_of_mem (Finset.mem_filter.mp hN2).2.2 (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h2).2.1.2
      exact hne (by rw [← hC1, hC2])
    change K_ne1.card = _
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun A _ => card_filter_ne_one A
  let Orb := Quotient (MulAction.orbitRel K TI)
  let _ : Fintype Orb := Fintype.ofFinite Orb
  have hstab_eq : ∀ A : TI, Nat.card (MulAction.stabilizer K A) = Nat.card (normG A.val ⊓ K : Subgroup G) := fun A =>
    Nat.card_congr
      { toFun := fun ⟨k, hk⟩ => ⟨k.val, by
          have hk' : conjK k A.val = A.val := congrArg Subtype.val hk
          show (k : G) ∈ normG A.val
          rw [Subgroup.mem_normalizer_iff]; intro h
          have : (k : G) * h * (k : G)⁻¹ ∈ conjK k A.val ↔ h ∈ A.val := by
            simp only [conjK, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            exact ⟨fun ⟨y, hy, heq⟩ => by
              have : y = h := by
                calc y = (k : G)⁻¹ * ((k : G) * y * (k : G)⁻¹) * (k : G) := by group
                  _ = (k : G)⁻¹ * ((k : G) * h * (k : G)⁻¹) * (k : G) := by rw [heq]
                  _ = h := by group
              rwa [← this], fun hh => ⟨h, hh, rfl⟩⟩
          rw [hk'] at this; exact this.symm, k.prop⟩
        invFun := fun ⟨g, hg1, hg2⟩ => ⟨⟨g, hg2⟩, Subtype.ext (by
          change conjK ⟨g, hg2⟩ A.val = A.val; ext x
          simp only [conjK, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact (Subgroup.mem_normalizer_iff.mp hg1 y).mp hy
          · intro hx
            exact ⟨g⁻¹ * x * g, (Subgroup.mem_normalizer_iff.mp hg1 _).mpr (by
              rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]), by group⟩)⟩
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  let nIdx (A : TI) : ℕ := Nat.card (normG A.val ⊓ K : Subgroup G) / Nat.card A.val
  have hAdvdN : ∀ A : TI, Nat.card A.val ∣ Nat.card (normG A.val ⊓ K : Subgroup G) := fun A =>
    Subgroup.card_dvd_of_le fun x hx => by
      rcases Finset.mem_image.mp A.prop with ⟨M, _, hMA⟩
      exact ⟨Subgroup.le_normalizer hx, by rw [← hMA] at hx; exact hx.1⟩
  have hterm_orb : ∀ A : TI,
      ∑ B ∈ Finset.univ.filter (fun B : TI => Quotient.mk (MulAction.orbitRel K TI) B = Quotient.mk _ A),
        (Nat.card B.val - 1) = Nat.card K / (nIdx A * Nat.card A.val) * (Nat.card A.val - 1) := fun A => by
    have hcard_eq : ∀ B : TI, Quotient.mk (MulAction.orbitRel K TI) B = Quotient.mk _ A →
        Nat.card B.val = Nat.card A.val := fun B hBA => by
      obtain ⟨k, hk⟩ := Quotient.exact hBA
      rw [← (congrArg Subtype.val hk : conjK k A.val = B.val)]
      exact Nat.card_congr (MulAut.conj (k : G) |>.subgroupMap A.val).symm.toEquiv
    rw [Finset.sum_congr rfl (fun B hB => by rw [hcard_eq B (Finset.mem_filter.mp hB).2]),
      Finset.sum_const, smul_eq_mul]
    have hfib : (Finset.univ.filter (fun B : TI => Quotient.mk (MulAction.orbitRel K TI) B = Quotient.mk _ A)).card =
        Fintype.card (MulAction.orbit K A) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun ⟨B, hB⟩ => ⟨B, Quotient.exact hB⟩
          invFun := fun ⟨B, hB⟩ => ⟨B, Quotient.sound hB⟩
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K A
    rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer K A), hstab_eq A,
      ← Nat.card_eq_fintype_card (α := K)] at horb_stab
    rw [hfib, Nat.div_mul_cancel (hAdvdN A), ← horb_stab, Nat.mul_div_cancel _ Nat.card_pos]
  let rep : Orb → TI := fun o => Quotient.out o
  have hrep_mk : ∀ o : Orb, Quotient.mk (MulAction.orbitRel K TI) (rep o) = o := fun o => Quotient.out_eq o
  let term (A : TI) : ℕ := Nat.card K / (nIdx A * Nat.card A.val) * (Nat.card A.val - 1)
  have hKeq_sum : Nat.card K - 1 = ∑ o : Orb, term (rep o) := by
    rw [hpart, ← Finset.sum_coe_sort TI (fun A => Nat.card A - 1),
      ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel K TI))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hfilt : Finset.univ.filter (fun x : TI => Quotient.mk (MulAction.orbitRel K TI) x = o) =
        Finset.univ.filter (fun x : TI => Quotient.mk (MulAction.orbitRel K TI) x = Quotient.mk _ (rep o)) := by
      rw [hrep_mk o]
    rw [hfilt, hterm_orb (rep o)]
  have hrep_term : ∀ (o : Orb) (A : TI), Quotient.mk (MulAction.orbitRel K TI) A = o →
      term (rep o) = term A := fun o A hA => by
    dsimp only [term]; rw [← hterm_orb A, ← hterm_orb (rep o), hA, hrep_mk o]
  let A1 : TI := ⟨K ⊓ C τ, Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHK τ_mem_H, τ_ne_one⟩, rfl⟩⟩
  let A2 : TI := ⟨K ⊓ C C3, Finset.mem_image.mpr ⟨C3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHK C3_mem_H, C3_ne_one⟩, rfl⟩⟩
  let O1 : Orb := Quotient.mk (MulAction.orbitRel K TI) A1
  let O2 : Orb := Quotient.mk (MulAction.orbitRel K TI) A2
  have hA1_even : 2 ∣ Nat.card A1.val := by
    have hτA1 : τ ∈ A1.val := ⟨hHK τ_mem_H, rfl⟩
    have hord : orderOf (⟨τ, hτA1⟩ : A1.val) = 2 :=
      orderOf_eq_prime (Subtype.ext (by rw [sq]; exact (sq_eq_one_iff_tr_eq_zero τ).mpr tr_τ))
        (fun h => τ_ne_one (congrArg Subtype.val h))
    have hdvd := orderOf_dvd_natCard (⟨τ, hτA1⟩ : A1.val)
    rwa [hord] at hdvd
  have hA1_dvd64 : Nat.card A1.val ∣ 64 := by
    rw [← card_C_unipotent τ_ne_one tr_τ]; exact Subgroup.card_dvd_of_le inf_le_right
  have ha1_mem : Nat.card A1.val ∈ [2, 4, 8, 16, 32, 64] := by
    obtain ⟨e, he1, he2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card A1.val ∣ 2 ^ 6 from hA1_dvd64)
    have he_pos : 1 ≤ e := by by_contra h0; push Not at h0; interval_cases e; rw [pow_zero] at he2; rw [he2] at hA1_even; omega
    interval_cases e <;> (rw [he2]; decide)
  have hA1_sylow : Nat.card A1.val ∣ Nat.card K ∧ ¬ (2 * Nat.card A1.val ∣ Nat.card K) := by
    obtain ⟨P, hP⟩ := unipotent_inf_is_sylow2 τ_ne_one (hHK τ_mem_H) tr_τ
    have hcardP : Nat.card (P : Subgroup K) = Nat.card A1.val := by
      change Nat.card (P : Subgroup K) = Nat.card (K ⊓ C τ : Subgroup G); rw [← hP]
      exact Nat.card_congr (Equiv.ofBijective
        (fun x : (P : Subgroup K) => (⟨x.val.val, ⟨x.val, x.prop, rfl⟩⟩ : ((P : Subgroup K).map K.subtype)))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩)
    rw [← hcardP]
    refine ⟨Subgroup.card_subgroup_dvd_card _, fun hdvd => ?_⟩
    rw [Sylow.card_eq_multiplicity] at hdvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp (by
      rw [pow_succ']; exact hdvd)
    omega
  have hn1_props : nIdx A1 ∣ 63 ∧ nIdx A1 ∣ Nat.card A1.val - 1 :=
    let h := normalizer_inf_unipotent_dvd τ_ne_one (hHK τ_mem_H) tr_τ; ⟨h.2, h.1⟩
  have hA1n1_dvd : Nat.card A1.val * nIdx A1 ∣ Nat.card K := by
    rw [mul_comm, Nat.div_mul_cancel (hAdvdN A1)]; exact Subgroup.card_dvd_of_le inf_le_right
  have hA1n1_lt : Nat.card A1.val * nIdx A1 < Nat.card K := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hA1n1_dvd) fun heq => ?_
    rw [mul_comm, Nat.div_mul_cancel (hAdvdN A1)] at heq
    have hNK : (normG A1.val ⊓ K : Subgroup G) = K := Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq heq.symm)
    have hC3norm : C3 ∈ normG A1.val := (hNK.symm ▸ hHK C3_mem_H).1
    have hcomm : C3 * τ * C3⁻¹ ∈ C τ := ((Subgroup.mem_normalizer_iff.mp hC3norm τ).mp ⟨hHK τ_mem_H, rfl⟩).2
    have hcalc : C3 * τ * C3⁻¹ = diagHom (ω * ω) * τ := by
      rw [C3, ← map_inv, mul_assoc, τ_mul_diagHom, inv_inv, ← mul_assoc, ← map_mul]
    rw [hcalc] at hcomm
    have hcomm' : diagHom (ω * ω) * τ * τ = τ * (diagHom (ω * ω) * τ) := hcomm
    rw [mul_assoc, τ_sq, mul_one, ← mul_assoc, τ_mul_diagHom, mul_assoc, τ_sq, mul_one] at hcomm'
    have hω4 : ω ^ 4 = 1 := by
      have h1 : (ω * ω) * (ω * ω) = 1 := by
        calc (ω * ω) * (ω * ω) = (ω * ω)⁻¹ * (ω * ω) := by rw [← diagHom_inj hcomm']
          _ = 1 := inv_mul_cancel _
      simpa [pow_succ, mul_assoc] using h1
    exact ω_ne_one (by calc ω = ω ^ 3 * ω := by rw [ω_pow_three, one_mul]
                          _ = ω ^ 4 := by rw [← pow_succ]
                          _ = 1 := hω4)
  have hA2_dvd63 : Nat.card A2.val ∣ 63 := by
    rw [← card_C_C3]; exact Subgroup.card_dvd_of_le inf_le_right
  have h3_dvd_A2 : 3 ∣ Nat.card A2.val := by
    have hC3A2 : C3 ∈ A2.val := ⟨hHK C3_mem_H, rfl⟩
    have hord : orderOf (⟨C3, hC3A2⟩ : A2.val) = 3 :=
      orderOf_eq_prime (Subtype.ext (by show (diagHom ω) ^ 3 = 1; rw [← map_pow, ω_pow_three, map_one]))
        (fun h => C3_ne_one (congrArg Subtype.val h))
    have hdvd := orderOf_dvd_natCard (⟨C3, hC3A2⟩ : A2.val)
    rwa [hord] at hdvd
  have ha2_mem : Nat.card A2.val ∈ [3, 9, 21, 63] := by
    have hmem := mem_divs_63 hA2_dvd63
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with h|h|h|h|h|h <;> omega
  have hn2_eq : nIdx A2 = 2 := by
    rcases normalizer_inf_card_le_two_mul C3_ne_one (hHK C3_mem_H) (by rw [tr_C3]; exact one_ne_zero) with h1 | h2
    · exfalso
      have hτN : τ ∈ (normG A2.val ⊓ K : Subgroup G) := by
        refine ⟨?_, hHK τ_mem_H⟩
        show τ ∈ normG A2.val
        rw [Subgroup.mem_normalizer_iff]; intro X
        have hτnorm : τ ∈ normG (C C3) := by rw [normalizer_C_C3_eq_D126]; exact ⟨1, trivial, Or.inr (by simp [antiMat])⟩
        have hτK := hHK τ_mem_H
        exact ⟨fun ⟨hXK, hXC⟩ => ⟨K.mul_mem (K.mul_mem hτK hXK) (K.inv_mem hτK), (Subgroup.mem_normalizer_iff.mp hτnorm X).mp hXC⟩,
               fun ⟨hXK, hXC⟩ => ⟨by
                 have : X = τ⁻¹ * (τ * X * τ⁻¹) * τ := by group
                 rw [this]; exact K.mul_mem (K.mul_mem (K.inv_mem hτK) hXK) hτK,
                 (Subgroup.mem_normalizer_iff.mp hτnorm X).mpr hXC⟩⟩
      have hA2_le_N : A2.val ≤ (normG A2.val ⊓ K : Subgroup G) :=
        fun x hx => ⟨Subgroup.le_normalizer hx, hx.1⟩
      have hEq : (normG A2.val ⊓ K : Subgroup G) = A2.val :=
        (Subgroup.eq_of_le_of_card_ge hA2_le_N (le_of_eq h1)).symm
      obtain ⟨u, hu⟩ := (C_C3_eq_diag τ).mp (hEq ▸ hτN).2
      exact diagHom_ne_antiMat u 1 (by simpa [antiMat] using hu.symm)
    · show Nat.card (normG A2.val ⊓ K : Subgroup G) / Nat.card A2.val = 2
      rw [h2, Nat.mul_div_cancel _ Nat.card_pos]
  have h2a2_dvd : 2 * Nat.card A2.val ∣ Nat.card K := by
    have hmul : 2 * Nat.card A2.val = Nat.card (normG A2.val ⊓ K : Subgroup G) := by
      calc 2 * Nat.card A2.val = nIdx A2 * Nat.card A2.val := by rw [hn2_eq]
        _ = Nat.card (normG A2.val ⊓ K : Subgroup G) := Nat.div_mul_cancel (hAdvdN A2)
    rw [hmul]; exact Subgroup.card_dvd_of_le inf_le_right
  have hO12 : O1 ≠ O2 := fun h => by
    obtain ⟨k, hk⟩ := Quotient.exact h
    have hcard_eq : Nat.card A2.val = Nat.card A1.val := by
      rw [← (congrArg Subtype.val hk : conjK k A2.val = A1.val)]
      exact Nat.card_congr (MulAut.conj (k : G) |>.subgroupMap A2.val).toEquiv
    have := Nat.dvd_trans (hcard_eq ▸ hA1_even) hA2_dvd63; omega
  have hnonunip : ∀ o : Orb, o ≠ O1 →
      (Nat.card (rep o).val ∣ 63 ∨ Nat.card (rep o).val ∣ 65) ∧
      3 ≤ Nat.card (rep o).val ∧
      (nIdx (rep o) = 1 ∨ nIdx (rep o) = 2) ∧
      nIdx (rep o) * Nat.card (rep o).val ∣ Nat.card K ∧
      Nat.card K ≤ 3 * term (rep o) := fun o ho1 => by
    rcases Finset.mem_image.mp (rep o).prop with ⟨M, hM, hMA⟩
    have hM' := (Finset.mem_filter.mp hM).2
    have htr_ne : tr M ≠ 0 := fun ht0 => ho1 (by
      obtain ⟨k, hk⟩ := unipotent_conj_in_K τ_ne_one (hHK τ_mem_H) tr_τ hM'.2 hM'.1 ht0
      rw [← hrep_mk o]; exact Quotient.sound ⟨k, Subtype.ext (hk.trans hMA)⟩)
    have hdvd_63_65 : Nat.card (rep o).val ∣ 63 ∨ Nat.card (rep o).val ∣ 65 := by
      have hd := Subgroup.card_dvd_of_le (hMA ▸ inf_le_right : (rep o).val ≤ C M)
      rcases card_C_cases hM'.2 with ⟨ht0, _⟩ | ⟨_, h63 | h65⟩
      · exact absurd ht0 htr_ne
      · left; rwa [h63] at hd
      · right; rwa [h65] at hd
    have ha_ge3 : 3 ≤ Nat.card (rep o).val := by
      have hne1 : Nat.card (rep o).val ≠ 1 := fun h1 => by
        have _ := (Nat.card_eq_one_iff_unique.mp h1).1
        exact hM'.2 (congrArg Subtype.val (Subsingleton.elim (⟨M, hMA ▸ ⟨hM'.1, rfl⟩⟩ : (rep o).val) 1))
      have hodd : ¬ 2 ∣ Nat.card (rep o).val := fun h2 =>
        hdvd_63_65.elim (fun h63 => by have := Nat.dvd_trans h2 h63; omega)
                        (fun h65 => by have := Nat.dvd_trans h2 h65; omega)
      have hpos : 0 < Nat.card (rep o).val := Nat.card_pos
      omega
    have hn_12 : nIdx (rep o) = 1 ∨ nIdx (rep o) = 2 := by
      have hnorm := normalizer_inf_card_le_two_mul hM'.2 hM'.1 htr_ne
      rw [hMA] at hnorm
      rcases hnorm with h1 | h2
      · left; show Nat.card (normG (rep o).val ⊓ K : Subgroup G) / Nat.card (rep o).val = 1
        rw [h1, Nat.div_self Nat.card_pos]
      · right; show Nat.card (normG (rep o).val ⊓ K : Subgroup G) / Nat.card (rep o).val = 2
        rw [h2, Nat.mul_div_cancel _ Nat.card_pos]
    have hna_dvd : nIdx (rep o) * Nat.card (rep o).val ∣ Nat.card K := by
      rw [Nat.div_mul_cancel (hAdvdN (rep o))]; exact Subgroup.card_dvd_of_le inf_le_right
    have h3term : Nat.card K ≤ 3 * term (rep o) := by
      dsimp only [term]
      have hmul : Nat.card K / (nIdx (rep o) * Nat.card (rep o).val) *
          (nIdx (rep o) * Nat.card (rep o).val) = Nat.card K := Nat.div_mul_cancel hna_dvd
      have h3a : nIdx (rep o) * Nat.card (rep o).val ≤ 3 * (Nat.card (rep o).val - 1) := by
        rcases hn_12 with hn | hn <;> rw [hn] <;> omega
      calc Nat.card K = Nat.card K / (nIdx (rep o) * Nat.card (rep o).val) * (nIdx (rep o) * Nat.card (rep o).val) := hmul.symm
        _ ≤ Nat.card K / (nIdx (rep o) * Nat.card (rep o).val) * (3 * (Nat.card (rep o).val - 1)) := Nat.mul_le_mul_left _ h3a
        _ = 3 * (Nat.card K / (nIdx (rep o) * Nat.card (rep o).val) * (Nat.card (rep o).val - 1)) := by ring
    exact ⟨hdvd_63_65, ha_ge3, hn_12, hna_dvd, h3term⟩
  let rest : Finset Orb := (Finset.univ.erase O1).erase O2
  have hsum_split : Nat.card K - 1 =
      Nat.card K / (nIdx A1 * Nat.card A1.val) * (Nat.card A1.val - 1) +
      Nat.card K / (2 * Nat.card A2.val) * (Nat.card A2.val - 1) +
      ∑ o ∈ rest, term (rep o) := by
    have huniv : (Finset.univ : Finset Orb) = insert O1 (insert O2 rest) := by
      ext o; by_cases h1 : o = O1 <;> [simp [rest, h1]; (by_cases h2 : o = O2 <;> simp [rest, h1, h2])]
    rw [hKeq_sum, huniv, Finset.sum_insert (by simp [rest, hO12]), Finset.sum_insert (by simp [rest]),
      hrep_term O1 A1 rfl, hrep_term O2 A2 rfl]
    dsimp only [term]; rw [hn2_eq, add_assoc]
  have hrest_card_lt : rest.card < 2 := by
    by_contra hge; push Not at hge
    have hO1_pos : 0 < Nat.card K / (nIdx A1 * Nat.card A1.val) * (Nat.card A1.val - 1) := by
      have ha1_ge2 : 2 ≤ Nat.card A1.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1_mem
        rcases ha1_mem with h|h|h|h|h|h <;> omega
      have hdiv_pos : 0 < Nat.card K / (nIdx A1 * Nat.card A1.val) :=
        Nat.div_pos (Nat.le_of_dvd Nat.card_pos (by rwa [mul_comm]))
          (Nat.mul_pos (Nat.pos_of_dvd_of_pos hn1_props.1 (by norm_num)) Nat.card_pos)
      exact Nat.mul_pos hdiv_pos (by omega)
    have hO2_3 : Nat.card K ≤ 3 * (Nat.card K / (2 * Nat.card A2.val) * (Nat.card A2.val - 1)) := by
      have := (hnonunip O2 hO12.symm).2.2.2.2
      rw [hrep_term O2 A2 rfl] at this; dsimp only [term] at this; rwa [hn2_eq] at this
    have hrest_3 : rest.card * Nat.card K ≤ 3 * ∑ o ∈ rest, term (rep o) := by
      rw [Finset.mul_sum]
      calc rest.card * Nat.card K = ∑ _o ∈ rest, Nat.card K := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ o ∈ rest, 3 * term (rep o) := Finset.sum_le_sum fun o ho =>
            (hnonunip o (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).1).2.2.2.2
    have h3sum := congrArg (3 * ·) hsum_split
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have h2K : 2 * Nat.card K ≤ rest.card * Nat.card K := Nat.mul_le_mul_right _ hge
    omega
  have hK6 : 6 ∣ Nat.card K := by have hd := Subgroup.card_dvd_of_le hHK; rwa [card_H] at hd
  have hKG : Nat.card K ∣ 262080 := by have hd := Subgroup.card_subgroup_dvd_card K; rwa [card_G] at hd
  have hK_le_D126_of_eq : Nat.card K = 2 * Nat.card A2.val → K ≤ D126 := fun hK2a2 => by
    have hNcard : Nat.card (normG A2.val ⊓ K : Subgroup G) = Nat.card K := by
      have hmul : nIdx A2 * Nat.card A2.val = Nat.card (normG A2.val ⊓ K : Subgroup G) := Nat.div_mul_cancel (hAdvdN A2)
      rw [hn2_eq] at hmul; omega
    have hNK : (normG A2.val ⊓ K : Subgroup G) = K := Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq hNcard.symm)
    intro X hXK; rw [← normalizer_C_C3_eq_D126]
    exact mem_normalizer_C_of_mem_normalizer_inf C3_ne_one (hHK C3_mem_H) (hNK.symm ▸ hXK).1
  interval_cases hrc : rest.card
  · rw [Finset.card_eq_zero.mp hrc, Finset.sum_empty] at hsum_split
    have heq : Nat.card K - 1 =
        Nat.card K / (nIdx A1 * Nat.card A1.val) * (Nat.card A1.val - 1) +
        Nat.card K / (2 * Nat.card A2.val) * (Nat.card A2.val - 1) +
        Nat.card K / (1 * 1) * (1 - 1) := by simpa using hsum_split
    rcases arith_orbits hK6 hKG ha1_mem hA1_sylow.1 hA1_sylow.2 hn1_props.1 hn1_props.2
      hA1n1_lt hA1n1_dvd ha2_mem h2a2_dvd (by simp) (by simp) (by simp) heq with
      ⟨_, ⟨hK, ha2⟩ | ⟨hK, ha2⟩ | ⟨hK, ha2⟩ | ⟨hK, ha2⟩⟩ | ⟨h1, _⟩
    · left; exact eq_monomial_of_le_D126 hHK (hK_le_D126_of_eq (by omega)) (by norm_num) ha2 (by omega)
    · right; right; left; exact eq_monomial_of_le_D126 hHK (hK_le_D126_of_eq (by omega)) (by norm_num) ha2 (by omega)
    · right; left; exact eq_monomial_of_le_D126 hHK (hK_le_D126_of_eq (by omega)) (by norm_num) ha2 (by omega)
    · right; right; right; left; exact Subgroup.eq_of_le_of_card_ge (hK_le_D126_of_eq (by omega)) (by rw [card_D126, hK])
    · exact absurd rfl h1
  · obtain ⟨O3, hrest_eq⟩ := Finset.card_eq_one.mp hrc
    have hO3_mem : O3 ∈ rest := by rw [hrest_eq]; exact Finset.mem_singleton_self O3
    have hO3_ne1 : O3 ≠ O1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hO3_mem).2).1
    obtain ⟨ha3_dvd, ha3_ge3, hn3_12, hna3_dvd, _⟩ := hnonunip O3 hO3_ne1
    rw [hrest_eq, Finset.sum_singleton] at hsum_split
    have ha3_mem : Nat.card (rep O3).val ∈ [1, 3, 7, 9, 21, 63, 5, 13, 65] :=
      List.mem_cons_of_mem 1 (mem_divs_63_or_65 ⟨ha3_dvd, ha3_ge3⟩)
    have hn3_mem : nIdx (rep O3) ∈ [1, 2] := by rcases hn3_12 with h | h <;> simp [h]
    rcases arith_orbits hK6 hKG ha1_mem hA1_sylow.1 hA1_sylow.2 hn1_props.1 hn1_props.2
      hA1n1_lt hA1n1_dvd ha2_mem h2a2_dvd ha3_mem hn3_mem hna3_dvd hsum_split with
      ⟨h1, _⟩ | ⟨_, hres⟩
    · omega
    have hpow_orb : ∀ (M : G) (hMK : M ∈ K) (hM1 : M ≠ 1) (A : TI),
        Quotient.mk (MulAction.orbitRel K TI)
          ⟨K ⊓ C M, Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMK, hM1⟩, rfl⟩⟩ =
        Quotient.mk (MulAction.orbitRel K TI) A → M ^ Nat.card A.val = 1 := fun M hMK hM1 A hEq => by
      obtain ⟨k, hk⟩ := Quotient.exact hEq
      let AM : Subgroup G := K ⊓ C M
      have hk' : conjK k A.val = AM := congrArg Subtype.val hk
      have hcard_AM : Nat.card AM = Nat.card A.val := by
        rw [← hk']
        exact Nat.card_congr (MulAut.conj (k : G) |>.subgroupMap A.val).symm.toEquiv
      let _ : Fintype AM := Fintype.ofFinite AM
      have hpow : (⟨M, hMK, rfl⟩ : AM) ^ Fintype.card AM = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hcard_AM] at hpow
      simpa using congrArg Subtype.val hpow
    have hmem_three : ∀ M ∈ K, M = 1 ∨ M ^ 2 = 1 ∨ M ^ Nat.card A2.val = 1 ∨ M ^ Nat.card (rep O3).val = 1 := by
      intro M hMK
      by_cases hM1 : M = 1; exact Or.inl hM1
      right
      let AM : TI := ⟨K ⊓ C M, Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMK, hM1⟩, rfl⟩⟩
      let oM : Orb := Quotient.mk (MulAction.orbitRel K TI) AM
      by_cases h1 : oM = O1
      · left
        obtain ⟨k, hk⟩ := Quotient.exact h1
        have hk' : conjK k A1.val = AM.val := congrArg Subtype.val hk
        have hM_in : M ∈ conjK k A1.val := by rw [hk']; exact ⟨hMK, rfl⟩
        rcases Subgroup.mem_map.mp hM_in with ⟨y, hy, rfl⟩
        rw [sq]; exact (sq_eq_one_iff_tr_eq_zero _).mpr (by
          rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, tr_conj]
          exact tr_eq_zero_of_mem_C_unipotent τ_ne_one tr_τ hy.2)
      · by_cases h2 : oM = O2
        · exact Or.inr (Or.inl (hpow_orb M hMK hM1 A2 h2))
        · have h3 : oM = O3 := by
            have hmem : oM ∈ rest := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ oM⟩⟩
            rw [hrest_eq, Finset.mem_singleton] at hmem; exact hmem
          exact Or.inr (Or.inr (hpow_orb M hMK hM1 (rep O3) (by rw [hrep_mk O3]; exact h3)))
    rcases hres with ⟨hK, ha2, ha3⟩ | ⟨hK, ha2, ha3⟩ | hK
    · right; right; right; right; right; left
      have htr4 : ∀ M ∈ K, (tr M) ^ 4 = tr M := fun M hMK => by
        rcases hmem_three M hMK with rfl | h2 | h3 | h5
        · rw [tr_one]; norm_num
        · exact tr_pow_four_of_pow_eq_one (Or.inl h2)
        · rw [ha2] at h3; exact tr_pow_four_of_pow_eq_one (Or.inr (Or.inl h3))
        · rw [ha3] at h5; exact tr_pow_four_of_pow_eq_one (Or.inr (Or.inr h5))
      exact Subgroup.eq_of_le_of_card_ge (le_SL2F4_of_tr_pow_four hHK htr4) (by rw [card_SL2F4, hK])
    · right; right; right; right; left
      have hηK : diagHom η ∈ K := by
        let D9 : Subgroup G := (unitSubgroup 9).map diagHom
        have hcardD9 : Nat.card D9 = 9 := by
          have e : unitSubgroup 9 ≃ D9 := Equiv.ofBijective
            (fun u => ⟨diagHom u.val, u.val, u.prop, rfl⟩)
            ⟨fun _ _ h => Subtype.ext (diagHom_inj (Subtype.mk.inj h)),
             fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
          rw [← Nat.card_congr e, card_unitSubgroup (by norm_num)]
        have hA2_le_D9 : A2.val ≤ D9 := fun X hXA2 => by
          obtain ⟨u, rfl⟩ := (C_C3_eq_diag X).mp hXA2.2
          let _ : Fintype A2.val := Fintype.ofFinite _
          have hpow : (⟨diagHom u, hXA2⟩ : A2.val) ^ Fintype.card A2.val = 1 := pow_card_eq_one
          rw [← Nat.card_eq_fintype_card, ha2] at hpow
          exact ⟨u, diagHom_inj (by rw [map_pow, map_one]; exact congrArg Subtype.val hpow), rfl⟩
        have hA2_eq_D9 := Subgroup.eq_of_le_of_card_ge hA2_le_D9 (by rw [hcardD9, ha2])
        have hηD9 : diagHom η ∈ D9 := ⟨η, η_pow_nine, rfl⟩
        rw [← hA2_eq_D9] at hηD9
        exact hηD9.1
      have htr8 : ∀ M ∈ K, (tr M) ^ 8 = tr M := fun M hMK => by
        rcases hmem_three M hMK with rfl | h2 | h9 | h7
        · rw [tr_one]; norm_num
        · exact tr_pow_eight_of_pow_eq_one (Or.inl h2)
        · rw [ha2] at h9; exact tr_pow_eight_of_pow_eq_one (Or.inr (Or.inr h9))
        · rw [ha3] at h7; exact tr_pow_eight_of_pow_eq_one (Or.inr (Or.inl h7))
      exact Subgroup.eq_of_le_of_card_ge (le_SU2F8_of_tr_pow_eight hHK hηK htr8) (by rw [card_SU2F8, hK])
    · right; right; right; right; right; right
      exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, card_G, hK])

/-! ### Section 6: Verification of the `L_7` interval isomorphism -/

lemma mono_le_mono {U V : Subgroup F64ˣ} (h : U ≤ V) :
    monomialSubgroup U ≤ monomialSubgroup V := fun _ ⟨u, hu, hM⟩ => ⟨u, h hu, hM⟩

lemma unitSubgroup_le_of_dvd {d1 d2 : ℕ} (h : d1 ∣ d2) :
    unitSubgroup d1 ≤ unitSubgroup d2 := fun u hu => by
  obtain ⟨k, rfl⟩ := h; show u ^ (d1 * k) = 1; rw [pow_mul, show u ^ d1 = 1 from hu, one_pow]

lemma H_le_D42 : H ≤ D42 := mono_le_mono (unitSubgroup_le_of_dvd (by norm_num))
lemma H_le_D18 : H ≤ D18 := mono_le_mono (unitSubgroup_le_of_dvd (by norm_num))
lemma H_le_D126 : H ≤ D126 := mono_le_mono le_top
lemma D42_le_D126 : D42 ≤ D126 := mono_le_mono le_top
lemma D18_le_D126 : D18 ≤ D126 := mono_le_mono le_top

lemma D18_le_SU2F8 : D18 ≤ SU2F8 := by
  rintro M ⟨u, hu, rfl | rfl⟩ <;>
    have hu8 : (u : F64) ^ 8 = ((u⁻¹ : F64ˣ) : F64) := by
      have : u ^ 8 = u⁻¹ := mul_left_cancel (a := u) (by rw [mul_inv_cancel, ← pow_succ']; exact hu)
      rw [← Units.val_pow_eq_pow_val, this]
  · exact ⟨by simp [diagHom_val, hu8], by simp [diagHom_val]⟩
  · exact ⟨by simp [antiMat_entry], by simp [antiMat_entry, hu8]⟩

lemma H_le_SU2F8 : H ≤ SU2F8 := le_trans H_le_D18 D18_le_SU2F8

lemma H_le_SL2F4 : H ≤ SL2F4 := by
  have pow4 : ∀ u : F64ˣ, u ^ 3 = 1 → (u : F64) ^ 4 = u := fun u hu => by
    rw [← Units.val_pow_eq_pow_val, pow_succ, hu, one_mul]
  rintro M ⟨u, hu, rfl | rfl⟩ i j
  · have hui : (u⁻¹ : F64ˣ) ^ 3 = 1 := by rw [inv_pow, show u ^ 3 = 1 from hu, inv_one]
    match i, j with
    | 0, 0 => exact pow4 u hu
    | 0, 1 => exact (fixedSubfield 2).zero_mem
    | 1, 0 => exact (fixedSubfield 2).zero_mem
    | 1, 1 => exact pow4 u⁻¹ hui
  · have hui : (u⁻¹ : F64ˣ) ^ 3 = 1 := by rw [inv_pow, show u ^ 3 = 1 from hu, inv_one]
    show (antiMat u i j) ^ 4 = antiMat u i j
    rw [antiMat_entry]
    fin_cases i <;> fin_cases j <;> simp [pow4 u hu]

lemma not_D42_le_SU2F8 : ¬ (D42 ≤ SU2F8) := fun h => by
  have hmem : diagHom (ζ ^ 3) ∈ D42 :=
    ⟨ζ ^ 3, by show (ζ ^ 3) ^ 21 = 1; rw [← pow_mul, pow_eq_one_iff_dvd_63], Or.inl rfl⟩
  have h11 : (((ζ ^ 3)⁻¹ : F64ˣ) : F64) = ((ζ ^ 3 : F64ˣ) : F64) ^ 8 := (h hmem).1
  have hu : (ζ ^ 3)⁻¹ = (ζ ^ 3) ^ 8 := Units.ext (by rw [h11, ← Units.val_pow_eq_pow_val])
  have h27 : ζ ^ 27 = 1 := by
    have hmul : (ζ ^ 3) * (ζ ^ 3) ^ 8 = 1 := by rw [← hu, mul_inv_cancel]
    rwa [← pow_mul, ← pow_add] at hmul
  have := (pow_eq_one_iff_dvd_63 27).mp h27; omega

lemma not_D126_le_SU2F8 : ¬ (D126 ≤ SU2F8) := fun h => not_D42_le_SU2F8 (le_trans D42_le_D126 h)

def fL7 : Fin 7 → Set.Ici H
  | ⟨0, _⟩ => ⟨H, show H ≤ H from le_rfl⟩
  | ⟨1, _⟩ => ⟨D42, H_le_D42⟩
  | ⟨2, _⟩ => ⟨D18, H_le_D18⟩
  | ⟨3, _⟩ => ⟨D126, H_le_D126⟩
  | ⟨4, _⟩ => ⟨SU2F8, H_le_SU2F8⟩
  | ⟨5, _⟩ => ⟨SL2F4, H_le_SL2F4⟩
  | ⟨6, _⟩ => ⟨⊤, show H ≤ ⊤ from le_top⟩

lemma card_fL7 (i : Fin 7) : Nat.card (fL7 i).val = fL7Card i := by
  fin_cases i
  · exact card_H
  · exact card_D42
  · exact card_D18
  · exact card_D126
  · exact card_SU2F8
  · exact card_SL2F4
  · change Nat.card (⊤ : Subgroup G) = 262080
    rw [← card_G]; exact Nat.card_congr Subgroup.topEquiv.toEquiv

lemma fL7_order_iff (i j : Fin 7) : OMA.S_mo_85724.l7Le i j ↔ fL7 i ≤ fL7 j := by
  rw [l7Le_iff_B]
  by_cases hij : i = j
  · subst hij; exact iff_of_true (by rw [← l7Le_iff_B]; exact Or.inl rfl) le_rfl
  by_cases hi0 : i = 0
  · subst hi0; exact iff_of_true (by rw [← l7Le_iff_B]; exact Or.inr (Or.inl rfl)) (fL7 j).prop
  by_cases hj6 : j = 6
  · subst hj6; exact iff_of_true (by rw [← l7Le_iff_B]; exact Or.inr (Or.inr (Or.inl rfl))) le_top
  by_cases hdvd : fL7Card i ∣ fL7Card j
  · rcases l7_remaining_cases i j hij hi0 hj6 hdvd with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_true rfl D42_le_D126
    · exact iff_of_true rfl D18_le_D126
    · exact iff_of_true rfl D18_le_SU2F8
    · exact iff_of_false Bool.false_ne_true not_D42_le_SU2F8
    · exact iff_of_false Bool.false_ne_true not_D126_le_SU2F8
  · refine iff_of_false (fun h => hdvd (l7LeB_dvd i j h)) (fun hle => hdvd ?_)
    have h1 := Subgroup.card_dvd_of_le hle
    rwa [card_fL7 i, card_fL7 j] at h1

lemma fL7_bijective : Function.Bijective fL7 := by
  refine ⟨fun i j hij => ?_, fun ⟨K, hHK⟩ => ?_⟩
  · have hle1 := (fL7_order_iff i j).mpr (le_of_eq hij)
    have hle2 := (fL7_order_iff j i).mpr (le_of_eq hij.symm)
    fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_85724.l7Le]
  · rcases classify_overgroup K hHK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, Subtype.ext rfl⟩
    · exact ⟨1, Subtype.ext rfl⟩
    · exact ⟨2, Subtype.ext rfl⟩
    · exact ⟨3, Subtype.ext rfl⟩
    · exact ⟨4, Subtype.ext rfl⟩
    · exact ⟨5, Subtype.ext rfl⟩
    · exact ⟨6, Subtype.ext rfl⟩

end

end Mo85724

theorem OMA.solution : type_of% @OMA.S_mo_85724.main := by
  refine ⟨Mo85724.G, inferInstance, inferInstance, Mo85724.H,
    Equiv.ofBijective Mo85724.fL7 Mo85724.fL7_bijective, ?_⟩
  intro i j
  exact Mo85724.fL7_order_iff i j
