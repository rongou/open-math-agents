import OMAStatements.S_mo_401946
import Mathlib

-- Credit: @pankajarm
open OMA.S_mo_401946 Complex
open scoped ComplexConjugate

namespace X169B

noncomputable def ψ (x : G) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * I

theorem ψ_re (x : G) : (ψ x).re = x.1 := by simp [ψ]
theorem ψ_im (x : G) : (ψ x).im = x.2 := by simp [ψ]

theorem ψ_inj {x y : G} (h : ψ x = ψ y) : x = y := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [ψ_re, ψ_re] at h1
  rw [ψ_im, ψ_im] at h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem ψ_add (x y : G) : ψ (gAdd x y) = ψ x + ψ y := by
  simp only [ψ, gAdd]; push_cast; ring
theorem ψ_sub (x y : G) : ψ (gSub x y) = ψ x - ψ y := by
  simp only [ψ, gSub]; push_cast; ring
theorem ψ_neg (x : G) : ψ (gNeg x) = - ψ x := by
  simp only [ψ, gNeg]; push_cast; ring
theorem ψ_mul (x y : G) : ψ (gMul x y) = ψ x * ψ y := by
  simp only [ψ, gMul]; push_cast; ring_nf; rw [I_sq]; ring
theorem ψ_conj (x : G) : ψ (gConj x) = conj (ψ x) := by
  apply Complex.ext <;> simp [ψ, gConj]
theorem ψ_ofRat (q : ℚ) : ψ (gOfRat q) = (q : ℂ) := by simp [ψ, gOfRat]
theorem ψ_zero : ψ ((0 : ℚ), (0 : ℚ)) = 0 := by simp [ψ]
theorem ψ_one : ψ ((1 : ℚ), (0 : ℚ)) = 1 := by simp [ψ]
theorem ψ_I : ψ gI = I := by simp [ψ, gI]
theorem ψ_eq_zero {x : G} : ψ x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h; exact ψ_inj (h.trans ψ_zero.symm)
  · rintro rfl; exact ψ_zero

theorem gSum_ψ (n : ℕ) (f : Fin n → G) : ψ (gSum n f) = ∑ i, ψ (f i) := by
  induction n with
  | zero => simp [gSum, ψ]
  | succ n ih =>
    rw [gSum, ψ_add, ih, Fin.sum_univ_castSucc]
    rfl

theorem qSum_eq (n : ℕ) (f : Fin n → ℚ) : qSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [qSum]
  | succ n ih =>
    rw [qSum, ih, Fin.sum_univ_castSucc]
    rfl

noncomputable def hat (M : SMat) : Matrix (Fin 32) (Fin 32) ℂ := Matrix.of fun s t => ψ (M s t)

theorem hat_apply (M : SMat) (s t : Fin 32) : hat M s t = ψ (M s t) := rfl

theorem hat_inj {M N : SMat} (h : hat M = hat N) : M = N := by
  funext s t
  exact ψ_inj (congrFun (congrFun h s) t)

theorem hat_mul (M N : SMat) : hat (sMatMul M N) = hat M * hat N := by
  ext s t
  simp only [hat_apply, sMatMul, gSum_ψ, ψ_mul, Matrix.mul_apply]

theorem hat_id : hat sMatId = 1 := by
  ext s t
  simp only [hat_apply, sMatId, Matrix.one_apply]
  split_ifs
  · exact ψ_one
  · exact ψ_zero

/-! Monomial matrices -/

def mono (π : Fin 32 → Fin 32) (c : Fin 32 → ℂ) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun s t => if s = π t then c t else 0

theorem mono_mul (π₁ π₂ : Fin 32 → Fin 32) (c₁ c₂ : Fin 32 → ℂ) :
    mono π₁ c₁ * mono π₂ c₂ = mono (fun t => π₁ (π₂ t)) (fun t => c₁ (π₂ t) * c₂ t) := by
  ext s t
  simp only [mono, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π₂ t)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem mono_add (π : Fin 32 → Fin 32) (c₁ c₂ : Fin 32 → ℂ) :
    mono π c₁ + mono π c₂ = mono π (fun t => c₁ t + c₂ t) := by
  ext s t
  simp only [mono, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem mono_sub (π : Fin 32 → Fin 32) (c₁ c₂ : Fin 32 → ℂ) :
    mono π c₁ - mono π c₂ = mono π (fun t => c₁ t - c₂ t) := by
  ext s t
  simp only [mono, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem mono_smul (a : ℂ) (π : Fin 32 → Fin 32) (c : Fin 32 → ℂ) :
    a • mono π c = mono π (fun t => a * c t) := by
  ext s t
  simp only [mono, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

theorem mono_congr {π₁ π₂ : Fin 32 → Fin 32} {c₁ c₂ : Fin 32 → ℂ}
    (h1 : ∀ t, π₁ t = π₂ t) (h2 : ∀ t, c₁ t = c₂ t) : mono π₁ c₁ = mono π₂ c₂ := by
  have : π₁ = π₂ := funext h1
  have : c₁ = c₂ := funext h2
  subst_vars; rfl

theorem mono_id (c : ℂ) : mono (fun t => t) (fun _ => c) = c • 1 := by
  ext s t
  simp only [mono, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem mono_zero (π : Fin 32 → Fin 32) : mono π (fun _ => 0) = 0 := by
  ext s t
  simp only [mono, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> rfl

/-! Gaussian integers -/

def gz := ℤ × ℤ

def zmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

noncomputable def ψz (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * I

theorem ψz_mul (a b : ℤ × ℤ) : ψz (zmul a b) = ψz a * ψz b := by
  simp only [ψz, zmul]; push_cast; ring_nf; rw [I_sq]; ring
theorem ψz_add (a b : ℤ × ℤ) : ψz (a + b) = ψz a + ψz b := by
  simp only [ψz, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem ψz_sub (a b : ℤ × ℤ) : ψz (a - b) = ψz a - ψz b := by
  simp only [ψz, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-! Closed forms of the generators -/

def jwZ (t : Fin 32) (k : Fin 5) : ℤ := if bitsBelow t k % 2 = 0 then 1 else -1

def cDag (k : Fin 5) (t : Fin 32) : ℤ × ℤ := if hasBit t k = false then (jwZ t k, 0) else (0, 0)
def cAnn (k : Fin 5) (t : Fin 32) : ℤ × ℤ := if hasBit t k = true then (jwZ t k, 0) else (0, 0)

theorem ψz_jw (t : Fin 32) (k : Fin 5) : ψz (jwZ t k, 0) = ψ (gOfRat (jwSign t k)) := by
  simp only [ψz, ψ, gOfRat, jwZ, jwSign]
  split_ifs <;> simp

theorem hat_aDag (k : Fin 5) : hat (aDag k) = mono (fun t => toggleBit t k) (fun t => ψz (cDag k t)) := by
  ext s t
  simp only [hat_apply, aDag, mono, Matrix.of_apply, cDag]
  by_cases hb : hasBit t k = false
  · by_cases hs : s = toggleBit t k
    · simp [hb, hs, ψz_jw]
    · simp [hb, hs, ψ_zero]
  · by_cases hs : s = toggleBit t k
    · simp [hb, hs, ψ_zero, ψz]
    · simp [hb, hs, ψ_zero]

theorem hat_aAnn (k : Fin 5) : hat (aAnn k) = mono (fun t => toggleBit t k) (fun t => ψz (cAnn k t)) := by
  ext s t
  simp only [hat_apply, aAnn, mono, Matrix.of_apply, cAnn]
  by_cases hb : hasBit t k = true
  · by_cases hs : s = toggleBit t k
    · simp [hb, hs, ψz_jw]
    · simp [hb, hs, ψ_zero]
  · by_cases hs : s = toggleBit t k
    · simp [hb, hs, ψ_zero, ψz]
    · simp [hb, hs, ψ_zero]

def kOf (μ : Fin 10) : Fin 5 := ⟨μ.1 / 2, by omega⟩

def cg (μ : Fin 10) (t : Fin 32) : ℤ × ℤ :=
  if μ.1 % 2 = 0 then cDag (kOf μ) t + cAnn (kOf μ) t
  else zmul (0, 1) (cDag (kOf μ) t - cAnn (kOf μ) t)

noncomputable def Γ (μ : Fin 10) : Matrix (Fin 32) (Fin 32) ℂ := hat (gammaMat μ)

theorem Γ_eq (μ : Fin 10) : Γ μ = mono (fun t => toggleBit t (kOf μ)) (fun t => ψz (cg μ t)) := by
  by_cases hμ : μ.1 % 2 = 0
  · have : Γ μ = hat (aDag (kOf μ)) + hat (aAnn (kOf μ)) := by
      ext s t
      simp only [Γ, hat_apply, gammaMat, hμ, if_true, Matrix.add_apply, ψ_add]
      rfl
    rw [this, hat_aDag, hat_aAnn, mono_add]
    apply mono_congr (fun t => rfl)
    intro t
    simp only [cg, hμ, if_true, ψz_add]
  · have : Γ μ = I • (hat (aDag (kOf μ)) - hat (aAnn (kOf μ))) := by
      ext s t
      simp only [Γ, hat_apply, gammaMat, hμ, if_false, Matrix.smul_apply, Matrix.sub_apply,
        ψ_mul, ψ_sub, ψ_I, smul_eq_mul]
      rfl
    rw [this, hat_aDag, hat_aAnn, mono_sub, mono_smul]
    apply mono_congr (fun t => rfl)
    intro t
    simp only [cg, hμ, if_false, ψz_mul, ψz_sub]
    simp [ψz]

theorem tog_comm : ∀ (k l : Fin 5) (t : Fin 32),
    toggleBit (toggleBit t l) k = toggleBit (toggleBit t k) l := by decide +kernel

theorem tog_inv : ∀ (k : Fin 5) (t : Fin 32), toggleBit (toggleBit t k) k = t := by decide +kernel

theorem cliff_table : ∀ (μ ν : Fin 10) (t : Fin 32),
    zmul (cg μ (toggleBit t (kOf ν))) (cg ν t) + zmul (cg ν (toggleBit t (kOf μ))) (cg μ t) =
      if μ = ν then (2, 0) else (0, 0) := by decide +kernel

theorem cliff (μ ν : Fin 10) :
    Γ μ * Γ ν + Γ ν * Γ μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
  rw [Γ_eq, Γ_eq, mono_mul, mono_mul]
  rw [mono_congr (π₁ := fun t => toggleBit (toggleBit t (kOf μ)) (kOf ν))
    (π₂ := fun t => toggleBit (toggleBit t (kOf ν)) (kOf μ)) (fun t => tog_comm _ _ t)
    (fun t => rfl), mono_add]
  have hc : ∀ t, ψz (cg μ (toggleBit t (kOf ν))) * ψz (cg ν t) +
      ψz (cg ν (toggleBit t (kOf μ))) * ψz (cg μ t) = if μ = ν then (2 : ℂ) else 0 := by
    intro t
    rw [← ψz_mul, ← ψz_mul, ← ψz_add, cliff_table]
    split_ifs <;> simp [ψz]
  by_cases h : μ = ν
  · subst h
    rw [mono_congr (π₂ := fun t => t) (c₂ := fun _ => (2 : ℂ)) (fun t => tog_inv _ t)
      (fun t => by rw [hc]; simp), mono_id]
    simp
  · rw [mono_congr (π₂ := fun t => toggleBit (toggleBit t (kOf ν)) (kOf μ))
      (c₂ := fun _ => (0 : ℂ)) (fun t => rfl) (fun t => by rw [hc]; simp [h]), mono_zero]
    simp [h]

noncomputable def T (A : Mat10) : Matrix (Fin 32) (Fin 32) ℂ :=
  ∑ μ, ∑ ν, ((A μ ν : ℚ) : ℂ) • (Γ μ * Γ ν)

theorem hat_rho (A : Mat10) : hat (rhoSpin A) = (1 / 4 : ℂ) • T A := by
  ext s t
  simp only [hat_apply, rhoSpin, ψ_mul, gSum_ψ, ψ_ofRat, T, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Γ, ← hat_mul]
  congr 1
  simp [ψ]

theorem ΓΓ_apply (μ ν : Fin 10) (s t : Fin 32) : (Γ μ * Γ ν) s t =
    if s = toggleBit (toggleBit t (kOf ν)) (kOf μ) then
      ψz (cg μ (toggleBit t (kOf ν))) * ψz (cg ν t) else 0 := by
  rw [Γ_eq, Γ_eq, mono_mul]; rfl

theorem parity_tog : ∀ (k l : Fin 5) (t : Fin 32),
    (bitCount (toggleBit (toggleBit t l) k) % 2 = 0 ↔ bitCount t % 2 = 0) := by decide +kernel

theorem P1a (A : Mat10) : PreservesChirality (rhoSpin A) := by
  intro s t hst
  apply ψ_inj
  rw [ψ_zero, ← hat_apply, hat_rho]
  simp only [T, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ΓΓ_apply]
  have : ∀ μ ν : Fin 10, ¬ s = toggleBit (toggleBit t (kOf ν)) (kOf μ) := by
    intro μ ν h
    have := parity_tog (kOf μ) (kOf ν) t
    rw [← h] at this
    unfold isEvenSpinor at hst
    tauto
  simp [this]

abbrev M32 := Matrix (Fin 32) (Fin 32) ℂ

theorem ΓΓΓ (μ ν κ : Fin 10) : Γ μ * Γ ν * Γ κ - Γ κ * (Γ μ * Γ ν) =
    (if ν = κ then (2 : ℂ) else 0) • Γ μ - (if μ = κ then (2 : ℂ) else 0) • Γ ν := by
  have h1 : Γ ν * Γ κ = (if ν = κ then (2 : ℂ) else 0) • (1 : M32) - Γ κ * Γ ν :=
    eq_sub_of_add_eq (cliff ν κ)
  have h2 : Γ κ * Γ μ = (if μ = κ then (2 : ℂ) else 0) • (1 : M32) - Γ μ * Γ κ := by
    have := cliff μ κ
    rw [add_comm] at this
    exact eq_sub_of_add_eq this
  calc Γ μ * Γ ν * Γ κ - Γ κ * (Γ μ * Γ ν)
      = Γ μ * (Γ ν * Γ κ) - (Γ κ * Γ μ) * Γ ν := by noncomm_ring
    _ = _ := by
      rw [h1, h2]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      noncomm_ring

theorem T_comm (A : Mat10) (hA : IsSo10 A) (κ : Fin 10) :
    T A * Γ κ - Γ κ * T A = (4 : ℂ) • ∑ μ, ((A μ κ : ℚ) : ℂ) • Γ μ := by
  have e1 : T A * Γ κ - Γ κ * T A = ∑ μ, ∑ ν, ((A μ ν : ℚ) : ℂ) •
      (Γ μ * Γ ν * Γ κ - Γ κ * (Γ μ * Γ ν)) := by
    simp only [T, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib]
  rw [e1]
  simp only [ΓΓΓ, smul_sub, smul_smul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_smul,
    zero_smul]
  have h1 : (∑ x, ∑ y, ((A x y : ℚ) : ℂ) • if y = κ then (2 : ℂ) • Γ x else 0) =
      ∑ x, (2 * ((A x κ : ℚ) : ℂ)) • Γ x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single κ (fun b _ hb => by simp [hb]) (by simp)]
    simp [smul_smul, mul_comm]
  have h2 : (∑ x, ∑ y, ((A x y : ℚ) : ℂ) • if x = κ then (2 : ℂ) • Γ y else 0) =
      ∑ y, (2 * ((A κ y : ℚ) : ℂ)) • Γ y := by
    rw [Finset.sum_eq_single κ (fun b _ hb => by simp [hb]) (by simp)]
    simp [smul_smul, mul_comm]
  rw [h1, h2]
  have hs : ∀ ν, ((A κ ν : ℚ) : ℂ) = - ((A ν κ : ℚ) : ℂ) := by
    intro ν; rw [hA κ ν]; push_cast; ring
  simp only [hs, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← sub_smul]
  congr 1
  ring

theorem T_bracket (A B : Mat10) (hA : IsSo10 A) :
    T A * T B - T B * T A = (4 : ℂ) • T (mat10Bracket A B) := by
  have e : T A * T B - T B * T A = ∑ κ, ∑ l, ((B κ l : ℚ) : ℂ) •
      ((T A * Γ κ - Γ κ * T A) * Γ l + Γ κ * (T A * Γ l - Γ l * T A)) := by
    have : ∀ κ l, (T A * Γ κ - Γ κ * T A) * Γ l + Γ κ * (T A * Γ l - Γ l * T A) =
        T A * (Γ κ * Γ l) - Γ κ * Γ l * T A := by intro κ l; noncomm_ring
    simp only [this]
    rw [show T B = ∑ κ, ∑ l, ((B κ l : ℚ) : ℂ) • (Γ κ * Γ l) from rfl]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib, mul_assoc]
  rw [e]
  simp only [T_comm A hA]
  have hsum3 : ∀ f : Fin 10 → Fin 10 → Fin 10 → M32,
      ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
    intro f
    calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  have hT : T (mat10Bracket A B) = ∑ μ, ∑ l, ∑ κ, (((A μ κ : ℚ) : ℂ) * ((B κ l : ℚ) : ℂ)) •
      (Γ μ * Γ l) - ∑ μ, ∑ l, ∑ κ, (((B μ κ : ℚ) : ℂ) * ((A κ l : ℚ) : ℂ)) • (Γ μ * Γ l) := by
    simp only [T, mat10Bracket, mat10Mul, qSum_eq]
    push_cast
    simp only [← Finset.sum_sub_distrib, sub_smul, Finset.sum_smul]
  rw [hT]
  simp only [smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, smul_smul, smul_sub]
  rw [hsum3 (fun κ l μ => (((B κ l : ℚ) : ℂ) * (4 * ((A μ κ : ℚ) : ℂ))) • (Γ μ * Γ l))]
  have h2 : ∑ κ, ∑ l, ∑ μ, (((B κ l : ℚ) : ℂ) * (4 * ((A μ l : ℚ) : ℂ))) • (Γ κ * Γ μ) =
      - ∑ μ, ∑ l, ∑ κ, (4 * (((B μ κ : ℚ) : ℂ) * ((A κ l : ℚ) : ℂ))) • (Γ μ * Γ l) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← neg_smul]
    congr 1
    rw [hA y z]
    push_cast
    ring
  rw [h2, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro κ _
  congr 1
  ring

theorem hat_bracket (M N : SMat) : hat (sMatBracket M N) = hat M * hat N - hat N * hat M := by
  ext s t
  simp only [hat_apply, sMatBracket, ψ_sub, Matrix.sub_apply, ← hat_mul]

theorem P1b (A B : Mat10) (hA : IsSo10 A) :
    sMatBracket (rhoSpin A) (rhoSpin B) = rhoSpin (mat10Bracket A B) := by
  apply hat_inj
  rw [hat_bracket, hat_rho, hat_rho, hat_rho]
  have h := T_bracket A B hA
  have : T (mat10Bracket A B) = (1 / 4 : ℂ) • (T A * T B - T B * T A) := by
    rw [h, smul_smul]; norm_num
  rw [this]
  simp only [smul_mul_smul_comm, smul_sub, smul_smul]

theorem so10_iotaB (X : CMat5) (hX : ∀ p q : Fin 5, X q p = gNeg (gConj (X p q))) :
    IsSo10 (iotaB X) := by
  intro μ ν
  have h := hX ⟨μ.1 / 2, by omega⟩ ⟨ν.1 / 2, by omega⟩
  simp only [gNeg, gConj, neg_neg] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  simp only [iotaB]
  split_ifs <;> linarith

noncomputable def Dm (p : Fin 5) : M32 := hat (aDag p)
noncomputable def Nm (p : Fin 5) : M32 := hat (aAnn p)

def ev (p : Fin 5) : Fin 10 := ⟨2 * p.1, by omega⟩
def od (p : Fin 5) : Fin 10 := ⟨2 * p.1 + 1, by omega⟩

theorem ev_tab : ∀ (p : Fin 5) (t : Fin 32), kOf (ev p) = p ∧ cg (ev p) t = cDag p t + cAnn p t ∧
    kOf (od p) = p ∧ cg (od p) t = zmul (0, 1) (cDag p t - cAnn p t) := by decide +kernel

theorem Γ_ev (p : Fin 5) : Γ (ev p) = Dm p + Nm p := by
  rw [Γ_eq, Dm, Nm, hat_aDag, hat_aAnn, mono_add]
  apply mono_congr
  · intro t; rw [(ev_tab p t).1]
  · intro t; rw [(ev_tab p t).2.1, ψz_add]

theorem Γ_od (p : Fin 5) : Γ (od p) = I • (Dm p - Nm p) := by
  rw [Γ_eq, Dm, Nm, hat_aDag, hat_aAnn, mono_sub, mono_smul]
  apply mono_congr
  · intro t; rw [(ev_tab p t).2.2.1]
  · intro t; rw [(ev_tab p t).2.2.2, ψz_mul, ψz_sub]; simp [ψz]

theorem car_table : ∀ (p q : Fin 5) (t : Fin 32),
    zmul (cAnn p (toggleBit t q)) (cDag q t) + zmul (cDag q (toggleBit t p)) (cAnn p t) =
      if p = q then (1, 0) else (0, 0) := by decide +kernel

theorem car (p q : Fin 5) :
    Nm p * Dm q + Dm q * Nm p = (if p = q then (1 : ℂ) else 0) • (1 : M32) := by
  rw [Nm, Dm, hat_aDag, hat_aAnn, mono_mul, mono_mul]
  rw [mono_congr (π₁ := fun t => toggleBit (toggleBit t p) q)
    (π₂ := fun t => toggleBit (toggleBit t q) p) (fun t => tog_comm _ _ t)
    (fun t => rfl), mono_add]
  have hc : ∀ t, ψz (cAnn p (toggleBit t q)) * ψz (cDag q t) +
      ψz (cDag q (toggleBit t p)) * ψz (cAnn p t) = if p = q then (1 : ℂ) else 0 := by
    intro t
    rw [← ψz_mul, ← ψz_mul, ← ψz_add, car_table]
    split_ifs <;> simp [ψz]
  by_cases h : p = q
  · subst h
    rw [mono_congr (π₂ := fun t => t) (c₂ := fun _ => (1 : ℂ)) (fun t => tog_inv _ t)
      (fun t => by rw [hc]; simp), mono_id]
    simp
  · rw [mono_congr (π₂ := fun t => toggleBit (toggleBit t q) p)
      (c₂ := fun _ => (0 : ℂ)) (fun t => rfl) (fun t => by rw [hc]; simp [h]), mono_zero]
    simp [h]

theorem sum10 (F : Fin 10 → M32) : ∑ μ, F μ = ∑ p : Fin 5, (F (ev p) + F (od p)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_assoc]
  rfl

theorem iotaB_tab (X : CMat5) (p q : Fin 5) :
    iotaB X (ev p) (ev q) = (X p q).1 ∧ iotaB X (ev p) (od q) = -(X p q).2 ∧
    iotaB X (od p) (ev q) = (X p q).2 ∧ iotaB X (od p) (od q) = (X p q).1 := by
  have h1 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by simp)
  have h2 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by simp)
  have h3 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by simp; omega)
  have h4 : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by simp; omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [iotaB, ev, od] <;> simp [h1, h2, h3, h4]

theorem pq_ident (x : G) (D N D' N' : M32) :
    ((x.1 : ℚ) : ℂ) • ((D + N) * (D' + N')) + ((-x.2 : ℚ) : ℂ) • ((D + N) * (I • (D' - N'))) +
      (((x.2 : ℚ) : ℂ) • ((I • (D - N)) * (D' + N')) +
        ((x.1 : ℚ) : ℂ) • ((I • (D - N)) * (I • (D' - N')))) =
    (2 * ψ x) • (D * N') + (2 * conj (ψ x)) • (N * D') := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, ψ]
  match_scalars <;> simp [Complex.ext_iff] <;> ring_nf <;> simp

theorem T_iotaB_aux (X : CMat5) :
    T (iotaB X) = ∑ p, ∑ q, ((2 * ψ (X p q)) • (Dm p * Nm q) +
      (2 * conj (ψ (X p q))) • (Nm p * Dm q)) := by
  rw [T, sum10]
  simp only [sum10, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  obtain ⟨e1, e2, e3, e4⟩ := iotaB_tab X p q
  rw [e1, e2, e3, e4, Γ_ev, Γ_ev, Γ_od, Γ_od, ← pq_ident]

theorem T_iotaB (X : CMat5) (hX : IsSu5 X) :
    T (iotaB X) = (4 : ℂ) • ∑ p, ∑ q, ψ (X p q) • (Dm p * Nm q) := by
  rw [T_iotaB_aux]
  have hc : ∀ p q, conj (ψ (X p q)) = - ψ (X q p) := by
    intro p q; rw [hX.1 p q, ψ_neg, ψ_conj, neg_neg]
  have htr : ∑ p, conj (ψ (X p p)) = 0 := by
    rw [← map_sum, ← gSum_ψ, hX.2, ψ_zero, map_zero]
  have hND : ∀ p q, Nm p * Dm q = (if p = q then (1 : ℂ) else 0) • (1 : M32) - Dm q * Nm p :=
    fun p q => eq_sub_of_add_eq (car p q)
  simp only [hND, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_smul]
  have e1 : ∑ p, ∑ q, ((2 * conj (ψ (X p q))) * (if p = q then (1 : ℂ) else 0)) • (1 : M32) = 0 := by
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum, htr, mul_zero, zero_smul]
  have e2 : ∑ p, ∑ q, (2 * conj (ψ (X p q))) • (Dm q * Nm p) =
      - ∑ p, ∑ q, (2 * ψ (X p q)) • (Dm p * Nm q) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [hc, ← neg_smul]
    congr 1; ring
  rw [e1, e2, Finset.smul_sum]
  simp only [Finset.smul_sum, smul_smul, zero_sub, sub_neg_eq_add]
  rw [zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q _
  rw [← add_smul]
  congr 1; ring

theorem hat_ext (X : CMat5) : hat (extDeriv X) = ∑ p, ∑ q, ψ (X p q) • (Dm p * Nm q) := by
  ext s t
  simp only [hat_apply, OMA.S_mo_401946.extDeriv, gSum_ψ, ψ_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Dm, Nm, ← hat_mul]

theorem rho_iotaB (X : CMat5) (hX : IsSu5 X) : rhoSpin (iotaB X) = extDeriv X := by
  apply hat_inj
  rw [hat_rho, T_iotaB X hX, hat_ext, smul_smul]
  norm_num

def Kz (s t : Fin 32) (μ ν : Fin 10) : ℤ × ℤ :=
  if s = toggleBit (toggleBit t (kOf ν)) (kOf μ) then zmul (cg μ (toggleBit t (kOf ν))) (cg ν t)
  else (0, 0)

theorem ΓΓ_Kz (μ ν : Fin 10) (s t : Fin 32) : (Γ μ * Γ ν) s t = ψz (Kz s t μ ν) := by
  rw [ΓΓ_apply, Kz]
  split_ifs
  · rw [ψz_mul]
  · simp [ψz]

theorem T_apply (C : Mat10) (s t : Fin 32) :
    T C s t = ∑ μ, ∑ ν, ((C μ ν : ℚ) : ℂ) * ψz (Kz s t μ ν) := by
  simp only [T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ΓΓ_Kz]

def Wtab : ℕ → ℕ → List (Fin 32 × Fin 32 × (ℤ × ℤ))
  | 0, 1 => [(0, 0, (0, -1)), (3, 3, (0, 1)), (5, 5, (0, 1)), (6, 6, (0, -1))]
  | 0, 2 => [(0, 3, (-1, 0)), (3, 0, (1, 0)), (5, 6, (1, 0)), (6, 5, (-1, 0))]
  | 0, 3 => [(0, 3, (0, -1)), (3, 0, (0, -1)), (5, 6, (0, 1)), (6, 5, (0, 1))]
  | 0, 4 => [(0, 5, (-1, 0)), (3, 6, (-1, 0)), (5, 0, (1, 0)), (6, 3, (1, 0))]
  | 0, 5 => [(0, 5, (0, -1)), (3, 6, (0, -1)), (5, 0, (0, -1)), (6, 3, (0, -1))]
  | 0, 6 => [(0, 9, (-1, 0)), (3, 10, (-1, 0)), (9, 0, (1, 0)), (10, 3, (1, 0))]
  | 0, 7 => [(0, 9, (0, -1)), (3, 10, (0, -1)), (9, 0, (0, -1)), (10, 3, (0, -1))]
  | 0, 8 => [(0, 17, (-1, 0)), (3, 18, (-1, 0)), (17, 0, (1, 0)), (18, 3, (1, 0))]
  | 0, 9 => [(0, 17, (0, -1)), (3, 18, (0, -1)), (17, 0, (0, -1)), (18, 3, (0, -1))]
  | 1, 2 => [(0, 3, (0, -1)), (3, 0, (0, -1)), (5, 6, (0, -1)), (6, 5, (0, -1))]
  | 1, 3 => [(0, 3, (1, 0)), (3, 0, (-1, 0)), (5, 6, (1, 0)), (6, 5, (-1, 0))]
  | 1, 4 => [(0, 5, (0, -1)), (3, 6, (0, 1)), (5, 0, (0, -1)), (6, 3, (0, 1))]
  | 1, 5 => [(0, 5, (1, 0)), (3, 6, (-1, 0)), (5, 0, (-1, 0)), (6, 3, (1, 0))]
  | 1, 6 => [(0, 9, (0, -1)), (3, 10, (0, 1)), (9, 0, (0, -1)), (10, 3, (0, 1))]
  | 1, 7 => [(0, 9, (1, 0)), (3, 10, (-1, 0)), (9, 0, (-1, 0)), (10, 3, (1, 0))]
  | 1, 8 => [(0, 17, (0, -1)), (3, 18, (0, 1)), (17, 0, (0, -1)), (18, 3, (0, 1))]
  | 1, 9 => [(0, 17, (1, 0)), (3, 18, (-1, 0)), (17, 0, (-1, 0)), (18, 3, (1, 0))]
  | 2, 3 => [(0, 0, (0, -1)), (3, 3, (0, 1)), (5, 5, (0, -1)), (6, 6, (0, 1))]
  | 2, 4 => [(0, 6, (-1, 0)), (3, 5, (1, 0)), (5, 3, (-1, 0)), (6, 0, (1, 0))]
  | 2, 5 => [(0, 6, (0, -1)), (3, 5, (0, 1)), (5, 3, (0, 1)), (6, 0, (0, -1))]
  | 2, 6 => [(0, 10, (-1, 0)), (3, 9, (1, 0)), (9, 3, (-1, 0)), (10, 0, (1, 0))]
  | 2, 7 => [(0, 10, (0, -1)), (3, 9, (0, 1)), (9, 3, (0, 1)), (10, 0, (0, -1))]
  | 2, 8 => [(0, 18, (-1, 0)), (3, 17, (1, 0)), (17, 3, (-1, 0)), (18, 0, (1, 0))]
  | 2, 9 => [(0, 18, (0, -1)), (3, 17, (0, 1)), (17, 3, (0, 1)), (18, 0, (0, -1))]
  | 3, 4 => [(0, 6, (0, -1)), (3, 5, (0, -1)), (5, 3, (0, -1)), (6, 0, (0, -1))]
  | 3, 5 => [(0, 6, (1, 0)), (3, 5, (1, 0)), (5, 3, (-1, 0)), (6, 0, (-1, 0))]
  | 3, 6 => [(0, 10, (0, -1)), (3, 9, (0, -1)), (9, 3, (0, -1)), (10, 0, (0, -1))]
  | 3, 7 => [(0, 10, (1, 0)), (3, 9, (1, 0)), (9, 3, (-1, 0)), (10, 0, (-1, 0))]
  | 3, 8 => [(0, 18, (0, -1)), (3, 17, (0, -1)), (17, 3, (0, -1)), (18, 0, (0, -1))]
  | 3, 9 => [(0, 18, (1, 0)), (3, 17, (1, 0)), (17, 3, (-1, 0)), (18, 0, (-1, 0))]
  | 4, 5 => [(0, 0, (0, -1)), (3, 3, (0, -1)), (5, 5, (0, 1)), (6, 6, (0, 1))]
  | 4, 6 => [(0, 12, (-1, 0)), (5, 9, (1, 0)), (9, 5, (-1, 0)), (12, 0, (1, 0))]
  | 4, 7 => [(0, 12, (0, -1)), (5, 9, (0, 1)), (9, 5, (0, 1)), (12, 0, (0, -1))]
  | 4, 8 => [(0, 20, (-1, 0)), (5, 17, (1, 0)), (17, 5, (-1, 0)), (20, 0, (1, 0))]
  | 4, 9 => [(0, 20, (0, -1)), (5, 17, (0, 1)), (17, 5, (0, 1)), (20, 0, (0, -1))]
  | 5, 6 => [(0, 12, (0, -1)), (5, 9, (0, -1)), (9, 5, (0, -1)), (12, 0, (0, -1))]
  | 5, 7 => [(0, 12, (1, 0)), (5, 9, (1, 0)), (9, 5, (-1, 0)), (12, 0, (-1, 0))]
  | 5, 8 => [(0, 20, (0, -1)), (5, 17, (0, -1)), (17, 5, (0, -1)), (20, 0, (0, -1))]
  | 5, 9 => [(0, 20, (1, 0)), (5, 17, (1, 0)), (17, 5, (-1, 0)), (20, 0, (-1, 0))]
  | 6, 7 => [(0, 0, (0, -1)), (3, 3, (0, -1)), (5, 5, (0, -1)), (6, 6, (0, 1)), (9, 9, (0, 2))]
  | 6, 8 => [(0, 24, (-1, 0)), (9, 17, (1, 0)), (17, 9, (-1, 0)), (24, 0, (1, 0))]
  | 6, 9 => [(0, 24, (0, -1)), (9, 17, (0, 1)), (17, 9, (0, 1)), (24, 0, (0, -1))]
  | 7, 8 => [(0, 24, (0, -1)), (9, 17, (0, -1)), (17, 9, (0, -1)), (24, 0, (0, -1))]
  | 7, 9 => [(0, 24, (1, 0)), (9, 17, (1, 0)), (17, 9, (-1, 0)), (24, 0, (-1, 0))]
  | 8, 9 => [(6, 6, (0, -1)), (9, 9, (0, -1))]
  | _, _ => []

def cTab : ℕ → ℕ → ℤ
  | 0, 1 => 4
  | 0, 2 => 4
  | 0, 3 => 4
  | 0, 4 => 4
  | 0, 5 => 4
  | 0, 6 => 4
  | 0, 7 => 4
  | 0, 8 => 4
  | 0, 9 => 4
  | 1, 2 => 4
  | 1, 3 => 4
  | 1, 4 => 4
  | 1, 5 => 4
  | 1, 6 => 4
  | 1, 7 => 4
  | 1, 8 => 4
  | 1, 9 => 4
  | 2, 3 => 4
  | 2, 4 => 4
  | 2, 5 => 4
  | 2, 6 => 4
  | 2, 7 => 4
  | 2, 8 => 4
  | 2, 9 => 4
  | 3, 4 => 4
  | 3, 5 => 4
  | 3, 6 => 4
  | 3, 7 => 4
  | 3, 8 => 4
  | 3, 9 => 4
  | 4, 5 => 4
  | 4, 6 => 4
  | 4, 7 => 4
  | 4, 8 => 4
  | 4, 9 => 4
  | 5, 6 => 4
  | 5, 7 => 4
  | 5, 8 => 4
  | 5, 9 => 4
  | 6, 7 => 4
  | 6, 8 => 4
  | 6, 9 => 4
  | 7, 8 => 4
  | 7, 9 => 4
  | 8, 9 => 2
  | _, _ => 0

theorem Wtab_ok : ∀ α β : Fin 10, α < β → (∀ w ∈ Wtab α.1 β.1, bitCount w.1 % 2 = 0 ∧
    bitCount w.2.1 % 2 = 0) ∧ cTab α.1 β.1 ≠ 0 ∧ ∀ μ ν : Fin 10, μ ≠ ν →
    ((Wtab α.1 β.1).map (fun w => zmul w.2.2 (Kz w.1 w.2.1 μ ν))).sum =
      if μ = α ∧ ν = β then (cTab α.1 β.1, 0) else if μ = β ∧ ν = α then (-cTab α.1 β.1, 0)
      else (0, 0) := by decide +kernel

theorem ψz_list_sum (L : List (ℤ × ℤ)) : ψz L.sum = (L.map ψz).sum := by
  induction L with
  | nil => simp [ψz]
  | cons a L ih => rw [List.sum_cons, ψz_add, ih, List.map_cons, List.sum_cons]

theorem faith_pair (C : Mat10) (hC : IsSo10 C)
    (hz : ∀ s t : Fin 32, bitCount s % 2 = 0 → bitCount t % 2 = 0 → T C s t = 0)
    (α β : Fin 10) (hαβ : α < β) : C α β = 0 := by
  obtain ⟨hev, hc0, hV⟩ := Wtab_ok α β hαβ
  set W := Wtab α.1 β.1
  have h0 : (W.map (fun w => ψz w.2.2 * T C w.1 w.2.1)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    rw [hz _ _ (hev w hw).1 (hev w hw).2, mul_zero]
  have h1 : (W.map (fun w => ψz w.2.2 * T C w.1 w.2.1)).sum =
      ∑ μ, ∑ ν, ((C μ ν : ℚ) : ℂ) * ψz ((W.map (fun w => zmul w.2.2 (Kz w.1 w.2.1 μ ν))).sum) := by
    simp only [ψz_list_sum, List.map_map]
    clear h0 hV hev
    induction W with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, Function.comp_apply]
      congr 1
      rw [T_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro μ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ν _
      rw [ψz_mul]; ring
  have hdiag : ∀ μ, C μ μ = 0 := by intro μ; have := hC μ μ; linarith
  clear hz
  have h2 : ∀ μ ν, ((C μ ν : ℚ) : ℂ) * ψz ((W.map (fun w => zmul w.2.2 (Kz w.1 w.2.1 μ ν))).sum) =
      (if μ = α then (if ν = β then ((C α β : ℚ) : ℂ) * (cTab α.1 β.1 : ℂ) else 0) else 0) +
      (if μ = β then (if ν = α then ((C β α : ℚ) : ℂ) * (-(cTab α.1 β.1 : ℂ)) else 0) else 0) := by
    intro μ ν
    clear h0 h1
    have hne : α ≠ β := ne_of_lt hαβ
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h1 : μ = α
      · subst h1; simp [hdiag, hne]
      · by_cases h2 : μ = β
        · subst h2; simp [hdiag, hne.symm]
        · simp [hdiag, h1, h2]
    · rw [hV μ ν hμν]
      split_ifs with ha hb h5 h6 h7 h8 h9 h10 <;> simp_all [ψz]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  clear h2 hV
  have hs : ((C β α : ℚ) : ℂ) = -((C α β : ℚ) : ℂ) := by rw [hC α β]; push_cast; ring
  rw [hs] at h1
  have h4 : (2 * (cTab α.1 β.1 : ℂ)) * ((C α β : ℚ) : ℂ) = 0 := by rw [← h0, h1]; ring
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd (by exact_mod_cast (by simpa using h : (cTab α.1 β.1 : ℂ) = 0)) hc0
  · exact_mod_cast h

theorem T_sub (A B : Mat10) : T (fun μ ν => A μ ν - B μ ν) = T A - T B := by
  simp only [T, ← Finset.sum_sub_distrib, ← sub_smul]
  push_cast; rfl

theorem P1c (A B : Mat10) (hA : IsSo10 A) (hB : IsSo10 B)
    (h : EqOnEven (rhoSpin A) (rhoSpin B)) : A = B := by
  set C : Mat10 := fun μ ν => A μ ν - B μ ν with hCdef
  have hC : IsSo10 C := by intro μ ν; simp only [C]; rw [hA μ ν, hB μ ν]; ring
  have hz : ∀ s t : Fin 32, bitCount s % 2 = 0 → bitCount t % 2 = 0 → T C s t = 0 := by
    intro s t hs ht
    have e := congrArg ψ (h s t hs ht)
    rw [← hat_apply, ← hat_apply, hat_rho, hat_rho] at e
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    rw [hCdef, T_sub, Matrix.sub_apply]
    have : T A s t = T B s t := by
      have h4 : (4 : ℂ) * ((1 / 4) * T A s t) = 4 * ((1 / 4) * T B s t) := by rw [e]
      simpa using h4
    rw [this, sub_self]
  have hC0 : ∀ μ ν, C μ ν = 0 := by
    intro μ ν
    rcases lt_trichotomy μ ν with h1 | h1 | h1
    · exact faith_pair C hC hz μ ν h1
    · subst h1; have := hC μ μ; linarith
    · have := faith_pair C hC hz ν μ h1; rw [hC ν μ, this]; simp
  funext μ ν
  have := hC0 μ ν
  simp only [C] at this
  linarith

theorem su5_conj (X : CMat5) (hX : IsSu5 X) : IsSu5 (cmat5Conj X) := by
  refine ⟨fun p q => ?_, ?_⟩
  · simp only [cmat5Conj]; rw [hX.1 p q]; simp [gConj, gNeg]
  · apply ψ_inj
    rw [gSum_ψ, ψ_zero]
    simp only [cmat5Conj, ψ_conj]
    rw [← map_sum, ← gSum_ψ, hX.2, ψ_zero, map_zero]

theorem rho_iotaA (X : CMat5) (hX : IsSu5 X) :
    rhoSpin (iotaA X) = OMA.S_mo_401946.extDeriv (cmat5Conj X) :=
  rho_iotaB (cmat5Conj X) (su5_conj X hX)

theorem bc_table : ∀ (p q : Fin 5) (t : Fin 32),
    bitCount (toggleBit (toggleBit t q) p) ≠ bitCount t →
      zmul (cDag p (toggleBit t q)) (cAnn q t) = (0, 0) := by decide +kernel

theorem ext_bc (X : CMat5) (s t : Fin 32) (h : bitCount s ≠ bitCount t) :
    OMA.S_mo_401946.extDeriv X s t = (0, 0) := by
  apply ψ_inj
  rw [← hat_apply, hat_ext, ψ_zero]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Dm, Nm, hat_aDag, hat_aAnn,
    mono_mul]
  simp only [mono, Matrix.of_apply]
  apply Finset.sum_eq_zero; intro p _
  apply Finset.sum_eq_zero; intro q _
  split_ifs with hs
  · subst hs
    rw [← ψz_mul, bc_table p q t h]; simp [ψz]
  · simp

theorem P1 : Part1 := by
  refine ⟨fun A _ => P1a A, fun A B hA _ => P1b A B hA, fun A B hA hB h => P1c A B hA hB h,
    fun X hX => ⟨so10_iotaB X hX.1, so10_iotaB (cmat5Conj X) (su5_conj X hX).1⟩,
    fun X hX => ⟨rho_iotaB X hX, rho_iotaA X hX, fun s t h => ?_⟩⟩
  rw [rho_iotaB X hX, rho_iotaA X hX]
  exact ⟨ext_bc X s t h, ext_bc _ s t h⟩

/-! Part 3 -/

def nz (p : Fin 5) (s : Fin 32) : ℤ × ℤ := zmul (cDag p (toggleBit s p)) (cAnn p s)

theorem hat_ext_apply (X : CMat5) (u s : Fin 32) : hat (OMA.S_mo_401946.extDeriv X) u s =
    ∑ p, ∑ q, ψ (X p q) * (if u = toggleBit (toggleBit s q) p then
      ψz (cDag p (toggleBit s q)) * ψz (cAnn q s) else 0) := by
  rw [hat_ext]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Dm, Nm, hat_aDag, hat_aAnn,
    mono_mul]
  rfl

theorem ψz_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    ψz (∑ i ∈ s, f i) = ∑ i ∈ s, ψz (f i) := map_sum (AddMonoidHom.mk' ψz ψz_add) f s

theorem hat_ext_diag (X : CMat5) (hz : Fin 5 → ℤ × ℤ) (hd : ∀ p, ψ (X p p) = ψz (hz p))
    (ho : ∀ p q, p ≠ q → X p q = (0, 0)) (u s : Fin 32) :
    hat (OMA.S_mo_401946.extDeriv X) u s =
      if u = s then ψz (∑ p, zmul (hz p) (nz p s)) else 0 := by
  rw [hat_ext_apply]
  have : ∀ p q, ψ (X p q) * (if u = toggleBit (toggleBit s q) p then
      ψz (cDag p (toggleBit s q)) * ψz (cAnn q s) else 0) =
      if p = q then (if u = s then ψz (zmul (hz p) (nz p s)) else 0) else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [tog_inv, if_pos rfl, hd, nz, ψz_mul, ψz_mul]
      split_ifs <;> simp
    · rw [ho p q hpq, ψ_zero, zero_mul, if_neg hpq]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs
  · rw [ψz_sum]
  · simp

theorem ψz_inj {a b : ℤ × ℤ} (h : ψz a = ψz b) : a = b := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [ψz] at h1 h2
  exact Prod.ext h1 h2

def Hm : CMat5 := fun p q => if p = q then (if p.1 = 0 then ((0 : ℚ), (4 : ℚ)) else (0, -1))
  else (0, 0)
def hzB (p : Fin 5) : ℤ × ℤ := if p.1 = 0 then (0, 4) else (0, -1)
def hzA (p : Fin 5) : ℤ × ℤ := if p.1 = 0 then (0, -4) else (0, 1)

theorem Hm_su5 : IsSu5 Hm := by
  unfold IsSu5
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem eig_tab : (∑ p, zmul (hzB p) (nz p 3)) = (0, 3) ∧
    ∀ u : Fin 32, bitCount u % 2 = 0 → (∑ p, zmul (hzA p) (nz p u)) ≠ (0, 3) := by
  decide +kernel

theorem P3a : ¬∃ P Pinv : SMat,
    IsEvenIntertwiner P Pinv (fun X => rhoSpin (iotaB X)) (fun X => rhoSpin (iotaA X)) := by
  rintro ⟨P, Pinv, hP, _, _, h2, h3⟩
  have hM := h3 Hm Hm_su5
  simp only at hM
  rw [rho_iotaB _ Hm_su5, rho_iotaA _ Hm_su5] at hM
  have hdB : ∀ p, ψ (Hm p p) = ψz (hzB p) := by
    intro p; fin_cases p <;> simp [Hm, ψ, ψz, hzB]
  have hoB : ∀ p q, p ≠ q → Hm p q = (0, 0) := by intro p q h; simp [Hm, h]
  have hdA : ∀ p, ψ (cmat5Conj Hm p p) = ψz (hzA p) := by
    intro p; fin_cases p <;> simp [cmat5Conj, gConj, Hm, ψ, ψz, hzA]
  have hoA : ∀ p q, p ≠ q → cmat5Conj Hm p q = (0, 0) := by
    intro p q h; simp [cmat5Conj, gConj, Hm, h]
  have hcol : ∀ u, P u 3 = (0, 0) := by
    intro u
    by_cases hu : bitCount u % 2 = 0
    · have e := congrArg ψ (hM u 3 hu (show bitCount 3 % 2 = 0 by decide))
      rw [← hat_apply, ← hat_apply, hat_mul, hat_mul, Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [hat_ext_diag Hm hzB hdB hoB, hat_ext_diag (cmat5Conj Hm) hzA hdA hoA,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at e
      rw [eig_tab.1] at e
      have hne : ψz (0, 3) - ψz (∑ p, zmul (hzA p) (nz p u)) ≠ 0 := by
        intro h
        exact eig_tab.2 u hu (ψz_inj (sub_eq_zero.mp h)).symm
      have : hat P u 3 * (ψz (0, 3) - ψz (∑ p, zmul (hzA p) (nz p u))) = 0 := by
        rw [mul_sub, e]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact ψ_eq_zero.mp h
      · exact absurd h hne
    · apply hP u 3
      unfold isEvenSpinor
      constructor
      · intro h; exact absurd h hu
      · intro h; exact absurd (show bitCount 3 % 2 = 0 by decide) h
  have e := congrArg ψ (h2 3 3 (show bitCount 3 % 2 = 0 by decide)
    (show bitCount 3 % 2 = 0 by decide))
  rw [← hat_apply, ← hat_apply, hat_mul, hat_id, Matrix.mul_apply] at e
  simp only [hat_apply, hcol, ψ_zero, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at e
  exact zero_ne_one e

theorem Γ_mul_mono (a : Fin 10) (p : Fin 32 → Fin 32) (c : Fin 32 → ℤ × ℤ) :
    Γ a * mono p (fun t => ψz (c t)) = mono (fun t => toggleBit (p t) (kOf a))
      (fun t => ψz (zmul (cg a (p t)) (c t))) := by
  rw [Γ_eq, mono_mul]
  apply mono_congr (fun t => rfl)
  intro t; rw [ψz_mul]

def p9 (t : Fin 32) : Fin 32 := toggleBit t (kOf 9)
def c9 (t : Fin 32) : ℤ × ℤ := cg 9 t
def p79 (t : Fin 32) : Fin 32 := toggleBit (p9 t) (kOf 7)
def c79 (t : Fin 32) : ℤ × ℤ := zmul (cg 7 (p9 t)) (c9 t)
def p579 (t : Fin 32) : Fin 32 := toggleBit (p79 t) (kOf 5)
def c579 (t : Fin 32) : ℤ × ℤ := zmul (cg 5 (p79 t)) (c79 t)
def p3579 (t : Fin 32) : Fin 32 := toggleBit (p579 t) (kOf 3)
def c3579 (t : Fin 32) : ℤ × ℤ := zmul (cg 3 (p579 t)) (c579 t)
def pC (t : Fin 32) : Fin 32 := toggleBit (p3579 t) (kOf 1)
def cC (t : Fin 32) : ℤ × ℤ := zmul (cg 1 (p3579 t)) (c3579 t)
def p3 (t : Fin 32) : Fin 32 := toggleBit t (kOf 3)
def c3 (t : Fin 32) : ℤ × ℤ := cg 3 t
def pS (t : Fin 32) : Fin 32 := toggleBit (p3 t) (kOf 1)
def cS (t : Fin 32) : ℤ × ℤ := zmul (cg 1 (p3 t)) (c3 t)

theorem Γ_def (μ : Fin 10) : hat (gammaMat μ) = Γ μ := rfl

theorem hat_gammaC : hat gammaC = mono pC (fun t => ψz (cC t)) := by
  have h9 : Γ 9 = mono p9 (fun t => ψz (c9 t)) := Γ_eq 9
  simp only [gammaC, hat_mul, Γ_def, h9, Γ_mul_mono]
  rfl

theorem hat_spinG2 : hat spinG2 = mono pS (fun t => ψz (cS t)) := by
  have h3 : Γ 3 = mono p3 (fun t => ψz (c3 t)) := Γ_eq 3
  simp only [spinG2, hat_mul, Γ_def, h3, Γ_mul_mono]
  rfl

def dC (κ : Fin 10) : ℤ := if κ.1 % 2 = 0 then 1 else -1
def dG (κ : Fin 10) : ℤ := if κ.1 = 1 ∨ κ.1 = 3 then -1 else 1

theorem gC_tab : ∀ t : Fin 32, pC (pC t) = t ∧ zmul (cC (pC t)) (cC t) = (1, 0) ∧
    (bitCount (pC t) % 2 = 0 ↔ ¬ bitCount t % 2 = 0) := by decide +kernel

theorem gC_conj_tab : ∀ (κ : Fin 10) (t : Fin 32),
    pC (toggleBit (pC t) (kOf κ)) = toggleBit t (kOf κ) ∧
    zmul (zmul (cC (toggleBit (pC t) (kOf κ))) (cg κ (pC t))) (cC t) =
      zmul (-dC κ, 0) (cg κ t) := by decide +kernel

theorem S_tab : ∀ t : Fin 32, pS (pS t) = t ∧ zmul (cS (pS t)) (cS t) = (-1, 0) ∧
    (bitCount (pS t) % 2 = 0 ↔ bitCount t % 2 = 0) := by decide +kernel

theorem S_comm_tab : ∀ (κ : Fin 10) (t : Fin 32),
    pS (toggleBit t (kOf κ)) = toggleBit (pS t) (kOf κ) ∧
    zmul (cS (toggleBit t (kOf κ))) (cg κ t) = zmul (dG κ, 0) (zmul (cg κ (pS t)) (cS t)) := by
  decide +kernel

theorem GG : hat gammaC * hat gammaC = 1 := by
  rw [hat_gammaC, mono_mul, show (1 : M32) = (1 : ℂ) • 1 by simp, ← mono_id]
  apply mono_congr
  · intro t; exact (gC_tab t).1
  · intro t; rw [← ψz_mul, (gC_tab t).2.1]; simp [ψz]

theorem GΓG (κ : Fin 10) : hat gammaC * Γ κ * hat gammaC = ((-dC κ : ℤ) : ℂ) • Γ κ := by
  rw [hat_gammaC, Γ_eq, mono_mul, mono_mul, mono_smul]
  apply mono_congr
  · intro t; exact (gC_conj_tab κ t).1
  · intro t
    rw [← ψz_mul, ← ψz_mul, (gC_conj_tab κ t).2, ψz_mul]
    simp [ψz]

theorem GΓΓG (μ ν : Fin 10) : hat gammaC * Γ μ * Γ ν * hat gammaC =
    (((dC μ * dC ν : ℤ) : ℂ)) • (Γ μ * Γ ν) := by
  have e : hat gammaC * Γ μ * hat gammaC * (hat gammaC * Γ ν * hat gammaC) =
      hat gammaC * Γ μ * (hat gammaC * hat gammaC) * Γ ν * hat gammaC := by noncomm_ring
  rw [GG, mul_one, GΓG, GΓG, smul_mul_smul_comm] at e
  rw [← e]
  congr 1
  push_cast; ring

theorem GTG (A : Mat10) : hat gammaC * T A * hat gammaC =
    T (fun μ ν => (dC μ : ℚ) * A μ ν * (dC ν : ℚ)) := by
  simp only [T, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  rw [← mul_assoc, GΓΓG, smul_smul]
  congr 1
  push_cast; ring

theorem SS : hat spinG2 * hat spinG2 = -1 := by
  rw [hat_spinG2, mono_mul, ← neg_one_smul ℂ (1 : M32), ← mono_id]
  apply mono_congr
  · intro t; exact (S_tab t).1
  · intro t; rw [← ψz_mul, (S_tab t).2.1]; simp [ψz]

theorem SΓ (κ : Fin 10) : hat spinG2 * Γ κ = ((dG κ : ℤ) : ℂ) • (Γ κ * hat spinG2) := by
  rw [hat_spinG2, Γ_eq, mono_mul, mono_mul, mono_smul]
  apply mono_congr
  · intro t; exact (S_comm_tab κ t).1
  · intro t
    rw [← ψz_mul, ← ψz_mul, (S_comm_tab κ t).2, ψz_mul]
    simp [ψz]

theorem SΓΓ (μ ν : Fin 10) : hat spinG2 * (Γ μ * Γ ν) =
    ((dG μ * dG ν : ℤ) : ℂ) • (Γ μ * Γ ν * hat spinG2) := by
  calc hat spinG2 * (Γ μ * Γ ν) = (hat spinG2 * Γ μ) * Γ ν := by rw [mul_assoc]
    _ = ((dG μ : ℤ) : ℂ) • (Γ μ * (hat spinG2 * Γ ν)) := by
        rw [SΓ, smul_mul_assoc, mul_assoc]
    _ = _ := by
        rw [SΓ, mul_smul_comm, smul_smul, ← mul_assoc]
        push_cast; ring_nf

theorem ST (A : Mat10) : hat spinG2 * T A =
    T (fun μ ν => (dG μ : ℚ) * A μ ν * (dG ν : ℚ)) * hat spinG2 := by
  simp only [T, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  rw [SΓΓ, smul_smul]
  congr 1
  push_cast; ring

theorem diag_conj (d e : Fin 10 → ℚ) (A : Mat10) (μ ν : Fin 10) :
    mat10Mul (diagMat10 d) (mat10Mul A (diagMat10 e)) μ ν = d μ * A μ ν * e ν := by
  simp only [mat10Mul, qSum_eq, diagMat10]
  rw [Finset.sum_eq_single μ]
  · rw [if_pos rfl, Finset.sum_eq_single ν]
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

theorem matC_eq : matC = diagMat10 (fun μ => ((dC μ : ℤ) : ℚ)) := by
  funext μ ν; simp only [matC, diagMat10, dC]; split_ifs <;> simp
theorem matG2_eq : matG2 = diagMat10 (fun μ => ((dG μ : ℤ) : ℚ)) := by
  funext μ ν; simp only [matG2, diagMat10, dG]; split_ifs <;> simp

theorem CiotaC (X : CMat5) : mat10Mul matC (mat10Mul (iotaB X) matC) = iotaA X := by
  funext μ ν
  rw [matC_eq, diag_conj]
  simp only [iotaA, iotaB, cmat5Conj, gConj, dC]
  split_ifs <;> push_cast <;> ring

theorem P3 : Part3 := by
  refine ⟨P3a, ⟨by decide +kernel, by decide +kernel, by decide +kernel, CiotaC⟩, ?_, ?_, ?_, ?_⟩
  · apply hat_inj; rw [hat_mul, GG, hat_id]
  · intro s t hst
    apply ψ_inj
    rw [← hat_apply, hat_gammaC, ψ_zero]
    simp only [mono, Matrix.of_apply]
    split_ifs with h
    · exfalso
      have := (gC_tab t).2.2
      rw [← h] at this
      unfold isEvenSpinor at hst
      tauto
    · rfl
  · intro A _
    apply hat_inj
    rw [hat_mul, hat_mul, hat_rho, hat_rho, smul_mul_assoc, mul_smul_comm, ← mul_assoc, GTG,
      matC_eq]
    congr 2
    funext μ ν
    rw [diag_conj]
  · intro X _
    apply hat_inj
    rw [hat_mul, hat_mul, hat_rho, hat_rho, smul_mul_assoc, mul_smul_comm, ← mul_assoc, GTG,
      ← CiotaC, matC_eq]
    congr 2
    funext μ ν
    rw [diag_conj]

/-! Part 2 -/

def X02 : CMat5 := fun p q =>
  if p.1 = 0 ∧ q.1 = 2 then ((1 : ℚ), (0 : ℚ)) else if p.1 = 2 ∧ q.1 = 0 then (-1, 0) else (0, 0)

theorem X02_su5 : IsSu5 X02 := by
  unfold IsSu5
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem P2A : mat10Mul (mat10Transpose matG1) matG1 = mat10Id ∧
    ∃ X : CMat5, IsSu5 X ∧
      mat10Mul matG1 (mat10Mul (iotaB X) (mat10Transpose matG1)) ≠ iotaB X ∧
      mat10Mul matG1 (mat10Mul (iotaA X) (mat10Transpose matG1)) ≠ iotaA X :=
  ⟨by decide +kernel, Hm, Hm_su5, by decide +kernel, by decide +kernel⟩

theorem P2B : mat10Mul (mat10Transpose matG2) matG2 = mat10Id ∧
   diagDet10 (fun μ => if μ.1 = 1 ∨ μ.1 = 3 then -1 else 1) = 1 ∧
   PreservesChirality spinG2 ∧
   sMatMul spinG2 spinG2 = (fun s t => gNeg (sMatId s t)) ∧
   (∀ A : Mat10, IsSo10 A →
     sMatMul spinG2 (rhoSpin A) =
       sMatMul (rhoSpin (mat10Mul matG2 (mat10Mul A matG2))) spinG2) ∧
   (∃ X : CMat5, IsSu5 X ∧
     ∀ Y : CMat5, IsSu5 Y →
       mat10Mul matG2 (mat10Mul (iotaB X) matG2) ≠ iotaB Y ∧
       mat10Mul matG2 (mat10Mul (iotaA X) matG2) ≠ iotaA Y) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    apply ψ_inj
    rw [← hat_apply, hat_spinG2, ψ_zero]
    simp only [mono, Matrix.of_apply]
    split_ifs with h
    · exfalso
      have := (S_tab t).2.2
      rw [← h] at this
      unfold isEvenSpinor at hst
      tauto
    · rfl
  · apply hat_inj
    rw [hat_mul, SS]
    ext s t
    rw [hat_apply, ψ_neg, Matrix.neg_apply, ← hat_apply (sMatId), hat_id]
  · intro A _
    apply hat_inj
    rw [hat_mul, hat_mul, hat_rho, hat_rho, mul_smul_comm, smul_mul_assoc, ST, matG2_eq]
    congr 3
    funext μ ν
    rw [diag_conj]
  · refine ⟨X02, X02_su5, fun Y _ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := congrFun (congrFun h 0) 4
      have h2 := congrFun (congrFun h 1) 5
      have e1 : mat10Mul matG2 (mat10Mul (iotaB X02) matG2) 0 4 = 1 := by decide +kernel
      have e2 : mat10Mul matG2 (mat10Mul (iotaB X02) matG2) 1 5 = -1 := by decide +kernel
      rw [e1] at h1; rw [e2] at h2
      have r1 : iotaB Y 0 4 = (Y 0 2).1 := rfl
      have r2 : iotaB Y 1 5 = (Y 0 2).1 := rfl
      rw [r1] at h1; rw [r2] at h2
      linarith
    · have h1 := congrFun (congrFun h 0) 4
      have h2 := congrFun (congrFun h 1) 5
      have e1 : mat10Mul matG2 (mat10Mul (iotaA X02) matG2) 0 4 = 1 := by decide +kernel
      have e2 : mat10Mul matG2 (mat10Mul (iotaA X02) matG2) 1 5 = -1 := by decide +kernel
      rw [e1] at h1; rw [e2] at h2
      have r1 : iotaA Y 0 4 = (Y 0 2).1 := rfl
      have r2 : iotaA Y 1 5 = (Y 0 2).1 := rfl
      rw [r1] at h1; rw [r2] at h2
      linarith

theorem sumQ10 (f : Fin 10 → ℚ) : ∑ κ, f κ = ∑ r : Fin 5, (f (ev r) + f (od r)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_assoc]
  rfl

theorem evod : ∀ μ : Fin 10, μ = ev (kOf μ) ∨ μ = od (kOf μ) := by decide

theorem mulL_ev (A : Mat10) (X : CMat5) (μ : Fin 10) (q : Fin 5) :
    mat10Mul A (iotaB X) μ (ev q) = ∑ r, (A μ (ev r) * (X r q).1 + A μ (od r) * (X r q).2) := by
  simp only [mat10Mul, qSum_eq, sumQ10]
  apply Finset.sum_congr rfl; intro r _
  rw [(iotaB_tab X r q).1, (iotaB_tab X r q).2.2.1]

theorem mulL_od (A : Mat10) (X : CMat5) (μ : Fin 10) (q : Fin 5) :
    mat10Mul A (iotaB X) μ (od q) = ∑ r, (-(A μ (ev r) * (X r q).2) + A μ (od r) * (X r q).1) := by
  simp only [mat10Mul, qSum_eq, sumQ10]
  apply Finset.sum_congr rfl; intro r _
  rw [(iotaB_tab X r q).2.1, (iotaB_tab X r q).2.2.2]; ring

theorem mulR_ev (A : Mat10) (X : CMat5) (ν : Fin 10) (p : Fin 5) :
    mat10Mul (iotaB X) A (ev p) ν = ∑ r, ((X p r).1 * A (ev r) ν - (X p r).2 * A (od r) ν) := by
  simp only [mat10Mul, qSum_eq, sumQ10]
  apply Finset.sum_congr rfl; intro r _
  rw [(iotaB_tab X p r).1, (iotaB_tab X p r).2.1]; ring

theorem mulR_od (A : Mat10) (X : CMat5) (ν : Fin 10) (p : Fin 5) :
    mat10Mul (iotaB X) A (od p) ν = ∑ r, ((X p r).2 * A (ev r) ν + (X p r).1 * A (od r) ν) := by
  simp only [mat10Mul, qSum_eq, sumQ10]
  apply Finset.sum_congr rfl; intro r _
  rw [(iotaB_tab X p r).2.2.1, (iotaB_tab X p r).2.2.2]

def hs (p : Fin 5) : ℚ := if p.1 = 0 then 0 else if p.1 = 1 then 1 else if p.1 = 2 then 2
  else if p.1 = 3 then 3 else -6
def Hs : CMat5 := fun p q => if p = q then ((0 : ℚ), hs p) else (0, 0)

theorem Hs_su5 : IsSu5 Hs := by
  unfold IsSu5
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem hs_tab : ∀ p q : Fin 5, p ≠ q → hs p + hs q ≠ 0 ∧ hs p - hs q ≠ 0 := by decide +kernel

theorem brHs (A : Mat10) (p q : Fin 5) :
    mat10Bracket A (iotaB Hs) (ev p) (ev q) = A (ev p) (od q) * hs q + hs p * A (od p) (ev q) ∧
    mat10Bracket A (iotaB Hs) (ev p) (od q) = -(A (ev p) (ev q) * hs q) + hs p * A (od p) (od q) ∧
    mat10Bracket A (iotaB Hs) (od p) (ev q) = A (od p) (od q) * hs q - hs p * A (ev p) (ev q) ∧
    mat10Bracket A (iotaB Hs) (od p) (od q) = -(A (od p) (ev q) * hs q) - hs p * A (ev p) (od q) := by
  simp only [mat10Bracket, mulL_ev, mulL_od, mulR_ev, mulR_od, Hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [apply_ite Prod.fst, apply_ite Prod.snd, mul_ite, ite_mul, mul_zero, zero_mul,
      ite_self, add_zero, zero_add, neg_zero, sub_zero, zero_sub, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    try ring

theorem J_tab : ∀ p q : Fin 5, matJ (ev p) (ev q) = 0 ∧ matJ (ev p) (od q) = (if p = q then -1 else 0) ∧
    matJ (od p) (ev q) = (if p = q then 1 else 0) ∧ matJ (od p) (od q) = 0 := by decide +kernel

theorem gSum_fst (n : ℕ) (f : Fin n → G) : (gSum n f).1 = ∑ i, (f i).1 := by
  have := congrArg Complex.re (gSum_ψ n f)
  rw [ψ_re, Complex.re_sum] at this
  simp only [ψ_re] at this
  exact_mod_cast this

theorem gSum_snd (n : ℕ) (f : Fin n → G) : (gSum n f).2 = ∑ i, (f i).2 := by
  have := congrArg Complex.im (gSum_ψ n f)
  rw [ψ_im, Complex.im_sum] at this
  simp only [ψ_im] at this
  exact_mod_cast this

theorem u5_rel (A : Mat10) (hA : IsSo10 A)
    (h1 : ∀ p q, mat10Bracket A (iotaB Hs) (ev p) (ev q) = mat10Bracket A (iotaB Hs) (od p) (od q))
    (h2 : ∀ p q, mat10Bracket A (iotaB Hs) (ev p) (od q) =
      -mat10Bracket A (iotaB Hs) (od p) (ev q)) :
    (∀ p q, A (ev p) (ev q) = A (od p) (od q)) ∧ (∀ p q, A (ev p) (od q) = -A (od p) (ev q)) := by
  constructor
  · intro p q
    by_cases hpq : p = q
    · subst hpq
      have e1 := hA (ev p) (ev p); have e2 := hA (od p) (od p); linarith
    · have e := h2 p q
      rw [(brHs A p q).2.1, (brHs A p q).2.2.1] at e
      have : (hs p + hs q) * (A (od p) (od q) - A (ev p) (ev q)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hs_tab p q hpq).1
      · linarith
  · intro p q
    by_cases hpq : p = q
    · subst hpq
      have e1 := hA (ev p) (od p); linarith
    · have e := h1 p q
      rw [(brHs A p q).1, (brHs A p q).2.2.2] at e
      have : (hs p + hs q) * (A (ev p) (od q) + A (od p) (ev q)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hs_tab p q hpq).1
      · linarith

def comm5 (Z X : CMat5) : CMat5 := fun p q =>
  gSub (gSum 5 (fun r => gMul (Z p r) (X r q))) (gSum 5 (fun r => gMul (X p r) (Z r q)))

theorem bracket_iotaB (Z X : CMat5) : mat10Bracket (iotaB Z) (iotaB X) = iotaB (comm5 Z X) := by
  funext μ ν
  rcases evod μ with hμ | hμ <;> rcases evod ν with hν | hν <;> rw [hμ, hν] <;>
  simp only [mat10Bracket, mulL_ev, mulL_od, mulR_ev, mulR_od, iotaB_tab, comm5, gSub,
    gSum_fst, gSum_snd, gMul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib] <;>
  apply Finset.sum_congr rfl <;> intro r _ <;> ring

theorem su5_comm (Z X : CMat5) (hZ : IsSu5 Z) (hX : IsSu5 X) : IsSu5 (comm5 Z X) := by
  refine ⟨fun p q => ?_, ?_⟩
  · apply ψ_inj
    simp only [comm5, ψ_sub, ψ_neg, ψ_conj, gSum_ψ, ψ_mul, map_sub, map_sum, map_mul]
    have hz : ∀ a b, ψ (Z a b) = - conj (ψ (Z b a)) := by
      intro a b; rw [hZ.1 b a, ψ_neg, ψ_conj]
    have hx : ∀ a b, ψ (X a b) = - conj (ψ (X b a)) := by
      intro a b; rw [hX.1 b a, ψ_neg, ψ_conj]
    simp only [hz q, hx q, hz _ p, hx _ p]
    simp only [neg_mul_neg, neg_sub]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro r _ <;> ring
  · apply ψ_inj
    rw [gSum_ψ, ψ_zero]
    simp only [comm5, ψ_sub, gSum_ψ, ψ_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun x y => ψ (X x y) * ψ (Z y x))]
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro x _
    ring

def Iz (c : ℚ) : CMat5 := fun p q => if p = q then (0, c) else (0, 0)

theorem comm_add_Iz (X0 X : CMat5) (c : ℚ) :
    comm5 (fun p q => gAdd (X0 p q) (Iz c p q)) X = comm5 X0 X := by
  funext p q
  apply ψ_inj
  simp only [comm5, ψ_sub, gSum_ψ, ψ_mul, ψ_add, add_mul, mul_add, Finset.sum_add_distrib, Iz]
  have : ∀ a b : Fin 5, ψ (if a = b then ((0 : ℚ), c) else (0, 0)) =
      if a = b then (c : ℂ) * I else 0 := by
    intro a b; split_ifs <;> simp [ψ]
  simp only [this, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem comm_Iz (X : CMat5) (c : ℚ) : comm5 (Iz c) X = fun _ _ => (0, 0) := by
  have := comm_add_Iz (fun _ _ => (0, 0)) X c
  have e : (fun p q => gAdd (((fun _ _ => ((0 : ℚ), (0 : ℚ))) : CMat5) p q) (Iz c p q)) = Iz c := by
    funext p q; simp [gAdd]
  rw [e] at this
  rw [this]
  funext p q
  simp [comm5, gSub, gSum_fst, gSum_snd, gMul]

theorem addJ_eq (X0 : CMat5) (c : ℚ) :
    mat10Add (iotaB X0) (mat10Smul c matJ) = iotaB (fun p q => gAdd (X0 p q) (Iz c p q)) := by
  funext μ ν
  rcases evod μ with hμ | hμ <;> rcases evod ν with hν | hν <;> rw [hμ, hν] <;>
  simp only [mat10Add, mat10Smul, iotaB_tab, J_tab, gAdd, Iz] <;>
  split_ifs <;> simp <;> ring

theorem smulJ_eq (c : ℚ) : mat10Smul c matJ = iotaB (Iz c) := by
  funext μ ν
  rcases evod μ with hμ | hμ <;> rcases evod ν with hν | hν <;> rw [hμ, hν] <;>
  simp only [mat10Smul, iotaB_tab, J_tab, Iz] <;>
  split_ifs <;> simp

theorem iotaB_zero : iotaB (fun _ _ => ((0 : ℚ), (0 : ℚ))) = fun _ _ => 0 := by
  funext μ ν; simp only [iotaB]; split_ifs <;> simp

def Ech (p : ℕ) : CMat5 := fun a b =>
  if a.1 = p ∧ b.1 = p + 1 then ((1 : ℚ), (0 : ℚ)) else if a.1 = p + 1 ∧ b.1 = p then (-1, 0)
  else (0, 0)

theorem Ech_su5 : IsSu5 (Ech 0) ∧ IsSu5 (Ech 1) ∧ IsSu5 (Ech 2) ∧ IsSu5 (Ech 3) := by
  unfold IsSu5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

theorem chain_step (A : Mat10) (p : Fin 5) (q : Fin 5) (hq : q.1 = p.1 + 1)
    (h : mat10Bracket A (iotaB (Ech p.1)) (ev p) (od q) = 0) :
    A (ev p) (od p) = A (ev q) (od q) := by
  have hE : Ech p.1 = fun a b => if a = p ∧ b = q then ((1 : ℚ), (0 : ℚ))
      else if a = q ∧ b = p then (-1, 0) else (0, 0) := by
    funext a b
    simp only [Ech]
    by_cases h1 : a = p <;> by_cases h2 : b = q <;> by_cases h3 : a = q <;> by_cases h4 : b = p <;>
      simp_all [Fin.ext_iff] <;> omega
  rw [hE] at h
  simp only [mat10Bracket, mulL_od, mulR_ev] at h
  have hpq : p ≠ q := fun e => by rw [e] at hq; omega
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, ite_self, neg_zero, zero_add, add_zero, sub_zero, and_true, true_and,
    hpq, hpq.symm, and_false, false_and, if_false, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, neg_mul] at h
  linarith

theorem P2C (A : Mat10) (hA : IsSo10 A) :
    (∀ X : CMat5, IsSu5 X → mat10Bracket A (iotaB X) = fun _ _ => 0) ↔
      ∃ lam : ℚ, A = mat10Smul lam matJ := by
  constructor
  · intro h
    have hH := h Hs Hs_su5
    have z : ∀ μ ν, mat10Bracket A (iotaB Hs) μ ν = 0 := fun μ ν => by rw [hH]
    obtain ⟨hu1, hu2⟩ := u5_rel A hA (fun p q => by rw [z, z]) (fun p q => by rw [z, z, neg_zero])
    have off : ∀ p q, p ≠ q → A (ev p) (od q) = 0 ∧ A (ev p) (ev q) = 0 := by
      intro p q hpq
      obtain ⟨b1, b2, _, _⟩ := brHs A p q
      rw [z] at b1 b2
      rw [hu2 p q] at b1
      rw [← hu1 p q] at b2
      constructor
      · have : (hs q - hs p) * A (od p) (ev q) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (by linarith : hs p - hs q = 0) (hs_tab p q hpq).2
        · rw [hu2 p q, h', neg_zero]
      · have : (hs p - hs q) * A (ev p) (ev q) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' (hs_tab p q hpq).2
        · exact h'
    have c0 := chain_step A 0 1 rfl (by have := h _ Ech_su5.1; exact congrFun (congrFun this _) _)
    have c1 := chain_step A 1 2 rfl (by have := h _ Ech_su5.2.1; exact congrFun (congrFun this _) _)
    have c2 := chain_step A 2 3 rfl (by have := h _ Ech_su5.2.2.1; exact congrFun (congrFun this _) _)
    have c3 := chain_step A 3 4 rfl (by have := h _ Ech_su5.2.2.2; exact congrFun (congrFun this _) _)
    have hz : ∀ p : Fin 5, A (ev p) (od p) = A (ev 0) (od 0) := by
      intro p; fin_cases p
      · rfl
      · exact c0.symm
      · exact (c0.trans c1).symm
      · exact (c0.trans (c1.trans c2)).symm
      · exact (c0.trans (c1.trans (c2.trans c3))).symm
    refine ⟨A (od 0) (ev 0), ?_⟩
    funext μ ν
    rcases evod μ with hμ | hμ <;> rcases evod ν with hν | hν <;> rw [hμ, hν] <;>
    simp only [mat10Smul, J_tab] <;> generalize kOf μ = p <;> generalize kOf ν = q
    · by_cases hpq : p = q
      · subst hpq; have := hA (ev p) (ev p); simp; linarith
      · simp [(off p q hpq).2]
    · by_cases hpq : p = q
      · subst hpq
        have e1 := hA (od 0) (ev 0)
        simp only [if_true]; rw [hz p]; linarith
      · simp [hpq, (off p q hpq).1]
    · by_cases hpq : p = q
      · subst hpq
        have e1 := hA (od p) (ev p)
        simp only [if_true]
        have := hz p; have := hu2 p p; have := hu2 0 0; linarith
      · have := (off p q hpq).1
        rw [hu2 p q] at this
        simp [hpq]; linarith
    · by_cases hpq : p = q
      · subst hpq; have := hA (od p) (od p); simp; linarith
      · rw [← hu1 p q]; simp [(off p q hpq).2]
  · rintro ⟨c, rfl⟩ X _
    rw [smulJ_eq, bracket_iotaB, comm_Iz, iotaB_zero]

theorem P2D (A : Mat10) (hA : IsSo10 A) :
    (∀ X : CMat5, IsSu5 X → ∃ Y : CMat5, IsSu5 Y ∧ mat10Bracket A (iotaB X) = iotaB Y) ↔
      ∃ X0 : CMat5, IsSu5 X0 ∧ ∃ lam : ℚ, A = mat10Add (iotaB X0) (mat10Smul lam matJ) := by
  constructor
  · intro h
    obtain ⟨Y, _, hY⟩ := h Hs Hs_su5
    have z : ∀ μ ν, mat10Bracket A (iotaB Hs) μ ν = iotaB Y μ ν := fun μ ν => by rw [hY]
    obtain ⟨hu1, hu2⟩ := u5_rel A hA
      (fun p q => by rw [z, z, (iotaB_tab Y p q).1, (iotaB_tab Y p q).2.2.2])
      (fun p q => by rw [z, z, (iotaB_tab Y p q).2.1, (iotaB_tab Y p q).2.2.1])
    set lam : ℚ := (∑ p, A (od p) (ev p)) / 5 with hlam
    set X0 : CMat5 := fun p q => if p = q then ((0 : ℚ), A (od p) (ev p) - lam)
      else (A (ev p) (ev q), A (od p) (ev q)) with hX0
    refine ⟨X0, ⟨fun p q => ?_, ?_⟩, lam, ?_⟩
    · by_cases hpq : p = q
      · subst hpq; simp [X0, gNeg, gConj]
      · have hqp : q ≠ p := Ne.symm hpq
        simp only [X0, if_neg hpq, if_neg hqp, gNeg, gConj, neg_neg]
        have e1 := hA (ev p) (ev q)
        have e2 := hA (ev p) (od q)
        have e3 := hu2 p q
        refine Prod.ext ?_ ?_
        · simp only; linarith
        · simp only; linarith
    · refine Prod.ext ?_ ?_
      · rw [gSum_fst]; simp [X0]
      · rw [gSum_snd]
        simp only [X0, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hlam]
        push_cast; ring
    · funext μ ν
      rcases evod μ with hμ | hμ <;> rcases evod ν with hν | hν <;> rw [hμ, hν] <;>
      simp only [mat10Add, mat10Smul, iotaB_tab, J_tab] <;> generalize kOf μ = p <;>
      generalize kOf ν = q
      · by_cases hpq : p = q
        · subst hpq; have := hA (ev p) (ev p); simp [X0]; linarith
        · simp [X0, hpq]
      · by_cases hpq : p = q
        · subst hpq; have := hA (ev p) (od p); simp [X0]; linarith
        · simp [X0, hpq]; linarith [hu2 p q]
      · by_cases hpq : p = q
        · subst hpq; simp [X0]
        · simp [X0, hpq]
      · by_cases hpq : p = q
        · subst hpq; have := hA (od p) (od p); simp [X0]; linarith
        · simp [X0, hpq]; linarith [hu1 p q]
  · rintro ⟨X0, hX0, c, rfl⟩ X hX
    refine ⟨comm5 X0 X, su5_comm X0 X hX0 hX, ?_⟩
    rw [addJ_eq, bracket_iotaB, comm_add_Iz]

theorem P2 : Part2 := by
  obtain ⟨a1, a2⟩ := P2A
  exact ⟨⟨a1, a2⟩, P2B, fun A hA => P2C A hA, fun A hA => P2D A hA⟩

theorem final : Part1 ∧ Part2 ∧ Part3 := ⟨P1, P2, P3⟩

end X169B

theorem OMA.solution : type_of% @OMA.S_mo_401946.main := X169B.final
