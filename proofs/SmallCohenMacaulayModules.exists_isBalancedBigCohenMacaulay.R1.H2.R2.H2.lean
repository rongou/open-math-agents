import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2

-- Step SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H2.R2.H2
-- Credit: @MatEE404
-- W is the direct limit of B -> B -> B -> ... where the map from stage k to stage k+1 is
-- multiplication by t (k+1). Every element of I W (I an ideal of R) comes from I B at some
-- stage. The image of 1 is not in m W because t 0 is a multiple of t 1 ... t k. If s_i x lies in
-- the prefix ideal times W, then at a later stage k it lies there in B, and one more
-- transition (multiplication by t (k+1)) puts x itself there.

namespace OMA.SmallCMDirectLimit

open IsLocalRing Module

variable {R : Type} [CommRing R] {B : Type} [CommRing B] [Algebra R B] (t : ℕ → B)

/-- Product of the transition multipliers from stage `i` to stage `j`. -/
def c (i j : ℕ) : B := ∏ k ∈ Finset.Ico i j, t (k + 1)

theorem c_mul {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : c t i j * c t j k = c t i k :=
  Finset.prod_Ico_consecutive _ hij hjk

theorem c_self (i : ℕ) : c t i i = 1 := by simp [c]

theorem c_succ {i k : ℕ} (hik : i ≤ k) : c t i (k + 1) = c t i k * t (k + 1) :=
  Finset.prod_Ico_succ_top hik _

variable (R) in
/-- Transition maps. -/
def tr (i j : ℕ) (_ : i ≤ j) : B →ₗ[R] B := LinearMap.mulLeft R (c t i j)

theorem tr_apply (i j : ℕ) (h : i ≤ j) (b : B) : tr R t i j h b = c t i j * b := rfl

instance dirSys : DirectedSystem (fun _ : ℕ ↦ B) (fun i j h ↦ tr R t i j h) where
  map_self := by
    intro i x
    rw [tr_apply, c_self, one_mul]
  map_map := by
    intro k j i hij hjk x
    rw [tr_apply, tr_apply, tr_apply, ← mul_assoc, mul_comm (c t j k), c_mul t hij hjk]

variable (R) in
abbrev W := Module.DirectLimit (fun _ : ℕ ↦ B) (tr R t)

variable (R) in
noncomputable abbrev ofs (i : ℕ) : B →ₗ[R] W R t := Module.DirectLimit.of R ℕ (fun _ : ℕ ↦ B) (tr R t) i

theorem mul_mem_smul (I : Ideal R) (a : B) {b : B} (hb : b ∈ I • (⊤ : Submodule R B)) :
    a * b ∈ I • (⊤ : Submodule R B) := by
  have h : (I • (⊤ : Submodule R B)).map (LinearMap.mulLeft R a) ≤ I • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h ⟨b, hb, rfl⟩

theorem ofs_mem (I : Ideal R) (i : ℕ) {b : B} (hb : b ∈ I • (⊤ : Submodule R B)) :
    ofs R t i b ∈ I • (⊤ : Submodule R (W R t)) := by
  have h : (I • (⊤ : Submodule R B)).map (ofs R t i) ≤ I • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h ⟨b, hb, rfl⟩

theorem ofs_tr (i j : ℕ) (h : i ≤ j) (b : B) : ofs R t j (c t i j * b) = ofs R t i b := by
  rw [← tr_apply (R := R) t i j h]
  exact Module.DirectLimit.of_f

theorem eq_lemma {i j : ℕ} {b d : B} (h : ofs R t i b = ofs R t j d) :
    ∃ k, i ≤ k ∧ j ≤ k ∧ c t i k * b = c t j k * d := by
  have h' : ofs R t (i + j) (tr R t i (i + j) (by omega) b) =
      ofs R t (i + j) (tr R t j (i + j) (by omega) d) := by
    rw [tr_apply, tr_apply, ofs_tr t i (i + j) (by omega), ofs_tr t j (i + j) (by omega)]
    exact h
  obtain ⟨k, hk, hk'⟩ := Module.DirectLimit.exists_eq_of_of_eq h'
  rw [tr_apply, tr_apply, tr_apply, tr_apply, ← mul_assoc, ← mul_assoc, mul_comm (c t (i + j) k),
    mul_comm (c t (i + j) k), c_mul t (by omega) hk, c_mul t (by omega) hk] at hk'
  exact ⟨k, by omega, by omega, hk'⟩

theorem lift_mem (I : Ideal R) {x : W R t} (hx : x ∈ I • (⊤ : Submodule R (W R t))) :
    ∃ i b, b ∈ I • (⊤ : Submodule R B) ∧ ofs R t i b = x := by
  let S : Submodule R (W R t) :=
    { carrier := {x | ∃ i b, b ∈ I • (⊤ : Submodule R B) ∧ ofs R t i b = x}
      zero_mem' := ⟨0, 0, zero_mem _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨i, b, hb, rfl⟩ ⟨j, d, hd, rfl⟩
        refine ⟨i + j, c t i (i + j) * b + c t j (i + j) * d,
          add_mem (mul_mem_smul I _ hb) (mul_mem_smul I _ hd), ?_⟩
        rw [map_add, ofs_tr t i (i + j) (by omega), ofs_tr t j (i + j) (by omega)]
      smul_mem' := by
        rintro r _ ⟨i, b, hb, rfl⟩
        exact ⟨i, r • b, Submodule.smul_mem _ r hb, map_smul _ _ _⟩ }
  have hle : I • (⊤ : Submodule R (W R t)) ≤ S := by
    rw [Submodule.smul_le]
    intro r hr w _
    obtain ⟨i, b, rfl⟩ := Module.DirectLimit.exists_of w
    exact ⟨i, r • b, Submodule.smul_mem_smul hr trivial, map_smul _ _ _⟩
  exact hle hx

theorem c_dvd (htdiv : ∀ n, t (n + 1) ^ 2 ∣ t n) : ∀ k, c t 0 k * t k ∣ t 0 := by
  intro k
  induction k with
  | zero => rw [c_self, one_mul]
  | succ k ih =>
    rw [c_succ t (Nat.zero_le k)]
    have h1 : c t 0 k * t (k + 1) * t (k + 1) ∣ c t 0 k * t k := by
      rw [mul_assoc, ← sq]
      exact mul_dvd_mul_left _ (htdiv k)
    exact h1.trans ih

end OMA.SmallCMDirectLimit

open OMA.SmallCMDirectLimit IsLocalRing Module in
theorem OMA.SmallCMDirectLimit.main_aux :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2.H2 := by
  intro R _ _ F hB
  obtain ⟨B, _, _, t, ht0, htdiv, hreg⟩ := hB
  refine ⟨W R t, inferInstance, inferInstance, ?_, ?_⟩
  · intro htop
    have hmem : ofs R t 0 1 ∈ maximalIdeal R • (⊤ : Submodule R (W R t)) := by
      rw [htop]
      trivial
    obtain ⟨i, b, hb, hib⟩ := lift_mem t _ hmem
    obtain ⟨k, -, -, hk⟩ := eq_lemma t hib
    rw [mul_one] at hk
    have hck : c t 0 k ∈ maximalIdeal R • (⊤ : Submodule R B) := by
      rw [← hk]
      exact mul_mem_smul _ _ hb
    obtain ⟨d, hd⟩ := (dvd_mul_right (c t 0 k) (t k)).trans (c_dvd t htdiv k)
    apply ht0
    rw [hd, mul_comm]
    exact mul_mem_smul _ _ hck
  · intro s hs
    rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro i
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    obtain ⟨n, b, rfl⟩ := Module.DirectLimit.exists_of x
    have hx' : ofs R t n (s.val[i] • b) ∈
        Ideal.ofList (s.val.take i) • (⊤ : Submodule R (W R t)) := by
      rw [map_smul]
      exact hx
    obtain ⟨j, d, hd, hjeq⟩ := lift_mem t _ hx'
    obtain ⟨k, -, hnk, hk⟩ := eq_lemma t hjeq
    have hsk : s.val[i] • (c t n k * b) ∈
        Ideal.ofList (s.val.take i) • (⊤ : Submodule R B) := by
      rw [← mul_smul_comm, ← hk]
      exact mul_mem_smul _ _ hd
    have hstep := hreg s hs i (c t n k * b) k hsk
    have heq : ofs R t n b = ofs R t (k + 1) (t (k + 1) * (c t n k * b)) := by
      rw [← ofs_tr t n (k + 1) (by omega) b, c_succ t hnk]
      congr 1
      ring
    change ofs R t n b ∈ _
    rw [heq]
    exact ofs_mem t _ _ hstep

theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2.H2 := by
  exact OMA.SmallCMDirectLimit.main_aux
