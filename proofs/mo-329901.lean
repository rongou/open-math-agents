import OMAStatements.S_mo_329901
import Mathlib

namespace OMA.S_mo_329901.Aux

open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

def A (M k : ℕ) : Set (SL(2, ZMod M)) := {x | ∃ w ∈ candidates k, reduce M w = x}

lemma A_succ_sub (M k : ℕ) : A M k ⊆ A M (k + 1) := by
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, by simp [candidates, hw], rfl⟩

lemma A_S (M k : ℕ) {x : SL(2, ZMod M)} (hx : x ∈ A M k) : reduce M S * x ∈ A M (k + 1) := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨S * w, by simp [candidates, hw], by simp⟩

lemma A_T (M k : ℕ) {x : SL(2, ZMod M)} (hx : x ∈ A M k) : reduce M T * x ∈ A M (k + 1) := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨T * w, by simp [candidates, hw], by simp⟩

lemma A_mono (M : ℕ) {k n : ℕ} (h : k ≤ n) : A M k ⊆ A M n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (A_succ_sub M _)

lemma one_mem_A (M k : ℕ) : (1 : SL(2, ZMod M)) ∈ A M k :=
  A_mono M (Nat.zero_le k) ⟨1, by simp [candidates], by simp⟩

lemma card_SL_le (M : ℕ) [NeZero M] : Nat.card (SL(2, ZMod M)) ≤ M ^ 4 := by
  have h1 : Nat.card (SL(2, ZMod M)) ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h2 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) = M ^ 4 := by
    change Nat.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  omega

lemma exists_stable (M : ℕ) [NeZero M] : ∃ k < M ^ 4, A M (k + 1) = A M k := by
  have key : ∀ n, (∃ k < n, A M (k + 1) = A M k) ∨ n + 1 ≤ (A M n).ncard := by
    intro n
    induction n with
    | zero =>
      right
      have : 0 < (A M 0).ncard := (Set.ncard_pos).2 ⟨1, one_mem_A M 0⟩
      omega
    | succ n ih =>
      rcases ih with ⟨k, hk, h⟩ | h
      · exact Or.inl ⟨k, by omega, h⟩
      · by_cases he : A M (n + 1) = A M n
        · exact Or.inl ⟨n, by omega, he⟩
        · right
          have hss : A M n ⊂ A M (n + 1) :=
            ssubset_of_subset_of_ne (A_succ_sub M n) (fun h' => he h'.symm)
          have := Set.ncard_lt_ncard hss
          omega
  rcases key (M ^ 4) with h | h
  · exact h
  · have := (Set.ncard_le_card (A M (M ^ 4))).trans (card_SL_le M)
    omega

lemma closed_all (M : ℕ) [NeZero M] (B : Set (SL(2, ZMod M)))
    (hS : ∀ x ∈ B, reduce M S * x ∈ B) (hT : ∀ x ∈ B, reduce M T * x ∈ B) (g : SL(2, ℤ)) :
    ∀ x ∈ B, reduce M g * x ∈ B := by
  have hg : g ∈ Subgroup.closure {S, T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  | one => simp
  | mul x y _ _ ihx ihy =>
    intro a ha
    rw [map_mul, mul_assoc]
    exact ihx _ (ihy _ ha)
  | inv x _ ih =>
    intro a ha
    have hm : Set.MapsTo (fun b => reduce M x * b) B B := ih
    have hi : Set.InjOn (fun b => reduce M x * b) B := fun b _ c _ h => mul_left_cancel h
    have hb := ((Set.toFinite B).injOn_iff_bijOn_of_mapsTo hm).1 hi
    obtain ⟨b, hb', hba⟩ := hb.surjOn ha
    have : (reduce M x⁻¹) * a = b := by
      rw [map_inv, ← hba]
      simp
    rw [this]
    exact hb'

end OMA.S_mo_329901.Aux

open OMA.S_mo_329901 OMA.S_mo_329901.Aux Matrix CongruenceSubgroup ModularGroup in
open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : ∀ g w : ZGroup, reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
    intro g w
    rw [Gamma_mem']
    change _ ↔ reduce M (g⁻¹ * w) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, h2⟩
  intro g hg
  obtain ⟨k, hk, hstab⟩ := exists_stable M
  have hmem := closed_all M (A M k)
    (fun x hx => hstab ▸ A_S M k hx) (fun x hx => hstab ▸ A_T M k hx) g 1 (one_mem_A M k)
  rw [mul_one] at hmem
  obtain ⟨w, hw, hwg⟩ := A_mono M hk.le hmem
  have hgw : g⁻¹ * w ∈ Gamma M := (h2 g w).1 hwg.symm
  refine ⟨w, hw, ?_, hgw⟩
  have hle : Gamma M ≤ Gamma N := by
    intro γ hγ
    rw [Gamma_mem] at hγ ⊢
    obtain ⟨k, rfl⟩ := hNM
    have cast : ∀ z : ℤ, ∀ c : ℤ, ((z : ZMod (N * k)) = c) → ((z : ZMod N) = c) := by
      intro z c h
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
      exact dvd_trans (by push_cast; exact Dvd.intro _ rfl) h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := cast _ 1 (by simpa using hγ.1); simpa using this
    · have := cast _ 0 (by simpa using hγ.2.1); simpa using this
    · have := cast _ 0 (by simpa using hγ.2.2.1); simpa using this
    · have := cast _ 1 (by simpa using hγ.2.2.2); simpa using this
  have : w = g * (g⁻¹ * w) := by simp
  rw [this]
  exact (Gamma N).mul_mem hg (hle hgw)
