import OMAStatements.S_mo_471802
import Mathlib

namespace OMA.W2690d

open CategoryTheory MonoidalCategory Limits OMA.S_mo_471802

variable {C : Type} [Category C] [MonoidalCategory C] [HasZeroMorphisms C]

theorem iso_cancel {A A' B B' : C} (a : A' ⟶ A) (g : A ⟶ B) (b : B ⟶ B') [IsIso a] [IsIso b]
    (h : a ≫ g ≫ b = 0) : g = 0 := by
  have : g = inv a ≫ (a ≫ g ≫ b) ≫ inv b := by simp
  rw [this, h, zero_comp, comp_zero]

theorem wl_zero (hz : ∀ (X Y Z W : C) (g : X ⟶ Y), g ⊗ₘ (0 : Z ⟶ W) = 0) (Y : C) {A B : C} :
    Y ◁ (0 : A ⟶ B) = 0 := by
  rw [← id_tensorHom]
  exact hz _ _ _ _ _

theorem kill_tensor (hz : ∀ (X Y Z W : C) (g : X ⟶ Y), g ⊗ₘ (0 : Z ⟶ W) = 0) {A B : C}
    (g : A ⟶ B) {Y : C} (h : Y ◁ g = 0) (W : C) : (W ⊗ Y) ◁ g = 0 := by
  rw [tensor_whiskerLeft, h, wl_zero hz, zero_comp, comp_zero]

theorem kill_iso {A B : C} (g : A ⟶ B) {Y Y' : C} (e : Y ≅ Y') (h : Y ◁ g = 0) :
    Y' ◁ g = 0 := by
  have : Y' ◁ g = e.inv ▷ A ≫ Y ◁ g ≫ e.hom ▷ B := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  rw [this, h, zero_comp, comp_zero]

def isoAdd (A : C) : ∀ a b : ℕ, tensorPow A a ⊗ tensorPow A b ≅ tensorPow A (b + a)
  | 0, b => λ_ (tensorPow A b)
  | a + 1, b => α_ A (tensorPow A a) (tensorPow A b) ≪≫ whiskerLeftIso A (isoAdd A a b)

def powPow (S : C) (k : ℕ) : ∀ n : ℕ, tensorPow (tensorPow S k) n ≅ tensorPow S (k * n)
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (tensorPow S k) (powPow S k n) ≪≫ isoAdd S k (k * n)

theorem kill_pow (hz : ∀ (X Y Z W : C) (g : X ⟶ Y), g ⊗ₘ (0 : Z ⟶ W) = 0) {A B : C}
    (g : A ⟶ B) (S : C) (N : ℕ) (h : tensorPow S N ◁ g = 0) :
    ∀ d : ℕ, tensorPow S (N + d) ◁ g = 0
  | 0 => h
  | d + 1 => kill_tensor hz g (kill_pow hz g S N h d) S

theorem cancel_unit {A B : C} (g : A ⟶ B) (h : 𝟙_ C ◁ g = 0) : g = 0 := by
  rw [id_whiskerLeft] at h
  exact iso_cancel _ g _ h

theorem P (S X : C) (k : ℕ) (f : tensorPow S k ⟶ X) :
    ∀ (j m : ℕ) (Y : C), Y ◁ (tensorPow (tensorPow S k) j ◁ tensorPowMap f m) = 0 →
      Y ◁ tensorPowMap f (m + j) = 0
  | 0, m, Y, h => by
      change Y ◁ (𝟙_ C ◁ tensorPowMap f m) = 0 at h
      rw [id_whiskerLeft, whiskerLeft_comp, whiskerLeft_comp] at h
      exact iso_cancel _ _ _ h
  | j + 1, m, Y, h => by
      have h1 : (Y ⊗ tensorPow S k) ◁ (tensorPow (tensorPow S k) j ◁ tensorPowMap f m) = 0 := by
        have e : tensorPow S k ◁ (tensorPow (tensorPow S k) j ◁ tensorPowMap f m) =
            (α_ _ _ _).inv ≫ (tensorPow S k ⊗ tensorPow (tensorPow S k) j) ◁ tensorPowMap f m ≫
              (α_ _ _ _).hom := by
          rw [tensor_whiskerLeft]
          simp
        change Y ◁ ((tensorPow S k ⊗ tensorPow (tensorPow S k) j) ◁ tensorPowMap f m) = 0 at h
        rw [tensor_whiskerLeft, e, whiskerLeft_comp, whiskerLeft_comp, h, zero_comp, comp_zero,
          zero_comp, comp_zero]
      have h2 := P S X k f j m (Y ⊗ tensorPow S k) h1
      rw [tensor_whiskerLeft] at h2
      have h3 := iso_cancel _ _ _ h2
      change Y ◁ (f ⊗ₘ tensorPowMap f (m + j)) = 0
      rw [tensorHom_def', whiskerLeft_comp, h3, zero_comp]

end OMA.W2690d

open CategoryTheory MonoidalCategory Limits OMA.S_mo_471802 OMA.W2690d in
theorem OMA.solution : type_of% @OMA.S_mo_471802.main := by
  intro C _ _ _ hz S X k hk f ⟨m, N, h⟩
  rw [id_tensorHom] at h
  obtain ⟨d, hd⟩ : ∃ d, k * N = N + d := ⟨k * N - N, by
    have : N ≤ k * N := Nat.le_mul_of_pos_left N hk
    omega⟩
  have h1 := kill_pow hz (tensorPowMap f m) S N h d
  rw [← hd] at h1
  have h2 := kill_iso (tensorPowMap f m) (powPow S k N).symm h1
  have h3 : 𝟙_ C ◁ (tensorPow (tensorPow S k) N ◁ tensorPowMap f m) = 0 := by
    rw [h2, wl_zero hz]
  exact ⟨m + N, cancel_unit _ (P S X k f N m (𝟙_ C) h3)⟩
