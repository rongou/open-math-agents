import OMAStatements.S_mo_490784
import Mathlib

namespace OMA.W2693

def itH {F : Type} [Group F] (φ : F →* F) : ℕ → F →* F
  | 0 => MonoidHom.id F
  | k + 1 => φ.comp (itH φ k)

theorem itH_apply {F : Type} [Group F] (φ : F →* F) (k : ℕ) (x : F) :
    itH φ k x = (⇑φ)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [itH, ih, Function.iterate_succ_apply']

def sys {F : Type} [Group F] (φ : F →* F) : ∀ i j : ℕ, i ≤ j → (F →* F) :=
  fun i j _ => itH φ (j - i)

instance dsys {F : Type} [Group F] (φ : F →* F) :
    DirectedSystem (fun _ : ℕ => F) (fun i j h => (sys φ i j h : F → F)) where
  map_self := by intro i x; simp [sys, itH_apply]
  map_map := by
    intro k j i hij hjk x
    simp only [sys, itH_apply]
    rw [← Function.iterate_add_apply]
    congr 2
    omega

theorem aux : ∀ (F : Type) [Group F] (φ : F →* F),
      Function.Injective φ →
      (∀ x : F, φ x ∈ commutator F) →
      ∃ (G : Type) (_ : Group G) (ι : ℕ → F →* G),
        (∀ (n : ℕ) (x : F), ι (n + 1) (φ x) = ι n x) ∧
        (∀ g : G, ∃ (n : ℕ) (x : F), ι n x = g) ∧
        (∀ n : ℕ, Function.Injective (ι n)) ∧
        commutator G = ⊤ ∧
        (Nontrivial F → Nontrivial G) := by
  intro F _ φ hinj hcomm
  let G := DirectLimit (fun _ : ℕ => F) (sys φ)
  let ι : ℕ → F →* G := fun n =>
    { toFun := fun x => (⟦⟨n, x⟩⟧ : G)
      map_one' := (DirectLimit.one_def (f := sys φ) n).symm
      map_mul' := fun x y => (DirectLimit.mul_def (f := sys φ) n x y).symm }
  have hι : ∀ n x, ι n x = (⟦⟨n, x⟩⟧ : G) := fun _ _ => rfl
  have hstep : ∀ (n : ℕ) (x : F), ι (n + 1) (φ x) = ι n x := by
    intro n x
    rw [hι, hι, DirectLimit.eq_of_le (f := sys φ) ⟨n, x⟩ (n + 1) (Nat.le_succ n)]
    simp [sys, itH_apply]
  have hinjs : ∀ i j hij, Function.Injective (sys φ i j hij) := by
    intro i j hij
    have : (⇑(sys φ i j hij)) = (⇑φ)^[j - i] := by
      funext x; simp [sys, itH_apply]
    rw [this]; exact hinj.iterate _
  have hιinj : ∀ n, Function.Injective (ι n) := fun n =>
    DirectLimit.mk_injective (sys φ) hinjs n
  have hsurj : ∀ g : G, ∃ (n : ℕ) (x : F), ι n x = g := by
    intro g
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk (sys φ) g
    exact ⟨i, x, rfl⟩
  refine ⟨G, inferInstance, ι, hstep, hsurj, hιinj, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨n, x, rfl⟩ := hsurj g
    rw [← hstep]
    have h1 : φ x ∈ commutator F := hcomm x
    have h2 := Subgroup.mem_map_of_mem (ι (n + 1)) h1
    have h3 : (commutator F).map (ι (n + 1)) ≤ commutator G := by
      rw [commutator, commutator, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h3 h2
  · intro hF
    obtain ⟨a, b, hab⟩ := hF
    exact ⟨ι 0 a, ι 0 b, fun h => hab (hιinj 0 h)⟩

end OMA.W2693

theorem OMA.solution : type_of% @OMA.S_mo_490784.main := OMA.W2693.aux
