import OMAReductions.R_oeis_a267861_R1

/-!
# Covering by homogeneous quartics at residues 0 and 1 modulo 4

Write A(m) for unrestricted representation by the homogeneous quartic form. After
the finite range, it suffices to cover m = 1 (mod 4) and m = 0 (mod 4): each n
is either an anchor m or m+2. In the second class remove m = 0,16 (mod 64).
There m=16*j with j equal to 0 or 1 modulo 4, so an unshifted representation
of j lifts by doubling its bases. Small j need fresh unshifted lift certificates.

This leaves 30 out of 64 residue classes for unshifted coverage. Sun's separate
homogeneous conjecture implies both open hypotheses, since its five listed
exceptions are all 3 modulo 4.
-/

namespace OMA.R_oeis_a267861_R1_H2_R1

/-- Finite coverage, including the unshifted lifts needed to begin the induction. -/
def H1 : Prop :=
  let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
  let A := fun n : ℕ => ∃ u v w x y z : ℕ, n = F u v w x y z
  ∀ m : ℕ, 0 < m → m ≤ 5000000 →
    (A m ∨ (2 < m ∧ A (m-2))) ∧ (m % 4 ≤ 1 → A (16*m))

/-- Restore an ordered first pair with positive second coordinate at positive values. -/
def H2 : Prop :=
  let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
  let A := fun n : ℕ => ∃ u v w x y z : ℕ, n = F u v w x y z
  ∀ n : ℕ, 0 < n → A n → ∃ u v w x y z : ℕ, u ≤ v ∧ 0 < v ∧ n = F u v w x y z

/-- Unshifted coverage on the odd progression. -/
def H3 : Prop :=
  let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
  let A := fun n : ℕ => ∃ u v w x y z : ℕ, n = F u v w x y z
  ∀ m : ℕ, 5000000 < m → m % 4 = 1 → A m

/-- The even anchors left after homogeneous lifting removes two residue classes. -/
def H4 : Prop :=
  let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
  let A := fun n : ℕ => ∃ u v w x y z : ℕ, n = F u v w x y z
  ∀ m : ℕ, 5000000 < m → 4 ∣ m → m % 64 ≠ 0 → m % 64 ≠ 16 → A m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a267861_R1.H2 := by
  intro seeds normalize odd even n hn
  let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
  let A := fun n : ℕ => ∃ u v w x y z : ℕ, n = F u v w x y z
  have scale {j : ℕ} : A j → A (16*j) := by
    rintro ⟨u,v,w,x,y,z,rfl⟩
    exact ⟨2*u,2*v,2*w,2*x,2*y,2*z,by dsimp [F]; ring⟩
  have multiple (m : ℕ) : 5000000 < m → 4 ∣ m → A m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hlarge hfour
      by_cases h : m % 64 = 0 ∨ m % 64 = 16
      · let j := m / 16
        have eq : m = 16*j := by dsimp [j]; omega
        have jr : j % 4 = 0 ∨ j % 4 = 1 := by dsimp [j]; omega
        have jp : 0 < j := by omega
        rw [eq]
        by_cases small : j ≤ 5000000
        · exact (seeds j jp small).2 (by omega)
        apply scale
        rcases jr with hj | hj
        · exact ih j (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hj)
        · exact odd j (by omega) hj
      · exact even m hlarge hfour (fun h0 => h (Or.inl h0)) (fun h16 => h (Or.inr h16))
  suffices h : A n ∨ A (n-2) by
    rcases h with h | h
    · obtain ⟨u,v,w,x,y,z,hu,hv,he⟩ := normalize n (by omega) h
      exact ⟨0,u,v,w,x,y,z,by decide,hu,hv,by simpa using he⟩
    · obtain ⟨u,v,w,x,y,z,hu,hv,he⟩ := normalize (n-2) (by omega) h
      refine ⟨1,u,v,w,x,y,z,by decide,hu,hv,?_⟩
      dsimp at he
      omega
  by_cases hsmall : n ≤ 5000000
  · exact ((seeds n (by omega) hsmall).1).imp_right And.right
  by_cases h0 : 4 ∣ n
  · exact Or.inl (multiple n (by omega) h0)
  by_cases h1 : n % 4 = 1
  · exact Or.inl (odd n (by omega) h1)
  by_cases boundary : n = 5000002
  · subst n
    exact Or.inr ((seeds 312500 (by decide) (by decide)).2 (by decide))
  by_cases h2 : n % 4 = 2
  · exact Or.inr (multiple (n-2) (by omega) (by omega))
  · exact Or.inr (odd (n-2) (by omega) (by omega))

end OMA.R_oeis_a267861_R1_H2_R1
