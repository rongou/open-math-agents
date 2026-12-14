import OMAStatements.S_mo_473326

/-!
Proof for MathOverflow 473326: an NNF arithmetic sentence is trackable iff it is true in `ℕ`,
proved by structural induction on formulas with an arbitrary variable assignment.
Credit: @yhay81
-/

namespace OMA.P_mo_473326

open OMA.S_mo_473326

private theorem tracks_iff_eval {k : ℕ} (φ : ArithNNF k) (ρ : Fin k → ℕ) :
    (∃ f : ℕ → ℕ, Tracks f ρ φ) ↔ evalNNF ρ φ := by
  induction φ with
  | eq s t =>
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | neq s t =>
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | and ψ θ ihψ ihθ =>
      constructor
      · rintro ⟨f, h1, h2⟩
        exact ⟨(ihψ ρ).mp ⟨_, h1⟩, (ihθ ρ).mp ⟨_, h2⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨f, hf⟩ := (ihψ ρ).mpr h1
        obtain ⟨g, hg⟩ := (ihθ ρ).mpr h2
        refine ⟨fun m => if m % 2 = 0 then f (m / 2) else g (m / 2), ?_, ?_⟩
        · have heven : (fun x => if (2 * x) % 2 = 0 then f ((2 * x) / 2) else g ((2 * x) / 2)) = f := by
            funext x
            have h1 : (2 * x) % 2 = 0 := by omega
            have h2 : (2 * x) / 2 = x := by omega
            simp [h1, h2]
          simpa [Tracks, heven] using hf
        · have hodd : (fun x => if (2 * x + 1) % 2 = 0 then f ((2 * x + 1) / 2) else g ((2 * x + 1) / 2)) = g := by
            funext x
            have h1 : (2 * x + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * x + 1) / 2 = x := by omega
            rw [if_neg h1, h2]
          rw [hodd]
          exact hg
  | or ψ θ ihψ ihθ =>
      constructor
      · rintro ⟨f, ⟨_, h1⟩ | ⟨_, h2⟩⟩
        · exact Or.inl ((ihψ ρ).mp ⟨_, h1⟩)
        · exact Or.inr ((ihθ ρ).mp ⟨_, h2⟩)
      · rintro (h1 | h2)
        · obtain ⟨f, hf⟩ := (ihψ ρ).mpr h1
          exact ⟨fun m => match m with | 0 => 0 | x + 1 => f x, Or.inl ⟨rfl, hf⟩⟩
        · obtain ⟨g, hg⟩ := (ihθ ρ).mpr h2
          exact ⟨fun m => match m with | 0 => 1 | x + 1 => g x, Or.inr ⟨rfl, hg⟩⟩
  | ex ψ ih =>
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f 0, (ih (Fin.cons (f 0) ρ)).mp ⟨_, hf⟩⟩
      · rintro ⟨n, hn⟩
        obtain ⟨f, hf⟩ := (ih (Fin.cons n ρ)).mpr hn
        exact ⟨fun m => match m with | 0 => n | x + 1 => f x, hf⟩
  | all ψ ih =>
      constructor
      · rintro ⟨f, hf⟩ n
        exact (ih (Fin.cons n ρ)).mp ⟨_, hf n⟩
      · intro h
        have h' : ∀ n : ℕ, ∃ g : ℕ → ℕ, Tracks g (Fin.cons n ρ) ψ :=
          fun n => (ih (Fin.cons n ρ)).mpr (h n)
        choose g hg using h'
        refine ⟨fun m => g (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
        intro n
        have hpair : (fun x => g (Nat.unpair (Nat.pair n x)).1 (Nat.unpair (Nat.pair n x)).2) = g n := by
          funext x
          rw [Nat.unpair_pair]
        simpa [Tracks, hpair] using hg n

end OMA.P_mo_473326

theorem OMA.solution : type_of% @OMA.S_mo_473326.main :=
  fun φ => OMA.P_mo_473326.tracks_iff_eval φ Fin.elim0
