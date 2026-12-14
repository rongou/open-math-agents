import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1

/-- A line-free family gains a fixed amount of density on a block subspace
of prescribed dimension. Each ambient coordinate is constant or copies
one of the smaller cube's coordinates, and every variable occurs. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ m : ℕ, ∃ n : ℕ, ∀ A : Finset (Fin n → Fin k),
      ∀ d : ℝ, δ ≤ d → d * k ^ n ≤ A.card →
      (¬ ∃ s : Finset (Fin n), s.Nonempty ∧ ∃ w : Fin n → Fin k,
        ∀ a : Fin k, (fun i => if i ∈ s then a else w i) ∈ A) →
      ∃ b : Fin n → Fin k ⊕ Fin m, (∀ j, ∃ i, b i = Sum.inr j) ∧
        (d + η) * k ^ m ≤
          ((Finset.univ.filter fun x : Fin m → Fin k =>
            (fun i => (b i).elim id x) ∈ A).card : ℝ)

/-- Substitution into nonempty variable blocks carries a masked line
to a masked line, with a single ambient mask for all letters. -/
def H2 : Prop :=
  ∀ k m n : ℕ, ∀ b : Fin n → Fin k ⊕ Fin m,
    (∀ j, ∃ i, b i = Sum.inr j) →
    ∀ s : Finset (Fin m), s.Nonempty → ∀ w : Fin m → Fin k,
    ∃ t : Finset (Fin n), t.Nonempty ∧ ∃ v : Fin n → Fin k,
      ∀ a : Fin k, ∀ i, (if i ∈ t then a else v i) =
        (b i).elim id (fun j => if j ∈ s then a else w j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1.H1 := by
  classical
  intro inc liftLine k hk δ hδ
  obtain ⟨η, hη, step⟩ := inc k hk δ hδ
  by_contra! bad
  let free := fun (n : ℕ) (A : Finset (Fin n → Fin k)) =>
    ¬ ∃ s : Finset (Fin n), s.Nonempty ∧ ∃ w : Fin n → Fin k,
      ∀ a : Fin k, (fun i => if i ∈ s then a else w i) ∈ A
  have iterate (r : ℕ) : ∀ m : ℕ, ∃ A : Finset (Fin m → Fin k),
      (δ + r * η) * k ^ m ≤ A.card ∧ free m A := by
    induction r with
    | zero =>
      intro m
      obtain ⟨A, hd, hf⟩ := bad m
      refine ⟨A, by simpa using hd, ?_⟩
      rintro ⟨s, hs, w, hw⟩
      obtain ⟨a, ha⟩ := hf s hs w
      exact ha (hw a)
    | succ r ih =>
      intro m
      obtain ⟨n, hn⟩ := step m
      obtain ⟨A, hd, hf⟩ := ih n
      obtain ⟨b, hb, gain⟩ := hn A _ (by exact le_add_of_nonneg_right (by positivity) : δ ≤ δ + (r : ℝ) * η) hd hf
      refine ⟨Finset.univ.filter (fun x : Fin m → Fin k => (fun i => (b i).elim id x) ∈ A), ?_, ?_⟩
      · convert gain using 1 <;> push_cast <;> ring
      · rintro ⟨s, hs, w, hw⟩
        obtain ⟨t, ht, v, hv⟩ := liftLine k m n b hb s hs w
        apply hf
        refine ⟨t, ht, v, fun a => ?_⟩
        simpa only [hv a] using (Finset.mem_filter.mp (hw a)).2
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / η)
  obtain ⟨A, hd, _⟩ := iterate r 0
  have bound : A.card ≤ 1 := by simpa using A.card_le_univ
  simp only [pow_zero, mul_one] at hd
  have := (div_lt_iff₀ hη).mp hr
  linarith [show (A.card : ℝ) ≤ 1 by exact_mod_cast bound]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1_H1_R1
