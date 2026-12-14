import OMAStatements.S_oeis_a131392

open OMA.S_oeis_a131392

private theorem E {p : ℕ → Prop} (hp : (Set.ofPred p).Infinite) (m : ℕ) :
    (∃ n : ℕ, 1 ≤ n ∧ Nat.nth p (n - 1) = m) ↔ p m := by
  classical exact ⟨fun ⟨n, _, e⟩ => e ▸ Nat.nth_mem_of_infinite hp _,
    fun hm => ⟨Nat.count p m + 1, by omega, by simpa using Nat.nth_count hm⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a131392.main := by
  intro h m hm
  have R : ∀ s, s ⊆ Set.range fun i => d (i+1) := fun _ z _ => by
    obtain ⟨n, hn, rfl⟩ := (h z).exists
    exact ⟨n-1, congrArg d (Nat.sub_add_cancel hn)⟩
  have hp : (Set.ofPred fun i => 0 < d (i+1)).Infinite := (Set.Ioi_infinite 0).preimage (R _)
  have hn : (Set.ofPred fun i => d (i+1) < 0).Infinite := (Set.Iio_infinite 0).preimage (R _)
  unfold A131392 A131391
  rw [E hn, E hp]
  have : d (m+1) ≠ 0 := fun he => by
    have := (h 0).unique ⟨by omega, he⟩ (⟨le_rfl, rfl⟩ : 1 ≤ 1 ∧ d 1 = 0); omega
  omega
