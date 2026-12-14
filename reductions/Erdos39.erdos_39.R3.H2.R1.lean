import OMAReductions.R_Erdos39_erdos_39_R3

/-!
# Finite windows for a dense infinite Sidon set

H1 extracts a common limiting Boolean profile from arbitrary finite observations.
H2 asks for finite Sidon sets satisfying the density inequalities at every earlier
cutoff in a bounded window, with a common threshold for each exponent. The sets
may differ between windows. Prefix agreement passes each additive collision and
each counting inequality to the limit. The bound at k = 3 gives infinitude.
-/

-- Credit: @tharunekam
namespace OMA.R_Erdos39_erdos_39_R3_H2_R1

def H1 : Prop :=
  ∀ f : ℕ → ℕ → Bool, ∃ a : ℕ → Bool, ∀ width cutoff : ℕ,
    ∃ m : ℕ, cutoff ≤ m ∧ ∀ j : ℕ, j < width → f m j = a j

def H2 : Prop :=
  ∃ T : ℕ → ℕ, ∀ m : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ IsSidon (S : Set ℕ) ∧
    ∀ k N : ℕ, 2 < k → k ≤ m → T k ≤ N → N ≤ m →
      N ^ (k-2) ≤ ((Set.Icc 1 N) ∩ (S : Set ℕ)).ncard ^ (2*k)

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3.H2 := by
  intro compact finite
  classical
  obtain ⟨T, finite⟩ := finite
  let sets := fun m => Classical.choose (finite m)
  let f := fun (m t : ℕ) => decide (t ∈ sets m)
  obtain ⟨pattern, agree⟩ := compact f
  let A : Set ℕ := {t | pattern t = true}
  have same (m t : ℕ) (h : f m t = pattern t) : t ∈ sets m ↔ t ∈ A := by
    change t ∈ sets m ↔ pattern t = true
    rw [← h]
    change t ∈ sets m ↔ decide (t ∈ sets m) = true
    simp
  have hs : IsSidon A := by
    intro a ha b hb c hc d hd eq
    let W := a+b+c+d+1
    obtain ⟨m, _, hm⟩ := agree W 0
    exact (Classical.choose_spec (finite m)).2.1 _ ((same m a (hm a (by dsimp [W]; omega))).2 ha)
      _ ((same m b (hm b (by dsimp [W]; omega))).2 hb)
      _ ((same m c (hm c (by dsimp [W]; omega))).2 hc)
      _ ((same m d (hm d (by dsimp [W]; omega))).2 hd) eq
  have bounds (k N : ℕ) (hk : 2 < k) (hn : T k ≤ N) :
      N ^ (k-2) ≤ ((Set.Icc 1 N) ∩ A).ncard ^ (2*k) := by
    obtain ⟨m, hm, ha⟩ := agree (N+1) (max k N)
    have eqs : (Set.Icc 1 N) ∩ (sets m : Set ℕ) = (Set.Icc 1 N) ∩ A := by
      ext t
      constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).1 h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).2 h⟩
    rw [← eqs]
    exact (Classical.choose_spec (finite m)).2.2 k N hk
      ((le_max_left k N).trans hm) hn ((le_max_right k N).trans hm)
  refine ⟨A, ?_, hs, fun k hk => ⟨1, T k, fun N hn => by simpa using bounds k N hk hn⟩⟩
  intro hfin
  let K := A.ncard ^ 6
  let N := max (T 3) (K+1)
  have hK : K+1 ≤ N := le_max_right _ _
  have hb := bounds 3 N (by decide) (show T 3 ≤ N from le_max_left _ _)
  have hcard : ((Set.Icc 1 N) ∩ A).ncard ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hfin
  have hc : ((Set.Icc 1 N) ∩ A).ncard ^ 6 ≤ K :=
    Nat.pow_le_pow_left hcard 6
  have hn : N ≤ ((Set.Icc 1 N) ∩ A).ncard ^ 6 := by simpa using hb
  omega

end OMA.R_Erdos39_erdos_39_R3_H2_R1
