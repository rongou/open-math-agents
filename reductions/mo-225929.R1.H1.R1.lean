import OMAReductions.R_mo_225929_R1

/-!
# A finite search criterion on a fixed strip for prime floors of powers

On a strip with first floor p, every candidate through exponent L is a word
over a finite alphabet. Strict cross-power comparisons encode the half-open
floor intervals without rounding real roots. Compactness and the parent
reduction's prime-prefix limit recover a single real base.
-/

-- Credit: @William7743
namespace OMA.R_mo_225929_R1_H1_R1
open Finset Filter Set
open scoped Topology

/-- Exact common-base test for a finite list of prescribed floor values. -/
def H1 : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ a : ℕ → ℕ,
    (∃ d : ℝ, 0 ≤ d ∧ ∀ i ∈ Finset.Icc 1 L, ⌊d^i⌋₊ = a i) ↔
    (∀ i ∈ Finset.Icc 1 L, ∀ j ∈ Finset.Icc 1 L, (a i)^j < (a j+1)^i)

theorem prefix_of_words (window : H1) {p L : ℕ} (hL : 1 ≤ L)
    (a : Fin (L+1) → Fin ((p+1)^L+1))
    (hfirst : ∀ i : Fin (L+1), (i:ℕ)=1 → (a i : ℕ)=p)
    (hpr : ∀ i : Fin (L+1), 0 < (i:ℕ) → (a i : ℕ).Prime)
    (hc : ∀ i j : Fin (L+1), 0 < (i:ℕ) → 0 < (j:ℕ) →
      (a i : ℕ)^(j:ℕ) < ((a j : ℕ)+1)^(i:ℕ)) :
    ∃ x : ℝ, x ∈ Set.Icc (p:ℝ) ((p:ℝ)+1) ∧
      ∀ i ∈ Finset.Icc 1 L, Nat.Prime ⌊x^i⌋₊ := by
  let b (i : ℕ) : ℕ := if hi : i<L+1 then (a ⟨i,hi⟩ : ℕ) else 0
  have compat : ∀ i ∈ Finset.Icc 1 L, ∀ j ∈ Finset.Icc 1 L, (b i)^j < (b j+1)^i := by
    intro i hi j hj
    obtain ⟨hi0,hiL⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj0,hjL⟩ := Finset.mem_Icc.mp hj
    simpa [b, hiL, Nat.lt_succ_of_le hiL, hjL, Nat.lt_succ_of_le hjL] using
      hc ⟨i,by omega⟩ ⟨j,by omega⟩ hi0 hj0
  obtain ⟨x,hx,hb⟩ := (window L hL b).2 compat
  have h1 := hb 1 (Finset.mem_Icc.mpr ⟨le_rfl,hL⟩)
  have hp : ⌊x⌋₊=p := by
    simpa [b, hL, Nat.lt_succ_of_le hL, hfirst ⟨1,by omega⟩ rfl] using h1
  refine ⟨x, ⟨?_,?_⟩, ?_⟩
  · exact hp ▸ Nat.floor_le hx
  · exact le_of_lt (hp ▸ Nat.lt_floor_add_one x)
  · intro i hi
    obtain ⟨hi0,hiL⟩ := Finset.mem_Icc.mp hi
    rw [hb i hi]
    simpa [b, hiL, Nat.lt_succ_of_le hiL] using hpr ⟨i,by omega⟩ hi0

/-- Each fixed (p,L) test ranges only over finite types and uses integer arithmetic. -/
def H2 : Prop :=
  ∃ p : ℕ, 11 ≤ p ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ a : Fin (L+1) → Fin ((p+1)^L+1),
      (∀ i : Fin (L+1), (i:ℕ) = 1 → (a i : ℕ) = p) ∧
      (∀ i : Fin (L+1), 0 < (i:ℕ) → (a i : ℕ).Prime) ∧
      ∀ i j : Fin (L+1), 0 < (i:ℕ) → 0 < (j:ℕ) → (a i : ℕ)^(j:ℕ) < ((a j : ℕ)+1)^(i:ℕ)

theorem main : H1 → H2 → OMA.R_mo_225929_R1.H1 := by
  intro window words
  obtain ⟨p,hp,hw⟩ := words
  have candidates (t : ℕ) : ∃ x : ℝ, x ∈ Set.Icc (p:ℝ) ((p:ℝ)+1) ∧
      ∀ i ∈ Finset.Icc 1 (t+1), Nat.Prime ⌊x^i⌋₊ := by
    obtain ⟨a,ha,hb,hc⟩ := hw (t+1) (by omega)
    exact prefix_of_words window (by omega) a ha hb hc
  choose x hx hprime using candidates
  obtain ⟨d,hd,f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have hd2 : 2 ≤ d := (by exact_mod_cast (show 2 ≤ p by omega) : (2:ℝ) ≤ p).trans hd.1
  apply OMA.R_mo_225929_R1.bound_of_solution
  refine ⟨d, OMA.R_mo_225929_R1.prime_prefix_limit (x ∘ f) d hd2 hlim ?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop n] with t ht
  exact hprime (f t) n (Finset.mem_Icc.mpr ⟨hn, (ht.trans (hf.id_le t)).trans (Nat.le_succ _)⟩)

/-- The same finite words can be read directly from a genuine prime-floor base. -/
theorem words_of_solution (window : H1) {d : ℝ} (hd : 11 ≤ d)
    (hall : ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d^n⌋₊) : H2 := by
  let p := ⌊d⌋₊
  have hp : 11 ≤ p := (Nat.le_floor_iff' (R := ℝ) (by decide : 11 ≠ 0)).2 (by simpa using hd)
  refine ⟨p,hp,?_⟩
  intro L hL
  let b (i : ℕ) := ⌊d^i⌋₊
  have bound (i : Fin (L+1)) : b i < (p+1)^L+1 := by
    have hd0 : 0 ≤ d := by linarith
    have hdp : d ≤ (↑(p+1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one d).le
    have hpow := Nat.floor_mono (pow_le_pow_left₀ hd0 hdp (i:ℕ))
    have hfloor : b i ≤ (p+1)^(i:ℕ) := by simpa only [← Nat.cast_pow, Nat.floor_natCast] using hpow
    exact Nat.lt_succ_of_le (hfloor.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  let a (i : Fin (L+1)) : Fin ((p+1)^L+1) := ⟨b i, bound i⟩
  have hc := (window L hL b).1 ⟨d, by linarith, fun _ _ => rfl⟩
  refine ⟨a, ?_, fun i hi => hall i hi, ?_⟩
  · intro i hi
    change ⌊d^(i:ℕ)⌋₊ = p
    simp [hi,p]
  · intro i j hi hj
    exact hc _ (Finset.mem_Icc.mpr ⟨hi,by omega⟩) _ (Finset.mem_Icc.mpr ⟨hj,by omega⟩)

end OMA.R_mo_225929_R1_H1_R1
