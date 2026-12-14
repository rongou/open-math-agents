import OMAStatements.S_mo_74480

/-!
Credit: @bigdegenenergy

Each theta factor has a single degree residue modulo the level, namely the
square of its index. In each of the six sums the squared multipliers add to
zero modulo the level, so only multiples of the level can contribute.
The positive multiples are the remaining parity identities.
-/

namespace OMA.R_mo_74480_R1

open PowerSeries
open OMA.S_mo_74480 (theta F G H C3 C4 IsC)

/-- The constant terms and all coefficients outside the support of the substitutions. -/
def H1 : Prop :=
  (let D := C4 23 3 3 1 2 + C3 23 1 3 6
   constantCoeff D = 0 ∧ ∀ n : ℕ, ¬ 23 ∣ n → coeff n (D ^ 2 + D) = coeff n (G 23 + H 23)) ∧
  (let D := C4 31 3 3 2 3 + C3 31 2 3 7
   constantCoeff D = 0 ∧ ∀ n : ℕ, ¬ 31 ∣ n → coeff n (D ^ 2 + D) = coeff n (G 31 + H 31)) ∧
  (let D := C4 47 3 3 2 5 + C3 47 2 3 9
   constantCoeff D = 0 ∧ ∀ n : ℕ, ¬ 47 ∣ n → coeff n (D ^ 2 + D) = coeff n (G 47 + H 47))

/-- The coefficient identities on the positive multiples of each level. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k →
    (let D := C4 23 3 3 1 2 + C3 23 1 3 6
     coeff (23 * k) (D ^ 2 + D) = coeff (23 * k) (G 23 + H 23)) ∧
    (let D := C4 31 3 3 2 3 + C3 31 2 3 7
     coeff (31 * k) (D ^ 2 + D) = coeff (31 * k) (G 31 + H 31)) ∧
    (let D := C4 47 3 3 2 5 + C3 47 2 3 9
     coeff (47 * k) (D ^ 2 + D) = coeff (47 * k) (G 47 + H 47))

theorem theta_residue (l : ℕ) (j : ℤ) :
    ∀ n : ℕ, coeff n (theta l j) ≠ 0 → (n : ZMod l) = (j : ZMod l)^2 := by
  intro n hn
  rw [theta, coeff_mk] at hn
  have hne : (Finset.Icc (-(n : ℤ)) n |>.filter
      (fun a => a % (l : ℤ) = j % (l : ℤ) ∧ a ^ 2 = (n : ℤ))).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero] at hn
    exact hn rfl
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hmod, hsq⟩ := (Finset.mem_filter.mp ha).2
  have ha' : (a : ZMod l) = (j : ZMod l) := by
    simpa only [ZMod.intCast_mod] using congrArg (fun x : ℤ => (x : ZMod l)) hmod
  calc
    (n : ZMod l) = ((a ^ 2 : ℤ) : ZMod l) := by rw [hsq, Int.cast_natCast]
    _ = (j : ZMod l)^2 := by rw [Int.cast_pow, ha']

private theorem mul_residue {l : ℕ} {a b : ZMod l} {f g : PowerSeries (ZMod 2)}
    (hf : ∀ n : ℕ, coeff n f ≠ 0 → (n : ZMod l) = a)
    (hg : ∀ n : ℕ, coeff n g ≠ 0 → (n : ZMod l) = b) :
    ∀ n : ℕ, coeff n (f * g) ≠ 0 → (n : ZMod l) = a + b := by
  intro n hn
  by_contra h
  apply hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_contra hp'
  have h₁ := hf p.1 (fun h₁ => hp' (by simp [h₁]))
  have h₂ := hg p.2 (fun h₂ => hp' (by simp [h₂]))
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact h (by rw [← hsum, Nat.cast_add, h₁, h₂])

private theorem C3_residue (l : ℕ) (r s t : ℤ)
    (h : (r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 = 0) :
    ∀ n : ℕ, coeff n (C3 l r s t) ≠ 0 → (n : ZMod l) = 0 := by
  intro n hn
  by_contra hn'
  apply hn
  rw [C3, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_contra hj
  apply hn'
  calc
    (n : ZMod l) = ((r * j : ℤ) : ZMod l)^2 + ((s * j : ℤ) : ZMod l)^2 +
        ((t * j : ℤ) : ZMod l)^2 :=
      mul_residue (mul_residue (theta_residue l _) (theta_residue l _))
        (theta_residue l _) n hj
    _ = ((r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2) * (j : ZMod l)^2 := by
      push_cast
      ring
    _ = 0 := by rw [h, zero_mul]

private theorem C4_residue (l : ℕ) (r s t u : ℤ)
    (h : (r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 + (u : ZMod l)^2 = 0) :
    ∀ n : ℕ, coeff n (C4 l r s t u) ≠ 0 → (n : ZMod l) = 0 := by
  intro n hn
  by_contra hn'
  apply hn
  rw [C4, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_contra hj
  apply hn'
  calc
    (n : ZMod l) = ((r * j : ℤ) : ZMod l)^2 + ((s * j : ℤ) : ZMod l)^2 +
        ((t * j : ℤ) : ZMod l)^2 + ((u * j : ℤ) : ZMod l)^2 :=
      mul_residue (mul_residue (mul_residue (theta_residue l _) (theta_residue l _))
        (theta_residue l _)) (theta_residue l _) n hj
    _ = ((r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 + (u : ZMod l)^2) *
        (j : ZMod l)^2 := by
      push_cast
      ring
    _ = 0 := by rw [h, zero_mul]

private theorem theta_const (l : ℕ) (a : ℤ) (ha : a % (l : ℤ) ≠ 0) :
    constantCoeff (theta l a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, theta, coeff_mk]
  simp [Finset.filter_singleton, Ne.symm ha]

private theorem C3_const (l : ℕ) (r s t : ℤ)
    (hr : ∀ j ∈ Finset.Icc 1 ((l - 1) / 2), (r * j : ℤ) % (l : ℤ) ≠ 0) :
    constantCoeff (C3 l r s t) = 0 := by
  rw [C3, map_sum]
  exact Finset.sum_eq_zero fun j hj => by simp [theta_const l _ (hr j hj)]

private theorem C4_const (l : ℕ) (r s t u : ℤ)
    (hr : ∀ j ∈ Finset.Icc 1 ((l - 1) / 2), (r * j : ℤ) % (l : ℤ) ≠ 0) :
    constantCoeff (C4 l r s t u) = 0 := by
  rw [C4, map_sum]
  exact Finset.sum_eq_zero fun j hj => by simp [theta_const l _ (hr j hj)]

private theorem outside_support (l : ℕ) (f g : PowerSeries (ZMod 2))
    (hf : ∀ n : ℕ, coeff n f ≠ 0 → (n : ZMod l) = 0)
    (hg : ∀ n : ℕ, coeff n g ≠ 0 → (n : ZMod l) = 0) :
    ∀ n : ℕ, ¬ l ∣ n → coeff n ((f + g)^2 + (f + g)) = coeff n (G l + H l) := by
  have hfg : ∀ n : ℕ, coeff n (f + g) ≠ 0 → (n : ZMod l) = 0 := by
    intro n hn
    by_contra h
    have hf' : coeff n f = 0 := not_not.mp fun hf' => h (hf n hf')
    have hg' : coeff n g = 0 := not_not.mp fun hg' => h (hg n hg')
    exact hn (by simp [hf', hg'])
  intro n hn
  have hn' : (n : ZMod l) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff n l).mp h)
  have hd : coeff n (f + g) = 0 := not_not.mp fun h => hn' (hfg n h)
  have hsq : coeff n ((f + g)^2) = 0 := by
    rw [pow_two]
    by_contra h
    exact hn' (by simpa using mul_residue hfg hfg n h)
  simp [map_add, hd, hsq, G, H, OMA.S_mo_74480.expand, coeff_mk, hn]

/-- This part of the reduction uses only the degree residues, not parity cancellations. -/
theorem prove_H1 : H1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [map_add, C4_const, C3_const]
    · simp
    all_goals intro j hj; have hj' := Finset.mem_Icc.mp hj; norm_num at *; omega
  · exact outside_support 23 _ _ (C4_residue 23 _ _ _ _ (by decide))
      (C3_residue 23 _ _ _ (by decide))
  · rw [map_add, C4_const, C3_const]
    · simp
    all_goals intro j hj; have hj' := Finset.mem_Icc.mp hj; norm_num at *; omega
  · exact outside_support 31 _ _ (C4_residue 31 _ _ _ _ (by decide))
      (C3_residue 31 _ _ _ (by decide))
  · rw [map_add, C4_const, C3_const]
    · simp
    all_goals intro j hj; have hj' := Finset.mem_Icc.mp hj; norm_num at *; omega
  · exact outside_support 47 _ _ (C4_residue 47 _ _ _ _ (by decide))
      (C3_residue 47 _ _ _ (by decide))

private theorem rhs_constant (l : ℕ) : constantCoeff (G l + H l) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [map_add, G, H, OMA.S_mo_74480.expand, coeff_mk, dvd_zero, if_true,
    Nat.zero_div, F]
  simp [Finset.filter_singleton]

private theorem join_coefficients (l : ℕ) (D : PowerSeries (ZMod 2))
    (h₀ : constantCoeff D = 0)
    (hoff : ∀ n : ℕ, ¬ l ∣ n → coeff n (D^2 + D) = coeff n (G l + H l))
    (hon : ∀ k : ℕ, 0 < k → coeff (l * k) (D^2 + D) = coeff (l * k) (G l + H l)) :
    IsC l D := by
  refine ⟨h₀, PowerSeries.ext fun n => ?_⟩
  by_cases hn : l ∣ n
  · obtain ⟨k, rfl⟩ := hn
    by_cases hk : k = 0
    · simp [hk, coeff_zero_eq_constantCoeff_apply, h₀, rhs_constant]
    · exact hon k (Nat.pos_of_ne_zero hk)
  · exact hoff n hn

theorem main : H1 → H2 → type_of% @OMA.S_mo_74480.main := by
  rintro ⟨⟨h23₀, h23⟩, ⟨h31₀, h31⟩, ⟨h47₀, h47⟩⟩ hm
  exact ⟨join_coefficients 23 _ h23₀ h23 fun k hk => (hm k hk).1,
    join_coefficients 31 _ h31₀ h31 fun k hk => (hm k hk).2.1,
    join_coefficients 47 _ h47₀ h47 fun k hk => (hm k hk).2.2⟩

end OMA.R_mo_74480_R1
