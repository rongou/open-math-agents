import OMAReductions.R_OeisA227923_conjecture_3_R2

/-
# Reducing the infinite range to a second moment of four signs

On the cube-root sifted set R, let S be the sum of the four signs.
Whenever the signs are mixed, S² ≤ 4. In the remaining case the weight
is eight. A uniform positive excess of the mean square over four therefore
suffices on the tail. Expanding S² uses only pair correlations, with no
fourfold term.

For the finite interval 95 through 2^18 use the full weight expansion.
A loss of at most 1/2 on average from the six pairs together and 3/7
from the fourfold term still leaves 1/14. These are separate finite
estimates. Neither needs a lower bound for the size of R.

The cutoff matters. At n = 94 the fourfold sum is -13 on 23 survivors.
Through that endpoint we instead certify a single all-prime tuple, whose
weight of eight suffices. The computation at n = 509 also shows why the
coefficient in the parent cannot be taken to be one or two.
-/

-- Credit: @Eloitor
namespace OMA.R_OeisA227923_conjecture_3_R2_H2_R1

-- The local functions reproduce the private definitions in the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/134668 (@perturbedmuffin)
/-- Lower bound on the sum of the six pair correlations together. -/
def H1 : Prop := ∀ n : ℕ, 94 < n → n ≤ 262144 →
  let f : ℕ → Fin 4 → ℕ := fun x i => match i with
    | 0 => 6 * x - 1
    | 1 => 12 * x - 1
    | 2 => 6 * (n - x) + 1
    | 3 => 6 * (n - x) + 5
  let R := (Finset.Ico 1 n).filter fun x =>
    ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
  let s : ℕ → Fin 4 → ℤ := fun x i =>
    if (f x i / (f x i).minFac).Prime then -1 else 1
  (-(R.card : ℤ)) ≤ 2 * ∑ x ∈ R,
    (s x 0 * s x 1 + s x 0 * s x 2 + s x 0 * s x 3 +
     s x 1 * s x 2 + s x 1 * s x 3 + s x 2 * s x 3)

/-- At most five sevenths of the survivors have an odd number of negative signs. -/
def H2 : Prop := ∀ n : ℕ, 94 < n → n ≤ 262144 →
  let f : ℕ → Fin 4 → ℕ := fun x i => match i with
    | 0 => 6 * x - 1
    | 1 => 12 * x - 1
    | 2 => 6 * (n - x) + 1
    | 3 => 6 * (n - x) + 5
  let R := (Finset.Ico 1 n).filter fun x =>
    ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
  let s : ℕ → Fin 4 → ℤ := fun x i =>
    if (f x i / (f x i).minFac).Prime then -1 else 1
  (-3) * (R.card : ℤ) ≤ 7 * ∑ x ∈ R, s x 0 * s x 1 * s x 2 * s x 3

/-- Only this estimate ranges over arbitrarily large inputs. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 262144 < n →
  let f : ℕ → Fin 4 → ℕ := fun x i => match i with
    | 0 => 6 * x - 1
    | 1 => 12 * x - 1
    | 2 => 6 * (n - x) + 1
    | 3 => 6 * (n - x) + 5
  let R := (Finset.Ico 1 n).filter fun x =>
    ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
  let s : ℕ → Fin 4 → ℤ := fun x i =>
    if (f x i / (f x i).minFac).Prime then -1 else 1
  (4 * (C : ℤ) + 2) * R.card ≤
    (C : ℤ) * ∑ x ∈ R, (s x 0 + s x 1 + s x 2 + s x 3)^2

lemma weight_expansion (a b c d : ℤ) (ha : a ^ 2 = 1) :
    (1 + a*b) * (1 + a*c) * (1 + a*d) =
    1 + (a*b + a*c + a*d + b*c + b*d + c*d) + a*b*c*d := by
  linear_combination (b*c + b*d + c*d + a*b*c*d) * ha

lemma correlation_bound (R : Finset ℕ) (s : ℕ → Fin 4 → ℤ)
    (hs : ∀ x, s x 0 ^ 2 = 1)
    (hp : -(R.card : ℤ) ≤ 2 * ∑ x ∈ R,
      (s x 0 * s x 1 + s x 0 * s x 2 + s x 0 * s x 3 +
       s x 1 * s x 2 + s x 1 * s x 3 + s x 2 * s x 3))
    (hq : -3 * (R.card : ℤ) ≤ 7 * ∑ x ∈ R, s x 0 * s x 1 * s x 2 * s x 3) :
    (R.card : ℤ) ≤ 14 * ∑ x ∈ R,
      (1 + s x 0 * s x 1) * (1 + s x 0 * s x 2) * (1 + s x 0 * s x 3) := by
  have hw (x : ℕ) := weight_expansion (s x 0) (s x 1) (s x 2) (s x 3) (hs x)
  simp only [hw, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Finset.sum_add_distrib] at hp
  linarith only [hp, hq]

lemma prime_rough {m : ℕ} (hm : m.Prime) :
    1 < m ∧ m < m.minFac ^ 3 := by
  refine ⟨hm.one_lt, ?_⟩
  rw [hm.minFac_eq]
  exact lt_self_pow₀ hm.one_lt (by decide)

lemma prime_sign {m : ℕ} (hm : m.Prime) :
    (if (m / m.minFac).Prime then (-1 : ℤ) else 1) = 1 := by
  simp [hm.minFac_eq, Nat.div_self hm.pos]

/-- For four signs the squared sum is 0, 4 or 16. Only the last case
needs the weight, which is then eight. -/
lemma sign_estimate (a b c d : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    let w := (1 + a*b) * (1 + a*c) * (1 + a*d)
    0 ≤ w ∧ (a+b+c+d)^2 ≤ 4 + 2*w := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

lemma moment_bound (C : ℕ) (R : Finset ℕ) (S W : ℕ → ℤ)
    (hpoint : ∀ x ∈ R, S x ^ 2 ≤ 4 + 2 * W x)
    (hm : (4 * (C : ℤ) + 2) * R.card ≤ (C : ℤ) * ∑ x ∈ R, S x ^ 2) :
    (R.card : ℤ) ≤ (C : ℤ) * ∑ x ∈ R, W x := by
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith only [hm, mul_le_mul_of_nonneg_left h (Int.natCast_nonneg C)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma counts_509 :
    let n := 509
    let f : ℕ → Fin 4 → ℕ := fun x i => match i with
      | 0 => 6 * x - 1
      | 1 => 12 * x - 1
      | 2 => 6 * (n - x) + 1
      | 3 => 6 * (n - x) + 5
    let R := (Finset.Ico 1 n).filter fun x =>
      ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
    let s : ℕ → Fin 4 → ℤ := fun x i =>
      if (f x i / (f x i).minFac).Prime then -1 else 1
    R.card = 42 ∧ (∑ x ∈ R, (1+s x 0*s x 1)*(1+s x 0*s x 2)*(1+s x 0*s x 3)) = 16 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma counts_94 :
    let n := 94
    let f : ℕ → Fin 4 → ℕ := fun x i => match i with
      | 0 => 6 * x - 1
      | 1 => 12 * x - 1
      | 2 => 6 * (n - x) + 1
      | 3 => 6 * (n - x) + 5
    let R := (Finset.Ico 1 n).filter fun x =>
      ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
    let s : ℕ → Fin 4 → ℤ := fun x i =>
      if (f x i / (f x i).minFac).Prime then -1 else 1
    R.card = 23 ∧ (∑ x ∈ R, s x 0 * s x 1 * s x 2 * s x 3) = -13 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma small_witness (n : ℕ) (hn : 1 < n) (hu : n ≤ 94) :
    ∃ x ∈ Finset.Ico 1 n, (6*x-1).Prime ∧ (12*x-1).Prime ∧
      (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime := by
  let w : List ℕ :=
    [0,0,1,1,1,2,4,1,1,2,4,4,1,2,1,2,5,1,1,1,2,4,1,2,7,4,5,9,1,2,9,4,
     5,1,2,14,4,5,1,1,2,4,4,5,7,7,9,1,2,22,4,5,1,1,2,4,4,5,7,1,2,9,4,5,
     1,2,14,1,2,32,4,5,9,7,1,2,30,1,1,2,4,4,1,2,1,2,5,4,5,72,7,14,9,30,42]
  have check : ∀ m : Fin 95, 1 < m.val →
      let x := w.getD m.val 0
      x ∈ Finset.Ico 1 m.val ∧ (6*x-1).Prime ∧ (12*x-1).Prime ∧
        (6*(m.val-x)+1).Prime ∧ (6*(m.val-x)+5).Prime := by
    unfold w
    decide +kernel
  exact ⟨w.getD n 0, check ⟨n, by omega⟩ hn⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA227923_conjecture_3_R2.H2 := by
  intro hp hq hm
  obtain ⟨C, hC⟩ := hm
  refine ⟨max 14 C, ?_⟩
  intro n hn
  let f : ℕ → Fin 4 → ℕ := fun x i => match i with
    | 0 => 6 * x - 1
    | 1 => 12 * x - 1
    | 2 => 6 * (n - x) + 1
    | 3 => 6 * (n - x) + 5
  let R := (Finset.Ico 1 n).filter fun x =>
    ∀ i : Fin 4, 1 < f x i ∧ f x i < (f x i).minFac ^ 3
  let s : ℕ → Fin 4 → ℤ := fun x i =>
    if (f x i / (f x i).minFac).Prime then -1 else 1
  let W := fun x => (1 + s x 0 * s x 1) * (1 + s x 0 * s x 2) * (1 + s x 0 * s x 3)
  let S := fun x => s x 0 + s x 1 + s x 2 + s x 3
  change (R.card : ℤ) ≤ (↑(max 14 C) : ℤ) * ∑ x ∈ R, W x
  have hsigned (x : ℕ) (i : Fin 4) : s x i = 1 ∨ s x i = -1 := by
    unfold s
    split <;> simp
  have he (x : ℕ) : 0 ≤ W x ∧ S x ^ 2 ≤ 4 + 2 * W x :=
    sign_estimate _ _ _ _ (hsigned x 0) (hsigned x 1) (hsigned x 2) (hsigned x 3)
  have hnn : ∀ x ∈ R, 0 ≤ W x := fun x _ => (he x).1
  have hmono (k : ℕ) (hk : k ≤ max 14 C) :
      (k : ℤ) * (∑ x ∈ R, W x) ≤ (↑(max 14 C) : ℤ) * ∑ x ∈ R, W x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Finset.sum_nonneg hnn)
  by_cases ht : 262144 < n
  · exact (moment_bound C R S W (fun x _ => (he x).2) (hC n ht)).trans
      (hmono C (le_max_right _ _))
  apply le_trans _ (hmono 14 (le_max_left _ _))
  norm_num only [Nat.cast_ofNat]
  have hi := le_of_not_gt ht
  by_cases hu : 94 < n
  · apply correlation_bound R s _ (hp n hu hi) (hq n hu hi)
    intro x
    rcases hsigned x 0 with h | h <;> norm_num [h]
  have hb : n ≤ 94 := by omega
  obtain ⟨x, hx, h₀, h₁, h₂, h₃⟩ := small_witness n hn hb
  have hall (i : Fin 4) : (f x i).Prime := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have hmem : x ∈ R := Finset.mem_filter.mpr ⟨hx, fun i => prime_rough (hall i)⟩
  have hs (i : Fin 4) : s x i = 1 := prime_sign (hall i)
  have hw : W x = 8 := by norm_num [W, hs]
  have hsum := Finset.single_le_sum hnn hmem
  have hcard : R.card ≤ n - 1 := by
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
  omega

end OMA.R_OeisA227923_conjecture_3_R2_H2_R1
