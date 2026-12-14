import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Splitting Impagliazzo–Wigderson (1997) into Hardness Amplification and Nisan–Wigderson (1994)

Splits `ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2` (worst-case exponential circuit
hardness in `E` implies polynomial-time PRGs fooling `n ^ d + d`-gate NAND circuits) along
its two classical provable pillars, while formally discharging the degenerate exponent `c = 0`
via an explicit universal binary-MUX NAND circuit construction:

* `H1` (**Worst-Case to Average-Case Hardness Amplification in `E`**, Impagliazzo–Wigderson 1997 /
  Sudan–Trevisan–Vadhan 2001): a function in `E` requiring worst-case NAND circuits of size
  `2 ^ (k / c)` (`1 ≤ c`) yields a function in `E` that no NAND circuit of size `s` with
  `s ^ c' < 2 ^ k` (`1 ≤ c'`) predicts with bias `≥ 1 / (s + 1)`.
* `H2` (**Nisan–Wigderson 1994 PRG from Exponential Average-Case Hardness in `E`**): an
  average-case hard function in `E` (`1 ≤ c`) yields, for every `d : ℕ`, a polynomial-time
  generator `G` and polynomial `q` fooling every well-formed NAND circuit of size
  `s ≤ n ^ d + d` with error strictly less than `1 / 6`.
* `main`: Constructs a well-formed binary-MUX NAND circuit for any Boolean function
  `f : (Fin k → Bool) → Bool` (showing `c = 0` contradicts the worst-case hardness premise
  at `k = max k₀ 1`), thereby establishing `1 ≤ c`, and chains `H1` and `H2`.
-/

-- Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2.R1 of step ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1

private lemma nand_mux_eval (sel w0 w1 : Bool) :
    (!(!(sel && w1) && !(!(sel && sel) && w0))) = if sel then w1 else w0 := by
  cases sel <;> cases w0 <;> cases w1 <;> decide

private lemma exists_nand_mux_aux (k m : ℕ) (hm : m ≤ k) (base : ℕ) (hbk : k ≤ base)
    (f : (Fin m → Bool) → Bool) :
    ∃ (s : ℕ) (g : ℕ → ℕ × ℕ), 1 ≤ s ∧
      (∀ t, base < t → t ≤ base + s → (g t).1 < t ∧ (g t).2 < t) ∧
      ∀ (z : Fin k → Bool) (v : ℕ → Bool),
        v 0 = true → (∀ i : Fin k, v (i.val + 1) = z i) →
        (∀ t, base < t → t ≤ base + s → v t = !(v (g t).1 && v (g t).2)) →
        v (base + s) = f (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := by
  induction m generalizing base with
  | zero =>
    cases hb : f Fin.elim0 with
    | false =>
      refine ⟨1, fun _ => (0, 0), le_rfl, fun t ht _ => by dsimp only; omega,
        fun z v hv0 _ hvg => ?_⟩
      have h1 := hvg (base + 1) (by omega) le_rfl
      rw [h1, hv0]
      have hfun : (fun i : Fin 0 => z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) = Fin.elim0 := by
        funext i; exact Fin.elim0 i
      rw [hfun, hb]; rfl
    | true =>
      refine ⟨2, fun t => if t = base + 1 then (0, 0) else (base + 1, base + 1), by omega,
        fun t ht hle => ?_, fun z v hv0 _ hvg => ?_⟩
      · dsimp only
        by_cases h1 : t = base + 1
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; omega
      · have h1 := hvg (base + 1) (by omega) (by omega)
        have h2 := hvg (base + 2) (by omega) le_rfl
        simp only [↓reduceIte] at h1
        have hne : base + 2 ≠ base + 1 := by omega
        simp only [hne, ↓reduceIte] at h2
        rw [h2, h1, hv0]
        have hfun : (fun i : Fin 0 => z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) = Fin.elim0 := by
          funext i; exact Fin.elim0 i
        rw [hfun, hb]; rfl
  | succ m ih =>
    let f0 : (Fin m → Bool) → Bool := fun x => f (Fin.snoc x false)
    let f1 : (Fin m → Bool) → Bool := fun x => f (Fin.snoc x true)
    obtain ⟨s0, g0, hs0, hwf0, hev0⟩ := ih (Nat.le_of_succ_le hm) base hbk f0
    obtain ⟨s1, g1, hs1, hwf1, hev1⟩ := ih (Nat.le_of_succ_le hm) (base + s0) (by omega) f1
    let w0 := base + s0
    let w1 := base + s0 + s1
    let sel := m + 1
    let g : ℕ → ℕ × ℕ := fun t =>
      if t ≤ w0 then g0 t
      else if t ≤ w1 then g1 t
      else if t = w1 + 1 then (sel, sel)
      else if t = w1 + 2 then (sel, w1)
      else if t = w1 + 3 then (w1 + 1, w0)
      else (w1 + 2, w1 + 3)
    refine ⟨s0 + s1 + 4, g, by omega, fun t ht hle => ?_, fun z v hv0 hvz hvg => ?_⟩
    · dsimp only [g]
      by_cases h1 : t ≤ w0
      · rw [if_pos h1]; exact hwf0 t ht h1
      · rw [if_neg h1]
        by_cases h2 : t ≤ w1
        · rw [if_pos h2]; exact hwf1 t (by omega) h2
        · rw [if_neg h2]
          by_cases h3 : t = w1 + 1
          · rw [if_pos h3]; omega
          · rw [if_neg h3]
            by_cases h4 : t = w1 + 2
            · rw [if_pos h4]; omega
            · rw [if_neg h4]
              by_cases h5 : t = w1 + 3
              · rw [if_pos h5]; omega
              · rw [if_neg h5]; omega
    · have hv0' : v w0 = f0 (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) := by
        apply hev0 z v hv0 hvz
        intro t ht hle
        have hg_eq : g t = g0 t := by dsimp only [g]; rw [if_pos hle]
        rw [← hg_eq]
        exact hvg t ht (by omega)
      have hv1' : v w1 = f1 (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) := by
        apply hev1 z v hv0 hvz
        intro t ht hle
        have hg_eq : g t = g1 t := by
          dsimp only [g]
          rw [if_neg (by omega : ¬ t ≤ w0), if_pos hle]
        rw [← hg_eq]
        exact hvg t (by omega) (by omega)
      have hsel : v sel = z ⟨m, hm⟩ := hvz ⟨m, hm⟩
      have hgt1 : v (w1 + 1) = !(v sel && v sel) := by
        have h := hvg (w1 + 1) (by omega) (by omega)
        have hge : g (w1 + 1) = (sel, sel) := by
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt2 : v (w1 + 2) = !(v sel && v w1) := by
        have h := hvg (w1 + 2) (by omega) (by omega)
        have hge : g (w1 + 2) = (sel, w1) := by
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt3 : v (w1 + 3) = !(v (w1 + 1) && v w0) := by
        have h := hvg (w1 + 3) (by omega) (by omega)
        have hge : g (w1 + 3) = (w1 + 1, w0) := by
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [h, hge]
      have hgt4 : v (w1 + 4) = !(v (w1 + 2) && v (w1 + 3)) := by
        have h := hvg (w1 + 4) (by omega) (by omega)
        have hge : g (w1 + 4) = (w1 + 2, w1 + 3) := by
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
        rw [h, hge]
      have hidx : base + (s0 + s1 + 4) = w1 + 4 := by dsimp only [w1]; omega
      rw [hidx, hgt4, hgt2, hgt3, hgt1, nand_mux_eval (v sel) (v w0) (v w1), hsel, hv0', hv1']
      have hsnoc : ∀ b : Bool,
          (fun i : Fin (m + 1) => z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
            Fin.snoc (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)
              (z ⟨m, hm⟩) := by
        intro _
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc]
      cases hzm : z ⟨m, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, f0]
        rw [hsnoc false, hzm]
      · simp only [↓reduceIte, f1]
        rw [hsnoc true, hzm]

private lemma exists_nand_circuit (k : ℕ) (f : (Fin k → Bool) → Bool) :
    ∃ (s : ℕ) (g : ℕ → ℕ × ℕ),
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) ∧
      ∀ (z : Fin k → Bool) (v : ℕ → Bool),
        v 0 = true → (∀ i : Fin k, v (i.val + 1) = z i) →
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) →
        v (k + s) = f z := by
  obtain ⟨s, g, _, hwf, hev⟩ := exists_nand_mux_aux k k le_rfl k le_rfl f
  exact ⟨s, g, hwf, fun z v hv0 hvz hvg => by simpa using hev z v hv0 hvz hvg⟩

/-- Sudan–Trevisan–Vadhan (2001) / Impagliazzo–Wigderson (1997) worst-case to average-case
hardness amplification in `E`: a function in `E` requiring worst-case NAND circuits of size
`2 ^ (k / c)` (`1 ≤ c`) yields a function in `E` that no NAND circuit of size `s` with
`s ^ c' < 2 ^ k` (`1 ≤ c'`) predicts with bias `≥ 1 / (s + 1)`. -/
def H1 : Prop :=
  (∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), 1 ≤ c ∧ ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      ∃ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) ∧
        v (k + s) ≠ F (List.replicate (2 ^ k) false, List.ofFn z)) →
  ∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), 1 ≤ c ∧ ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      (∀ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin k, v (i.val + 1) = z i) →
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) → v (k + s) = h (List.ofFn z)) →
      |((Finset.univ.filter fun z : Fin k → Bool =>
          h (List.ofFn z) = F (List.replicate (2 ^ k) false, List.ofFn z)).card : ℚ) /
          (2 : ℚ) ^ k - (1 : ℚ) / 2| * ((s + 1 : ℕ) : ℚ) < 1

/-- Nisan–Wigderson (1994) pseudorandom generator from exponential average-case circuit
hardness in `E`: an average-case hard function in `E` (`1 ≤ c`) yields, for every `d : ℕ`,
a polynomial-time generator `G` and polynomial `q` fooling every well-formed NAND circuit
of size `s ≤ n ^ d + d` with error strictly less than `1 / 6`. -/
def H2 : Prop :=
  (∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), 1 ≤ c ∧ ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      (∀ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin k, v (i.val + 1) = z i) →
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) → v (k + s) = h (List.ofFn z)) →
      |((Finset.univ.filter fun z : Fin k → Bool =>
          h (List.ofFn z) = F (List.replicate (2 ^ k) false, List.ofFn z)).card : ℚ) /
          (2 : ℚ) ^ k - (1 : ℚ) / 2| * ((s + 1 : ℕ) : ℚ) < 1) →
  ∀ d : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool), ComplexityTheory.IsPolyTime G ∧
    ∀ n : ℕ, 0 < q.eval n ∧ (∀ i < q.eval n, (G (List.replicate n false, i)).length = n) ∧
      ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool), s ≤ n ^ d + d →
        (∀ t, n < t → t ≤ n + s → (g t).1 < t ∧ (g t).2 < t) →
        (∀ (z : Fin n → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin n, v (i.val + 1) = z i) →
          (∀ t, n < t → t ≤ n + s → v t = !(v (g t).1 && v (g t).2)) → v (n + s) = h (List.ofFn z)) →
        |(((Finset.range (q.eval n)).filter fun i => h (G (List.replicate n false, i)) = true).card : ℚ) /
            ((q.eval n : ℕ) : ℚ) -
          ((Finset.univ.filter fun r : Fin n → Bool => h (List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ n| < (1 : ℚ) / 6

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro hamp hnw hwc
  obtain ⟨F, c, k₀, hF, hhard⟩ := hwc
  have hc : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    let k := max k₀ 1
    have hk : k ≥ k₀ := le_max_left _ _
    have hk1 : 1 ≤ k := le_max_right _ _
    obtain ⟨s, g, hwf, hev⟩ := exists_nand_circuit k (fun z => F (List.replicate (2 ^ k) false, List.ofFn z))
    have hlt : s ^ 0 < 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      simp only [pow_zero]
      omega
    obtain ⟨z, v, hv0, hvz, hvg, hne⟩ := hhard k hk s g hlt hwf
    exact hne (hev z v hv0 hvz hvg)
  exact hnw (hamp ⟨F, c, k₀, hc, hF, hhard⟩)

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1
