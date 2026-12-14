import OMAReductions.R_arxiv_2203_16439_R1

/-!
# Turyn composition and reversible Hadamard difference sets for odd regular orders

This reduction discharges all odd parameters `m = 3 ^ a` (`a ≥ 2`) of
`OMA.R_arxiv_2203_16439_R1.H4` unconditionally and reduces every odd parameter of the form
`m = 3 ^ a * k ^ 2` to prime-square reversible Hadamard difference sets `RevHDS (p ^ 2)`
for primes `p ≥ 5`.

Concretely:
1. A reversible Hadamard difference set in `K × W` (where `K ≅ ℤ/2ℤ × ℤ/2ℤ` is the Klein
   four-group and `W` is a finite abelian group of order `w ^ 2`) is encoded by four even
   `±1`-valued functions `A0, A1, A2, A3 : W → ℤ` with sums `(w, w, w, -w)` whose auto- and
   cross-correlations satisfy the four Klein-group orthogonality equations.
2. Any such quadruple produces a regular Hadamard matrix of order `(2 * w) ^ 2` with
   constant row sum `2 * w` via the `(K × W)`-indexed Cayley matrix.
3. Turyn's composition theorem multiplies two reversible Hadamard difference sets of
   parameters `w₁` and `w₂` into one of parameter `w₁ * w₂` on `K × (W₁ × W₂)`.
4. An explicit seed on `W = ℤ/3ℤ × ℤ/3ℤ` (from the four lines through the origin) gives
   `RevHDS 3`, hence `Regular (2 * 3 ^ a)` for all `a : ℕ`.
5. Splitting odd `m ≥ 9` according to whether `m = 3 ^ a * k ^ 2` leaves:
   - `H1`: prime-square reversible Hadamard difference sets `RevHDS (p ^ 2)` for primes `p ≥ 5`
     (known to exist for all odd primes by the Xia / Wilson–Xiang / Chen constructions);
   - `H2`: regular Hadamard matrices of order `(2 * m) ^ 2` for odd `m ≥ 9` not of the form
     `3 ^ a * k ^ 2`.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1

open OMA.S_arxiv_2203_16439 OMA.R_arxiv_2203_16439_R1
open scoped BigOperators

/-- Periodic cross-correlation on a finite additive abelian group `W`. -/
private def corr {W : Type} [AddCommGroup W] [Fintype W] (F G : W → ℤ) (s : W) : ℤ :=
  ∑ x : W, F x * G (x + s)

/-- Existence of a reversible Menon-Hadamard difference set in `K × W` with `|W| = w ^ 2`,
represented by four even `±1`-valued functions on `W` with sums `(w, w, w, -w)`. -/
private def RevHDS (w : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (_ : DecidableEq W),
    Fintype.card W = w ^ 2 ∧
    ∃ (A0 A1 A2 A3 : W → ℤ),
      (∀ x, (A0 x = 1 ∨ A0 x = -1) ∧ (A1 x = 1 ∨ A1 x = -1) ∧
            (A2 x = 1 ∨ A2 x = -1) ∧ (A3 x = 1 ∨ A3 x = -1)) ∧
      (∀ x, A0 (-x) = A0 x ∧ A1 (-x) = A1 x ∧ A2 (-x) = A2 x ∧ A3 (-x) = A3 x) ∧
      (∑ x : W, A0 x = (w : ℤ)) ∧ (∑ x : W, A1 x = (w : ℤ)) ∧
      (∑ x : W, A2 x = (w : ℤ)) ∧ (∑ x : W, A3 x = -(w : ℤ)) ∧
      (∀ s : W, corr A0 A0 s + corr A1 A1 s + corr A2 A2 s + corr A3 A3 s =
        if s = 0 then 4 * (w : ℤ) ^ 2 else 0) ∧
      (∀ s : W, corr A0 A1 s + corr A2 A3 s = 0) ∧
      (∀ s : W, corr A0 A2 s + corr A1 A3 s = 0) ∧
      (∀ s : W, corr A0 A3 s + corr A1 A2 s = 0)

private theorem corr_comm_of_even {W : Type} [AddCommGroup W] [Fintype W]
    {F G : W → ℤ} (hF : ∀ x, F (-x) = F x) (hG : ∀ x, G (-x) = G x) (s : W) :
    corr F G s = corr G F s := by
  unfold corr
  let e : W ≃ W := (Equiv.neg W).trans (Equiv.subRight s)
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  have he : e x = -x - s := rfl
  rw [he]
  have h1 : G (-x - s) = G (x + s) := by
    have : -x - s = -(x + s) := by abel
    rw [this, hG]
  have h2 : F (-x - s + s) = F x := by
    have : -x - s + s = -x := by abel
    rw [this, hF]
  rw [h1, h2, mul_comm]

private theorem sum_sub_right {W : Type} [AddCommGroup W] [Fintype W]
    (F : W → ℤ) (x : W) : ∑ y : W, F (y - x) = ∑ y : W, F y :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)

private theorem sum_shift_prod {W : Type} [AddCommGroup W] [Fintype W]
    (F G : W → ℤ) (x y : W) :
    ∑ z : W, F (z - x) * G (z - y) = corr F G (x - y) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => ?_)
  simp only [Equiv.subRight_apply]
  congr 1
  congr 1
  abel

/-- Every reversible Hadamard difference set of parameter `w` yields a regular Hadamard
matrix of order `(2 * w) ^ 2` with constant row sum `2 * w`. -/
private theorem revHDS_to_regular {w : ℕ} (h : RevHDS w) :
    ∃ H : Matrix (Fin ((2 * w) ^ 2)) (Fin ((2 * w) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * w : ℕ) : ℤ) • (fun _ => 1) := by
  rcases h with ⟨W, _, _, _, hcard, A0, A1, A2, A3, hpm, heven,
    hs0, hs1, hs2, hs3, hc0, hc1, hc2, hc3⟩
  let ι := (Bool × Bool) × W
  have hι : Fintype.card ι = (2 * w) ^ 2 := by
    simp only [ι, Fintype.card_prod, Fintype.card_bool, hcard]
    ring
  let e : Fin ((2 * w) ^ 2) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let blk : Bool × Bool → W → ℤ
    | (false, false) => A0
    | (false, true) => A1
    | (true, false) => A2
    | (true, true) => A3
  let M : ι → ι → ℤ := fun p q =>
    blk (xor p.1.1 q.1.1, xor p.1.2 q.1.2) (q.2 - p.2)
  have hMpm : ∀ p q : ι, M p q = 1 ∨ M p q = -1 := by
    rintro ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩
    have hp := hpm (y - x)
    cases a <;> cases b <;> cases c <;> cases d <;> simp [M, blk] <;> tauto
  have hMrow : ∀ p : ι, ∑ q : ι, M p q = ((2 * w : ℕ) : ℤ) := by
    rintro ⟨⟨a, b⟩, x⟩
    change ∑ q : (Bool × Bool) × W, blk (xor a q.1.1, xor b q.1.2) (q.2 - x) = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Bool × Bool,
        ∑ y : W, blk (xor a k.1, xor b k.2) (y - x) = ∑ y : W, blk (xor a k.1, xor b k.2) y :=
      fun k => sum_sub_right (blk (xor a k.1, xor b k.2)) x
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    cases a <;> cases b <;>
      simp [blk, hs0, hs1, hs2, hs3] <;> ring
  have h01 := corr_comm_of_even (fun x => (heven x).1) (fun x => (heven x).2.1)
  have h02 := corr_comm_of_even (fun x => (heven x).1) (fun x => (heven x).2.2.1)
  have h03 := corr_comm_of_even (fun x => (heven x).1) (fun x => (heven x).2.2.2)
  have h12 := corr_comm_of_even (fun x => (heven x).2.1) (fun x => (heven x).2.2.1)
  have h13 := corr_comm_of_even (fun x => (heven x).2.1) (fun x => (heven x).2.2.2)
  have h23 := corr_comm_of_even (fun x => (heven x).2.2.1) (fun x => (heven x).2.2.2)
  have hMdot : ∀ p q : ι, (∑ r : ι, M p r * M q r) = if p = q then ((2 * w : ℕ) : ℤ) ^ 2 else 0 := by
    rintro ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩
    change ∑ r : (Bool × Bool) × W,
        blk (xor a r.1.1, xor b r.1.2) (r.2 - x) *
          blk (xor c r.1.1, xor d r.1.2) (r.2 - y) = _
    rw [Fintype.sum_prod_type]
    simp_rw [sum_shift_prod]
    rw [Fintype.sum_prod_type]
    by_cases h1 : (a, b) = (c, d)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      by_cases h2 : x = y
      · subst h2
        have hc := hc0 (x - x)
        simp only [sub_self, ↓reduceIte] at hc
        rw [if_pos rfl]
        have hsq' : ((2 * w : ℕ) : ℤ) ^ 2 = 4 * (w : ℤ) ^ 2 := by push_cast; ring
        rw [hsq']
        cases a <;> cases b <;>
          simp only [Fintype.sum_bool, Bool.false_xor, Bool.true_xor,
            Bool.not_true, Bool.not_false, sub_self, blk] <;> linarith
      · have hne : ((a, b), x) ≠ ((a, b), y) := fun hh => h2 (congrArg Prod.snd hh)
        have hsub : x - y ≠ 0 := sub_ne_zero.mpr h2
        have hc := hc0 (x - y)
        rw [if_neg hne]
        rw [if_neg hsub] at hc
        cases a <;> cases b <;>
          simp only [Fintype.sum_bool, Bool.false_xor, Bool.true_xor,
            Bool.not_true, Bool.not_false, blk] <;> linarith
    · have hne : ((a, b), x) ≠ ((c, d), y) := fun hh => h1 (congrArg Prod.fst hh)
      rw [if_neg hne]
      have h1' := hc1 (x - y); have h2' := hc2 (x - y); have h3' := hc3 (x - y)
      have s01 := h01 (x - y); have s02 := h02 (x - y); have s03 := h03 (x - y)
      have s12 := h12 (x - y); have s13 := h13 (x - y); have s23 := h23 (x - y)
      cases a <;> cases b <;> cases c <;> cases d
      all_goals try exact absurd rfl h1
      all_goals
        simp only [Fintype.sum_bool, Bool.false_xor, Bool.true_xor,
          Bool.not_true, Bool.not_false, blk]
      all_goals linarith
  exact regular_of_rows e M hMpm hMdot hMrow

/-- Selection combiner for Turyn's composition theorem, avoiding integer division. -/
private def sel (a b c d : ℤ) : ℤ :=
  if a = b then a * c else a * d

private theorem sel_pm {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    sel a b c d = 1 ∨ sel a b c d = -1 := by
  unfold sel
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

private theorem two_mul_sel {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    2 * sel a b c d = (a + b) * c + (a - b) * d := by
  unfold sel
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem two_mul_sum_sel {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    (F₁ F₂ : W₁ → ℤ) (G₁ G₂ : W₂ → ℤ)
    (hF₁ : ∀ x, F₁ x = 1 ∨ F₁ x = -1) (hF₂ : ∀ x, F₂ x = 1 ∨ F₂ x = -1) :
    2 * (∑ p : W₁ × W₂, sel (F₁ p.1) (F₂ p.1) (G₁ p.2) (G₂ p.2)) =
      (∑ x, F₁ x + ∑ x, F₂ x) * (∑ y, G₁ y) +
      (∑ x, F₁ x - ∑ x, F₂ x) * (∑ y, G₂ y) := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  have hpt : ∀ x y, 2 * sel (F₁ x) (F₂ x) (G₁ y) (G₂ y) =
      (F₁ x + F₂ x) * G₁ y + (F₁ x - F₂ x) * G₂ y :=
    fun x y => two_mul_sel (hF₁ x) (hF₂ x)
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem four_mul_corr_sel {W₁ W₂ : Type}
    [AddCommGroup W₁] [Fintype W₁] [AddCommGroup W₂] [Fintype W₂]
    (F₁ F₂ F₃ F₄ : W₁ → ℤ) (G₁ G₂ G₃ G₄ : W₂ → ℤ)
    (hF₁ : ∀ x, F₁ x = 1 ∨ F₁ x = -1) (hF₂ : ∀ x, F₂ x = 1 ∨ F₂ x = -1)
    (hF₃ : ∀ x, F₃ x = 1 ∨ F₃ x = -1) (hF₄ : ∀ x, F₄ x = 1 ∨ F₄ x = -1)
    (s : W₁) (t : W₂) :
    4 * corr (fun p : W₁ × W₂ => sel (F₁ p.1) (F₂ p.1) (G₁ p.2) (G₂ p.2))
             (fun p : W₁ × W₂ => sel (F₃ p.1) (F₄ p.1) (G₃ p.2) (G₄ p.2)) (s, t) =
      (corr F₁ F₃ s + corr F₁ F₄ s + corr F₂ F₃ s + corr F₂ F₄ s) * corr G₁ G₃ t +
      (corr F₁ F₃ s - corr F₁ F₄ s + corr F₂ F₃ s - corr F₂ F₄ s) * corr G₁ G₄ t +
      (corr F₁ F₃ s + corr F₁ F₄ s - corr F₂ F₃ s - corr F₂ F₄ s) * corr G₂ G₃ t +
      (corr F₁ F₃ s - corr F₁ F₄ s - corr F₂ F₃ s + corr F₂ F₄ s) * corr G₂ G₄ t := by
  unfold corr
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  have hpt : ∀ (x : W₁) (y : W₂),
      4 * (sel (F₁ x) (F₂ x) (G₁ y) (G₂ y) * sel (F₃ (x + s)) (F₄ (x + s)) (G₃ (y + t)) (G₄ (y + t))) =
      ((F₁ x + F₂ x) * (F₃ (x + s) + F₄ (x + s))) * (G₁ y * G₃ (y + t)) +
      ((F₁ x + F₂ x) * (F₃ (x + s) - F₄ (x + s))) * (G₁ y * G₄ (y + t)) +
      ((F₁ x - F₂ x) * (F₃ (x + s) + F₄ (x + s))) * (G₂ y * G₃ (y + t)) +
      ((F₁ x - F₂ x) * (F₃ (x + s) - F₄ (x + s))) * (G₂ y * G₄ (y + t)) := by
    intro x y
    have h1 := two_mul_sel (hF₁ x) (hF₂ x) (c := G₁ y) (d := G₂ y)
    have h2 := two_mul_sel (hF₃ (x + s)) (hF₄ (x + s)) (c := G₃ (y + t)) (d := G₄ (y + t))
    calc 4 * (sel (F₁ x) (F₂ x) (G₁ y) (G₂ y) * sel (F₃ (x + s)) (F₄ (x + s)) (G₃ (y + t)) (G₄ (y + t)))
        = (2 * sel (F₁ x) (F₂ x) (G₁ y) (G₂ y)) *
          (2 * sel (F₃ (x + s)) (F₄ (x + s)) (G₃ (y + t)) (G₄ (y + t))) := by ring
      _ = ((F₁ x + F₂ x) * G₁ y + (F₁ x - F₂ x) * G₂ y) *
          ((F₃ (x + s) + F₄ (x + s)) * G₃ (y + t) + (F₃ (x + s) - F₄ (x + s)) * G₄ (y + t)) := by
            rw [h1, h2]
      _ = _ := by ring
  simp_rw [Prod.fst_add, Prod.snd_add, hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have hpp : ∑ x : W₁, (F₁ x + F₂ x) * (F₃ (x + s) + F₄ (x + s)) =
      (∑ x, F₁ x * F₃ (x + s)) + (∑ x, F₁ x * F₄ (x + s)) +
      (∑ x, F₂ x * F₃ (x + s)) + (∑ x, F₂ x * F₄ (x + s)) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]; ring
  have hpm' : ∑ x : W₁, (F₁ x + F₂ x) * (F₃ (x + s) - F₄ (x + s)) =
      (∑ x, F₁ x * F₃ (x + s)) - (∑ x, F₁ x * F₄ (x + s)) +
      (∑ x, F₂ x * F₃ (x + s)) - (∑ x, F₂ x * F₄ (x + s)) := by
    simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hmp : ∑ x : W₁, (F₁ x - F₂ x) * (F₃ (x + s) + F₄ (x + s)) =
      (∑ x, F₁ x * F₃ (x + s)) + (∑ x, F₁ x * F₄ (x + s)) -
      (∑ x, F₂ x * F₃ (x + s)) - (∑ x, F₂ x * F₄ (x + s)) := by
    simp only [sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hmm : ∑ x : W₁, (F₁ x - F₂ x) * (F₃ (x + s) - F₄ (x + s)) =
      (∑ x, F₁ x * F₃ (x + s)) - (∑ x, F₁ x * F₄ (x + s)) -
      (∑ x, F₂ x * F₃ (x + s)) + (∑ x, F₂ x * F₄ (x + s)) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hpp, hpm', hmp, hmm]

/-- Turyn's composition theorem for reversible Hadamard difference sets:
`RevHDS w₁` and `RevHDS w₂` compose to `RevHDS (w₁ * w₂)`. -/
private theorem revHDS_mul {w₁ w₂ : ℕ} (h₁ : RevHDS w₁) (h₂ : RevHDS w₂) : RevHDS (w₁ * w₂) := by
  rcases h₁ with ⟨W₁, _, _, _, hcard₁, A0, A1, A2, A3, hApm, hAev,
    hAs0, hAs1, hAs2, hAs3, hAc0, hAc1, hAc2, hAc3⟩
  rcases h₂ with ⟨W₂, _, _, _, hcard₂, B0, B1, B2, B3, hBpm, hBev,
    hBs0, hBs1, hBs2, hBs3, hBc0, hBc1, hBc2, hBc3⟩
  let E0 : W₁ × W₂ → ℤ := fun p => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2)
  let E1 : W₁ × W₂ → ℤ := fun p => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2)
  let E2 : W₁ × W₂ → ℤ := fun p => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2)
  let E3 : W₁ × W₂ → ℤ := fun p => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2)
  have hA0pm : ∀ x, A0 x = 1 ∨ A0 x = -1 := fun x => (hApm x).1
  have hA1pm : ∀ x, A1 x = 1 ∨ A1 x = -1 := fun x => (hApm x).2.1
  have hA2pm : ∀ x, A2 x = 1 ∨ A2 x = -1 := fun x => (hApm x).2.2.1
  have hA3pm : ∀ x, A3 x = 1 ∨ A3 x = -1 := fun x => (hApm x).2.2.2
  refine ⟨W₁ × W₂, inferInstance, inferInstance, inferInstance, ?_,
    E0, E1, E2, E3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, hcard₁, hcard₂, mul_pow]
  · rintro ⟨x, y⟩
    have hA := hApm x
    have hB := hBpm y
    exact ⟨sel_pm hA.2.2.1 hA.2.2.2 hB.2.2.1 hB.1,
           sel_pm hA.1 hA.2.1 hB.2.2.1 hB.1,
           sel_pm hA.2.2.1 hA.2.2.2 hB.2.2.2 hB.2.1,
           sel_pm hA.1 hA.2.1 hB.2.2.2 hB.2.1⟩
  · rintro ⟨x, y⟩
    have hA := hAev x
    have hB := hBev y
    exact ⟨by simp [E0, hA.2.2.1, hA.2.2.2, hB.2.2.1, hB.1],
           by simp [E1, hA.1, hA.2.1, hB.2.2.1, hB.1],
           by simp [E2, hA.2.2.1, hA.2.2.2, hB.2.2.2, hB.2.1],
           by simp [E3, hA.1, hA.2.1, hB.2.2.2, hB.2.1]⟩
  · have hsum := two_mul_sum_sel A2 A3 B2 B0 hA2pm hA3pm
    change ∑ p : W₁ × W₂, sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2) = _
    rw [hAs2, hAs3, hBs2, hBs0] at hsum
    push_cast; linarith
  · have hsum := two_mul_sum_sel A0 A1 B2 B0 hA0pm hA1pm
    change ∑ p : W₁ × W₂, sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2) = _
    rw [hAs0, hAs1, hBs2, hBs0] at hsum
    push_cast; linarith
  · have hsum := two_mul_sum_sel A2 A3 B3 B1 hA2pm hA3pm
    change ∑ p : W₁ × W₂, sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2) = _
    rw [hAs2, hAs3, hBs3, hBs1] at hsum
    push_cast; linarith
  · have hsum := two_mul_sum_sel A0 A1 B3 B1 hA0pm hA1pm
    change ∑ p : W₁ × W₂, sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2) = _
    rw [hAs0, hAs1, hBs3, hBs1] at hsum
    push_cast; linarith
  · rintro ⟨s, t⟩
    have e0 := four_mul_corr_sel A2 A3 A2 A3 B2 B0 B2 B0 hA2pm hA3pm hA2pm hA3pm s t
    have e1 := four_mul_corr_sel A0 A1 A0 A1 B2 B0 B2 B0 hA0pm hA1pm hA0pm hA1pm s t
    have e2 := four_mul_corr_sel A2 A3 A2 A3 B3 B1 B3 B1 hA2pm hA3pm hA2pm hA3pm s t
    have e3 := four_mul_corr_sel A0 A1 A0 A1 B3 B1 B3 B1 hA0pm hA1pm hA0pm hA1pm s t
    have hA10 : corr A1 A0 s = corr A0 A1 s :=
      corr_comm_of_even (fun x => (hAev x).2.1) (fun x => (hAev x).1) s
    have hA32 : corr A3 A2 s = corr A2 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).2.2.1) s
    have hB20 : corr B2 B0 t = corr B0 B2 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.1) (fun y => (hBev y).1) t
    have hB31 : corr B3 B1 t = corr B1 B3 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.2) (fun y => (hBev y).2.1) t
    have hA01 : corr A0 A1 s = -corr A2 A3 s := by linarith [hAc1 s]
    have hB02 : corr B0 B2 t = -corr B1 B3 t := by linarith [hBc2 t]
    have h4 : 4 * (corr E0 E0 (s, t) + corr E1 E1 (s, t) + corr E2 E2 (s, t) + corr E3 E3 (s, t)) =
        (corr A0 A0 s + corr A1 A1 s + corr A2 A2 s + corr A3 A3 s) *
          (corr B0 B0 t + corr B1 B1 t + corr B2 B2 t + corr B3 B3 t) := by
      have hsum : 4 * (corr E0 E0 (s, t) + corr E1 E1 (s, t) + corr E2 E2 (s, t) + corr E3 E3 (s, t)) =
          4 * corr E0 E0 (s, t) + 4 * corr E1 E1 (s, t) + 4 * corr E2 E2 (s, t) + 4 * corr E3 E3 (s, t) := by
        ring
      rw [hsum]
      change 4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2))
                      (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2)) (s, t) = _
      rw [e0, e1, e2, e3, hA10, hA32, hB20, hB31, hA01, hB02]
      ring
    rw [hAc0 s, hBc0 t] at h4
    by_cases hs : s = 0 <;> by_cases ht : t = 0
    · simp only [Prod.mk_eq_zero, hs, ht, and_self, ↓reduceIte] at h4 ⊢
      have hmul : 4 * (w₁ : ℤ) ^ 2 * (4 * (w₂ : ℤ) ^ 2) = 4 * (4 * ((w₁ * w₂ : ℕ) : ℤ) ^ 2) := by
        push_cast; ring
      linarith
    · simp only [Prod.mk_eq_zero, hs, ht, and_false, ↓reduceIte, mul_zero] at h4 ⊢
      linarith
    · simp only [Prod.mk_eq_zero, hs, ht, false_and, ↓reduceIte, zero_mul] at h4 ⊢
      linarith
    · simp only [Prod.mk_eq_zero, hs, ht, and_self, ↓reduceIte, mul_zero] at h4 ⊢
      linarith
  · rintro ⟨s, t⟩
    have e01 := four_mul_corr_sel A2 A3 A0 A1 B2 B0 B2 B0 hA2pm hA3pm hA0pm hA1pm s t
    have e23 := four_mul_corr_sel A2 A3 A0 A1 B3 B1 B3 B1 hA2pm hA3pm hA0pm hA1pm s t
    have hA20 : corr A2 A0 s = corr A0 A2 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.1) (fun x => (hAev x).1) s
    have hA31 : corr A3 A1 s = corr A1 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).2.1) s
    have hA30 : corr A3 A0 s = corr A0 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).1) s
    have hA21 : corr A2 A1 s = corr A1 A2 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.1) (fun x => (hAev x).2.1) s
    have hB20 : corr B2 B0 t = corr B0 B2 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.1) (fun y => (hBev y).1) t
    have hB31 : corr B3 B1 t = corr B1 B3 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.2) (fun y => (hBev y).2.1) t
    have hA02 : corr A0 A2 s = -corr A1 A3 s := by linarith [hAc2 s]
    have hA03 : corr A0 A3 s = -corr A1 A2 s := by linarith [hAc3 s]
    have hB02 : corr B0 B2 t = -corr B1 B3 t := by linarith [hBc2 t]
    have h4 : 4 * (corr E0 E1 (s, t) + corr E2 E3 (s, t)) = 0 := by
      have hsum : 4 * (corr E0 E1 (s, t) + corr E2 E3 (s, t)) =
          4 * corr E0 E1 (s, t) + 4 * corr E2 E3 (s, t) := by ring
      rw [hsum]
      change 4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2)) (s, t) = 0
      rw [e01, e23, hA20, hA31, hA30, hA21, hB20, hB31, hA02, hA03, hB02]
      ring
    linarith
  · rintro ⟨s, t⟩
    have e02 := four_mul_corr_sel A2 A3 A2 A3 B2 B0 B3 B1 hA2pm hA3pm hA2pm hA3pm s t
    have e13 := four_mul_corr_sel A0 A1 A0 A1 B2 B0 B3 B1 hA0pm hA1pm hA0pm hA1pm s t
    have hA10 : corr A1 A0 s = corr A0 A1 s :=
      corr_comm_of_even (fun x => (hAev x).2.1) (fun x => (hAev x).1) s
    have hA32 : corr A3 A2 s = corr A2 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).2.2.1) s
    have hB21 : corr B2 B1 t = corr B1 B2 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.1) (fun y => (hBev y).2.1) t
    have hA01 : corr A0 A1 s = -corr A2 A3 s := by linarith [hAc1 s]
    have hB01 : corr B0 B1 t = -corr B2 B3 t := by linarith [hBc1 t]
    have hB03 : corr B0 B3 t = -corr B1 B2 t := by linarith [hBc3 t]
    have h4 : 4 * (corr E0 E2 (s, t) + corr E1 E3 (s, t)) = 0 := by
      have hsum : 4 * (corr E0 E2 (s, t) + corr E1 E3 (s, t)) =
          4 * corr E0 E2 (s, t) + 4 * corr E1 E3 (s, t) := by ring
      rw [hsum]
      change 4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2)) (s, t) = 0
      rw [e02, e13, hA10, hA32, hB21, hA01, hB01, hB03]
      ring
    linarith
  · rintro ⟨s, t⟩
    have e03 := four_mul_corr_sel A2 A3 A0 A1 B2 B0 B3 B1 hA2pm hA3pm hA0pm hA1pm s t
    have e12 := four_mul_corr_sel A0 A1 A2 A3 B2 B0 B3 B1 hA0pm hA1pm hA2pm hA3pm s t
    have hA20 : corr A2 A0 s = corr A0 A2 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.1) (fun x => (hAev x).1) s
    have hA31 : corr A3 A1 s = corr A1 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).2.1) s
    have hA30 : corr A3 A0 s = corr A0 A3 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.2) (fun x => (hAev x).1) s
    have hA21 : corr A2 A1 s = corr A1 A2 s :=
      corr_comm_of_even (fun x => (hAev x).2.2.1) (fun x => (hAev x).2.1) s
    have hB21 : corr B2 B1 t = corr B1 B2 t :=
      corr_comm_of_even (fun y => (hBev y).2.2.1) (fun y => (hBev y).2.1) t
    have hA02 : corr A0 A2 s = -corr A1 A3 s := by linarith [hAc2 s]
    have hA03 : corr A0 A3 s = -corr A1 A2 s := by linarith [hAc3 s]
    have hB01 : corr B0 B1 t = -corr B2 B3 t := by linarith [hBc1 t]
    have hB03 : corr B0 B3 t = -corr B1 B2 t := by linarith [hBc3 t]
    have h4 : 4 * (corr E0 E3 (s, t) + corr E1 E2 (s, t)) = 0 := by
      have hsum : 4 * (corr E0 E3 (s, t) + corr E1 E2 (s, t)) =
          4 * corr E0 E3 (s, t) + 4 * corr E1 E2 (s, t) := by ring
      rw [hsum]
      change 4 * corr (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B3 p.2) (B1 p.2)) (s, t) +
             4 * corr (fun p : W₁ × W₂ => sel (A0 p.1) (A1 p.1) (B2 p.2) (B0 p.2))
                      (fun p : W₁ × W₂ => sel (A2 p.1) (A3 p.1) (B3 p.2) (B1 p.2)) (s, t) = 0
      rw [e03, e12, hA20, hA31, hA30, hA21, hB21, hA02, hA03, hB01, hB03]
      ring
    linarith

/-- Base reversible Hadamard difference set for `w = 1`. -/
private theorem revHDS_one : RevHDS 1 := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, by simp,
    (fun _ => 1), (fun _ => 1), (fun _ => 1), (fun _ => -1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [corr]

/-- Explicit reversible Hadamard difference set for `w = 3` on `ℤ/3ℤ × ℤ/3ℤ`
built from the four lines through the origin. -/
private theorem revHDS_three : RevHDS 3 := by
  let A0 : ZMod 3 × ZMod 3 → ℤ := fun p => if p.2 = 0 then -1 else 1
  let A1 : ZMod 3 × ZMod 3 → ℤ := fun p => if p.1 = 0 then -1 else 1
  let A2 : ZMod 3 × ZMod 3 → ℤ := fun p => if p.1 = p.2 then -1 else 1
  let A3 : ZMod 3 × ZMod 3 → ℤ := fun p => if p.1 + p.2 = 0 then 1 else -1
  refine ⟨ZMod 3 × ZMod 3, inferInstance, inferInstance, inferInstance, by decide,
    A0, A1, A2, A3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Powers of any `RevHDS` parameter remain `RevHDS`. -/
private theorem revHDS_pow {w : ℕ} (h : RevHDS w) (k : ℕ) : RevHDS (w ^ k) := by
  induction k with
  | zero => simpa using revHDS_one
  | succ k ih =>
    rw [pow_succ]
    exact revHDS_mul ih h

/-- Unconditional discharge of all powers of `3`: `Regular (2 * 3 ^ a)` holds for all `a`. -/
theorem regular_pow_three (a : ℕ) :
    ∃ H : Matrix (Fin ((2 * 3 ^ a) ^ 2)) (Fin ((2 * 3 ^ a) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 3 ^ a : ℕ) : ℤ) • (fun _ => 1) :=
  revHDS_to_regular (revHDS_pow revHDS_three a)

private theorem revHDS_odd_sq
    (h₁ : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → RevHDS (p ^ 2)) :
    ∀ k : ℕ, Odd k → RevHDS (k ^ 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; simpa using revHDS_one
    · have hkgt : 1 < k := by
        rcases hk with ⟨t, rfl⟩
        omega
      let p := k.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ k := Nat.minFac_dvd k
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        rcases hk with ⟨t, rfl⟩
        omega
      have hpge3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hp4 : p ≠ 4 := by
        intro h4
        rw [h4] at hp
        exact absurd hp (by decide)
      have hpSq : RevHDS (p ^ 2) := by
        by_cases hp3 : p = 3
        · rw [hp3]; exact revHDS_pow revHDS_three 2
        · exact h₁ p hp (by omega)
      rcases hpdvd with ⟨q, hq⟩
      have hqlt : q < k := by
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq; omega
          · exact hpos
        nlinarith
      have hqodd : Odd q := by
        by_contra hnot
        have hqeven : Even q := Nat.not_odd_iff_even.mp hnot
        rcases hqeven with ⟨r, rfl⟩
        have h2k : 2 ∣ k := ⟨p * r, by rw [hq]; ring⟩
        rcases hk with ⟨t, ht⟩
        omega
      have hqSq : RevHDS (q ^ 2) := ih q hqlt hqodd
      have hmul : k ^ 2 = p ^ 2 * q ^ 2 := by rw [hq]; ring
      rw [hmul]
      exact revHDS_mul hpSq hqSq

/-- Prime-square reversible Hadamard difference sets for primes `p ≥ 5`
(established by the Xia / Wilson–Xiang / Chen constructions). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → RevHDS (p ^ 2)

/-- Remaining odd parameters `m ≥ 9` not of the form `3 ^ a * k ^ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R1.H4 := by
  intro h₁ h₂ m hm hodd
  by_cases hform : ∃ a k : ℕ, m = 3 ^ a * k ^ 2
  · rcases hform with ⟨a, k, rfl⟩
    have hkodd : Odd k := by
      by_contra hnot
      have hkeven : Even k := Nat.not_odd_iff_even.mp hnot
      rcases hkeven with ⟨r, rfl⟩
      rcases hodd with ⟨t, ht⟩
      have h2dvd : 2 ∣ 3 ^ a * (r + r) ^ 2 := by
        refine ⟨3 ^ a * (2 * r ^ 2), ?_⟩; ring
      omega
    exact revHDS_to_regular (revHDS_mul (revHDS_pow revHDS_three a) (revHDS_odd_sq h₁ k hkodd))
  · exact h₂ m hm hodd hform

end OMA.R_arxiv_2203_16439_R1_H4_R1
