import OMAStatements.S_mo_303583

/-!
# Proof of MathOverflow 303583: Lunatic objects in `2Vect K`

We prove all parts of `OMA.S_mo_303583.main`:
1. Involution laws for `(op1, op2)` (Fact 1).
2. Monoidal closed currying equivalence `(curry1, uncurry1, curry2, uncurry2)`.
3. Existence of strict two-sided adjoints `op1 g ⊣ g` (verifying both zigzag
   identities in `2Vect K`), hence `φ_! ⊣ φ^*` for every 1-cell `φ`.
4. Field-independent dimension invariance of 2-isomorphisms (`twoIso_eq`) via
   Gaussian elimination over any field `K`.
5. Complete classification of lunatic objects: `IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = 1`,
   identifying `⟨1⟩ = vectEmbedObj` as the unique nonzero lunatic object.
-/

namespace OMA.P_mo_303583

open OMA.S_mo_303583

/-! ## Section 1: Finite Sums and Index Encodings -/

private lemma finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]

private lemma finSum_single {n : Nat} (f : Fin n → Nat) (i₀ : Fin n)
    (h0 : ∀ i : Fin n, i ≠ i₀ → f i = 0) :
    finSum n f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : i₀ = Fin.last n
    · subst hlast
      have hz : finSum n (fun i => f i.castSucc) = 0 := by
        rw [finSum_congr (fun i => h0 i.castSucc ((fun h => by have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; omega)))]
        exact finSum_zero n
      rw [hz, Nat.zero_add]
    · have hlt : i₀.val < n := by
        have h1 := i₀.isLt
        have hne : i₀.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j₀ : Fin n := ⟨i₀.val, hlt⟩
      have hcast : j₀.castSucc = i₀ := Fin.ext rfl
      have hlast0 : f (Fin.last n) = 0 := h0 (Fin.last n) (Ne.symm hlast)
      rw [hlast0, Nat.add_zero]
      rw [ih (fun i => f i.castSucc) j₀ (fun i hi => by
        apply h0 i.castSucc
        intro heq
        apply hi
        apply Fin.ext
        have := congrArg Fin.val heq
        simpa [j₀] using this)]
      rw [hcast]

private lemma finSumK_congr {K : Type} [Field K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) :
    finSumK n f = finSumK n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumK]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma finSumK_zero {K : Type} [Field K] (n : Nat) :
    finSumK (K := K) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumK, ih, add_zero]

private lemma finSumK_single {K : Type} [Field K] {n : Nat} (f : Fin n → K) (i₀ : Fin n)
    (h0 : ∀ i : Fin n, i ≠ i₀ → f i = 0) :
    finSumK n f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSumK]
    by_cases hlast : i₀ = Fin.last n
    · subst hlast
      have hz : finSumK n (fun i => f i.castSucc) = 0 := by
        rw [finSumK_congr (fun i => h0 i.castSucc ((fun h => by have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; omega)))]
        exact finSumK_zero n
      rw [hz, zero_add]
    · have hlt : i₀.val < n := by
        have h1 := i₀.isLt
        have hne : i₀.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j₀ : Fin n := ⟨i₀.val, hlt⟩
      have hcast : j₀.castSucc = i₀ := Fin.ext rfl
      have hlast0 : f (Fin.last n) = 0 := h0 (Fin.last n) (Ne.symm hlast)
      rw [hlast0, add_zero]
      rw [ih (fun i => f i.castSucc) j₀ (fun i hi => by
        apply h0 i.castSucc
        intro heq
        apply hi
        apply Fin.ext
        have := congrArg Fin.val heq
        simpa [j₀] using this)]
      rw [hcast]

private lemma finSumK_add {K : Type} [Field K] {n : Nat} (f g : Fin n → K) :
    finSumK n (fun i => f i + g i) = finSumK n f + finSumK n g := by
  induction n with
  | zero => simp [finSumK]
  | succ n ih =>
    simp only [finSumK, ih]
    ring

private lemma finSumK_mul_left {K : Type} [Field K] {n : Nat} (c : K) (f : Fin n → K) :
    finSumK n (fun i => c * f i) = c * finSumK n f := by
  induction n with
  | zero => simp [finSumK]
  | succ n ih =>
    simp only [finSumK, ih]
    ring

private lemma finSumK_mul_right {K : Type} [Field K] {n : Nat} (f : Fin n → K) (c : K) :
    finSumK n (fun i => f i * c) = finSumK n f * c := by
  induction n with
  | zero => simp [finSumK]
  | succ n ih =>
    simp only [finSumK, ih]
    ring

private lemma finSumK_swap {K : Type} [Field K] {m n : Nat} (f : Fin m → Fin n → K) :
    finSumK m (fun i => finSumK n (fun j => f i j)) =
    finSumK n (fun j => finSumK m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumK]
    exact (finSumK_zero n).symm
  | succ m ih =>
    simp only [finSumK, ih]
    rw [← finSumK_add]

private lemma finToPair_pairToFin {a b : Nat} (x : Fin a) (y : Fin b) :
    finToPair (pairToFin x y) = (x, y) := by
  have hb : 0 < b := by
    have := y.isLt; omega
  apply Prod.ext
  · apply Fin.ext
    show (x.val * b + y.val) / b = x.val
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  · apply Fin.ext
    show (x.val * b + y.val) % b = y.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

private lemma pairToFin_finToPair {a b : Nat} (z : Fin (a * b)) :
    pairToFin (finToPair z).1 (finToPair z).2 = z := by
  apply Fin.ext
  show (z.val / b) * b + z.val % b = z.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod z.val b

private lemma finToPair_injective {a b : Nat} {z₁ z₂ : Fin (a * b)}
    (h : finToPair z₁ = finToPair z₂) : z₁ = z₂ := by
  rw [← pairToFin_finToPair z₁, ← pairToFin_finToPair z₂, h]

private def sigmaToFin : {n : Nat} → {a : Fin n → Nat} →
    (p : (r : Fin n) × Fin (a r)) → Fin (finSum n a)
  | 0, _, p => Fin.elim0 p.1
  | n + 1, a, ⟨r, x⟩ =>
    if h : r.val < n then
      let z := sigmaToFin (n := n) (a := fun i => a i.castSucc) ⟨⟨r.val, h⟩, x⟩
      ⟨z.val, by
        have hz := z.isLt
        change z.val < finSum n (fun i => a i.castSucc) + a (Fin.last n)
        omega⟩
    else
      have hr : r = Fin.last n := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
      ⟨finSum n (fun i => a i.castSucc) + x.val, by
        have hx : x.val < a (Fin.last n) := hr ▸ x.isLt
        change finSum n (fun i => a i.castSucc) + x.val <
          finSum n (fun i => a i.castSucc) + a (Fin.last n)
        omega⟩

private lemma finToSigma_sigmaToFin {n : Nat} {a : Fin n → Nat}
    (p : (r : Fin n) × Fin (a r)) :
    finToSigma (sigmaToFin p) = p := by
  induction n with
  | zero => exact Fin.elim0 p.1
  | succ n ih =>
    rcases p with ⟨r, x⟩
    simp only [sigmaToFin]
    by_cases h : r.val < n
    · rw [dif_pos h]
      set z := sigmaToFin (n := n) (a := fun i => a i.castSucc) ⟨⟨r.val, h⟩, x⟩
      have hz : z.val < finSum n (fun i => a i.castSucc) := z.isLt
      simp only [finToSigma]
      rw [dif_pos hz]
      have hih := ih (a := fun i => a i.castSucc) ⟨⟨r.val, h⟩, x⟩
      have hzeq : (⟨z.val, hz⟩ : Fin (finSum n (fun i => a i.castSucc))) = z := Fin.ext rfl
      rw [hzeq, hih]
      have hrc : (⟨r.val, h⟩ : Fin n).castSucc = r := Fin.ext rfl
      cases hrc
      rfl
    · rw [dif_neg h]
      have hge : ¬ (finSum n (fun i => a i.castSucc) + x.val < finSum n (fun i => a i.castSucc)) := by omega
      simp only [finToSigma, dif_neg hge]
      have hr : r = Fin.last n := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
      subst hr
      congr 1
      apply Fin.ext
      simp

private lemma sigmaToFin_finToSigma {n : Nat} {a : Fin n → Nat}
    (x : Fin (finSum n a)) :
    sigmaToFin (finToSigma x) = x := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [finToSigma]
    by_cases h : x.val < finSum n (fun i => a i.castSucc)
    · rw [dif_pos h]
      set p := finToSigma (n := n) (a := fun i => a i.castSucc) ⟨x.val, h⟩
      have hp : p.1.castSucc.val < n := p.1.isLt
      simp only [sigmaToFin]
      rw [dif_pos hp]
      have hih := ih (a := fun i => a i.castSucc) ⟨x.val, h⟩
      apply Fin.ext
      have hval := congrArg Fin.val hih
      simpa [p] using hval
    · rw [dif_neg h]
      have hnot : ¬ ((Fin.last n).val < n) := by simp
      simp only [sigmaToFin, dif_neg hnot]
      apply Fin.ext
      change finSum n (fun i => a i.castSucc) + (x.val - finSum n (fun i => a i.castSucc)) = x.val
      omega

private lemma finToSigma_injective {n : Nat} {a : Fin n → Nat}
    {x₁ x₂ : Fin (finSum n a)} (h : finToSigma x₁ = finToSigma x₂) : x₁ = x₂ := by
  rw [← sigmaToFin_finToSigma x₁, ← sigmaToFin_finToSigma x₂, h]

private lemma vcomp_vid_left {K : Type} [Field K] {n m : Nat} {φ ψ : OneCell n m}
    (α : TwoCell K φ ψ) : vcomp (vid ψ) α = α := by
  funext i j a c
  unfold vcomp vid
  rw [finSumK_single _ a (fun b hb => by rw [if_neg (Ne.symm hb), zero_mul])]
  simp

private lemma vcomp_vid_right {K : Type} [Field K] {n m : Nat} {φ ψ : OneCell n m}
    (α : TwoCell K φ ψ) : vcomp α (vid φ) = α := by
  funext i j a c
  unfold vcomp vid
  rw [finSumK_single _ c (fun b hb => by rw [if_neg hb, mul_zero])]
  simp

private lemma twoIso_of_eq {K : Type} [Field K] {n m : Nat} {φ ψ : OneCell n m}
    (h : φ = ψ) : Nonempty (TwoIso K φ ψ) := by
  subst h
  exact ⟨⟨vid φ, vid φ, vcomp_vid_left (vid φ), vcomp_vid_left (vid φ)⟩⟩

/-! ## Section 2: Fact 1 Involution and Monoidal Closed Structure -/

private lemma op1_op1 {n m : Nat} (φ : OneCell n m) : op1 (op1 φ) = φ := rfl

private lemma op1_comp1 {n m p : Nat} (ψ : OneCell m p) (φ : OneCell n m) :
    op1 (comp1 ψ φ) = comp1 (op1 φ) (op1 ψ) := by
  funext j i
  unfold op1 comp1
  exact finSum_congr (fun r => Nat.mul_comm (ψ i r) (φ r j))

private lemma op2_op2 {K : Type} {n m : Nat} {φ ψ : OneCell n m} (α : TwoCell K φ ψ) :
    op2 (op2 α) = α := rfl

private lemma uncurry1_curry1 {a b c : Nat} (φ : OneCell (a * b) c) :
    uncurry1 (curry1 φ) = φ := by
  funext y ab
  simp only [uncurry1, curry1, finToPair_pairToFin, pairToFin_finToPair]

private lemma curry1_uncurry1 {a b c : Nat} (ψ : OneCell a (b * c)) :
    curry1 (uncurry1 ψ) = ψ := by
  funext bc x
  simp only [curry1, uncurry1, finToPair_pairToFin, pairToFin_finToPair]

private lemma curry2_vid {K : Type} [Field K] {a b c : Nat} (φ : OneCell (a * b) c) :
    curry2 (vid (K := K) φ) = vid (curry1 φ) := rfl

private lemma curry2_vcomp {K : Type} [Field K] {a b c : Nat}
    {φ₁ φ₂ φ₃ : OneCell (a * b) c} (β : TwoCell K φ₂ φ₃) (α : TwoCell K φ₁ φ₂) :
    curry2 (vcomp β α) = vcomp (curry2 β) (curry2 α) := rfl

private lemma uncurry2_curry2 {K : Type} {a b c : Nat} {φ₁ φ₂ : OneCell (a * b) c}
    (α : TwoCell K φ₁ φ₂) (y : Fin c) (ab : Fin (a * b))
    (u : Fin (uncurry1 (curry1 φ₂) y ab)) (v : Fin (uncurry1 (curry1 φ₁) y ab)) :
    ∃ (u' : Fin (φ₂ y ab)) (v' : Fin (φ₁ y ab)),
      u'.val = u.val ∧ v'.val = v.val ∧
      uncurry2 (curry2 α) y ab u v = α y ab u' v' := by
  have heq2 : uncurry1 (curry1 φ₂) y ab = φ₂ y ab := by rw [uncurry1_curry1]
  have heq1 : uncurry1 (curry1 φ₁) y ab = φ₁ y ab := by rw [uncurry1_curry1]
  refine ⟨Fin.cast heq2 u, Fin.cast heq1 v, rfl, rfl, ?_⟩
  unfold uncurry2 curry2
  have h1 : finToPair (pairToFin (finToPair ab).2 y) = ((finToPair ab).2, y) :=
    finToPair_pairToFin (finToPair ab).2 y
  have h2 : pairToFin (finToPair ab).1 (finToPair ab).2 = ab := pairToFin_finToPair ab
  have hcast : ∀ (p : Fin b × Fin c) (hp : p = ((finToPair ab).2, y))
      (u0 : Fin (φ₂ p.2 (pairToFin (finToPair ab).1 p.1)))
      (v0 : Fin (φ₁ p.2 (pairToFin (finToPair ab).1 p.1))),
      α p.2 (pairToFin (finToPair ab).1 p.1) u0 v0 =
      α y ab (Fin.cast (by rw [hp, h2]) u0) (Fin.cast (by rw [hp, h2]) v0) := by
    intro p hp u0 v0
    subst hp
    have hcast2 : ∀ (ab' : Fin (a * b)) (hab : ab' = ab)
        (u1 : Fin (φ₂ y ab')) (v1 : Fin (φ₁ y ab')),
        α y ab' u1 v1 = α y ab (Fin.cast (by rw [hab]) u1) (Fin.cast (by rw [hab]) v1) := by
      intro ab' hab u1 v1; subst hab; rfl
    exact hcast2 (pairToFin (finToPair ab).1 (finToPair ab).2) h2 u0 v0
  exact hcast (finToPair (pairToFin (finToPair ab).2 y)) h1 u v

/-! ## Section 3: Unconditional Two-Sided Adjoints `op1 g ⊣ g` -/

private def adjUnit {K : Type} [Field K] {n m : Nat} (g : OneCell m n) :
    TwoCell K (id1 n) (comp1 g (op1 g)) :=
  fun i j u _ =>
    if i = j then
      let pu := finToSigma (a := fun r => g i r * op1 g r j) u
      let ab := finToPair pu.2
      if ab.1.val = ab.2.val then 1 else 0
    else
      0

private def adjCounit {K : Type} [Field K] {n m : Nat} (g : OneCell m n) :
    TwoCell K (comp1 (op1 g) g) (id1 m) :=
  fun i j _ v =>
    if i = j then
      let pv := finToSigma (a := fun r => op1 g i r * g r j) v
      let ab := finToPair pv.2
      if ab.1.val = ab.2.val then 1 else 0
    else
      0

private lemma fin_id1_eq_zero {n : Nat} {i : Fin n} (x : Fin (id1 n i i)) :
    x = ⟨0, by simp [id1]⟩ := by
  apply Fin.ext
  have h : x.val < 1 := by simpa [id1] using x.isLt
  exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)

private lemma hcomp_sigma_same {K : Type} [Field K] {n m p : Nat}
    {φ₁ φ₂ : OneCell n m} {ψ₁ ψ₂ : OneCell m p}
    (β : TwoCell K ψ₁ ψ₂) (α : TwoCell K φ₁ φ₂)
    (i : Fin p) (j : Fin n) (r : Fin m)
    (x₂ : Fin (ψ₂ i r * φ₂ r j)) (x₁ : Fin (ψ₁ i r * φ₁ r j)) :
    hcomp β α i j
      (sigmaToFin (a := fun r' => ψ₂ i r' * φ₂ r' j) ⟨r, x₂⟩)
      (sigmaToFin (a := fun r' => ψ₁ i r' * φ₁ r' j) ⟨r, x₁⟩) =
    β i r (finToPair x₂).1 (finToPair x₁).1 * α r j (finToPair x₂).2 (finToPair x₁).2 := by
  unfold hcomp
  have h1 : finToSigma (a := fun r' => ψ₂ i r' * φ₂ r' j)
      (sigmaToFin (a := fun r' => ψ₂ i r' * φ₂ r' j) ⟨r, x₂⟩) = ⟨r, x₂⟩ :=
    finToSigma_sigmaToFin _
  have h2 : finToSigma (a := fun r' => ψ₁ i r' * φ₁ r' j)
      (sigmaToFin (a := fun r' => ψ₁ i r' * φ₁ r' j) ⟨r, x₁⟩) = ⟨r, x₁⟩ :=
    finToSigma_sigmaToFin _
  rw [h1, h2]
  simp

private lemma hcomp_sigma_ne {K : Type} [Field K] {n m p : Nat}
    {φ₁ φ₂ : OneCell n m} {ψ₁ ψ₂ : OneCell m p}
    (β : TwoCell K ψ₁ ψ₂) (α : TwoCell K φ₁ φ₂)
    (i : Fin p) (j : Fin n) {r₂ r₁ : Fin m} (hne : r₁ ≠ r₂)
    (x₂ : Fin (ψ₂ i r₂ * φ₂ r₂ j)) (x₁ : Fin (ψ₁ i r₁ * φ₁ r₁ j)) :
    hcomp β α i j
      (sigmaToFin (a := fun r' => ψ₂ i r' * φ₂ r' j) ⟨r₂, x₂⟩)
      (sigmaToFin (a := fun r' => ψ₁ i r' * φ₁ r' j) ⟨r₁, x₁⟩) = 0 := by
  unfold hcomp
  have h1 : finToSigma (a := fun r' => ψ₂ i r' * φ₂ r' j)
      (sigmaToFin (a := fun r' => ψ₂ i r' * φ₂ r' j) ⟨r₂, x₂⟩) = ⟨r₂, x₂⟩ :=
    finToSigma_sigmaToFin _
  have h2 : finToSigma (a := fun r' => ψ₁ i r' * φ₁ r' j)
      (sigmaToFin (a := fun r' => ψ₁ i r' * φ₁ r' j) ⟨r₁, x₁⟩) = ⟨r₁, x₁⟩ :=
    finToSigma_sigmaToFin _
  rw [h1, h2]
  simp [hne]

private lemma vcomp_leftUnitor {K : Type} [Field K] {n m : Nat}
    {φ ψ : OneCell n m} (α : TwoCell K ψ (comp1 (id1 m) φ))
    (i : Fin m) (j : Fin n) (a : Fin (φ i j)) (b : Fin (ψ i j)) :
    vcomp (leftUnitor (K := K) φ) α i j a b =
      α i j (sigmaToFin (a := fun r => id1 m i r * φ r j)
        ⟨i, pairToFin ⟨0, by simp [id1]⟩ a⟩) b := by
  let u0 : Fin (comp1 (id1 m) φ i j) :=
    sigmaToFin (a := fun r => id1 m i r * φ r j) ⟨i, pairToFin ⟨0, by simp [id1]⟩ a⟩
  show finSumK (comp1 (id1 m) φ i j) (fun u => leftUnitor (K := K) φ i j a u * α i j u b) = α i j u0 b
  rw [finSumK_single _ u0]
  · have hl1 : leftUnitor (K := K) φ i j a u0 = 1 := by
      unfold leftUnitor
      have hpu : finToSigma (a := fun r => id1 m i r * φ r j) u0 =
          ⟨i, pairToFin ⟨0, by simp [id1]⟩ a⟩ := finToSigma_sigmaToFin _
      rw [hpu]
      simp [finToPair_pairToFin]
    rw [hl1, one_mul]
  · intro u hu
    have hl0 : leftUnitor (K := K) φ i j a u = 0 := by
      unfold leftUnitor
      rcases hpu : finToSigma (a := fun r => id1 m i r * φ r j) u with ⟨r, x⟩
      by_cases hi : r = i
      · subst hi
        simp only [↓reduceDIte]
        have hne : a ≠ (finToPair x).2 := by
          intro heq
          apply hu
          apply finToSigma_injective
          rw [hpu, finToSigma_sigmaToFin]
          congr 1
          rw [← pairToFin_finToPair x, fin_id1_eq_zero (finToPair x).1, ← heq]
        rw [if_neg hne]
      · simp only [hi, ↓reduceDIte]
    rw [hl0, zero_mul]

private lemma vcomp_rightUnitor {K : Type} [Field K] {n m : Nat}
    {φ ψ : OneCell n m} (α : TwoCell K ψ (comp1 φ (id1 n)))
    (i : Fin m) (j : Fin n) (a : Fin (φ i j)) (b : Fin (ψ i j)) :
    vcomp (rightUnitor (K := K) φ) α i j a b =
      α i j (sigmaToFin (a := fun r => φ i r * id1 n r j)
        ⟨j, pairToFin a ⟨0, by simp [id1]⟩⟩) b := by
  let u0 : Fin (comp1 φ (id1 n) i j) :=
    sigmaToFin (a := fun r => φ i r * id1 n r j) ⟨j, pairToFin a ⟨0, by simp [id1]⟩⟩
  show finSumK (comp1 φ (id1 n) i j) (fun u => rightUnitor (K := K) φ i j a u * α i j u b) = α i j u0 b
  rw [finSumK_single _ u0]
  · have hr1 : rightUnitor (K := K) φ i j a u0 = 1 := by
      unfold rightUnitor
      have hpu : finToSigma (a := fun r => φ i r * id1 n r j) u0 =
          ⟨j, pairToFin a ⟨0, by simp [id1]⟩⟩ := finToSigma_sigmaToFin _
      rw [hpu]
      simp [finToPair_pairToFin]
    rw [hr1, one_mul]
  · intro u hu
    have hr0 : rightUnitor (K := K) φ i j a u = 0 := by
      unfold rightUnitor
      rcases hpu : finToSigma (a := fun r => φ i r * id1 n r j) u with ⟨r, x⟩
      by_cases hj : r = j
      · subst hj
        simp only [↓reduceDIte]
        have hne : a ≠ (finToPair x).1 := by
          intro heq
          apply hu
          apply finToSigma_injective
          rw [hpu, finToSigma_sigmaToFin]
          congr 1
          rw [← pairToFin_finToPair x, ← heq, fin_id1_eq_zero (finToPair x).2]
        rw [if_neg hne]
      · simp only [hj, ↓reduceDIte]
    rw [hr0, zero_mul]

private lemma vcomp_rightUnitorInv {K : Type} [Field K] {n m : Nat}
    {φ ψ : OneCell n m} (α : TwoCell K (comp1 φ (id1 n)) ψ)
    (i : Fin m) (j : Fin n) (a : Fin (ψ i j)) (b : Fin (φ i j)) :
    vcomp α (rightUnitorInv (K := K) φ) i j a b =
      α i j a (sigmaToFin (a := fun r => φ i r * id1 n r j)
        ⟨j, pairToFin b ⟨0, by simp [id1]⟩⟩) := by
  let v0 : Fin (comp1 φ (id1 n) i j) :=
    sigmaToFin (a := fun r => φ i r * id1 n r j) ⟨j, pairToFin b ⟨0, by simp [id1]⟩⟩
  show finSumK (comp1 φ (id1 n) i j) (fun v => α i j a v * rightUnitorInv (K := K) φ i j v b) = α i j a v0
  rw [finSumK_single _ v0]
  · have hr1 : rightUnitorInv (K := K) φ i j v0 b = 1 := by
      unfold rightUnitorInv
      have hpv : finToSigma (a := fun r => φ i r * id1 n r j) v0 =
          ⟨j, pairToFin b ⟨0, by simp [id1]⟩⟩ := finToSigma_sigmaToFin _
      rw [hpv]
      simp [finToPair_pairToFin]
    rw [hr1, mul_one]
  · intro v hv
    have hr0 : rightUnitorInv (K := K) φ i j v b = 0 := by
      unfold rightUnitorInv
      rcases hpv : finToSigma (a := fun r => φ i r * id1 n r j) v with ⟨r, x⟩
      by_cases hj : r = j
      · subst hj
        simp only [↓reduceDIte]
        have hne : (finToPair x).1 ≠ b := by
          intro heq
          apply hv
          apply finToSigma_injective
          rw [hpv, finToSigma_sigmaToFin]
          congr 1
          rw [← pairToFin_finToPair x, heq, fin_id1_eq_zero (finToPair x).2]
        rw [if_neg hne]
      · simp only [hj, ↓reduceDIte]
    rw [hr0, mul_zero]

private lemma vcomp_leftUnitorInv {K : Type} [Field K] {n m : Nat}
    {φ ψ : OneCell n m} (α : TwoCell K (comp1 (id1 m) φ) ψ)
    (i : Fin m) (j : Fin n) (a : Fin (ψ i j)) (b : Fin (φ i j)) :
    vcomp α (leftUnitorInv (K := K) φ) i j a b =
      α i j a (sigmaToFin (a := fun r => id1 m i r * φ r j)
        ⟨i, pairToFin ⟨0, by simp [id1]⟩ b⟩) := by
  let v0 : Fin (comp1 (id1 m) φ i j) :=
    sigmaToFin (a := fun r => id1 m i r * φ r j) ⟨i, pairToFin ⟨0, by simp [id1]⟩ b⟩
  show finSumK (comp1 (id1 m) φ i j) (fun v => α i j a v * leftUnitorInv (K := K) φ i j v b) = α i j a v0
  rw [finSumK_single _ v0]
  · have hl1 : leftUnitorInv (K := K) φ i j v0 b = 1 := by
      unfold leftUnitorInv
      have hpv : finToSigma (a := fun r => id1 m i r * φ r j) v0 =
          ⟨i, pairToFin ⟨0, by simp [id1]⟩ b⟩ := finToSigma_sigmaToFin _
      rw [hpv]
      simp [finToPair_pairToFin]
    rw [hl1, mul_one]
  · intro v hv
    have hl0 : leftUnitorInv (K := K) φ i j v b = 0 := by
      unfold leftUnitorInv
      rcases hpv : finToSigma (a := fun r => id1 m i r * φ r j) v with ⟨r, x⟩
      by_cases hi : r = i
      · subst hi
        simp only [↓reduceDIte]
        have hne : (finToPair x).2 ≠ b := by
          intro heq
          apply hv
          apply finToSigma_injective
          rw [hpv, finToSigma_sigmaToFin]
          congr 1
          rw [← pairToFin_finToPair x, fin_id1_eq_zero (finToPair x).1, heq]
        rw [if_neg hne]
      · simp only [hi, ↓reduceDIte]
    rw [hl0, mul_zero]

private def assocFwd {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j)) :
    Fin (comp1 χ (comp1 ψ φ) i j) :=
  let pu := finToSigma (a := fun r => comp1 χ ψ i r * φ r j) u
  let p12 := finToPair pu.2
  let pchi := finToSigma (a := fun s => χ i s * ψ s pu.1) p12.1
  let ab := finToPair pchi.2
  sigmaToFin (a := fun s => χ i s * comp1 ψ φ s j)
    ⟨pchi.1, pairToFin ab.1 (sigmaToFin (a := fun r => ψ pchi.1 r * φ r j) ⟨pu.1, pairToFin ab.2 p12.2⟩)⟩

private def assocBwd {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (v : Fin (comp1 χ (comp1 ψ φ) i j)) :
    Fin (comp1 (comp1 χ ψ) φ i j) :=
  let pv := finToSigma (a := fun s => χ i s * comp1 ψ φ s j) v
  let cd := finToPair pv.2
  let ppsi := finToSigma (a := fun r => ψ pv.1 r * φ r j) cd.2
  let ef := finToPair ppsi.2
  sigmaToFin (a := fun r => comp1 χ ψ i r * φ r j)
    ⟨ppsi.1, pairToFin (sigmaToFin (a := fun s => χ i s * ψ s ppsi.1) ⟨pv.1, pairToFin cd.1 ef.1⟩) ef.2⟩

private def compSigma {n m p : Nat} (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin p) (j : Fin n) (r : Fin m) (x : Fin (ψ i r * φ r j)) : Fin (comp1 ψ φ i j) :=
  sigmaToFin (a := fun r' => ψ i r' * φ r' j) ⟨r, x⟩

private lemma finToSigma_compSigma {n m p : Nat} (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin p) (j : Fin n) (r : Fin m) (x : Fin (ψ i r * φ r j)) :
    finToSigma (a := fun r' => ψ i r' * φ r' j) (compSigma ψ φ i j r x) = ⟨r, x⟩ :=
  finToSigma_sigmaToFin _

private lemma hcomp_compSigma_same {K : Type} [Field K] {n m p : Nat}
    {φ₁ φ₂ : OneCell n m} {ψ₁ ψ₂ : OneCell m p}
    (β : TwoCell K ψ₁ ψ₂) (α : TwoCell K φ₁ φ₂)
    (i : Fin p) (j : Fin n) (r : Fin m)
    (x₂ : Fin (ψ₂ i r * φ₂ r j)) (x₁ : Fin (ψ₁ i r * φ₁ r j)) :
    hcomp β α i j (compSigma ψ₂ φ₂ i j r x₂) (compSigma ψ₁ φ₁ i j r x₁) =
    β i r (finToPair x₂).1 (finToPair x₁).1 * α r j (finToPair x₂).2 (finToPair x₁).2 :=
  hcomp_sigma_same β α i j r x₂ x₁

private lemma hcomp_compSigma_ne {K : Type} [Field K] {n m p : Nat}
    {φ₁ φ₂ : OneCell n m} {ψ₁ ψ₂ : OneCell m p}
    (β : TwoCell K ψ₁ ψ₂) (α : TwoCell K φ₁ φ₂)
    (i : Fin p) (j : Fin n) {r₂ r₁ : Fin m} (hne : r₁ ≠ r₂)
    (x₂ : Fin (ψ₂ i r₂ * φ₂ r₂ j)) (x₁ : Fin (ψ₁ i r₁ * φ₁ r₁ j)) :
    hcomp β α i j (compSigma ψ₂ φ₂ i j r₂ x₂) (compSigma ψ₁ φ₁ i j r₁ x₁) = 0 :=
  hcomp_sigma_ne β α i j hne x₂ x₁

private lemma assocFwd_sigma {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (r : Fin m) (s : Fin p)
    (x1 : Fin (χ i s)) (x2 : Fin (ψ s r)) (x3 : Fin (φ r j)) :
    assocFwd χ ψ φ i j
      (compSigma (comp1 χ ψ) φ i j r (pairToFin (compSigma χ ψ i r s (pairToFin x1 x2)) x3)) =
      compSigma χ (comp1 ψ φ) i j s (pairToFin x1 (compSigma ψ φ s j r (pairToFin x2 x3))) := by
  unfold assocFwd
  rw [finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]
  dsimp only
  rw [finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]
  rfl

private lemma assocBwd_sigma {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (r : Fin m) (s : Fin p)
    (x1 : Fin (χ i s)) (x2 : Fin (ψ s r)) (x3 : Fin (φ r j)) :
    assocBwd χ ψ φ i j
      (compSigma χ (comp1 ψ φ) i j s (pairToFin x1 (compSigma ψ φ s j r (pairToFin x2 x3)))) =
      compSigma (comp1 χ ψ) φ i j r (pairToFin (compSigma χ ψ i r s (pairToFin x1 x2)) x3) := by
  unfold assocBwd
  rw [finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]
  dsimp only
  rw [finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]
  rfl

private lemma assoc_u_decomp {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j)) :
    ∃ (r : Fin m) (s : Fin p) (x1 : Fin (χ i s)) (x2 : Fin (ψ s r)) (x3 : Fin (φ r j)),
      u = compSigma (comp1 χ ψ) φ i j r (pairToFin (compSigma χ ψ i r s (pairToFin x1 x2)) x3) := by
  rcases hpu : finToSigma (a := fun r' => comp1 χ ψ i r' * φ r' j) u with ⟨r, x⟩
  rcases hp12 : finToPair x with ⟨a, x3⟩
  rcases hpchi : finToSigma (a := fun s' => χ i s' * ψ s' r) a with ⟨s, y⟩
  rcases hpy : finToPair y with ⟨x1, x2⟩
  refine ⟨r, s, x1, x2, x3, ?_⟩
  apply finToSigma_injective
  rw [hpu, finToSigma_compSigma]
  congr 1
  have hy : y = pairToFin x1 x2 := by rw [← pairToFin_finToPair y, hpy]
  have ha : a = compSigma χ ψ i r s (pairToFin x1 x2) := by
    rw [← sigmaToFin_finToSigma a, hpchi, hy]; rfl
  rw [← pairToFin_finToPair x, hp12, ha]

private lemma assoc_v_decomp {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (v : Fin (comp1 χ (comp1 ψ φ) i j)) :
    ∃ (r : Fin m) (s : Fin p) (x1 : Fin (χ i s)) (x2 : Fin (ψ s r)) (x3 : Fin (φ r j)),
      v = compSigma χ (comp1 ψ φ) i j s (pairToFin x1 (compSigma ψ φ s j r (pairToFin x2 x3))) := by
  rcases hpv : finToSigma (a := fun s' => χ i s' * comp1 ψ φ s' j) v with ⟨s, x⟩
  rcases hp12 : finToPair x with ⟨x1, b⟩
  rcases hppsi : finToSigma (a := fun r' => ψ s r' * φ r' j) b with ⟨r, y⟩
  rcases hpy : finToPair y with ⟨x2, x3⟩
  refine ⟨r, s, x1, x2, x3, ?_⟩
  apply finToSigma_injective
  rw [hpv, finToSigma_compSigma]
  congr 1
  have hy : y = pairToFin x2 x3 := by rw [← pairToFin_finToPair y, hpy]
  have hb : b = compSigma ψ φ s j r (pairToFin x2 x3) := by
    rw [← sigmaToFin_finToSigma b, hppsi, hy]; rfl
  rw [← pairToFin_finToPair x, hp12, hb]

private lemma assocFwd_assocBwd {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (v : Fin (comp1 χ (comp1 ψ φ) i j)) :
    assocFwd χ ψ φ i j (assocBwd χ ψ φ i j v) = v := by
  obtain ⟨r, s, x1, x2, x3, rfl⟩ := assoc_v_decomp χ ψ φ i j v
  rw [assocBwd_sigma, assocFwd_sigma]

private lemma assocBwd_assocFwd {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j)) :
    assocBwd χ ψ φ i j (assocFwd χ ψ φ i j u) = u := by
  obtain ⟨r, s, x1, x2, x3, rfl⟩ := assoc_u_decomp χ ψ φ i j u
  rw [assocFwd_sigma, assocBwd_sigma]

private def assocCellInvAux {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n)
    (pu : (r : Fin m) × Fin (comp1 χ ψ i r * φ r j))
    (pv : (s : Fin p) × Fin (χ i s * comp1 ψ φ s j)) : K :=
  let p12 := finToPair pu.2
  let pchi := finToSigma (a := fun s => χ i s * ψ s pu.1) p12.1
  let ab := finToPair pchi.2
  if hs : pv.1 = pchi.1 then
    let cd := finToPair (Fin.cast (by rw [hs]; rfl) pv.2)
    let ppsi := finToSigma (a := fun r => ψ pchi.1 r * φ r j) cd.2
    if hr : ppsi.1 = pu.1 then
      let ef := finToPair (Fin.cast (by rw [hr]) ppsi.2)
      if ab.1 = cd.1 ∧ ab.2 = ef.1 ∧ p12.2 = ef.2 then 1 else 0
    else 0
  else 0

private def assocCellInvInner {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (r1 : Fin m)
    (pchi : (s : Fin p) × Fin (χ i s * ψ s r1)) (x3 : Fin (φ r1 j))
    (s2 : Fin p) (y12 : Fin (χ i s2 * comp1 ψ φ s2 j)) : K :=
  let ab := finToPair pchi.2
  if hs : s2 = pchi.1 then
    let cd := finToPair (Fin.cast (by rw [hs]; rfl) y12)
    let ppsi := finToSigma (a := fun r => ψ pchi.1 r * φ r j) cd.2
    if hr : ppsi.1 = r1 then
      let ef := finToPair (Fin.cast (by rw [hr]) ppsi.2)
      if ab.1 = cd.1 ∧ ab.2 = ef.1 ∧ x3 = ef.2 then 1 else 0
    else 0
  else 0

private def assocCellInvLeaf {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (r1 : Fin m) (s1 : Fin p)
    (x1 : Fin (χ i s1)) (x2 : Fin (ψ s1 r1)) (x3 : Fin (φ r1 j))
    (y1 : Fin (χ i s1)) (ppsi : (r : Fin m) × Fin (ψ s1 r * φ r j)) : K :=
  if hr : ppsi.1 = r1 then
    let ef := finToPair (Fin.cast (by rw [hr]) ppsi.2)
    if x1 = y1 ∧ x2 = ef.1 ∧ x3 = ef.2 then 1 else 0
  else 0

private lemma assocCellInv_eval {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n)
    (r1 : Fin m) (s1 : Fin p) (x1 : Fin (χ i s1)) (x2 : Fin (ψ s1 r1)) (x3 : Fin (φ r1 j))
    (r2 : Fin m) (s2 : Fin p) (y1 : Fin (χ i s2)) (y2 : Fin (ψ s2 r2)) (y3 : Fin (φ r2 j)) :
    assocCellInv (K := K) χ ψ φ i j
      (compSigma (comp1 χ ψ) φ i j r1 (pairToFin (compSigma χ ψ i r1 s1 (pairToFin x1 x2)) x3))
      (compSigma χ (comp1 ψ φ) i j s2 (pairToFin y1 (compSigma ψ φ s2 j r2 (pairToFin y2 y3)))) =
    if hs : s2 = s1 then
      if hr : r2 = r1 then
        if x1 = (hs ▸ y1) ∧ x2 = (hs ▸ hr ▸ y2) ∧ x3 = (hr ▸ y3) then 1 else 0
      else 0
    else 0 := by
  change assocCellInvAux (K := K) χ ψ φ i j
    (finToSigma (a := fun r' => comp1 χ ψ i r' * φ r' j)
      (compSigma (comp1 χ ψ) φ i j r1 (pairToFin (compSigma χ ψ i r1 s1 (pairToFin x1 x2)) x3)))
    (finToSigma (a := fun s' => χ i s' * comp1 ψ φ s' j)
      (compSigma χ (comp1 ψ φ) i j s2 (pairToFin y1 (compSigma ψ φ s2 j r2 (pairToFin y2 y3))))) = _
  rw [finToSigma_compSigma, finToSigma_compSigma]
  change (fun (p12 : Fin (comp1 χ ψ i r1) × Fin (φ r1 j)) =>
    assocCellInvInner (K := K) χ ψ φ i j r1
      (finToSigma (a := fun s' => χ i s' * ψ s' r1) p12.1)
      p12.2 s2 (pairToFin y1 (compSigma ψ φ s2 j r2 (pairToFin y2 y3))))
    (finToPair (pairToFin (compSigma χ ψ i r1 s1 (pairToFin x1 x2)) x3)) = _
  rw [finToPair_pairToFin]
  change assocCellInvInner (K := K) χ ψ φ i j r1
    (finToSigma (a := fun s' => χ i s' * ψ s' r1) (compSigma χ ψ i r1 s1 (pairToFin x1 x2)))
    x3 s2 (pairToFin y1 (compSigma ψ φ s2 j r2 (pairToFin y2 y3))) = _
  rw [finToSigma_compSigma]
  unfold assocCellInvInner
  dsimp only
  rw [finToPair_pairToFin]
  by_cases hs : s2 = s1
  · subst hs
    simp only [↓reduceDIte]
    change (fun (cd : Fin (χ i s2) × Fin (comp1 ψ φ s2 j)) =>
      assocCellInvLeaf (K := K) χ ψ φ i j r1 s2 x1 x2 x3 cd.1
        (finToSigma (a := fun r' => ψ s2 r' * φ r' j) cd.2))
      (finToPair (pairToFin y1 (compSigma ψ φ s2 j r2 (pairToFin y2 y3)))) = _
    rw [finToPair_pairToFin]
    dsimp only
    rw [finToSigma_compSigma]
    unfold assocCellInvLeaf
    dsimp only
    by_cases hr : r2 = r1
    · subst hr
      simp only [↓reduceDIte, Fin.cast_refl, id_eq, finToPair_pairToFin]
    · simp only [hr, ↓reduceDIte]
  · simp only [hs, ↓reduceDIte]

private lemma assocCellInv_eq_one {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j)) :
    assocCellInv (K := K) χ ψ φ i j u (assocFwd χ ψ φ i j u) = 1 := by
  obtain ⟨r, s, x1, x2, x3, rfl⟩ := assoc_u_decomp χ ψ φ i j u
  rw [assocFwd_sigma, assocCellInv_eval]
  simp

private lemma assocCellInv_eq_zero {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m)
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j))
    (v : Fin (comp1 χ (comp1 ψ φ) i j)) (hv : v ≠ assocFwd χ ψ φ i j u) :
    assocCellInv (K := K) χ ψ φ i j u v = 0 := by
  obtain ⟨r1, s1, x1, x2, x3, rfl⟩ := assoc_u_decomp χ ψ φ i j u
  obtain ⟨r2, s2, y1, y2, y3, rfl⟩ := assoc_v_decomp χ ψ φ i j v
  rw [assocFwd_sigma] at hv
  rw [assocCellInv_eval]
  by_cases hs : s2 = s1
  · subst hs
    by_cases hr : r2 = r1
    · subst hr
      simp only [↓reduceDIte]
      have hne : ¬ (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hv rfl
      rw [if_neg hne]
    · simp [hr]
  · simp [hs]

private lemma vcomp_assocCellInv {K : Type} [Field K] {n m p q : Nat}
    {χ : OneCell p q} {ψ : OneCell m p} {φ : OneCell n m} {θ : OneCell n q}
    (α : TwoCell K θ (comp1 χ (comp1 ψ φ)))
    (i : Fin q) (j : Fin n) (u : Fin (comp1 (comp1 χ ψ) φ i j)) (b : Fin (θ i j)) :
    vcomp (assocCellInv (K := K) χ ψ φ) α i j u b = α i j (assocFwd χ ψ φ i j u) b := by
  show finSumK (comp1 χ (comp1 ψ φ) i j)
    (fun v => assocCellInv (K := K) χ ψ φ i j u v * α i j v b) = α i j (assocFwd χ ψ φ i j u) b
  rw [finSumK_single _ (assocFwd χ ψ φ i j u)]
  · rw [assocCellInv_eq_one (K := K), one_mul]
  · intro v hv
    rw [assocCellInv_eq_zero (K := K) χ ψ φ i j u v hv, zero_mul]

private lemma vcomp_assocCell {K : Type} [Field K] {n m p q : Nat}
    {χ : OneCell p q} {ψ : OneCell m p} {φ : OneCell n m} {θ : OneCell n q}
    (α : TwoCell K θ (comp1 (comp1 χ ψ) φ))
    (i : Fin q) (j : Fin n) (v : Fin (comp1 χ (comp1 ψ φ) i j)) (b : Fin (θ i j)) :
    vcomp (assocCell (K := K) χ ψ φ) α i j v b = α i j (assocBwd χ ψ φ i j v) b := by
  show finSumK (comp1 (comp1 χ ψ) φ i j)
    (fun u => assocCellInv (K := K) χ ψ φ i j u v * α i j u b) = α i j (assocBwd χ ψ φ i j v) b
  rw [finSumK_single _ (assocBwd χ ψ φ i j v)]
  · have h1 : assocCellInv (K := K) χ ψ φ i j (assocBwd χ ψ φ i j v) v = 1 := by
      have h2 := assocCellInv_eq_one (K := K) χ ψ φ i j (assocBwd χ ψ φ i j v)
      rwa [assocFwd_assocBwd] at h2
    rw [h1, one_mul]
  · intro u hu
    have hne : v ≠ assocFwd χ ψ φ i j u := by
      intro heq
      apply hu
      rw [heq, assocBwd_assocFwd]
    rw [assocCellInv_eq_zero (K := K) χ ψ φ i j u v hne, zero_mul]

private lemma adjUnit_compSigma {K : Type} [Field K] {n m : Nat} (g : OneCell m n)
    (i : Fin n) (r : Fin m) (x : Fin (g i r)) (y : Fin (op1 g r i))
    (z : Fin (id1 n i i)) :
    adjUnit (K := K) g i i (compSigma g (op1 g) i i r (pairToFin x y)) z =
      if x.val = y.val then 1 else 0 := by
  unfold adjUnit
  rw [if_pos rfl, finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]

private lemma adjCounit_compSigma {K : Type} [Field K] {n m : Nat} (g : OneCell m n)
    (i : Fin m) (s : Fin n) (x : Fin (op1 g i s)) (y : Fin (g s i))
    (z : Fin (id1 m i i)) :
    adjCounit (K := K) g i i z (compSigma (op1 g) g i i s (pairToFin x y)) =
      if x.val = y.val then 1 else 0 := by
  unfold adjCounit
  rw [if_pos rfl, finToSigma_compSigma]
  dsimp only
  rw [finToPair_pairToFin]

private lemma twoAdj_op1 {K : Type} [Field K] {n m : Nat} (g : OneCell m n) :
    Nonempty (TwoAdj K (op1 g) g) := by
  refine ⟨⟨adjUnit g, adjCounit g, ?_, ?_⟩⟩
  · -- left_zig: f → f ∘ id → f ∘ (g ∘ f) → (f ∘ g) ∘ f → id ∘ f → f
    funext i j a b
    rw [vcomp_leftUnitor]
    let u0 : Fin (comp1 (id1 m) (op1 g) i j) :=
      compSigma (id1 m) (op1 g) i j i (pairToFin ⟨0, by simp [id1]⟩ a)
    let b' : Fin (g j i) := b
    let inner0 : Fin (comp1 (op1 g) g i i) :=
      compSigma (op1 g) g i i j (pairToFin b b')
    let t0 : Fin (comp1 (comp1 (op1 g) g) (op1 g) i j) :=
      compSigma (comp1 (op1 g) g) (op1 g) i j i (pairToFin inner0 a)
    show finSumK (comp1 (comp1 (op1 g) g) (op1 g) i j) (fun t =>
      hcomp (adjCounit (K := K) g) (vid (op1 g)) i j u0 t *
        vcomp (assocCellInv (K := K) (op1 g) g (op1 g))
          (vcomp (hcomp (vid (K := K) (op1 g)) (adjUnit g)) (rightUnitorInv (K := K) (op1 g))) i j t b) =
      vid (K := K) (op1 g) i j a b
    rw [finSumK_single _ t0]
    · rw [vcomp_assocCellInv, vcomp_rightUnitorInv]
      have h1 : hcomp (adjCounit (K := K) g) (vid (op1 g)) i j u0 t0 = 1 := by
        dsimp only [u0, t0, inner0]
        rw [hcomp_compSigma_same]
        simp only [finToPair_pairToFin, adjCounit_compSigma, vid, ↓reduceIte, mul_one]
        simp [b']
      rw [h1, one_mul]
      dsimp only [t0, inner0]
      rw [assocFwd_sigma]
      show hcomp (vid (K := K) (op1 g)) (adjUnit g) i j _
        (compSigma (op1 g) (id1 n) i j j (pairToFin b ⟨0, by simp [id1]⟩)) = _
      rw [hcomp_compSigma_same]
      simp only [finToPair_pairToFin, vid, ↓reduceIte, one_mul, adjUnit_compSigma]
      by_cases hab : a = b
      · subst hab; simp [b']
      · have hne : b'.val ≠ a.val := fun hv => hab (Fin.ext hv.symm)
        simp [hab, hne]
    · intro t ht
      obtain ⟨r, s, c1, c2, d, rfl⟩ := assoc_u_decomp (op1 g) g (op1 g) i j t
      rw [vcomp_assocCellInv, vcomp_rightUnitorInv, assocFwd_sigma]
      by_cases hr : r = i
      · subst hr
        by_cases hs : s = j
        · subst hs
          dsimp only [u0]
          rw [hcomp_compSigma_same]
          show _ * hcomp (vid (K := K) (op1 g)) (adjUnit g) r s _
            (compSigma (op1 g) (id1 n) r s s (pairToFin b ⟨0, by simp [id1]⟩)) = 0
          rw [hcomp_compSigma_same]
          simp only [finToPair_pairToFin, adjCounit_compSigma, vid, adjUnit_compSigma]
          by_cases hc12 : c1.val = c2.val
          · by_cases had : a = d
            · by_cases hc1b : c1 = b
              · exfalso
                apply ht
                subst had hc1b
                have hc2b : c2 = b' := Fin.ext hc12.symm
                subst hc2b
                rfl
              · simp [hc1b]
            · simp [had]
          · simp [hc12]
        · show _ * hcomp (vid (K := K) (op1 g)) (adjUnit g) r j _
            (compSigma (op1 g) (id1 n) r j j (pairToFin b ⟨0, by simp [id1]⟩)) = 0
          rw [hcomp_compSigma_ne (hne := fun h => hs h.symm), mul_zero]
      · dsimp only [u0]
        rw [hcomp_compSigma_ne (hne := hr), zero_mul]
  · -- right_zig: g → id ∘ g → (g ∘ f) ∘ g → g ∘ (f ∘ g) → g ∘ id → g
    funext i j a b
    rw [vcomp_rightUnitor]
    let u0 : Fin (comp1 g (id1 m) i j) :=
      compSigma g (id1 m) i j j (pairToFin a ⟨0, by simp [id1]⟩)
    let b' : Fin (op1 g j i) := b
    let inner0 : Fin (comp1 (op1 g) g j j) :=
      compSigma (op1 g) g j j i (pairToFin b' b)
    let t0 : Fin (comp1 g (comp1 (op1 g) g) i j) :=
      compSigma g (comp1 (op1 g) g) i j j (pairToFin a inner0)
    show finSumK (comp1 g (comp1 (op1 g) g) i j) (fun t =>
      hcomp (vid (K := K) g) (adjCounit (K := K) g) i j u0 t *
        vcomp (assocCell (K := K) g (op1 g) g)
          (vcomp (hcomp (adjUnit (K := K) g) (vid g)) (leftUnitorInv (K := K) g)) i j t b) =
      vid (K := K) g i j a b
    rw [finSumK_single _ t0]
    · rw [vcomp_assocCell, vcomp_leftUnitorInv]
      have h1 : hcomp (vid (K := K) g) (adjCounit (K := K) g) i j u0 t0 = 1 := by
        dsimp only [u0, t0, inner0]
        rw [hcomp_compSigma_same]
        simp only [finToPair_pairToFin, vid, adjCounit_compSigma, ↓reduceIte, one_mul]
        simp [b']
      rw [h1, one_mul]
      dsimp only [t0, inner0]
      rw [assocBwd_sigma]
      show hcomp (adjUnit (K := K) g) (vid g) i j _
        (compSigma (id1 n) g i j i (pairToFin ⟨0, by simp [id1]⟩ b)) = _
      rw [hcomp_compSigma_same]
      simp only [finToPair_pairToFin, adjUnit_compSigma, vid, ↓reduceIte, mul_one]
      by_cases hab : a = b
      · subst hab; simp [b']
      · have hne : a.val ≠ b'.val := fun hv => hab (Fin.ext hv)
        simp [hab, hne]
    · intro t ht
      obtain ⟨r, s, c1, c2, d, rfl⟩ := assoc_v_decomp g (op1 g) g i j t
      rw [vcomp_assocCell, vcomp_leftUnitorInv, assocBwd_sigma]
      by_cases hs : s = j
      · subst hs
        by_cases hr : r = i
        · subst hr
          dsimp only [u0]
          rw [hcomp_compSigma_same]
          show _ * hcomp (adjUnit (K := K) g) (vid g) r s _
            (compSigma (id1 n) g r s r (pairToFin ⟨0, by simp [id1]⟩ b)) = 0
          rw [hcomp_compSigma_same]
          simp only [finToPair_pairToFin, vid, adjCounit_compSigma, adjUnit_compSigma]
          by_cases hac1 : a = c1
          · by_cases hc2d : c2.val = d.val
            · by_cases hdb : d = b
              · exfalso
                apply ht
                subst hac1 hdb
                have hc2b : c2 = b' := Fin.ext hc2d
                subst hc2b
                rfl
              · simp [hdb]
            · simp [hc2d]
          · simp [hac1]
        · show _ * hcomp (adjUnit (K := K) g) (vid g) i s _
            (compSigma (id1 n) g i s i (pairToFin ⟨0, by simp [id1]⟩ b)) = 0
          rw [hcomp_compSigma_ne (hne := fun h => hr h.symm), mul_zero]
      · dsimp only [u0]
        rw [hcomp_compSigma_ne (hne := hs), zero_mul]

private lemma phiStar_has_left_adjoint {K : Type} [Field K] (n m Ω : Nat) (φ : OneCell n m) :
    ∃ φ_shriek : OneCell (m * Ω) (n * Ω), Nonempty (TwoAdj K φ_shriek (phiStar φ Ω)) :=
  ⟨op1 (phiStar φ Ω), twoAdj_op1 (phiStar φ Ω)⟩

/-! ## Section 4: Dimension Invariance of 2-Isomorphisms over Any Field `K` -/

private lemma finSumK_cast {K : Type} [Field K] {a b : Nat} (h : a = b) (f : Fin b → K) :
    finSumK a (fun i => f (Fin.cast h i)) = finSumK b f := by
  subst h
  rfl

private lemma finSumK_split_at {K : Type} [Field K] :
    ∀ (p : Nat) (j₀ : Fin (p + 1)) (f : Fin (p + 1) → K),
      finSumK (p + 1) f = f j₀ + finSumK p (fun k =>
        f (if k.val < j₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩))
  | 0, j₀, f => by
    have hj : j₀ = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simp [finSumK]
  | p + 1, j₀, f => by
    by_cases hlast : j₀.val = p + 1
    · have hj : j₀ = Fin.last (p + 1) := Fin.ext hlast
      rw [hj, finSumK]
      have hcongr : finSumK (p + 1) (fun i => f i.castSucc) =
          finSumK (p + 1) (fun k =>
            f (if k.val < (Fin.last (p + 1)).val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩)) := by
        apply finSumK_congr
        intro k
        have hlt : k.val < (Fin.last (p + 1)).val := by simp [Fin.val_last]
        rw [if_pos hlt]
        rfl
      rw [hcongr]
      ring
    · have hjlt : j₀.val < p + 1 := by omega
      let j₀' : Fin (p + 1) := ⟨j₀.val, hjlt⟩
      rw [finSumK, finSumK_split_at p j₀' (fun i => f i.castSucc)]
      conv_rhs => rw [finSumK]
      have h0 : f j₀'.castSucc = f j₀ := congrArg f (Fin.ext rfl)
      rw [h0]
      have hlast_not : ¬ ((Fin.last p).val < j₀.val) := by simp [Fin.val_last]; omega
      rw [if_neg hlast_not]
      have hlast_eq : (⟨(Fin.last p).val + 1, by omega⟩ : Fin (p + 2)) = Fin.last (p + 1) := by
        apply Fin.ext; simp [Fin.val_last]
      rw [hlast_eq]
      have hcongr : finSumK p (fun k =>
          f (if k.val < j₀'.val then (⟨k.val, by omega⟩ : Fin (p + 1)) else ⟨k.val + 1, by omega⟩).castSucc) =
          finSumK p (fun k =>
            f (if k.castSucc.val < j₀.val then ⟨k.castSucc.val, by omega⟩ else ⟨k.castSucc.val + 1, by omega⟩)) := by
        apply finSumK_congr
        intro k
        by_cases hk : k.val < j₀.val
        · have hk1 : k.val < j₀'.val := hk
          have hk2 : k.castSucc.val < j₀.val := hk
          rw [if_pos hk1, if_pos hk2]
          rfl
        · have hk1 : ¬ (k.val < j₀'.val) := hk
          have hk2 : ¬ (k.castSucc.val < j₀.val) := hk
          rw [if_neg hk1, if_neg hk2]
          rfl
      rw [hcongr]
      ring

private lemma exists_nonzero_kernel_of_lt {K : Type} [Field K] :
    ∀ (q p : Nat), q < p → ∀ (M : Fin q → Fin p → K),
      ∃ v : Fin p → K, (∃ j : Fin p, v j ≠ 0) ∧ ∀ r : Fin q, finSumK p (fun j => M r j * v j) = 0
  | 0, p, hlt, _ => by
    refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hlt⟩, by simp⟩, fun r => Fin.elim0 r⟩
  | q + 1, p, hlt, M => by
    by_cases hrow0 : ∀ j : Fin p, M ⟨0, by omega⟩ j = 0
    · -- First row is identically zero; solve the remaining q rows
      have hlt' : q < p := by omega
      obtain ⟨v, hvnz, hvker⟩ := exists_nonzero_kernel_of_lt q p hlt' (fun r j => M r.succ j)
      refine ⟨v, hvnz, fun r => ?_⟩
      cases r using Fin.cases with
      | zero =>
        rw [finSumK_congr (fun j => by change M ⟨0, by omega⟩ j * v j = 0; rw [hrow0 j, zero_mul]), finSumK_zero]
      | succ r' => exact hvker r'
    · -- Find a pivot column j₀ in row 0
      have hex : ∃ j₀ : Fin p, M ⟨0, by omega⟩ j₀ ≠ 0 := by
        by_contra hnone
        apply hrow0
        intro j
        by_contra hne
        exact hnone ⟨j, hne⟩
      obtain ⟨j₀, hpiv⟩ := hex
      -- Remove column j₀: define skip : Fin (p - 1) → Fin p
      have hp1 : 1 ≤ p := by omega
      let p' : Nat := p - 1
      have hpp : p' + 1 = p := by omega
      let skip : Fin p' → Fin p := fun k =>
        if h : k.val < j₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
      have hskip_ne : ∀ k : Fin p', skip k ≠ j₀ := by
        intro k heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        by_cases hk : k.val < j₀.val
        · rw [dif_pos hk] at hv; dsimp only at hv; omega
        · rw [dif_neg hk] at hv; dsimp only at hv; omega
      -- Eliminate column j₀ from rows 1..q
      let M' : Fin q → Fin p' → K := fun r k =>
        M r.succ (skip k) - M r.succ j₀ * (M ⟨0, by omega⟩ j₀)⁻¹ * M ⟨0, by omega⟩ (skip k)
      have hlt' : q < p' := by omega
      obtain ⟨w, ⟨k₀, hwk₀⟩, hwker⟩ := exists_nonzero_kernel_of_lt q p' hlt' M'
      -- Lift w : Fin p' → K to v : Fin p → K
      let c0 : K := -(M ⟨0, by omega⟩ j₀)⁻¹ * finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k)
      let v : Fin p → K := fun j =>
        if h1 : j = j₀ then c0
        else if h2 : j.val < j₀.val then w ⟨j.val, by omega⟩
        else w ⟨j.val - 1, by omega⟩
      have hv_j0 : v j₀ = c0 := by simp [v]
      have hv_skip : ∀ k : Fin p', v (skip k) = w k := by
        intro k
        simp only [v, dif_neg (hskip_ne k), skip]
        by_cases hk : k.val < j₀.val
        · simp only [hk, ↓reduceDIte]
        · have hnot : ¬ (k.val + 1 < j₀.val) := by omega
          simp only [hk, hnot, ↓reduceDIte]
          exact congrArg w (Fin.ext (Nat.add_sub_cancel k.val 1))
      -- Key sum splitting lemma: finSumK p f = f j₀ + finSumK p' (fun k => f (skip k))
      have hsplit : ∀ f : Fin p → K,
          finSumK p f = f j₀ + finSumK p' (fun k => f (skip k)) := by
        intro f
        have h1 := finSumK_split_at p' (Fin.cast hpp.symm j₀) (fun i => f (Fin.cast hpp i))
        have hlhs : finSumK (p' + 1) (fun i => f (Fin.cast hpp i)) = finSumK p f :=
          finSumK_cast hpp f
        rw [hlhs] at h1
        have hmid : f (Fin.cast hpp (Fin.cast hpp.symm j₀)) = f j₀ := congrArg f (Fin.ext rfl)
        rw [hmid] at h1
        rw [h1]
        congr 1
        apply finSumK_congr
        intro k
        dsimp only [skip]
        by_cases hk : k.val < j₀.val
        · have hk' : k.val < (Fin.cast hpp.symm j₀).val := hk
          rw [if_pos hk', dif_pos hk]
          rfl
        · have hk' : ¬ (k.val < (Fin.cast hpp.symm j₀).val) := hk
          rw [if_neg hk', dif_neg hk]
          rfl
      refine ⟨v, ⟨skip k₀, by rw [hv_skip]; exact hwk₀⟩, fun r => ?_⟩
      rw [hsplit (fun j => M r j * v j), hv_j0]
      rw [finSumK_congr (fun k => by rw [hv_skip k])]
      cases r using Fin.cases with
      | zero =>
        change M ⟨0, by omega⟩ j₀ * (-(M ⟨0, by omega⟩ j₀)⁻¹ *
          finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k)) +
          finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k) = 0
        have hmul : M ⟨0, by omega⟩ j₀ * -(M ⟨0, by omega⟩ j₀)⁻¹ = -1 := by
          rw [mul_neg, mul_inv_cancel₀ hpiv]
        rw [← mul_assoc, hmul]
        ring
      | succ r' =>
        have hkr := hwker r'
        have hexp : finSumK p' (fun k => M' r' k * w k) =
            finSumK p' (fun k => M r'.succ (skip k) * w k) -
              M r'.succ j₀ * (M ⟨0, by omega⟩ j₀)⁻¹ *
                finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k) := by
          have h1 : ∀ k : Fin p', M' r' k * w k =
              M r'.succ (skip k) * w k +
                (-(M r'.succ j₀ * (M ⟨0, by omega⟩ j₀)⁻¹)) * (M ⟨0, by omega⟩ (skip k) * w k) := by
            intro k; dsimp only [M']; ring
          rw [finSumK_congr h1, finSumK_add, finSumK_mul_left]
          ring
        rw [hexp] at hkr
        dsimp only [c0]
        have hring : M r'.succ j₀ * (-(M ⟨0, by omega⟩ j₀)⁻¹ *
              finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k)) +
            finSumK p' (fun k => M r'.succ (skip k) * w k) =
            finSumK p' (fun k => M r'.succ (skip k) * w k) -
              M r'.succ j₀ * (M ⟨0, by omega⟩ j₀)⁻¹ *
                finSumK p' (fun k => M ⟨0, by omega⟩ (skip k) * w k) := by ring
        rw [hring]
        exact hkr

private lemma mat_inv_dim_eq {K : Type} [Field K] {p q : Nat}
    (A : Fin p → Fin q → K) (B : Fin q → Fin p → K)
    (hAB : ∀ i j : Fin p, finSumK q (fun r => A i r * B r j) = if i = j then 1 else 0)
    (hBA : ∀ i j : Fin q, finSumK p (fun r => B i r * A r j) = if i = j then 1 else 0) :
    p = q := by
  by_contra hne
  have hle : q < p ∨ p < q := by omega
  rcases hle with hlt | hlt
  · obtain ⟨v, ⟨j₀, hv0⟩, hvker⟩ := exists_nonzero_kernel_of_lt q p hlt B
    have hcalc : v j₀ = 0 := by
      have h1 : finSumK p (fun j => finSumK q (fun r => A j₀ r * B r j) * v j) = v j₀ := by
        rw [finSumK_congr (fun j => by rw [hAB j₀ j])]
        rw [finSumK_single _ j₀ (fun j hj => by rw [if_neg (Ne.symm hj), zero_mul])]
        simp
      have h2 : finSumK p (fun j => finSumK q (fun r => A j₀ r * B r j) * v j) = 0 := by
        rw [finSumK_congr (fun j => (finSumK_mul_right (fun r => A j₀ r * B r j) (v j)).symm)]
        rw [finSumK_swap]
        have hz : ∀ r : Fin q, finSumK p (fun j => A j₀ r * B r j * v j) = 0 := by
          intro r
          rw [finSumK_congr (fun j => mul_assoc (A j₀ r) (B r j) (v j))]
          rw [finSumK_mul_left, hvker r, mul_zero]
        rw [finSumK_congr hz, finSumK_zero]
      rw [← h1, h2]
    exact hv0 hcalc
  · obtain ⟨w, ⟨j₀, hw0⟩, hwker⟩ := exists_nonzero_kernel_of_lt p q hlt A
    have hcalc : w j₀ = 0 := by
      have h1 : finSumK q (fun j => finSumK p (fun r => B j₀ r * A r j) * w j) = w j₀ := by
        rw [finSumK_congr (fun j => by rw [hBA j₀ j])]
        rw [finSumK_single _ j₀ (fun j hj => by rw [if_neg (Ne.symm hj), zero_mul])]
        simp
      have h2 : finSumK q (fun j => finSumK p (fun r => B j₀ r * A r j) * w j) = 0 := by
        rw [finSumK_congr (fun j => (finSumK_mul_right (fun r => B j₀ r * A r j) (w j)).symm)]
        rw [finSumK_swap]
        have hz : ∀ r : Fin p, finSumK q (fun j => B j₀ r * A r j * w j) = 0 := by
          intro r
          rw [finSumK_congr (fun j => mul_assoc (B j₀ r) (A r j) (w j))]
          rw [finSumK_mul_left, hwker r, mul_zero]
        rw [finSumK_congr hz, finSumK_zero]
      rw [← h1, h2]
    exact hw0 hcalc

private lemma twoIso_eq {K : Type} [Field K] {n m : Nat} {φ ψ : OneCell n m}
    (h : Nonempty (TwoIso K φ ψ)) : φ = ψ := by
  rcases h with ⟨iso⟩
  funext i j
  have h1 : ∀ a b : Fin (ψ i j),
      finSumK (φ i j) (fun r => iso.toCell i j a r * iso.invCell i j r b) =
      if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun (congrFun (congrFun iso.to_inv i) j) a) b
    exact this
  have h2 : ∀ a b : Fin (φ i j),
      finSumK (ψ i j) (fun r => iso.invCell i j a r * iso.toCell i j r b) =
      if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun (congrFun (congrFun iso.inv_to i) j) a) b
    exact this
  exact (mat_inv_dim_eq (iso.toCell i j) (iso.invCell i j) h1 h2).symm

/-! ## Section 5: Classification of Lunatic Objects in `2Vect K` -/

private lemma lunatic_zero (K : Type) [Field K] : IsLunaticObj K 0 := by
  refine ⟨fun n m φ => phiStar_has_left_adjoint n m 0 φ, ?_⟩
  let η : ∀ n : Nat, OneCell n (n * 0) := fun _ i _ => Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  let μ : ∀ n : Nat, OneCell ((n * 0) * 0) (n * 0) :=
    fun _ i _ => Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  refine ⟨η, μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m φ; apply twoIso_of_eq; funext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  · intro n; apply twoIso_of_eq; funext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  · intro n; apply twoIso_of_eq; funext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  · intro n; apply twoIso_of_eq; funext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero _) i)
  · intro n; apply twoIso_of_eq; funext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero _) i)

private lemma finToPair_mul_one {n : Nat} (i : Fin (n * 1)) :
    (finToPair i).1.val = i.val ∧ (finToPair i).2 = ⟨0, by omega⟩ := by
  constructor
  · show i.val / 1 = i.val; exact Nat.div_one i.val
  · apply Fin.ext; show i.val % 1 = 0; exact Nat.mod_one i.val

private lemma lunatic_one (K : Type) [Field K] : IsLunaticObj K vectEmbedObj := by
  change IsLunaticObj K 1
  refine ⟨fun n m φ => phiStar_has_left_adjoint n m 1 φ, ?_⟩
  let η : ∀ n : Nat, OneCell n (n * 1) := fun _ i j => if i.val = j.val then 1 else 0
  let μ : ∀ n : Nat, OneCell ((n * 1) * 1) (n * 1) := fun n => ihomLeft (η n) 1
  have hphiStar1 : ∀ {n m : Nat} (φ : OneCell n m) (i : Fin (m * 1)) (j : Fin (n * 1)),
      phiStar φ 1 i j = φ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
    intro n m φ i j
    unfold phiStar ihomLeft tensor1 op1 id1
    dsimp only
    rcases finToPair_mul_one i with ⟨hi1, hi2⟩
    rcases finToPair_mul_one j with ⟨hj1, hj2⟩
    rw [hi2, hj2]
    simp only [↓reduceIte, Nat.mul_one]
    congr 1 <;> (apply Fin.ext; assumption)
  have hmu1 : ∀ (n : Nat) (i : Fin (n * 1)) (j : Fin ((n * 1) * 1)),
      μ n i j = if i.val = j.val then 1 else 0 := by
    intro n i j
    show ihomLeft (η n) 1 i j = if i.val = j.val then 1 else 0
    unfold ihomLeft tensor1 op1 id1
    dsimp only
    rcases finToPair_mul_one i with ⟨hi1, hi2⟩
    rcases finToPair_mul_one j with ⟨hj1, hj2⟩
    rw [hi2, hj2]
    simp only [↓reduceIte, Nat.mul_one, η, hi1, hj1]
    by_cases h : j.val = i.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  refine ⟨η, μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- Naturality of η
    intro n m φ
    apply twoIso_of_eq
    funext i j
    unfold comp1
    let rL : Fin m := ⟨i.val, by omega⟩
    have hL : finSum m (fun r => η m i r * φ r j) = φ rL j := by
      rw [finSum_single _ rL (fun r hr => by
        have hne : i.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
        simp [η, hne])]
      simp [η, rL]
    let rR : Fin (n * 1) := ⟨j.val, by omega⟩
    have hR : finSum (n * 1) (fun r => phiStar φ 1 i r * η n r j) = φ rL j := by
      rw [finSum_single _ rR (fun r hr => by
        have hne : r.val ≠ j.val := fun hv => hr (Fin.ext hv)
        simp [η, hne])]
      rw [hphiStar1 φ i rR]
      simp [η, rR, rL]
    rw [hL, hR]
  · -- Left unit: comp1 (μ n) (phiStar (η n) 1) = id1 (n * 1)
    intro n
    apply twoIso_of_eq
    funext i j
    unfold comp1 id1
    let r0 : Fin ((n * 1) * 1) := ⟨i.val, by omega⟩
    rw [finSum_single _ r0 (fun r hr => by
      have hne : i.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
      rw [hmu1 n i r, if_neg hne, Nat.zero_mul])]
    rw [hmu1 n i r0, if_pos rfl, Nat.one_mul, hphiStar1 (η n) r0 j]
    simp only [η, r0]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simp [hij, hne]
  · -- Right unit: comp1 (μ n) (η (n * 1)) = id1 (n * 1)
    intro n
    apply twoIso_of_eq
    funext i j
    unfold comp1 id1
    let r0 : Fin ((n * 1) * 1) := ⟨i.val, by omega⟩
    rw [finSum_single _ r0 (fun r hr => by
      have hne : i.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
      rw [hmu1 n i r, if_neg hne, Nat.zero_mul])]
    rw [hmu1 n i r0, if_pos rfl, Nat.one_mul]
    simp only [η, r0]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simp [hij, hne]
  · -- Associativity: comp1 (μ n) (μ (n * 1)) = comp1 (μ n) (phiStar (μ n) 1)
    intro n
    apply twoIso_of_eq
    funext i j
    unfold comp1
    let r0 : Fin ((n * 1) * 1) := ⟨i.val, by omega⟩
    rw [finSum_single _ r0 (fun r hr => by
      have hne : i.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
      rw [hmu1 n i r, if_neg hne, Nat.zero_mul])]
    rw [finSum_single _ r0 (fun r hr => by
      have hne : i.val ≠ r.val := fun hv => hr (Fin.ext hv.symm)
      rw [hmu1 n i r, if_neg hne, Nat.zero_mul])]
    rw [hmu1 n i r0, if_pos rfl, Nat.one_mul, Nat.one_mul]
    rw [hmu1 (n * 1) r0 j, hphiStar1 (μ n) r0 j, hmu1 n ⟨r0.val, by omega⟩ ⟨j.val, by omega⟩]
  · -- Axiom 3: μ n = ihomLeft (η n) 1
    intro n
    exact twoIso_of_eq rfl

private lemma lunatic_only_zero_or_one {K : Type} [Field K] (Ω : Nat)
    (hL : IsLunaticObj K Ω) : Ω = 0 ∨ Ω = 1 := by
  by_contra hnot
  have hge2 : 2 ≤ Ω := by omega
  rcases hL with ⟨_, η, μ, hnat, _, hrunit, _, hmu_iso⟩
  -- Convert all 2-isos into strict matrix equalities via `twoIso_eq`
  have hmu1_eq : μ 1 = ihomLeft (η 1) Ω := twoIso_eq (hmu_iso 1)
  have hrunit1_eq : comp1 (μ 1) (η (1 * Ω)) = id1 (1 * Ω) := twoIso_eq (hrunit 1)
  -- Define vector u : Fin Ω → Nat from η 1
  let u : Fin Ω → Nat := fun a => η 1 ⟨a.val, by omega⟩ ⟨0, by omega⟩
  -- For each r : Fin (1 * Ω), naturality along basis 1-cell eVec r gives η (1 * Ω)
  have heta_omega : ∀ (a : Fin (1 * Ω)) (b : Fin Ω) (r : Fin (1 * Ω)),
      η (1 * Ω) (pairToFin a b) r = (if a = r then 1 else 0) * u b := by
    intro a b r
    let eVec : OneCell 1 (1 * Ω) := fun x _ => if x = r then 1 else 0
    have hnat_e : comp1 (η (1 * Ω)) eVec = comp1 (phiStar eVec Ω) (η 1) :=
      twoIso_eq (hnat 1 (1 * Ω) eVec)
    have hpt := congrFun (congrFun hnat_e (pairToFin a b)) ⟨0, by omega⟩
    unfold comp1 at hpt
    -- LHS simplifies to η (1 * Ω) (pairToFin a b) r
    have hL : finSum (1 * Ω) (fun x => η (1 * Ω) (pairToFin a b) x * eVec x ⟨0, by omega⟩) =
        η (1 * Ω) (pairToFin a b) r := by
      rw [finSum_single _ r (fun x hx => by simp [eVec, hx])]
      simp [eVec]
    -- RHS simplifies to (if a = r then 1 else 0) * u b
    let b' : Fin (1 * Ω) := ⟨b.val, by omega⟩
    have hR : finSum (1 * Ω) (fun x => phiStar eVec Ω (pairToFin a b) x * η 1 x ⟨0, by omega⟩) =
        (if a = r then 1 else 0) * u b := by
      have hphi_val : ∀ x : Fin (1 * Ω),
          phiStar eVec Ω (pairToFin a b) x = (if a = r then 1 else 0) * (if b.val = x.val then 1 else 0) := by
        intro x
        unfold phiStar ihomLeft tensor1 op1 id1 eVec
        dsimp only
        rw [finToPair_pairToFin]
        have hx2 : (finToPair (a := 1) (b := Ω) x).2.val = x.val := by
          show x.val % Ω = x.val
          exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
        congr 1
        by_cases hbx : b = (finToPair (a := 1) (b := Ω) x).2
        · have hv : b.val = x.val := (congrArg Fin.val hbx).trans hx2
          rw [if_pos hbx, if_pos hv]
        · have hv : b.val ≠ x.val := fun heq => hbx (Fin.ext (heq.trans hx2.symm))
          rw [if_neg hbx, if_neg hv]
      rw [finSum_congr (fun x => by rw [hphi_val x])]
      rw [finSum_single _ b' (fun x hx => by
        have hne : b.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
        simp [hne])]
      simp [b', u]
    rw [hL, hR] at hpt
    exact hpt
  -- Compute μ 1 s (pairToFin a b)
  have hmu_val : ∀ (s : Fin (1 * Ω)) (a : Fin (1 * Ω)) (b : Fin Ω),
      μ 1 s (pairToFin a b) = u ⟨a.val, by have := a.isLt; omega⟩ * (if s.val = b.val then 1 else 0) := by
    intro s a b
    rw [hmu1_eq]
    unfold ihomLeft tensor1 op1 id1
    dsimp only
    rw [finToPair_pairToFin]
    have hs1 : (finToPair (a := 1) (b := Ω) s).1 = ⟨0, by omega⟩ := by
      apply Fin.ext; have := (finToPair (a := 1) (b := Ω) s).1.isLt; omega
    have hs2 : (finToPair (a := 1) (b := Ω) s).2.val = s.val := by
      show s.val % Ω = s.val
      exact Nat.mod_eq_of_lt (by have := s.isLt; omega)
    rw [hs1]
    have hu_eq : η 1 a ⟨0, by omega⟩ = u ⟨a.val, by have := a.isLt; omega⟩ := rfl
    rw [hu_eq]
    congr 1
    by_cases hsb : (finToPair (a := 1) (b := Ω) s).2 = b
    · have hv : s.val = b.val := hs2.symm.trans (congrArg Fin.val hsb)
      rw [if_pos hsb, if_pos hv]
    · have hv : s.val ≠ b.val := fun heq => hsb (Fin.ext (hs2.trans heq))
      rw [if_neg hsb, if_neg hv]
  -- Evaluate right unit law at (s₁, s₂)
  have hprod_eq : ∀ (s₁ s₂ : Fin (1 * Ω)),
      u ⟨s₂.val, by have := s₂.isLt; omega⟩ * u ⟨s₁.val, by have := s₁.isLt; omega⟩ =
      if s₁ = s₂ then 1 else 0 := by
    intro s₁ s₂
    have hpt := congrFun (congrFun hrunit1_eq s₁) s₂
    unfold comp1 id1 at hpt
    let z0 : Fin ((1 * Ω) * Ω) := pairToFin s₂ ⟨s₁.val, by have := s₁.isLt; omega⟩
    have hsum : finSum ((1 * Ω) * Ω) (fun z => μ 1 s₁ z * η (1 * Ω) z s₂) =
        u ⟨s₂.val, by have := s₂.isLt; omega⟩ * u ⟨s₁.val, by have := s₁.isLt; omega⟩ := by
      rw [finSum_single _ z0]
      · rw [hmu_val s₁ s₂ ⟨s₁.val, by have := s₁.isLt; omega⟩,
            heta_omega s₂ ⟨s₁.val, by have := s₁.isLt; omega⟩ s₂]
        simp
      · intro z hz
        rw [← pairToFin_finToPair z]
        set p := finToPair z
        rw [hmu_val s₁ p.1 p.2, heta_omega p.1 p.2 s₂]
        by_cases h1 : p.1 = s₂
        · by_cases h2 : s₁.val = p.2.val
          · exfalso
            apply hz
            rw [← pairToFin_finToPair z]
            change pairToFin p.1 p.2 = pairToFin s₂ ⟨s₁.val, by have := s₁.isLt; omega⟩
            rw [h1]
            congr 1; apply Fin.ext; exact h2.symm
          · simp [h2]
        · simp [h1]
    rw [hsum] at hpt
    exact hpt
  -- Contradiction at 0 and 1 since Ω ≥ 2
  let s0 : Fin (1 * Ω) := ⟨0, by omega⟩
  let s1 : Fin (1 * Ω) := ⟨1, by omega⟩
  have h00 := hprod_eq s0 s0
  have h11 := hprod_eq s1 s1
  have h01 := hprod_eq s0 s1
  have hne01 : s0 ≠ s1 := fun h => by
    have hv := congrArg Fin.val h; simp [s0, s1] at hv
  simp only [↓reduceIte, if_neg hne01] at h00 h11 h01
  have hu0 : u ⟨0, by omega⟩ ≠ 0 := fun hz => by rw [hz] at h00; simp at h00
  have hu1 : u ⟨1, by omega⟩ ≠ 0 := fun hz => by rw [hz] at h11; simp at h11
  have hmul0 : u ⟨1, by omega⟩ = 0 ∨ u ⟨0, by omega⟩ = 0 := Nat.mul_eq_zero.mp h01
  rcases hmul0 with h1z | h0z
  · exact hu1 h1z
  · exact hu0 h0z

private lemma lunatic_iff (K : Type) [Field K] (Ω : Nat) :
    IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = vectEmbedObj := by
  constructor
  · exact lunatic_only_zero_or_one Ω
  · intro h
    rcases h with rfl | rfl
    · exact lunatic_zero K
    · exact lunatic_one K

end OMA.P_mo_303583

theorem OMA.solution : type_of% @OMA.S_mo_303583.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ φ => OMA.P_mo_303583.op1_op1 φ
  · exact fun _ _ _ ψ φ => OMA.P_mo_303583.op1_comp1 ψ φ
  · exact fun _ _ _ _ α => OMA.P_mo_303583.op2_op2 α
  · intro a b c
    exact ⟨OMA.P_mo_303583.uncurry1_curry1,
      OMA.P_mo_303583.curry1_uncurry1,
      OMA.P_mo_303583.curry2_vid,
      fun _ _ _ β α => OMA.P_mo_303583.curry2_vcomp β α,
      fun _ _ α => OMA.P_mo_303583.uncurry2_curry2 α⟩
  · exact OMA.P_mo_303583.phiStar_has_left_adjoint
  · funext i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have h := j.isLt; change j.val < 1 at h; change j.val = 0; omega)
    subst hi; subst hj
    rfl
  · exact OMA.P_mo_303583.lunatic_one K
  · exact OMA.P_mo_303583.lunatic_iff K
  · intro Ω hne hL
    rcases (OMA.P_mo_303583.lunatic_iff K Ω).mp hL with rfl | h1
    · exact absurd rfl hne
    · exact h1
