import OMAStatements.S_mo_357489

/-!
Reduction mo-357489.R1 of Are most semigroups nilpotent of degree 3?

Source: https://mathoverflow.net/questions/357489
Credit: @jarrettbranch

Unlabeled `3`-Nilpotent Semigroup Density Conjecture (`lim_{n → ∞} S_3(n) / S(n) = 1`), step R1:
equivalence-relation structure of binary-operation isomorphism, isomorphism invariance of `Assoc`
and `Nil3`, injective quotient embedding proving `classes n Nil3 ≤ classes n Assoc`, strict ratio
bounds `0 < S_3(n) / S(n) ≤ 1` for all `n ≥ 1`, exact small-order evaluations (`n = 0` and `n = 1`),
the orbit-counting bound `|{m // P m}| ≤ n! * classes n P`, and the parity split (`Even n` vs
`Odd n`) reduced to the asymptotic lower bound `1 - ε < S_3(n) / S(n)`.

What this file proves unconditionally:
1. Semigroup Isomorphism Equivalence & Invariance:
   - `iso_refl`, `iso_symm`, `iso_trans`: permutation conjugation `σ (m₁ a b) = m₂ (σ a) (σ b)` is
     an equivalence relation on binary operations `Fin n → Fin n → Fin n`.
   - `assoc_of_iso` & `nil3_of_iso`: both `Assoc` and `Nil3` are invariant under isomorphism.
   - `quot_mk_eq_iff`: `Quot.exact` + `Relation.EqvGen` induction characterizes equality in the
     isomorphism-class quotient `Quot` for any property `P` directly by `∃ σ, ∀ a b, ...`.
2. Injective Quotient Embedding & Sharp Ratio Bounds `(0, 1]`:
   - `classes_nil3_le_assoc`: descending `{m // Nil3 m} → {m // Assoc m}` to `Quot` gives an
     injective map of isomorphism classes, proving `classes n Nil3 ≤ classes n Assoc` for all `n`.
   - `one_le_classes_nil3`, `one_le_classes_assoc`, and `ratio_bounds`: the constant zero-product
     semigroup witnesses `1 ≤ classes n Nil3 ≤ classes n Assoc` for all `1 ≤ n`, establishing
     `0 < (classes n Nil3 : ℝ) / classes n Assoc ≤ 1`.
3. Exact Small-Order Evaluations & Orbit-Counting Bound:
   - `classes_zero_eval`: `classes 0 Nil3 = 0 ∧ classes 0 Assoc = 1`.
   - `classes_one_eval`: `classes 1 Nil3 = 1 ∧ classes 1 Assoc = 1` (so ratio `= 1` at `n = 1`).
   - `card_le_factorial_mul_classes`: `Nat.card {m // P m} ≤ n.factorial * classes n P` via an
     explicit injection `x ↦ (σ_x, Quot.mk _ x)` into `Equiv.Perm (Fin n) × Quot _`.
4. Parity Decomposition Using the Proved Upper Bound `ratio n ≤ 1`:
   - `H1`: Even orders (`Even n`), lower asymptotic bound `1 - ε < S_3(n) / S(n)`.
   - `H2`: Odd orders (`Odd n`), lower asymptotic bound `1 - ε < S_3(n) / S(n)`.
-/

namespace OMA.R_mo_357489_R1

open Classical Filter Topology OMA.S_mo_357489

/-- Reflexivity of binary-operation isomorphism on `Fin n`. -/
private lemma iso_refl {n : ℕ} (m : Fin n → Fin n → Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m a b) = m (σ a) (σ b) :=
  ⟨1, fun _ _ => rfl⟩

/-- Symmetry of binary-operation isomorphism on `Fin n`. -/
private lemma iso_symm {n : ℕ} {m₁ m₂ : Fin n → Fin n → Fin n}
    (h : ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁ a b) = m₂ (σ a) (σ b)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ a b, τ (m₂ a b) = m₁ (τ a) (τ b) := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ.symm, fun a b => ?_⟩
  have hab := hσ (σ.symm a) (σ.symm b)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at hab
  rw [← hab, σ.symm_apply_apply]

/-- Transitivity of binary-operation isomorphism on `Fin n`. -/
private lemma iso_trans {n : ℕ} {m₁ m₂ m₃ : Fin n → Fin n → Fin n}
    (h₁₂ : ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁ a b) = m₂ (σ a) (σ b))
    (h₂₃ : ∃ τ : Equiv.Perm (Fin n), ∀ a b, τ (m₂ a b) = m₃ (τ a) (τ b)) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ a b, ρ (m₁ a b) = m₃ (ρ a) (ρ b) := by
  rcases h₁₂ with ⟨σ, hσ⟩
  rcases h₂₃ with ⟨τ, hτ⟩
  refine ⟨τ * σ, fun a b => ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ, hτ]

/-- Associativity `Assoc` is invariant under binary-operation isomorphism. -/
private lemma assoc_of_iso {n : ℕ} {m₁ m₂ : Fin n → Fin n → Fin n}
    (hm₁ : Assoc m₁)
    (hiso : ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁ a b) = m₂ (σ a) (σ b)) :
    Assoc m₂ := by
  obtain ⟨τ, hτ⟩ := iso_symm hiso
  intro a b c
  apply τ.injective
  rw [hτ, hτ, hm₁, ← hτ, ← hτ]

/-- Degree-`3` nilpotency `Nil3` is invariant under binary-operation isomorphism. -/
private lemma nil3_of_iso {n : ℕ} {m₁ m₂ : Fin n → Fin n → Fin n}
    (hm₁ : Nil3 m₁)
    (hiso : ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁ a b) = m₂ (σ a) (σ b)) :
    Nil3 m₂ := by
  refine ⟨assoc_of_iso hm₁.1 hiso, ?_⟩
  rcases hm₁.2 with ⟨z, hz⟩
  obtain ⟨τ, hτ⟩ := iso_symm hiso
  refine ⟨τ.symm z, fun a b c => ?_⟩
  apply τ.injective
  rw [hτ, hτ, hz, τ.apply_symm_apply]

/-- Exact characterization of equality in the isomorphism-class quotient `Quot` for any property `P`. -/
private lemma quot_mk_eq_iff {n : ℕ} {P : (Fin n → Fin n → Fin n) → Prop}
    (x y : {m : Fin n → Fin n → Fin n // P m}) :
    Quot.mk (fun m₁ m₂ : {m // P m} =>
      ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)) x =
    Quot.mk (fun m₁ m₂ : {m // P m} =>
      ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)) y ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (x.1 a b) = y.1 (σ a) (σ b) := by
  let R := fun m₁ m₂ : {m : Fin n → Fin n → Fin n // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  constructor
  · intro heq
    let pred_x : Quot R → Prop :=
      Quot.lift (fun z => R x z)
        (fun _ _ hz => propext ⟨fun h₁ => iso_trans h₁ hz, fun h₂ => iso_trans h₂ (iso_symm hz)⟩)
    have hxx : pred_x (Quot.mk R x) := iso_refl x.1
    rw [heq] at hxx
    exact hxx
  · intro h
    exact Quot.sound h

/-- Injective quotient embedding: `classes n Nil3 ≤ classes n Assoc` for every `n : ℕ`. -/
private lemma classes_nil3_le_assoc (n : ℕ) :
    classes n Nil3 ≤ classes n Assoc := by
  let R_nil := fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  let R_ass := fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Assoc m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  let ι : Quot R_nil → Quot R_ass :=
    Quot.lift (fun x => Quot.mk R_ass ⟨x.1, x.2.1⟩) (fun _ _ h => Quot.sound h)
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    refine Quot.induction_on₂ q₁ q₂ (fun x y hxy => ?_) hq
    have hiso : ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (x.1 a b) = y.1 (σ a) (σ b) :=
      (quot_mk_eq_iff ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩).mp hxy
    exact Quot.sound hiso
  have hfin : Finite (Quot R_ass) := Finite.of_surjective (Quot.mk R_ass) Quot.exists_rep
  exact @Nat.card_le_card_of_injective (Quot R_nil) (Quot R_ass) hfin ι hι_inj

/-- For every `n ≥ 1`, the constant zero-product semigroup witnesses `1 ≤ classes n Nil3`. -/
private lemma one_le_classes_nil3 {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ classes n Nil3 := by
  let R_nil := fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  let z₀ : Fin n := ⟨0, by omega⟩
  let m₀ : Fin n → Fin n → Fin n := fun _ _ => z₀
  have hnil : Nil3 m₀ := ⟨fun _ _ _ => rfl, z₀, fun _ _ _ => rfl⟩
  have hfin : Finite (Quot R_nil) := Finite.of_surjective (Quot.mk R_nil) Quot.exists_rep
  have hpos : 0 < classes n Nil3 :=
    @Nat.card_pos (Quot R_nil) ⟨Quot.mk R_nil ⟨m₀, hnil⟩⟩ hfin
  omega

/-- For every `n ≥ 1`, `1 ≤ classes n Assoc`. -/
private lemma one_le_classes_assoc {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ classes n Assoc :=
  (one_le_classes_nil3 hn).trans (classes_nil3_le_assoc n)

/-- Unconditional strict positivity and upper bound `1` for the unlabeled ratio when `1 ≤ n`. -/
private lemma ratio_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < (classes n Nil3 : ℝ) / classes n Assoc ∧
      (classes n Nil3 : ℝ) / classes n Assoc ≤ 1 := by
  have hnil_pos : (0 : ℝ) < (classes n Nil3 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_classes_nil3 hn))
  have hass_pos : (0 : ℝ) < (classes n Assoc : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_classes_assoc hn))
  have hle : (classes n Nil3 : ℝ) ≤ (classes n Assoc : ℝ) := by
    exact_mod_cast classes_nil3_le_assoc n
  exact ⟨div_pos hnil_pos hass_pos, div_le_one_of_le₀ hle hass_pos.le⟩

/-- Exact evaluation at `n = 0`: `classes 0 Nil3 = 0` (`∃ z : Fin 0` is empty) and `classes 0 Assoc = 1`. -/
private lemma classes_zero_eval :
    classes 0 Nil3 = 0 ∧ classes 0 Assoc = 1 := by
  constructor
  · let R_nil := fun m₁ m₂ : {m : Fin 0 → Fin 0 → Fin 0 // Nil3 m} =>
      ∃ σ : Equiv.Perm (Fin 0), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
    let emptyMap : Quot R_nil → Fin 0 :=
      fun q => False.elim (@Quot.ind _ R_nil (fun _ => False) (fun ⟨_, _, z, _⟩ => Fin.elim0 z) q)
    have hinj : Function.Injective emptyMap :=
      fun q => False.elim (@Quot.ind _ R_nil (fun _ => False) (fun ⟨_, _, z, _⟩ => Fin.elim0 z) q)
    have hcard := Nat.card_le_card_of_injective emptyMap hinj
    have h0 : classes 0 Nil3 ≤ 0 := by simpa [classes, R_nil] using hcard
    omega
  · let R_ass := fun m₁ m₂ : {m : Fin 0 → Fin 0 → Fin 0 // Assoc m} =>
      ∃ σ : Equiv.Perm (Fin 0), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
    let m₀ : Fin 0 → Fin 0 → Fin 0 := fun a => Fin.elim0 a
    have hass₀ : Assoc m₀ := fun a => Fin.elim0 a
    have hfin : Finite (Quot R_ass) := Finite.of_surjective (Quot.mk R_ass) Quot.exists_rep
    have hge1 : 1 ≤ classes 0 Assoc :=
      @Nat.card_pos (Quot R_ass) ⟨Quot.mk R_ass ⟨m₀, hass₀⟩⟩ hfin
    have hsub : Subsingleton (Quot R_ass) :=
      ⟨fun q₁ q₂ => Quot.induction_on₂ q₁ q₂ fun x y =>
        congrArg (Quot.mk R_ass) (Subsingleton.elim x y)⟩
    have hle1 : classes 0 Assoc ≤ 1 := by
      have hinj : Function.Injective (fun _ : Quot R_ass => (0 : Fin 1)) :=
        fun a b _ => @Subsingleton.elim (Quot R_ass) hsub a b
      have hcard := Nat.card_le_card_of_injective (fun _ : Quot R_ass => (0 : Fin 1)) hinj
      simpa [classes, R_ass] using hcard
    omega

/-- Exact evaluation at `n = 1`: `classes 1 Nil3 = 1`, `classes 1 Assoc = 1`, and ratio `= 1`. -/
private lemma classes_one_eval :
    classes 1 Nil3 = 1 ∧ classes 1 Assoc = 1 ∧
      (classes 1 Nil3 : ℝ) / classes 1 Assoc = 1 := by
  have hge_nil : 1 ≤ classes 1 Nil3 := one_le_classes_nil3 (le_refl 1)
  have hle_na : classes 1 Nil3 ≤ classes 1 Assoc := classes_nil3_le_assoc 1
  let R_ass := fun m₁ m₂ : {m : Fin 1 → Fin 1 → Fin 1 // Assoc m} =>
    ∃ σ : Equiv.Perm (Fin 1), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  have hsub : Subsingleton (Quot R_ass) :=
    ⟨fun q₁ q₂ => Quot.induction_on₂ q₁ q₂ fun x y =>
      congrArg (Quot.mk R_ass) (Subsingleton.elim x y)⟩
  have hle1 : classes 1 Assoc ≤ 1 := by
    have hinj : Function.Injective (fun _ : Quot R_ass => (0 : Fin 1)) :=
      fun a b _ => @Subsingleton.elim (Quot R_ass) hsub a b
    have hcard := Nat.card_le_card_of_injective (fun _ : Quot R_ass => (0 : Fin 1)) hinj
    simpa [classes, R_ass] using hcard
  have hnil1 : classes 1 Nil3 = 1 := by omega
  have hass1 : classes 1 Assoc = 1 := by omega
  refine ⟨hnil1, hass1, ?_⟩
  rw [hnil1, hass1]
  norm_num

/-- Orbit-counting bound: for every property `P` of binary operations on `Fin n`,
`Nat.card {m // P m} ≤ n.factorial * classes n P`. -/
private lemma card_le_factorial_mul_classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) :
    Nat.card {m : Fin n → Fin n → Fin n // P m} ≤ n.factorial * classes n P := by
  let R := fun m₁ m₂ : {m : Fin n → Fin n → Fin n // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  have hrep_iso : ∀ x : {m : Fin n → Fin n → Fin n // P m},
      ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ ((Quot.out (Quot.mk R x)).1 a b) = x.1 (σ a) (σ b) := by
    intro x
    exact (quot_mk_eq_iff (Quot.out (Quot.mk R x)) x).mp (Quot.out_eq (Quot.mk R x))
  let Φ : {m : Fin n → Fin n → Fin n // P m} → Equiv.Perm (Fin n) × Quot R :=
    fun x => ((hrep_iso x).choose, Quot.mk R x)
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    set σx : Equiv.Perm (Fin n) := (hrep_iso x).choose
    set σy : Equiv.Perm (Fin n) := (hrep_iso y).choose
    have hσ : σx = σy := congrArg Prod.fst hxy
    have hq : Quot.mk R x = Quot.mk R y := congrArg Prod.snd hxy
    have hout : (Quot.out (Quot.mk R x)).1 = (Quot.out (Quot.mk R y)).1 := by
      rw [hq]
    apply Subtype.ext
    funext u v
    have hx_eq : σx ((Quot.out (Quot.mk R x)).1 (σx.symm u) (σx.symm v)) = x.1 u v := by
      have h := (hrep_iso x).choose_spec (σx.symm u) (σx.symm v)
      simpa only [σx, Equiv.apply_symm_apply] using h
    have hy_eq : σy ((Quot.out (Quot.mk R y)).1 (σy.symm u) (σy.symm v)) = y.1 u v := by
      have h := (hrep_iso y).choose_spec (σy.symm u) (σy.symm v)
      simpa only [σy, Equiv.apply_symm_apply] using h
    rw [← hx_eq, ← hy_eq, hout, hσ]
  have hfin_prod : Finite (Equiv.Perm (Fin n) × Quot R) :=
    Finite.of_surjective
      (fun p : Equiv.Perm (Fin n) × {m : Fin n → Fin n → Fin n // P m} => (p.1, Quot.mk R p.2))
      (fun ⟨σ, q⟩ => by
        obtain ⟨x, hx⟩ := Quot.exists_rep q
        refine ⟨(σ, x), ?_⟩
        dsimp only
        rw [hx])
  have hle := @Nat.card_le_card_of_injective _ _ hfin_prod Φ hΦ_inj
  have hcard_prod : Nat.card (Equiv.Perm (Fin n) × Quot R) = n.factorial * classes n P := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rwa [hcard_prod] at hle

/-- Asymptotic lower bound `1 - ε < S_3(n) / S(n)` along even orders `Even n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      1 - ε < (classes n Nil3 : ℝ) / classes n Assoc

/-- Asymptotic lower bound `1 - ε < S_3(n) / S(n)` along odd orders `Odd n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      1 - ε < (classes n Nil3 : ℝ) / classes n Assoc

theorem main : H1 → H2 → type_of% @OMA.S_mo_357489.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h1 ε hε
  obtain ⟨N₂, hN₂⟩ := h2 ε hε
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hN_max : max N₁ N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hle1 : (classes n Nil3 : ℝ) / classes n Assoc ≤ 1 := (ratio_bounds hn1).2
  have hgt : 1 - ε < (classes n Nil3 : ℝ) / classes n Assoc := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact hN₁ n (le_trans (le_max_left _ _) hN_max) heven
    · exact hN₂ n (le_trans (le_max_right _ _) hN_max) hodd
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

end OMA.R_mo_357489_R1
