import OMAStatements.S_mo_185143

-- Problem: Does fReR₀ prove existence of Cartesian products?
-- Upstream: statements/mo-185143.lean (declaration OMA.S_mo_185143.main)
-- Credit: @elisemory

/-!
We build a Fraenkel–Mostowski permutation model over a countably infinite set of Quine atoms
(`a = {a}` for `a : ℕ`) inside the finite-rank cumulative hierarchy over `ℕ`.

An element `w` of the ambient extensional universe `W` belongs to the submodel `M` iff there
exists a finite set of atoms `E : Finset ℕ` such that:
1. every permutation of `ℕ` fixing `E` pointwise fixes `w`, and
2. every element `z` in the reflexive-transitive closure of `w` is fixed by all permutations
   fixing `insert q E` pointwise for some atom `q : ℕ`.

This submodel `M` is transitive, invariant under all permutations of `ℕ`, contains every Quine
atom as well as the set `A` of all Quine atoms, and satisfies extensionality, empty set, pairing,
union, and flat restricted replacement for all first-order formulas in the membership language.
However, `A × A` cannot belong to `M`, because any Kuratowski pair `(x, y)` of distinct atoms
outside `E` requires both `x` and `y` in its support.
-/

namespace OMA.P_mo_185143

open OMA.S_mo_185143
open scoped FirstOrder

/-- Condition characterizing subsets newly introduced at stage `k + 1`. -/
private def NewCondOn (k : ℕ) (P : Σ T : Type, T → Prop) (S : Set P.1) : Prop :=
  match k with
  | 0 => ∀ a : P.1, S ≠ {a}
  | _ + 1 => ∃ x ∈ S, P.2 x

/-- Finite-rank cumulative hierarchy over Quine atoms `ℕ`, paired with a predicate marking
elements newly introduced at each stage. -/
private def stagePair : ℕ → Σ T : Type, T → Prop
  | 0 => ⟨ℕ, fun _ => True⟩
  | k + 1 =>
    let prev := stagePair k
    ⟨prev.1 ⊕ { S : Set prev.1 // NewCondOn k prev S }, fun x => x.isRight = true⟩

private abbrev U (k : ℕ) : Type := (stagePair k).1
private abbrev isNew (k : ℕ) : U k → Prop := (stagePair k).2
private abbrev NewCond (k : ℕ) (S : Set (U k)) : Prop := NewCondOn k (stagePair k) S
private abbrev Layer (k : ℕ) : Type := { S : Set (U k) // NewCond k S }

/-- The ambient finite-rank extensional Quine-atom universe. -/
private abbrev W : Type := ℕ ⊕ (Σ k : ℕ, Layer k)

private def rank : W → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨k, _⟩ => k + 1

private def emb : {k : ℕ} → U k → W
  | 0, a => Sum.inl a
  | _ + 1, Sum.inl x => emb x
  | k + 1, Sum.inr S => Sum.inr ⟨k, S⟩

private lemma rank_emb_le : ∀ {k : ℕ} (x : U k), rank (emb x) ≤ k
  | 0, _ => le_rfl
  | _ + 1, Sum.inl x => Nat.le_succ_of_le (rank_emb_le x)
  | _ + 1, Sum.inr _ => le_rfl

private lemma rank_emb_of_isNew : ∀ {k : ℕ} {x : U k}, isNew k x → rank (emb x) = k
  | 0, _, _ => rfl
  | _ + 1, Sum.inl _, hx => False.elim (Bool.noConfusion hx)
  | _ + 1, Sum.inr _, _ => rfl

private lemma isNew_of_rank_emb : ∀ {k : ℕ} {x : U (k + 1)}, rank (emb x) = k + 1 → isNew (k + 1) x
  | _, Sum.inl x, h => by
    have hle := rank_emb_le x
    change rank (emb x) = _ + 1 at h
    omega
  | _, Sum.inr _, _ => rfl

private lemma emb_injective : ∀ {k : ℕ}, Function.Injective (emb (k := k))
  | 0, _, _, h => Sum.inl.inj h
  | k + 1, Sum.inl x, Sum.inl y, h => congrArg Sum.inl (emb_injective h)
  | k + 1, Sum.inr S, Sum.inr T, h => by
    have h' : (⟨k, S⟩ : Σ j, Layer j) = ⟨k, T⟩ := Sum.inr.inj h
    exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h').2)
  | k + 1, Sum.inl x, Sum.inr S, h => by
    have h1 := rank_emb_le x
    have h2 : rank (emb x) = k + 1 := congrArg rank h
    omega
  | k + 1, Sum.inr S, Sum.inl y, h => by
    have h1 := rank_emb_le y
    have h2 : rank (emb y) = k + 1 := congrArg rank h.symm
    omega

private lemma exists_emb_of_rank_le : ∀ {k : ℕ} {w : W}, rank w ≤ k → ∃ x : U k, emb x = w
  | 0, Sum.inl a, _ => ⟨a, rfl⟩
  | 0, Sum.inr ⟨_, _⟩, h => False.elim (Nat.not_succ_le_zero _ h)
  | k + 1, w, h => by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · obtain ⟨x, hx⟩ := exists_emb_of_rank_le (Nat.le_of_lt_succ hlt)
      exact ⟨Sum.inl x, hx⟩
    · cases w with
      | inl _ => exact False.elim (Nat.noConfusion heq)
      | inr p =>
        rcases p with ⟨j, S⟩
        have hj : j = k := Nat.succ.inj heq
        subst hj
        exact ⟨Sum.inr S, rfl⟩

/-- Membership relation on `W`: Quine atoms satisfy `a ∈ a`; sets at layer `k` have elements
embedded from `U k`. -/
private def mem (z w : W) : Prop :=
  match w with
  | Sum.inl a => z = Sum.inl a
  | Sum.inr ⟨_, S⟩ => ∃ x ∈ S.1, emb x = z

private lemma rank_le_of_mem {z w : W} (h : mem z w) : rank z ≤ rank w := by
  cases w with
  | inl a =>
    change z = Sum.inl a at h
    rw [h]
  | inr p =>
    rcases p with ⟨k, S⟩
    rcases h with ⟨x, _, rfl⟩
    exact Nat.le_succ_of_le (rank_emb_le x)

private lemma rank_lt_of_mem_inr {z : W} {k : ℕ} {S : Layer k} (h : mem z (Sum.inr ⟨k, S⟩)) :
    rank z ≤ k := by
  rcases h with ⟨x, _, rfl⟩
  exact rank_emb_le x

private lemma exists_mem_rank_eq {k : ℕ} (S : Layer (k + 1)) :
    ∃ z, mem z (Sum.inr ⟨k + 1, S⟩) ∧ rank z = k + 1 := by
  obtain ⟨x, hxS, hxnew⟩ := S.2
  exact ⟨emb x, ⟨x, hxS, rfl⟩, rank_emb_of_isNew hxnew⟩

private lemma ext_W {w₁ w₂ : W} (h : ∀ z, mem z w₁ ↔ mem z w₂) : w₁ = w₂ := by
  cases w₁ with
  | inl a₁ =>
    cases w₂ with
    | inl a₂ =>
      exact (h (Sum.inl a₁)).mp rfl
    | inr p₂ =>
      rcases p₂ with ⟨k₂, S₂⟩
      cases k₂ with
      | zero =>
        exfalso
        apply S₂.2 a₁
        apply Set.ext
        intro b
        change b ∈ S₂.1 ↔ b = a₁
        constructor
        · intro hb
          have hm : mem (Sum.inl b) (Sum.inr ⟨0, S₂⟩) := ⟨b, hb, rfl⟩
          exact Sum.inl.inj ((h (Sum.inl b)).mpr hm)
        · rintro rfl
          obtain ⟨x, hxS, hxe⟩ := (h (Sum.inl b)).mp rfl
          cases Sum.inl.inj hxe
          exact hxS
      | succ m₂ =>
        exfalso
        obtain ⟨z, hzm, hzr⟩ := exists_mem_rank_eq S₂
        have hz1 : z = Sum.inl a₁ := (h z).mpr hzm
        rw [hz1] at hzr
        exact Nat.noConfusion hzr
  | inr p₁ =>
    rcases p₁ with ⟨k₁, S₁⟩
    cases w₂ with
    | inl a₂ =>
      exfalso
      cases k₁ with
      | zero =>
        apply S₁.2 a₂
        apply Set.ext
        intro b
        change b ∈ S₁.1 ↔ b = a₂
        constructor
        · intro hb
          have hm : mem (Sum.inl b) (Sum.inr ⟨0, S₁⟩) := ⟨b, hb, rfl⟩
          exact Sum.inl.inj ((h (Sum.inl b)).mp hm)
        · rintro rfl
          obtain ⟨x, hxS, hxe⟩ := (h (Sum.inl b)).mpr rfl
          cases Sum.inl.inj hxe
          exact hxS
      | succ m₁ =>
        obtain ⟨z, hzm, hzr⟩ := exists_mem_rank_eq S₁
        have hz2 : z = Sum.inl a₂ := (h z).mp hzm
        rw [hz2] at hzr
        exact Nat.noConfusion hzr
    | inr p₂ =>
      rcases p₂ with ⟨k₂, S₂⟩
      have hk : k₁ = k₂ := by
        cases k₁ with
        | zero =>
          cases k₂ with
          | zero => rfl
          | succ m₂ =>
            obtain ⟨z, hzm, hzr⟩ := exists_mem_rank_eq S₂
            have hle := rank_lt_of_mem_inr ((h z).mpr hzm)
            omega
        | succ m₁ =>
          cases k₂ with
          | zero =>
            obtain ⟨z, hzm, hzr⟩ := exists_mem_rank_eq S₁
            have hle := rank_lt_of_mem_inr ((h z).mp hzm)
            omega
          | succ m₂ =>
            obtain ⟨z₁, hz₁m, hz₁r⟩ := exists_mem_rank_eq S₁
            obtain ⟨z₂, hz₂m, hz₂r⟩ := exists_mem_rank_eq S₂
            have h12 := rank_lt_of_mem_inr ((h z₁).mp hz₁m)
            have h21 := rank_lt_of_mem_inr ((h z₂).mpr hz₂m)
            omega
      subst hk
      congr 1
      apply congrArg (Sigma.mk k₁)
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hye⟩ := (h (emb x)).mp ⟨x, hx, rfl⟩
        rw [← emb_injective hye]
        exact hy
      · intro hx
        obtain ⟨y, hy, hye⟩ := (h (emb x)).mpr ⟨x, hx, rfl⟩
        rw [← emb_injective hye]
        exact hy

/-- Every rank-bounded set of elements of `W` is represented by an element of `W`. -/
private lemma exists_of_bounded (T : Set W) (hT : ∃ N : ℕ, ∀ z ∈ T, rank z ≤ N) :
    ∃ w : W, ∀ z, mem z w ↔ z ∈ T := by
  classical
  by_cases hsing : ∃ a : ℕ, T = {Sum.inl a}
  · obtain ⟨a, rfl⟩ := hsing
    exact ⟨Sum.inl a, fun z => by simp [mem]⟩
  by_cases hzero : ∀ z ∈ T, rank z = 0
  · let S : Set (U 0) := {a : ℕ | Sum.inl a ∈ T}
    have hS : NewCond 0 S := by
      intro a hEq
      apply hsing
      refine ⟨a, ?_⟩
      ext z
      constructor
      · intro hz
        cases z with
        | inl b =>
          have hb : b ∈ S := hz
          rw [hEq] at hb
          simp only [Set.mem_singleton_iff] at hb ⊢
          rw [hb]
        | inr p =>
          have := hzero (Sum.inr p) hz
          exact False.elim (Nat.noConfusion this)
      · intro hz
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        have ha : a ∈ S := by rw [hEq]; exact rfl
        exact ha
    refine ⟨Sum.inr ⟨0, ⟨S, hS⟩⟩, fun z => ?_⟩
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hz
      cases z with
      | inl a => exact ⟨a, hz, rfl⟩
      | inr p =>
        have := hzero (Sum.inr p) hz
        exact False.elim (Nat.noConfusion this)
  · push Not at hzero
    obtain ⟨z₀, hz₀T, hz₀pos⟩ := hzero
    obtain ⟨N, hN⟩ := hT
    let P : ℕ → Prop := fun r => ∃ z ∈ T, rank z = r
    let m := Nat.findGreatest P N
    have hmP : P m := by
      apply Nat.findGreatest_spec (m := rank z₀) (hN z₀ hz₀T)
      exact ⟨z₀, hz₀T, rfl⟩
    have hm_pos : 0 < m := by
      have hle : rank z₀ ≤ m := Nat.le_findGreatest (hN z₀ hz₀T) ⟨z₀, hz₀T, rfl⟩
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    have hle_m : ∀ z ∈ T, rank z ≤ k + 1 := by
      intro z hz
      have hle : rank z ≤ m := Nat.le_findGreatest (hN z hz) ⟨z, hz, rfl⟩
      omega
    let S : Set (U (k + 1)) := {x | emb x ∈ T}
    have hS : NewCond (k + 1) S := by
      obtain ⟨z₁, hz₁T, hz₁r⟩ := hmP
      rw [hk] at hz₁r
      obtain ⟨x₁, hx₁⟩ := exists_emb_of_rank_le (le_of_eq hz₁r)
      refine ⟨x₁, ?_, isNew_of_rank_emb (by rw [hx₁]; exact hz₁r)⟩
      show emb x₁ ∈ T
      rw [hx₁]
      exact hz₁T
    refine ⟨Sum.inr ⟨k + 1, ⟨S, hS⟩⟩, fun z => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, hx⟩ := exists_emb_of_rank_le (hle_m z hz)
      refine ⟨x, ?_, hx⟩
      show emb x ∈ T
      rw [hx]
      exact hz

/-- Action of permutations of `ℕ` on the hierarchy `U k`, bundled with `isNew` preservation. -/
private def actUPair (π : Equiv.Perm ℕ) :
    (k : ℕ) → { f : U k → U k // ∀ x, isNew k x → isNew k (f x) }
  | 0 => ⟨fun a => π a, fun _ _ => trivial⟩
  | 1 =>
    ⟨fun x =>
      match x with
      | Sum.inl a => Sum.inl (π a)
      | Sum.inr ⟨S, hS⟩ =>
        Sum.inr ⟨(fun n : U 0 => (π n : U 0)) '' S, by
          intro a hEq
          apply hS (π.symm a)
          apply Set.ext
          intro b
          change b ∈ S ↔ b = π.symm a
          constructor
          · intro hb
            have hmem : (π b : U 0) ∈ (fun n : U 0 => (π n : U 0)) '' S := ⟨b, hb, rfl⟩
            have hsing : (π b : U 0) ∈ ({a} : Set (U 0)) := hEq ▸ hmem
            have hba : π b = a := hsing
            exact ((π.symm_apply_eq).mpr hba.symm).symm
          · rintro rfl
            have hmem : a ∈ (fun n : U 0 => (π n : U 0)) '' S :=
              hEq.symm ▸ (Set.mem_singleton a)
            rcases hmem with ⟨b, hb, hba⟩
            have hbe : b = π.symm a := ((π.symm_apply_eq).mpr hba.symm).symm
            rw [← hbe]
            exact hb⟩,
     fun x hx => by
      cases x with
      | inl _ => exact False.elim (Bool.noConfusion hx)
      | inr _ => rfl⟩
  | k + 2 =>
    let prev := actUPair π (k + 1)
    ⟨fun x =>
      match x with
      | Sum.inl y => Sum.inl (prev.1 y)
      | Sum.inr ⟨S, hS⟩ =>
        Sum.inr ⟨prev.1 '' S, by
          obtain ⟨y, hyS, hynew⟩ := hS
          exact ⟨prev.1 y, ⟨y, hyS, rfl⟩, prev.2 y hynew⟩⟩,
     fun x hx => by
      cases x with
      | inl _ => exact False.elim (Bool.noConfusion hx)
      | inr _ => rfl⟩

private def actU (π : Equiv.Perm ℕ) (k : ℕ) (x : U k) : U k := (actUPair π k).1 x

private lemma actU_one : ∀ (k : ℕ) (x : U k), actU 1 k x = x
  | 0, _ => rfl
  | 1, Sum.inl _ => rfl
  | 1, Sum.inr ⟨S, hS⟩ => by
    show (Sum.inr ⟨(fun n : U 0 => ((1 : Equiv.Perm ℕ) n : U 0)) '' S, _⟩ : U 1) =
      Sum.inr ⟨S, hS⟩
    apply congrArg Sum.inr
    apply Subtype.ext
    apply Set.ext
    intro y
    change y ∈ (fun n : U 0 => n) '' S ↔ y ∈ S
    simp
  | k + 2, Sum.inl x => congrArg Sum.inl (actU_one (k + 1) x)
  | k + 2, Sum.inr ⟨S, hS⟩ => by
    show (Sum.inr ⟨actU 1 (k + 1) '' S, _⟩ : U (k + 2)) = Sum.inr ⟨S, hS⟩
    apply congrArg Sum.inr
    apply Subtype.ext
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [actU_one]
      exact hx
    · intro hy
      exact ⟨y, hy, actU_one (k + 1) y⟩

private lemma actU_mul (π σ : Equiv.Perm ℕ) :
    ∀ (k : ℕ) (x : U k), actU (π * σ) k x = actU π k (actU σ k x)
  | 0, _ => rfl
  | 1, Sum.inl _ => rfl
  | 1, Sum.inr ⟨S, hS⟩ => by
    show (Sum.inr ⟨(fun n : U 0 => ((π * σ) n : U 0)) '' S, _⟩ : U 1) =
      Sum.inr ⟨(fun n : U 0 => (π n : U 0)) '' ((fun n : U 0 => (σ n : U 0)) '' S), _⟩
    apply congrArg Sum.inr
    apply Subtype.ext
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  | k + 2, Sum.inl x => congrArg Sum.inl (actU_mul π σ (k + 1) x)
  | k + 2, Sum.inr ⟨S, hS⟩ => by
    show (Sum.inr ⟨actU (π * σ) (k + 1) '' S, _⟩ : U (k + 2)) =
      Sum.inr ⟨actU π (k + 1) '' (actU σ (k + 1) '' S), _⟩
    apply congrArg Sum.inr
    apply Subtype.ext
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨actU σ (k + 1) x, ⟨x, hx, rfl⟩, (actU_mul π σ (k + 1) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, actU_mul π σ (k + 1) x⟩

/-- Action of `Equiv.Perm ℕ` on the ambient universe `W`. -/
private def act (π : Equiv.Perm ℕ) : W → W
  | Sum.inl a => Sum.inl (π a)
  | Sum.inr ⟨k, S⟩ =>
    let x : U (k + 1) := Sum.inr S
    emb (actU π (k + 1) x)

private lemma act_emb (π : Equiv.Perm ℕ) : ∀ {k : ℕ} (x : U k), act π (emb x) = emb (actU π k x)
  | 0, _ => rfl
  | 1, Sum.inl _ => rfl
  | 1, Sum.inr _ => rfl
  | k + 2, Sum.inl x => act_emb π (k := k + 1) x
  | _ + 2, Sum.inr _ => rfl

private lemma act_one (w : W) : act 1 w = w := by
  cases w with
  | inl _ => rfl
  | inr p =>
    rcases p with ⟨k, S⟩
    let x : U (k + 1) := Sum.inr S
    change emb (actU 1 (k + 1) x) = emb x
    rw [actU_one]

private lemma act_mul (π σ : Equiv.Perm ℕ) (w : W) : act (π * σ) w = act π (act σ w) := by
  cases w with
  | inl _ => rfl
  | inr p =>
    rcases p with ⟨k, S⟩
    let x : U (k + 1) := Sum.inr S
    change act (π * σ) (emb x) = act π (act σ (emb x))
    rw [act_emb, act_emb, act_emb, actU_mul]

private lemma act_inv_apply (π : Equiv.Perm ℕ) (w : W) : act π⁻¹ (act π w) = w := by
  rw [← act_mul, inv_mul_cancel, act_one]

private lemma act_apply_inv (π : Equiv.Perm ℕ) (w : W) : act π (act π⁻¹ w) = w := by
  rw [← act_mul, mul_inv_cancel, act_one]

private lemma act_mem (π : Equiv.Perm ℕ) (z w : W) : mem (act π z) (act π w) ↔ mem z w := by
  cases w with
  | inl a =>
    constructor
    · intro h
      change act π z = act π (Sum.inl a) at h
      have := congrArg (act π⁻¹) h
      rw [act_inv_apply, act_inv_apply] at this
      exact this
    · intro h
      change z = Sum.inl a at h
      rw [h]
      rfl
  | inr p =>
    rcases p with ⟨k, ⟨S, hS⟩⟩
    cases k with
    | zero =>
      change (∃ y ∈ (fun n : U 0 => (π n : U 0)) '' S, emb (k := 0) y = act π z) ↔
        (∃ x ∈ S, emb (k := 0) x = z)
      constructor
      · rintro ⟨y, ⟨x, hxS, rfl⟩, hyz⟩
        refine ⟨x, hxS, ?_⟩
        change act π (Sum.inl x) = act π z at hyz
        have := congrArg (act π⁻¹) hyz
        rw [act_inv_apply, act_inv_apply] at this
        exact this
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨π x, ⟨x, hxS, rfl⟩, rfl⟩
    | succ m =>
      change (∃ y ∈ actU π (m + 1) '' S, emb y = act π z) ↔ (∃ x ∈ S, emb x = z)
      constructor
      · rintro ⟨y, ⟨x, hxS, rfl⟩, hyz⟩
        refine ⟨x, hxS, ?_⟩
        rw [← act_emb] at hyz
        have := congrArg (act π⁻¹) hyz
        rw [act_inv_apply, act_inv_apply] at this
        exact this
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨actU π (m + 1) x, ⟨x, hxS, rfl⟩, (act_emb π x).symm⟩

private lemma act_mem_iff_inv (π : Equiv.Perm ℕ) (z w : W) :
    mem z (act π w) ↔ mem (act π⁻¹ z) w := by
  rw [← act_mem π (act π⁻¹ z) w, act_apply_inv]

/-- `E` is a finite support of `w` under the permutation action. -/
private def Supports (E : Finset ℕ) (w : W) : Prop :=
  ∀ π : Equiv.Perm ℕ, (∀ a ∈ E, π a = a) → act π w = w

private lemma supports_mono {E₁ E₂ : Finset ℕ} {w : W} (hsub : E₁ ⊆ E₂)
    (h : Supports E₁ w) : Supports E₂ w :=
  fun π hπ => h π (fun a ha => hπ a (hsub ha))

private lemma supports_image {E : Finset ℕ} {w : W} (π : Equiv.Perm ℕ) (h : Supports E w) :
    Supports (E.image π) (act π w) := by
  intro σ hσ
  have hconj : act (π⁻¹ * σ * π) w = w := by
    apply h
    intro a ha
    have hfix := hσ (π a) (Finset.mem_image_of_mem π ha)
    simp [Equiv.Perm.mul_apply, hfix]
  have h' := congrArg (act π) hconj
  rw [← act_mul, show π * (π⁻¹ * σ * π) = σ * π by group, act_mul] at h'
  exact h'

private lemma reflTransGen_act_inv (π : Equiv.Perm ℕ) {z w : W}
    (h : Relation.ReflTransGen mem z (act π w)) :
    Relation.ReflTransGen mem (act π⁻¹ z) w := by
  have h' : ∀ u v, Relation.ReflTransGen mem u v →
      Relation.ReflTransGen mem (act π⁻¹ u) (act π⁻¹ v) := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ((act_mem π⁻¹ _ _).mpr hstep)
  simpa [act_inv_apply] using h' z (act π w) h

/-- The submodel predicate: `w` is finitely supported by `E`, and every element in the
transitive closure of `w` needs at most one additional atom beyond `E`. -/
private def InM (w : W) : Prop :=
  ∃ E : Finset ℕ,
    Supports E w ∧
    ∀ z, Relation.ReflTransGen mem z w → ∃ q : ℕ, Supports (insert q E) z

private lemma inM_of_mem {y w : W} (hw : InM w) (hyw : mem y w) : InM y := by
  obtain ⟨E, _, hTC⟩ := hw
  obtain ⟨q, hq⟩ := hTC y (Relation.ReflTransGen.single hyw)
  refine ⟨insert q E, hq, fun z hzy => ?_⟩
  obtain ⟨q', hq'⟩ := hTC z (hzy.trans (Relation.ReflTransGen.single hyw))
  exact ⟨q', supports_mono (fun a ha => by
    simp only [Finset.mem_insert] at ha ⊢
    rcases ha with rfl | haE
    · exact Or.inl rfl
    · exact Or.inr (Or.inr haE)) hq'⟩

private lemma inM_act (π : Equiv.Perm ℕ) {w : W} (hw : InM w) : InM (act π w) := by
  obtain ⟨E, hE, hTC⟩ := hw
  refine ⟨E.image π, supports_image π hE, fun z hz => ?_⟩
  obtain ⟨q, hq⟩ := hTC (act π⁻¹ z) (reflTransGen_act_inv π hz)
  refine ⟨π q, ?_⟩
  have h1 := supports_image π hq
  rw [act_apply_inv, Finset.image_insert] at h1
  exact h1

private lemma reflTransGen_atom {z : W} {a : ℕ}
    (h : Relation.ReflTransGen mem z (Sum.inl a)) : z = Sum.inl a := by
  suffices ∀ w, Relation.ReflTransGen mem z w → w = Sum.inl a → z = Sum.inl a from
    this (Sum.inl a) h rfl
  intro w hw
  induction hw with
  | refl => intro hEq; exact hEq
  | tail _ hstep ih =>
    intro hEq
    subst hEq
    exact ih hstep

private lemma inM_atom (a : ℕ) : InM (Sum.inl a) := by
  refine ⟨{a}, ?_, fun z hz => ?_⟩
  · intro π hπ
    show Sum.inl (π a) = Sum.inl a
    rw [hπ a (Finset.mem_singleton_self a)]
  · have hza : z = Sum.inl a := reflTransGen_atom hz
    subst hza
    refine ⟨a, ?_⟩
    intro π hπ
    show Sum.inl (π a) = Sum.inl a
    rw [hπ a (Finset.mem_insert_self a _)]

/-- The `Type 1` carrier of the countermodel. -/
private abbrev M : Type 1 := ULift.{1} {w : W // InM w}

private def mRel (x y : M) : Prop := mem x.down.1 y.down.1

private def mkM (w : W) (hw : InM w) : M := ULift.up ⟨w, hw⟩

private def autM (π : Equiv.Perm ℕ) :
    letI := membershipStructure M mRel
    FirstOrder.Language.Equiv membershipLanguage M M := by
  letI := membershipStructure M mRel
  exact
    { toFun := fun x => mkM (act π x.down.1) (inM_act π x.down.2)
      invFun := fun x => mkM (act π⁻¹ x.down.1) (inM_act π⁻¹ x.down.2)
      left_inv := fun x => by
        cases x with
        | up x =>
          cases x with
          | mk w hw =>
            exact congrArg ULift.up (Subtype.ext (act_inv_apply π w))
      right_inv := fun x => by
        cases x with
        | up x =>
          cases x with
          | mk w hw =>
            exact congrArg ULift.up (Subtype.ext (act_apply_inv π w))
      map_fun' := fun f _ => Empty.elim f
      map_rel' := fun r v => by
        cases r with
        | mem => exact act_mem π (v 0).down.1 (v 1).down.1 }

private lemma autM_eq_self {π : Equiv.Perm ℕ} {x : M} (h : act π x.down.1 = x.down.1) :
    autM π x = x := by
  cases x with
  | up x =>
    cases x with
    | mk w hw =>
      exact congrArg ULift.up (Subtype.ext h)

private lemma m_ext : ∀ a b : M, (∀ z, mRel z a ↔ mRel z b) → a = b := by
  intro a b h
  cases a with
  | up a =>
    cases a with
    | mk wa hwa =>
      cases b with
      | up b =>
        cases b with
        | mk wb hwb =>
          apply congrArg ULift.up
          apply Subtype.ext
          apply ext_W
          intro z
          constructor
          · intro hza
            exact (h (mkM z (inM_of_mem hwa hza))).mp hza
          · intro hzb
            exact (h (mkM z (inM_of_mem hwb hzb))).mpr hzb

private lemma m_empty : ∃ e : M, ∀ z, ¬ mRel z e := by
  obtain ⟨e, he⟩ := exists_of_bounded ∅ ⟨0, fun _ h => False.elim h⟩
  have he_empty : ∀ z, ¬ mem z e := fun z => by simpa using he z
  have hInM : InM e := by
    refine ⟨∅, ?_, fun z hz => ?_⟩
    · intro π _
      apply ext_W
      intro z
      rw [act_mem_iff_inv]
      simp [he_empty]
    · rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨y, _, hye⟩
      · refine ⟨0, fun π _ => ?_⟩
        apply ext_W
        intro z
        rw [act_mem_iff_inv]
        simp [he_empty]
      · exact False.elim (he_empty y hye)
  exact ⟨mkM e hInM, fun z => he_empty z.down.1⟩

private lemma m_pair : ∀ a b : M, ∃ p : M, IsPair mRel a b p := by
  intro a b
  obtain ⟨p, hp⟩ := exists_of_bounded {a.down.1, b.down.1}
    ⟨max (rank a.down.1) (rank b.down.1), fun z hz => by
      rcases hz with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _⟩
  obtain ⟨Ea, hEa, hTCa⟩ := a.down.2
  obtain ⟨Eb, hEb, hTCb⟩ := b.down.2
  have hSup : Supports (Ea ∪ Eb) p := by
    intro π hπ
    have ha : act π a.down.1 = a.down.1 := hEa π (fun x hx => hπ x (Finset.mem_union_left Eb hx))
    have hb : act π b.down.1 = b.down.1 := hEb π (fun x hx => hπ x (Finset.mem_union_right Ea hx))
    apply ext_W
    intro z
    rw [act_mem_iff_inv, hp, hp]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; have := congrArg (act π) h; rw [act_apply_inv, ha] at this; exact this
      · right; have := congrArg (act π) h; rw [act_apply_inv, hb] at this; exact this
    · rintro (rfl | rfl)
      · left; rw [← ha, act_inv_apply]; exact ha.symm
      · right; rw [← hb, act_inv_apply]; exact hb.symm
  have hInM : InM p := by
    refine ⟨Ea ∪ Eb, hSup, fun z hz => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨y, hzy, hyp⟩
    · exact ⟨0, supports_mono (Finset.subset_insert 0 _) hSup⟩
    · rw [hp] at hyp
      rcases hyp with rfl | rfl
      · obtain ⟨q, hq⟩ := hTCa z hzy
        exact ⟨q, supports_mono (Finset.insert_subset_insert q Finset.subset_union_left) hq⟩
      · obtain ⟨q, hq⟩ := hTCb z hzy
        exact ⟨q, supports_mono (Finset.insert_subset_insert q Finset.subset_union_right) hq⟩
  refine ⟨mkM p hInM, fun z => ?_⟩
  change mem z.down.1 p ↔ z = a ∨ z = b
  rw [hp]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; cases z with | up z => cases a with | up a => exact congrArg ULift.up (Subtype.ext h)
    · right; cases z with | up z => cases b with | up b => exact congrArg ULift.up (Subtype.ext h)
  · rintro (rfl | rfl) <;> simp

private lemma m_union : ∀ a : M, ∃ u : M, ∀ z, mRel z u ↔ ∃ v, mRel v a ∧ mRel z v := by
  intro a
  let T : Set W := {z | ∃ v, mem v a.down.1 ∧ mem z v}
  obtain ⟨u, hu⟩ := exists_of_bounded T
    ⟨rank a.down.1, fun z ⟨v, hva, hzv⟩ => (rank_le_of_mem hzv).trans (rank_le_of_mem hva)⟩
  obtain ⟨Ea, hEa, hTCa⟩ := a.down.2
  have hSup : Supports Ea u := by
    intro π hπ
    have ha : act π a.down.1 = a.down.1 := hEa π hπ
    apply ext_W
    intro z
    rw [act_mem_iff_inv, hu, hu]
    constructor
    · rintro ⟨v, hva, hzv⟩
      refine ⟨act π v, ?_, ?_⟩
      · rw [← ha]; exact (act_mem π v a.down.1).mpr hva
      · have := (act_mem π (act π⁻¹ z) v).mpr hzv
        rwa [act_apply_inv] at this
    · rintro ⟨v, hva, hzv⟩
      refine ⟨act π⁻¹ v, ?_, ?_⟩
      · rw [← act_mem_iff_inv, ha]; exact hva
      · exact (act_mem π⁻¹ z v).mpr hzv
  have hInM : InM u := by
    refine ⟨Ea, hSup, fun z hz => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨w, hzw, hwu⟩
    · exact ⟨0, supports_mono (Finset.subset_insert 0 _) hSup⟩
    · rw [hu] at hwu
      rcases hwu with ⟨v, hva, hwv⟩
      exact hTCa z ((hzw.tail hwv).tail hva)
  refine ⟨mkM u hInM, fun z => ?_⟩
  change mem z.down.1 u ↔ ∃ v : M, mem v.down.1 a.down.1 ∧ mem z.down.1 v.down.1
  rw [hu]
  constructor
  · rintro ⟨v, hva, hzv⟩
    exact ⟨mkM v (inM_of_mem a.down.2 hva), hva, hzv⟩
  · rintro ⟨v, hva, hzv⟩
    exact ⟨v.down.1, hva, hzv⟩

private lemma rank_le_succ_of_subset {y c : W} (hsub : ∀ z, mem z y → mem z c) :
    rank y ≤ rank c + 1 := by
  cases y with
  | inl _ => simp [rank]
  | inr p =>
    rcases p with ⟨k, S⟩
    cases k with
    | zero => simp [rank]
    | succ m =>
      obtain ⟨z, hzy, hzr⟩ := exists_mem_rank_eq S
      have hzc : rank z ≤ rank c := rank_le_of_mem (hsub z hzy)
      rw [hzr] at hzc
      change m + 2 ≤ rank c + 1
      omega

private lemma m_flat_replacement :
    letI := membershipStructure M mRel
    ∀ (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 2)))
      (p : Fin n → M) (a c : M),
      (∀ x, mRel x a → ∃! y, φ.Realize (Fin.cons x (Fin.cons y p)) ∧
        ∀ z, mRel z y → mRel z c) →
      ∃ b, ∀ y, mRel y b ↔
        ∃ x, mRel x a ∧ φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          ∀ z, mRel z y → mRel z c := by
  let _ := membershipStructure M mRel
  intro n φ p a c huniq
  let T : Set W :=
    {y | ∃ (hy : InM y) (x : M), mRel x a ∧
      φ.Realize (Fin.cons x (Fin.cons (mkM y hy) p)) ∧
      ∀ z, mRel z (mkM y hy) → mRel z c}
  have hTbound : ∃ N : ℕ, ∀ y ∈ T, rank y ≤ N := by
    refine ⟨rank c.down.1 + 1, fun y ⟨hy, _, _, _, hsub⟩ => ?_⟩
    apply rank_le_succ_of_subset
    intro z hzy
    exact hsub (mkM z (inM_of_mem hy hzy)) hzy
  obtain ⟨b, hb⟩ := exists_of_bounded T hTbound
  obtain ⟨Ea, hEa, hTCa⟩ := a.down.2
  obtain ⟨Ec, hEc, hTCc⟩ := c.down.2
  have hpE : ∀ i : Fin n, ∃ Ei : Finset ℕ, Supports Ei (p i).down.1 := fun i => by
    obtain ⟨Ei, hEi, _⟩ := (p i).down.2
    exact ⟨Ei, hEi⟩
  choose Ep hEp using hpE
  let E : Finset ℕ := Ea ∪ Ec ∪ Finset.univ.biUnion Ep
  have hE_a : Ea ⊆ E := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hE_c : Ec ⊆ E := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hE_p : ∀ i : Fin n, Ep i ⊆ E := fun i x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hfix_a : ∀ π : Equiv.Perm ℕ, (∀ t ∈ E, π t = t) → autM π a = a := fun π hπ =>
    autM_eq_self (hEa π (fun t ht => hπ t (hE_a ht)))
  have hfix_c : ∀ π : Equiv.Perm ℕ, (∀ t ∈ E, π t = t) → autM π c = c := fun π hπ =>
    autM_eq_self (hEc π (fun t ht => hπ t (hE_c ht)))
  have hfix_p : ∀ π : Equiv.Perm ℕ, (∀ t ∈ E, π t = t) → ∀ i, autM π (p i) = p i := fun π hπ i =>
    autM_eq_self (hEp i π (fun t ht => hπ t (hE_p i ht)))
  have hcomp_cons : ∀ (π : Equiv.Perm ℕ), (∀ t ∈ E, π t = t) → ∀ (x y : M),
      ((autM π) ∘ Fin.cons x (Fin.cons y p)) = Fin.cons (autM π x) (Fin.cons (autM π y) p) := by
    intro π hπ x y
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rfl
    · rfl
    · simp [Function.comp, hfix_p π hπ k]
  have hSup : Supports E b := by
    intro π hπ
    have hπinv : ∀ t ∈ E, π⁻¹ t = t := fun t ht => (π.symm_apply_eq).mpr (hπ t ht).symm
    have hT_map : ∀ (σ : Equiv.Perm ℕ), (∀ t ∈ E, σ t = t) → ∀ y ∈ T, act σ y ∈ T := by
      intro σ hσ y ⟨hy, x, hxa, hφ, hsub⟩
      refine ⟨inM_act σ hy, autM σ x, ?_, ?_, ?_⟩
      · have hxa' : mRel (autM σ x) (autM σ a) := (act_mem σ x.down.1 a.down.1).mpr hxa
        rwa [hfix_a σ hσ] at hxa'
      · have hφ' : φ.Realize ((autM σ) ∘ Fin.cons x (Fin.cons (mkM y hy) p)) :=
          (FirstOrder.Language.StrongHomClass.realize_formula (autM σ) φ).mpr hφ
        rw [hcomp_cons σ hσ x (mkM y hy)] at hφ'
        exact hφ'
      · intro z hzy
        have h1 : mRel (autM σ⁻¹ z) (mkM y hy) := (act_mem_iff_inv σ z.down.1 y).mp hzy
        have h2 : mRel (autM σ⁻¹ z) c := hsub _ h1
        have h3 : mRel (autM σ (autM σ⁻¹ z)) (autM σ c) :=
          (act_mem σ (act σ⁻¹ z.down.1) c.down.1).mpr h2
        rw [hfix_c σ hσ] at h3
        change mem (act σ (act σ⁻¹ z.down.1)) c.down.1 at h3
        rw [act_apply_inv] at h3
        exact h3
    apply ext_W
    intro y
    rw [act_mem_iff_inv, hb, hb]
    constructor
    · intro h
      have h' := hT_map π hπ (act π⁻¹ y) h
      rwa [act_apply_inv] at h'
    · intro h
      exact hT_map π⁻¹ hπinv y h
  have hInM : InM b := by
    refine ⟨E, hSup, fun z hz => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨y, hzy, hyb⟩
    · exact ⟨0, supports_mono (Finset.subset_insert 0 _) hSup⟩
    · rw [hb] at hyb
      obtain ⟨hyM, x, hxa, hφ, hsub⟩ := hyb
      rcases Relation.ReflTransGen.cases_tail hzy with rfl | ⟨u, hzu, huy⟩
      · obtain ⟨q, hq⟩ := hTCa x.down.1 (Relation.ReflTransGen.single hxa)
        refine ⟨q, fun π hπ => ?_⟩
        have hπE : ∀ t ∈ E, π t = t := fun t ht => hπ t (Finset.mem_insert_of_mem ht)
        have hfix_x : autM π x = x := autM_eq_self (hq π (fun t ht => by
          simp only [Finset.mem_insert] at ht
          rcases ht with rfl | htEa
          · exact hπ t (Finset.mem_insert_self t E)
          · exact hπE t (hE_a htEa)))
        have hφ' : φ.Realize (Fin.cons x (Fin.cons (autM π (mkM y hyM)) p)) := by
          have h1 := (FirstOrder.Language.StrongHomClass.realize_formula (autM π) φ).mpr hφ
          rw [hcomp_cons π hπE x (mkM y hyM), hfix_x] at h1
          exact h1
        have hsub' : ∀ w, mRel w (autM π (mkM y hyM)) → mRel w c := by
          intro w hwy
          have h1 : mRel (autM π⁻¹ w) (mkM y hyM) := (act_mem_iff_inv π w.down.1 y).mp hwy
          have h2 : mRel (autM π⁻¹ w) c := hsub _ h1
          have h3 : mRel (autM π (autM π⁻¹ w)) (autM π c) :=
            (act_mem π (act π⁻¹ w.down.1) c.down.1).mpr h2
          rw [hfix_c π hπE] at h3
          change mem (act π (act π⁻¹ w.down.1)) c.down.1 at h3
          rw [act_apply_inv] at h3
          exact h3
        obtain ⟨y₀, _, hy₀u⟩ := huniq x hxa
        have heq1 : autM π (mkM y hyM) = y₀ := hy₀u _ ⟨hφ', hsub'⟩
        have heq2 : mkM y hyM = y₀ := hy₀u _ ⟨hφ, hsub⟩
        have heq : autM π (mkM y hyM) = mkM y hyM := heq1.trans heq2.symm
        exact congrArg (fun t : M => t.down.1) heq
      · have huc : mem u c.down.1 := hsub (mkM u (inM_of_mem hyM huy)) huy
        obtain ⟨q, hq⟩ := hTCc z (hzu.tail huc)
        exact ⟨q, supports_mono (Finset.insert_subset_insert q hE_c) hq⟩
  refine ⟨mkM b hInM, fun y => ?_⟩
  change mem y.down.1 b ↔ _
  rw [hb]
  constructor
  · rintro ⟨hyM, x, hxa, hφ, hsub⟩
    have hyEq : mkM y.down.1 hyM = y := by
      cases y with | up y => cases y with | mk w hw => rfl
    rw [hyEq] at hφ hsub
    exact ⟨x, hxa, hφ, hsub⟩
  · rintro ⟨x, hxa, hφ, hsub⟩
    exact ⟨y.down.2, x, hxa, hφ, hsub⟩

private lemma m_no_cartesian_product :
    ∃ a b : M, ¬ ∃ c : M, ∀ p, mRel p c ↔
      ∃ x y, mRel x a ∧ mRel y b ∧ IsOrderedPair mRel x y p := by
  let T : Set W := Set.range Sum.inl
  obtain ⟨A, hA⟩ := exists_of_bounded T ⟨0, fun z ⟨n, hn⟩ => by rw [← hn]; rfl⟩
  have hSupA : Supports ∅ A := by
    intro π _
    apply ext_W
    intro z
    rw [act_mem_iff_inv, hA, hA]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨π n, ?_⟩
      have := congrArg (act π) hn
      rw [act_apply_inv] at this
      exact this
    · rintro ⟨n, rfl⟩
      exact ⟨π⁻¹ n, rfl⟩
  have hInMA : InM A := by
    refine ⟨∅, hSupA, fun z hz => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hz with rfl | ⟨y, hzy, hyA⟩
    · exact ⟨0, supports_mono (Finset.subset_insert 0 _) hSupA⟩
    · rw [hA] at hyA
      rcases hyA with ⟨n, rfl⟩
      have hzn : z = Sum.inl n := reflTransGen_atom hzy
      subst hzn
      refine ⟨n, fun π hπ => ?_⟩
      show Sum.inl (π n) = Sum.inl n
      rw [hπ n (Finset.mem_insert_self n ∅)]
  let aM : M := mkM A hInMA
  refine ⟨aM, aM, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨E, _, hTCc⟩ := c.down.2
  let x : ℕ := E.sup id + 1
  let y : ℕ := x + 1
  have hxE : x ∉ E := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id_eq] at this
    omega
  have hyE : y ∉ E := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id_eq] at this
    omega
  have hxy : x ≠ y := by omega
  let xM : M := mkM (Sum.inl x) (inM_atom x)
  let yM : M := mkM (Sum.inl y) (inM_atom y)
  have hxA : mRel xM aM := (hA (Sum.inl x)).mpr ⟨x, rfl⟩
  have hyA : mRel yM aM := (hA (Sum.inl y)).mpr ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := m_pair xM xM
  obtain ⟨t, ht⟩ := m_pair xM yM
  obtain ⟨p, hp⟩ := m_pair s t
  have hpc : mRel p c := (hc p).mpr ⟨xM, yM, hxA, hyA, ⟨s, t, hs, ht, hp⟩⟩
  obtain ⟨q, hq⟩ := hTCc p.down.1 (Relation.ReflTransGen.single hpc)
  let w : ℕ := max q y + 1
  have hwE : w ∉ E := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id_eq] at this
    omega
  have hwq : w ≠ q := by omega
  have hwx : w ≠ x := by omega
  have hwy : w ≠ y := by omega
  have hs_eq : s = xM := by
    apply m_ext
    intro z
    rw [hs]
    simp only [or_self]
    change z = xM ↔ z.down.1 = Sum.inl x
    constructor
    · rintro rfl; rfl
    · intro h; cases z with | up z => cases z with | mk zv _ =>
      exact congrArg ULift.up (Subtype.ext h)
  have hmem_s_p : mRel xM p := by
    rw [← hs_eq]
    exact (hp s).mpr (Or.inl rfl)
  have hmem_t_p : mRel t p := (hp t).mpr (Or.inr rfl)
  have hmem_x_t : mRel xM t := (ht xM).mpr (Or.inl rfl)
  have hmem_y_t : mRel yM t := (ht yM).mpr (Or.inr rfl)
  by_cases hxq : x ≠ q
  · let π : Equiv.Perm ℕ := Equiv.swap x w
    have hfix : act π p.down.1 = p.down.1 := by
      apply hq
      intro a ha
      simp only [Finset.mem_insert] at ha
      have hax : a ≠ x := by
        rcases ha with rfl | haE
        · exact hxq.symm
        · exact fun h => hxE (h ▸ haE)
      have haw : a ≠ w := by
        rcases ha with rfl | haE
        · exact hwq.symm
        · exact fun h => hwE (h ▸ haE)
      exact Equiv.swap_apply_of_ne_of_ne hax haw
    have hwp : mem (Sum.inl w) p.down.1 := by
      have h1 : mem (act π (Sum.inl x)) (act π p.down.1) := (act_mem π _ _).mpr hmem_s_p
      rw [hfix] at h1
      simpa [π, act, Equiv.swap_apply_left] using h1
    let wM : M := mkM (Sum.inl w) (inM_atom w)
    have hw_st : wM = s ∨ wM = t := (hp wM).mp hwp
    rcases hw_st with hws | hwt
    · rw [hs_eq] at hws
      have : Sum.inl w = (Sum.inl x : W) := congrArg (fun u : M => u.down.1) hws
      exact hwx (Sum.inl.inj this)
    · have hxw : mRel xM wM := by rw [hwt]; exact hmem_x_t
      have : Sum.inl x = (Sum.inl w : W) := hxw
      exact hwx (Sum.inl.inj this).symm
  · push Not at hxq
    have hyq : y ≠ q := by omega
    let π : Equiv.Perm ℕ := Equiv.swap y w
    have hfix : act π p.down.1 = p.down.1 := by
      apply hq
      intro a ha
      simp only [Finset.mem_insert] at ha
      have hay : a ≠ y := by
        rcases ha with rfl | haE
        · exact hyq.symm
        · exact fun h => hyE (h ▸ haE)
      have haw : a ≠ w := by
        rcases ha with rfl | haE
        · exact hwq.symm
        · exact fun h => hwE (h ▸ haE)
      exact Equiv.swap_apply_of_ne_of_ne hay haw
    have htp' : mem (act π t.down.1) p.down.1 := by
      have h1 : mem (act π t.down.1) (act π p.down.1) := (act_mem π _ _).mpr hmem_t_p
      rwa [hfix] at h1
    let t' : M := autM π t
    have ht'_st : t' = s ∨ t' = t := (hp t').mp (show mRel t' p from htp')
    have hw_t' : mem (Sum.inl w) t'.down.1 := by
      change mem (Sum.inl w) (act π t.down.1)
      have h1 : mem (act π (Sum.inl y)) (act π t.down.1) := (act_mem π _ _).mpr hmem_y_t
      simpa [π, act, Equiv.swap_apply_left] using h1
    let wM : M := mkM (Sum.inl w) (inM_atom w)
    rcases ht'_st with ht's | ht't
    · have hws : mRel wM s := by rw [← ht's]; exact hw_t'
      rw [hs_eq] at hws
      exact hwx (Sum.inl.inj hws)
    · have hwt : mRel wM t := by rw [← ht't]; exact hw_t'
      rcases (ht wM).mp hwt with hwxM | hwyM
      · exact hwx (Sum.inl.inj (congrArg (fun u : M => u.down.1) hwxM))
      · exact hwy (Sum.inl.inj (congrArg (fun u : M => u.down.1) hwyM))

end OMA.P_mo_185143

theorem OMA.solution : type_of% @OMA.S_mo_185143.main := by
  exact ⟨OMA.P_mo_185143.M, OMA.P_mo_185143.mRel,
    OMA.P_mo_185143.m_ext,
    OMA.P_mo_185143.m_empty,
    OMA.P_mo_185143.m_pair,
    OMA.P_mo_185143.m_union,
    OMA.P_mo_185143.m_flat_replacement,
    OMA.P_mo_185143.m_no_cartesian_product⟩
