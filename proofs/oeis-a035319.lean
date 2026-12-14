import OMAStatements.S_oeis_a035319
import Mathlib

namespace OMA.P_oeis_a035319

open Equiv Equiv.Perm Finset OMA.S_oeis_a035319

/-! ### Part 1: Fixed-point-free involutions and odd double factorials -/

def q0 (m : ℕ) : Type :=
  { α : Perm (Fin m) // α * α = 1 ∧ ∀ x, α x ≠ x }

instance (m : ℕ) : Fintype (q0 m) :=
  inferInstanceAs (Fintype { α : Perm (Fin m) // α * α = 1 ∧ ∀ x, α x ≠ x })

private lemma q1 {m : ℕ} {α : Perm (Fin m)} (h : α * α = 1) (x : Fin m) :
    α (α x) = x := by
  have := congrArg (fun f : Perm (Fin m) => f x) h
  simpa [Perm.mul_apply] using this

private def q2 {n : ℕ} (y : Fin (n + 1)) :
    Fin n ≃ { x : Fin (n + 2) // x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (n + 2))) y).1 } where
  toFun i :=
    ⟨((finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1).1,
      ((finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1).2,
      fun heq => by
        have hsub : (finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1 =
            (finSuccAboveEquiv (0 : Fin (n + 2))) y := Subtype.ext heq
        have h1 : (finSuccAboveEquiv y i).1 = y :=
          (finSuccAboveEquiv (0 : Fin (n + 2))).injective hsub
        exact (finSuccAboveEquiv y i).2 h1⟩
  invFun x :=
    (finSuccAboveEquiv y).symm
      ⟨(finSuccAboveEquiv (0 : Fin (n + 2))).symm ⟨x.1, x.2.1⟩, fun heq => by
        apply x.2.2
        have h1 := congrArg (fun t => ((finSuccAboveEquiv (0 : Fin (n + 2))) t).1) heq
        simpa using h1⟩
  left_inv i := by ext; simp
  right_inv x := by ext; simp

private lemma q3 {m : ℕ} [NeZero m] (α : q0 m) (a : Fin m) (ha : a = α.1 0) (x : Fin m) :
    (x ≠ 0 ∧ x ≠ a) ↔ (α.1 x ≠ 0 ∧ α.1 x ≠ a) := by
  subst ha
  constructor
  · rintro ⟨hx0, hxa⟩
    refine ⟨fun h => hxa ?_, fun h => hx0 ?_⟩
    · have := congrArg α.1 h; rw [q1 α.2.1] at this; exact this
    · have := congrArg α.1 h; rw [q1 α.2.1, q1 α.2.1] at this; exact this
  · rintro ⟨hx0, hxa⟩
    refine ⟨fun h => hxa ?_, fun h => hx0 ?_⟩
    · rw [h]
    · rw [h, q1 α.2.1]

open Classical in
private noncomputable def q4 (k : ℕ) (y : Fin (2 * k + 1)) (β : q0 (2 * k)) :
    q0 (2 * k + 2) :=
  let a := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1
  have ha0 : a ≠ 0 := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).2
  let subβ : Perm { x : Fin (2 * k + 2) // x ≠ 0 ∧ x ≠ a } := Equiv.permCongr (q2 y) β.1
  let αp : Perm (Fin (2 * k + 2)) := Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ
  have hdisj : Disjoint (Equiv.swap 0 a) (Equiv.Perm.ofSubtype subβ) := by
    intro x
    by_cases hx0 : x = 0
    · right; subst hx0; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
    · by_cases hxa : x = a
      · right; subst hxa; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
      · left; simp [Equiv.swap_apply_of_ne_of_ne hx0 hxa]
  have hsub2 : subβ * subβ = 1 := by
    ext ⟨x, hx⟩; simp [subβ, q1 β.2.1]
  have hα2 : αp * αp = 1 := by
    dsimp only [αp]
    have h1 : Equiv.swap 0 a * Equiv.swap 0 a = 1 := Equiv.swap_mul_self 0 a
    have h2 : Equiv.Perm.ofSubtype subβ * Equiv.Perm.ofSubtype subβ = 1 := by
      rw [← Equiv.Perm.ofSubtype.map_mul, hsub2, Equiv.Perm.ofSubtype.map_one]
    calc (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ) * (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ)
        = Equiv.swap 0 a * (Equiv.Perm.ofSubtype subβ * Equiv.swap 0 a) * Equiv.Perm.ofSubtype subβ := by
            simp only [mul_assoc]
      _ = Equiv.swap 0 a * (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ) * Equiv.Perm.ofSubtype subβ := by
            rw [hdisj.commute.eq]
      _ = (Equiv.swap 0 a * Equiv.swap 0 a) * (Equiv.Perm.ofSubtype subβ * Equiv.Perm.ofSubtype subβ) := by
            simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, mul_one]
  have hαne : ∀ x, αp x ≠ x := by
    intro x
    dsimp only [αp]
    by_cases hx0 : x = 0
    · subst hx0
      rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_left]
      exact ha0
    · by_cases hxa : x = a
      · subst hxa
        rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_right]
        exact ha0.symm
      · have hxmem : x ≠ 0 ∧ x ≠ a := ⟨hx0, hxa⟩
        have hsub : subβ ⟨x, hxmem⟩ ≠ ⟨x, hxmem⟩ := by
          intro h
          have := congrArg (q2 y).symm h
          simp only [subβ, Equiv.permCongr_apply, Equiv.symm_apply_apply] at this
          exact β.2.2 ((q2 y).symm ⟨x, hxmem⟩) this
        rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ 0 ∧ z ≠ a) subβ hxmem]
        have hmem2 := (subβ ⟨x, hxmem⟩).2
        rw [Equiv.swap_apply_of_ne_of_ne hmem2.1 hmem2.2]
        intro h; exact hsub (Subtype.ext h)
  ⟨αp, hα2, hαne⟩

open Classical in
private lemma q5 (k : ℕ) (y : Fin (2 * k + 1)) (β : q0 (2 * k)) :
    (q4 k y β).1 0 = ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := by
  dsimp only [q4]
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_left]

open Classical in
private lemma q6 (k : ℕ) (y : Fin (2 * k + 1)) (β : q0 (2 * k)) :
    (q4 k y β).1 ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = 0 := by
  dsimp only [q4]
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_right]

open Classical in
private lemma q7 (k : ℕ) (y : Fin (2 * k + 1)) (β : q0 (2 * k)) (i : Fin (2 * k)) :
    (q4 k y β).1 ((q2 y i).1) = ((q2 y (β.1 i)).1) := by
  dsimp only [q4]
  set a := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1
  have hi : (q2 y i).1 ≠ 0 ∧ (q2 y i).1 ≠ a := (q2 y i).2
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ 0 ∧ z ≠ a)
    (Equiv.permCongr (q2 y) β.1) hi]
  have hi2 : (Equiv.permCongr (q2 y) β.1 ⟨(q2 y i).1, hi⟩) = q2 y (β.1 i) := by
    change q2 y (β.1 ((q2 y).symm ⟨(q2 y i).1, hi⟩)) = q2 y (β.1 i)
    have hsub : (⟨(q2 y i).1, hi⟩ : { x // x ≠ 0 ∧ x ≠ a }) = q2 y i := Subtype.ext rfl
    rw [hsub, (q2 y).symm_apply_apply]
  rw [hi2]
  have h2 := (q2 y (β.1 i)).2
  exact Equiv.swap_apply_of_ne_of_ne h2.1 h2.2

open Classical in
private noncomputable def q8 (k : ℕ) (α : q0 (2 * k + 2)) :
    Fin (2 * k + 1) × q0 (2 * k) :=
  let a := α.1 0
  have ha0 : a ≠ 0 := α.2.2 0
  let y : Fin (2 * k + 1) := (finSuccAboveEquiv (0 : Fin (2 * k + 2))).symm ⟨a, ha0⟩
  have hy : ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = a := by simp [y]
  have hmem : ∀ x, (x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1) ↔
      (α.1 x ≠ 0 ∧ α.1 x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1) := by
    intro x; rw [hy]; exact q3 α a rfl x
  let βp : Perm (Fin (2 * k)) :=
    (Equiv.permCongr (q2 y).symm) (α.1.subtypePerm fun x => (hmem x).symm)
  have hβinv : βp * βp = 1 := by
    ext i
    simp only [βp, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
      Equiv.Perm.subtypePerm_apply, Equiv.apply_symm_apply, q1 α.2.1, Perm.one_apply]
    have hsub : ∀ h2, (q2 y).symm ⟨(q2 y i).1, h2⟩ = i := fun h2 => by
      have : (⟨(q2 y i).1, h2⟩ :
          { z // z ≠ 0 ∧ z ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 }) =
          q2 y i := Subtype.ext rfl
      rw [this, (q2 y).symm_apply_apply]
    rw [hsub]
  have hβne : ∀ i, βp i ≠ i := by
    intro i hi
    have := congrArg (q2 y) hi
    simp only [βp, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply] at this
    exact α.2.2 (q2 y i).1 (congrArg Subtype.val this)
  (y, ⟨βp, hβinv, hβne⟩)

open Classical in
private lemma q9 (k : ℕ) (α : q0 (2 * k + 2)) :
    ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) (q8 k α).1).1 = α.1 0 := by
  dsimp only [q8]; simp

open Classical in
private lemma q10 (k : ℕ) (α : q0 (2 * k + 2)) (i : Fin (2 * k)) :
    (q2 (q8 k α).1 ((q8 k α).2.1 i)).1 =
      α.1 (q2 (q8 k α).1 i).1 := by
  dsimp only [q8]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
  exact congrArg Subtype.val ((q2 _).apply_symm_apply _)

open Classical in
private noncomputable def q11 (k : ℕ) :
    q0 (2 * k + 2) ≃ Fin (2 * k + 1) × q0 (2 * k) where
  toFun := q8 k
  invFun p := q4 k p.1 p.2
  left_inv α := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    set y := (q8 k α).1
    set β := (q8 k α).2
    have hy : ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = α.1 0 := q9 k α
    have hβ_apply : ∀ i : Fin (2 * k), (q2 y (β.1 i)).1 = α.1 (q2 y i).1 :=
      q10 k α
    change (q4 k y β).1 x = α.1 x
    by_cases hx0 : x = 0
    · subst hx0; rw [q5, hy]
    · by_cases hxa : x = α.1 0
      · subst hxa; conv_lhs => rw [← hy, q6]
        exact (q1 α.2.1 0).symm
      · have hxmem : x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := by
          rw [hy]; exact ⟨hx0, hxa⟩
        set i := (q2 y).symm ⟨x, hxmem⟩
        have hxi : (q2 y i).1 = x :=
          congrArg Subtype.val ((q2 y).apply_symm_apply ⟨x, hxmem⟩)
        rw [← hxi, q7, hβ_apply, hxi]
  right_inv p := by
    rcases p with ⟨y, β⟩
    set α := q4 k y β
    have hy0 : α.1 0 = ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := q5 k y β
    have hy_eq : (q8 k α).1 = y := by
      apply (finSuccAboveEquiv (0 : Fin (2 * k + 2))).injective
      apply Subtype.ext
      rw [q9 k α, hy0]
    apply Prod.ext hy_eq
    apply Subtype.ext
    apply Perm.ext
    intro i
    have hL : (q2 (q8 k α).1 ((q8 k α).2.1 i)).1 =
        α.1 (q2 (q8 k α).1 i).1 := q10 k α i
    rw [hy_eq, q7] at hL
    exact (q2 y).injective (Subtype.ext hL)

open Classical in
private lemma q12 : ∀ (k : ℕ) (α : q0 (2 * k)), Perm.sign α.1 = (-1 : ℤˣ) ^ k
  | 0, α => by
    have h0 : α.1 = 1 := by ext x; exact Fin.elim0 (Fin.cast (by decide) x)
    simp [h0]
  | k + 1, α => by
    set p := q11 k α
    have hα : α.1 = (q4 k p.1 p.2).1 := congrArg Subtype.val ((q11 k).left_inv α).symm
    rw [hα]
    dsimp only [q4]
    rw [Perm.sign_mul, Perm.sign_swap ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) p.1).2.symm,
      Perm.sign_ofSubtype, Perm.sign_permCongr, q12 k p.2, pow_succ']

private lemma q13 {m k : ℕ} (hm : m = 2 * k) (α : q0 m) :
    Perm.sign α.1 = (-1 : ℤˣ) ^ k := by
  subst hm; exact q12 k α

private lemma q14 (k : ℕ) :
    oddDoubleFact (2 * (k + 1) - 1) = (2 * k + 1) * oddDoubleFact (2 * k - 1) := by
  rcases k with _ | k
  · simp only [oddDoubleFact, mul_zero, zero_add, mul_one,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    simp
  · have h1 : 2 * (k + 1 + 1) - 1 + 1 = 2 * (k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
    simp only [oddDoubleFact, h1, h2, Finset.prod_range_succ]
    have heven : ¬ Odd (2 * (k + 1)) := by simp
    have hodd' : Odd (2 * (k + 1) + 1) := ⟨k + 1, by ring⟩
    simp [heven, hodd']
    ring

private lemma q15 : ∀ k : ℕ, Nat.card (q0 (2 * k)) = oddDoubleFact (2 * k - 1)
  | 0 => by
    have hsub : Subsingleton (q0 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have hinh : Inhabited (q0 0) := ⟨⟨1, by simp, fun x => x.elim0⟩⟩
    have hcard1 : Nat.card (q0 0) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨default, fun a => hsub.elim a default⟩
    change Nat.card (q0 0) = oddDoubleFact 0
    rw [hcard1]; simp [oddDoubleFact]
  | k + 1 => by
    have heq : Nat.card (q0 (2 * k + 2)) = Nat.card (Fin (2 * k + 1) × q0 (2 * k)) :=
      Nat.card_congr (q11 k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, heq, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_fin, q15 k, ← q14 k]
    rfl

private lemma q16 :
    ∀ k : ℕ, oddDoubleFact (2 * k - 1) * (2 ^ k * k.factorial) = (2 * k).factorial
  | 0 => by simp [oddDoubleFact]
  | k + 1 => by
    rw [q14 k, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), pow_succ, Nat.factorial_succ k]
    have ih := q16 k
    calc ((2 * k + 1) * oddDoubleFact (2 * k - 1)) * (2 ^ k * 2 * ((k + 1) * k.factorial))
        = (oddDoubleFact (2 * k - 1) * (2 ^ k * k.factorial)) * (2 * (k + 1) * (2 * k + 1)) := by ring
      _ = (2 * k).factorial * (2 * (k + 1) * (2 * k + 1)) := by rw [ih]
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

/-! ### Part 2: Sign, orbit count, and q22 -/

private lemma q17 {α : Type*} [DecidableEq α] [Fintype α] (s : Perm α) :
    Perm.sign s = (-1 : ℤˣ) ^ (s.support.card + s.cycleFactorsFinset.card) := by
  refine Perm.cycle_induction_on (P := fun p : Perm α =>
      Perm.sign p = (-1 : ℤˣ) ^ (p.support.card + p.cycleFactorsFinset.card)) s ?_ ?_ ?_
  · simp
  · intro σ hσ
    rw [hσ.sign, hσ.cycleFactorsFinset_eq_singleton, Finset.card_singleton, pow_add, pow_one,
      mul_comm, neg_one_mul]
  · intro σ τ hd _ hσ hτ
    rw [Perm.sign_mul, hσ, hτ, hd.support_mul, Finset.card_union_of_disjoint hd.disjoint_support,
      hd.cycleFactorsFinset_mul_eq_union, Finset.card_union_of_disjoint hd.disjoint_cycleFactorsFinset]
    simp only [pow_add]
    ac_rfl

def q18 {N : ℕ} (r : Perm (Fin N)) : Prop :=
  r.IsCycle ∧ ∀ x, r x ≠ x

def q19 {N : ℕ} (s : Perm (Fin N)) : ℕ :=
  (Finset.univ \ s.support).card + s.cycleFactorsFinset.card

private lemma q20 (g : ℕ) (α : q0 (4 * (g + 1)))
    (r : Perm (Fin (4 * (g + 1)))) (hr : q18 r) :
    Odd (q19 (α.1 * r)) := by
  set s := α.1 * r
  have hαsign : Perm.sign α.1 = 1 := by
    rw [q13 (show 4 * (g + 1) = 2 * (2 * (g + 1)) by ring) α]
    simp
  have hrsup : r.support = Finset.univ := by
    ext x; simp [Perm.mem_support, hr.2 x]
  have hrsign : Perm.sign r = -1 := by
    rw [hr.1.sign, hrsup, Finset.card_univ, Fintype.card_fin]
    have hev : Even (4 * (g + 1)) := ⟨2 * (g + 1), by ring⟩
    simp [hev.neg_one_pow]
  have hssign : Perm.sign s = -1 := by
    simp [s, Perm.sign_mul, hαsign, hrsign]
  rw [q17 s] at hssign
  have hodd1 : Odd (s.support.card + s.cycleFactorsFinset.card) := by
    rcases Nat.even_or_odd (s.support.card + s.cycleFactorsFinset.card) with ⟨m, hm⟩ | ho
    · exfalso
      rw [hm, ← two_mul, pow_mul] at hssign
      simp at hssign
    · exact ho
  have hcard : (Finset.univ \ s.support).card + s.support.card = 4 * (g + 1) := by
    have hle : s.support ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hle
    simpa [Fintype.card_fin] using this
  obtain ⟨k, hk⟩ := hodd1
  refine ⟨k + 2 * (g + 1) - s.support.card, ?_⟩
  have hle : s.support.card ≤ 4 * (g + 1) := by
    simpa [Fintype.card_fin] using Finset.card_le_univ s.support
  dsimp only [q19]
  omega

private lemma q21 {N : ℕ} (hN : 2 ≤ N) (s : Perm (Fin N)) :
    q19 s = 1 ↔ q18 s := by
  constructor
  · intro h
    dsimp only [q19] at h
    rcases Nat.eq_zero_or_pos s.cycleFactorsFinset.card with hc | hc
    · rw [hc, add_zero] at h
      have hcy : s.cycleFactorsFinset = ∅ := Finset.card_eq_zero.mp hc
      rw [Perm.cycleFactorsFinset_eq_empty_iff] at hcy
      rw [hcy, Perm.support_one, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] at h
      omega
    · have hc1 : s.cycleFactorsFinset.card = 1 := by omega
      have hs0 : (Finset.univ \ s.support).card = 0 := by omega
      have hsup : s.support = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hs0
        exact Finset.Subset.antisymm (Finset.subset_univ _) hs0
      have hne : ∀ x, s x ≠ x := fun x => by
        have hx : x ∈ s.support := by rw [hsup]; exact Finset.mem_univ x
        exact Perm.mem_support.mp hx
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc1
      rw [Perm.cycleFactorsFinset_eq_singleton_iff] at hc_eq
      exact ⟨hc_eq.1, hne⟩
  · intro ⟨hcyc, hne⟩
    have hsup : s.support = Finset.univ := by
      ext x; simp [Perm.mem_support, hne x]
    dsimp only [q19]
    rw [hsup, Finset.sdiff_self, Finset.card_empty, zero_add, hcyc.cycleFactorsFinset_eq_singleton,
      Finset.card_singleton]

def q22 {N : ℕ} [NeZero N] (α : Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun τ : Fin N => τ ≠ 0 ∧ τ < (α * finRotate N)⁻¹ τ)

private lemma q23 (g : ℕ) (α : MapInvol g) :
    (q22 α.1).card = 2 * (g + 1) := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  set S₂ : Finset (Fin (4 * (g + 1))) := Finset.univ.filter (fun y => y < α.1 y)
  have hS₂_card : 2 * S₂.card = 4 * (g + 1) := by
    set S₁ : Finset (Fin (4 * (g + 1))) := Finset.univ.filter (fun y => α.1 y < y)
    have hbij : S₁.card = S₂.card := by
      refine Finset.card_bij (fun y _ => α.1 y) ?_ ?_ ?_
      · intro y hy
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [q1 α.2.1]; exact hy
      · intro a _ b _ h; exact α.1.injective h
      · intro y hy
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨α.1 y, ?_, q1 α.2.1 y⟩
        rw [q1 α.2.1]; exact hy
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext y
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (α.1 y) y with h | h | h
      · exact Or.inl h
      · exact absurd h (α.2.2.1 y)
      · exact Or.inr h
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact absurd (lt_trans hy1 hy2) (lt_irrefl (α.1 y))
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hbij] at htot
    omega
  have hS₂_val : S₂.card = 2 * (g + 1) := by omega
  have hinv_eq : ∀ τ : Fin (4 * (g + 1)), (α.1 * finRotate (4 * (g + 1)))⁻¹ τ = α.1 τ - 1 := by
    intro τ
    rw [_root_.mul_inv_rev, Perm.mul_apply, inv_eq_of_mul_eq_one_right α.2.1]
    simp [finRotate_symm_apply]
  have h0S₂ : (0 : Fin (4 * (g + 1))) ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.pos_of_ne_zero (α.2.2.1 0)
  have hα0_not_S₂ : α.1 0 ∉ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [q1 α.2.1]; exact Fin.zero_le _
  have hdrops_eq : q22 α.1 = insert (α.1 0) (S₂.erase 0) := by
    ext τ
    simp only [q22, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, S₂]
    by_cases hτα : τ = α.1 0
    · subst hτα
      simp only [q1 α.2.1, true_or, iff_true, hinv_eq]
      refine ⟨α.2.2.1 0, ?_⟩
      have h01 : (0 : Fin (4 * (g + 1))) - 1 = ⟨4 * (g + 1) - 1, by omega⟩ := by
        refine (eq_sub_of_add_eq ?_).symm
        ext
        have h1 : (1 : Fin (4 * (g + 1))).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, h1, Fin.val_zero]
        change (4 * (g + 1) - 1 + 1) % (4 * (g + 1)) = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [h01, Fin.lt_def]
      have hne_last : α.1 0 ≠ ⟨4 * (g + 1) - 1, by omega⟩ := by
        intro h
        apply α.2.2.2.2 ⟨4 * (g + 1) - 1, by omega⟩
        rw [Perm.mul_apply, show finRotate (4 * (g + 1)) ⟨4 * (g + 1) - 1, by omega⟩ = 0 from
          finRotate_last, ← h]
      have hle : (α.1 0).val ≤ 4 * (g + 1) - 1 := Nat.le_pred_of_lt (α.1 0).isLt
      exact lt_of_le_of_ne hle (fun hval => hne_last (Fin.ext hval))
    · have hατ0 : α.1 τ ≠ 0 := fun h => hτα (by
        have := congrArg α.1 h; rw [q1 α.2.1] at this; exact this)
      have hne_step : α.1 τ - 1 ≠ τ := fun h => by
        apply α.2.2.2.2 τ
        have := congrArg (· + 1) h
        simp only [sub_add_cancel] at this
        rw [Perm.mul_apply, finRotate_apply]
        have := congrArg α.1 this
        rw [q1 α.2.1] at this
        exact this.symm
      have hval1 : (α.1 τ - 1).val = (α.1 τ).val - 1 := Fin.val_sub_one_of_ne_zero hατ0
      rw [hinv_eq]
      constructor
      · rintro ⟨hτ0, hlt⟩
        right
        refine ⟨hτ0, ?_⟩
        rw [Fin.lt_def] at hlt ⊢
        rw [hval1] at hlt
        omega
      · rintro (rfl | ⟨hτ0, hlt⟩)
        · exact absurd rfl hτα
        · refine ⟨hτ0, ?_⟩
          rw [Fin.lt_def] at hlt ⊢
          rw [hval1]
          have hne_v : (α.1 τ).val - 1 ≠ τ.val := fun hv => hne_step (Fin.ext (by rw [hval1]; exact hv))
          omega
  rw [hdrops_eq, Finset.card_insert_of_notMem (fun h => hα0_not_S₂ (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem h0S₂, hS₂_val]
  omega

/-! ### Part 3: Full cycles, q28, q35, q47 -/

private lemma q24 (N : ℕ) (hN : 2 ≤ N) : q18 (finRotate N) := by
  obtain ⟨m, rfl⟩ := exists_add_of_le hN
  rw [add_comm]
  refine ⟨isCycle_finRotate, fun x => ?_⟩
  have : NeZero (m + 2) := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have := congrArg (· - x) h
  simp at this

private lemma q25 {N : ℕ} (hN : 2 ≤ N) {r p : Perm (Fin N)}
    (hr : p * r * p⁻¹ = finRotate N) : q18 r := by
  have hfc := q24 N hN
  have hreq : r = p⁻¹ * finRotate N * p := by rw [← hr]; group
  rw [hreq]
  refine ⟨hfc.1.conj, fun x => ?_⟩
  intro hx
  apply hfc.2 (p x)
  have := congrArg p hx
  simpa [Perm.mul_apply] using this

private lemma q26 {N : ℕ} {r : Perm (Fin N)} (hr : q18 r) :
    orderOf r = N := by
  rw [hr.1.orderOf]
  have hsup : r.support = Finset.univ := by ext x; simp [Perm.mem_support, hr.2 x]
  rw [hsup, Finset.card_univ, Fintype.card_fin]

private lemma q27 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) :
    Function.Injective (fun k : Fin N => (r ^ k.val) 0) := by
  have hsup : r.support = Finset.univ := by ext x; simp [Perm.mem_support, hr.2 x]
  have hcyc : r.IsCycleOn (r.support : Set (Fin N)) := by
    have hc := hr.1.isCycleOn
    convert hc using 1
    ext x; simp [Perm.mem_support]
  have h0 : (0 : Fin N) ∈ r.support := by rw [hsup]; exact Finset.mem_univ 0
  intro a b hab
  have hmod := (hcyc.pow_apply_eq_pow_apply h0).mp hab
  rw [hsup, Finset.card_univ, Fintype.card_fin] at hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact Fin.ext hmod

private noncomputable def q28 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) :
    Perm (Fin N) :=
  (Equiv.ofBijective (fun k : Fin N => (r ^ k.val) 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨q27 hr, rfl⟩)).symm

private lemma q29 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) (k : Fin N) :
    (q28 hr).symm k = (r ^ k.val) 0 := rfl

private lemma q30 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) :
    q28 hr 0 = 0 := by
  rw [← Equiv.eq_symm_apply, q29]
  simp

private lemma q31 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) :
    q28 hr * r * (q28 hr)⁻¹ = finRotate N := by
  ext k
  rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, q29]
  have h1 : r ((r ^ k.val) 0) = (r ^ (k.val + 1)) 0 := by
    rw [pow_succ', Perm.mul_apply]
  rw [h1]
  have hmod : (r ^ (k.val + 1)) 0 = (r ^ (k + 1).val) 0 := by
    have hkval : (k + 1).val = (k.val + 1) % N := by simp [Fin.val_add]
    rw [hkval]
    by_cases hlast : k.val + 1 = N
    · rw [hlast, Nat.mod_self, pow_zero]
      have hpow_ord : (r ^ orderOf r) 0 = 0 := by rw [pow_orderOf_eq_one, Perm.one_apply]
      have hord : (r ^ N) 0 = 0 := by rwa [q26 hr] at hpow_ord
      rw [hord, Perm.one_apply]
    · have hlt : k.val + 1 < N := lt_of_le_of_ne k.isLt hlast
      rw [Nat.mod_eq_of_lt hlt]
  rw [hmod, ← q29 hr (k + 1), Equiv.apply_symm_apply, finRotate_apply]

private lemma q32 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r) (x : Fin N) :
    q28 hr (r x) = q28 hr x + 1 := by
  have h := congrArg (fun f : Perm (Fin N) => f (q28 hr x)) (q31 hr)
  simpa [Perm.mul_apply, finRotate_apply] using h

private lemma q33 {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    q28 (q24 N hN) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  apply Perm.ext
  intro x
  rw [Perm.one_apply, ← Equiv.eq_symm_apply, q29]
  induction x using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ', Perm.mul_apply, ← ih, finRotate_apply]
    ext
    have h1 : (1 : Fin m.succ).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]

private lemma q34 {N : ℕ} [NeZero N] {r p : Perm (Fin N)}
    (hr : q18 r) (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) :
    q28 hp = q28 hr * p⁻¹ := by
  apply Equiv.symm_bijective.injective
  apply Perm.ext
  intro k
  have hinv : (q28 hr * p⁻¹)⁻¹ = p * (q28 hr)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
  change ((q28 hp)⁻¹) k = ((q28 hr * p⁻¹)⁻¹) k
  rw [hinv, Perm.mul_apply,
    show (q28 hp)⁻¹ k = (q28 hp).symm k from rfl,
    show (q28 hr)⁻¹ k = (q28 hr).symm k from rfl,
    q29, q29]
  have hpow : ∀ m : ℕ, ((p * r * p⁻¹) ^ m) 0 = p ((r ^ m) 0) := by
    intro m
    have hconj : (p * r * p⁻¹) ^ m = p * r ^ m * p⁻¹ := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', pow_succ', ih]; group
    rw [hconj, Perm.mul_apply, Perm.mul_apply, Perm.inv_def,
      show p.symm 0 = 0 from p.symm_apply_eq.mpr hp0.symm]
  exact hpow k.val

def q35 {N : ℕ} (a b c : Fin N) : Perm (Fin N) :=
  Equiv.swap a b * Equiv.swap b c

private lemma q36 {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    q35 a b c a = b := by
  simp [q35, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]

private lemma q37 {N : ℕ} {a b c : Fin N} (hbc : b ≠ c) (hac : a ≠ c) :
    q35 a b c b = c := by
  simp [q35, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma q38 {N : ℕ} {a b c : Fin N} :
    q35 a b c c = a := by
  simp [q35, Perm.mul_apply]

private lemma q39 {N : ℕ} {a b c x : Fin N}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : q35 a b c x = x := by
  simp [q35, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma q40 {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (q35 a b c)⁻¹ = q35 a c b := by
  apply inv_eq_of_mul_eq_one_right
  ext x
  rw [Perm.mul_apply, Perm.one_apply]
  by_cases hxa : x = a
  · subst hxa; rw [q36 hac hab, q38]
  · by_cases hxb : x = b
    · subst hxb; rw [q38, q36 hab hac]
    · by_cases hxc : x = c
      · subst hxc; rw [q37 hbc.symm hab, q37 hbc hac]
      · rw [q39 hxa hxc hxb, q39 hxa hxb hxc]

private lemma q41 {N : ℕ} [NeZero N] {x : Fin N} (h2 : 2 ≤ N)
    (hx : x.val + 1 < N) : (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private lemma q42 {N : ℕ} [NeZero N] (h2 : 2 ≤ N) {x : Fin N} (hx : x.val + 1 = N) :
    x + 1 = 0 := by
  ext
  have h1 : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Fin.val_zero, hx, Nat.mod_self]

private def q43 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) : Fin N :=
  if h1 : p.val ≤ pa then p
  else if h2 : p.val ≤ pb then ⟨p.val + (pc - pb), by rcases h with ⟨_, _, _⟩; omega⟩
  else if h3 : p.val ≤ pc then ⟨p.val - (pb - pa), by rcases h with ⟨_, _, _⟩; omega⟩
  else p

private def q44 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) : Fin N :=
  if h1 : p.val ≤ pa then p
  else if h2 : p.val ≤ pa + (pc - pb) then ⟨p.val + (pb - pa), by rcases h with ⟨_, _, _⟩; omega⟩
  else if h3 : p.val ≤ pc then ⟨p.val - (pc - pb), by rcases h with ⟨_, _, _⟩; omega⟩
  else p

private lemma q45 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (q43 pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pb then p.val + (pc - pb)
      else if p.val ≤ pc then p.val - (pb - pa)
      else p.val := by
  dsimp only [q43]; split_ifs <;> rfl

private lemma q46 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (q44 pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pa + (pc - pb) then p.val + (pb - pa)
      else if p.val ≤ pc then p.val - (pc - pb)
      else p.val := by
  dsimp only [q44]; split_ifs <;> rfl

def q47 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) : Perm (Fin N) where
  toFun := q43 pa pb pc h
  invFun := q44 pa pb pc h
  left_inv p := by
    rcases h with ⟨h1, h2, h3⟩
    ext
    rw [q46, q45]
    split_ifs <;> omega
  right_inv p := by
    rcases h with ⟨h1, h2, h3⟩
    ext
    rw [q45, q46]
    split_ifs <;> omega

private lemma q48 {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (q47 pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pb then p.val + (pc - pb)
      else if p.val ≤ pc then p.val - (pb - pa)
      else p.val :=
  q45 pa pb pc h p

private lemma q49 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : Perm (Fin N)} (hr : q18 r)
    {a b c : Fin N} (hab : q28 hr a < q28 hr b) (hbc : q28 hr b < q28 hr c) :
    let pa := (q28 hr a).val
    let pb := (q28 hr b).val
    let pc := (q28 hr c).val
    let h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hab, hbc, (q28 hr c).isLt⟩
    (q47 pa pb pc h * q28 hr) * (r * q35 a b c) * (q47 pa pb pc h * q28 hr)⁻¹ =
      finRotate N := by
  intro pa pb pc h
  have hpa : (q28 hr a).val = pa := rfl
  have hpb : (q28 hr b).val = pb := rfl
  have hpc : (q28 hr c).val = pc := rfl
  rcases h with ⟨hpab, hpbc, hpcN⟩
  set h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  have hane : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  have hbne : b ≠ c := fun e => by subst e; exact lt_irrefl _ hbc
  have hane' : a ≠ c := fun e => by subst e; exact lt_irrefl _ (lt_trans hab hbc)
  set f := q47 pa pb pc h
  set q := f * q28 hr
  apply Perm.ext
  intro k
  obtain ⟨x, rfl⟩ : ∃ x : Fin N, q x = k := ⟨q⁻¹ k, by simp⟩
  rw [Perm.mul_apply, Perm.mul_apply]
  have hqq : q⁻¹ (q x) = x := by simp
  rw [hqq, finRotate_apply]
  change f (q28 hr (r (q35 a b c x))) = f (q28 hr x) + 1
  by_cases hxa : x = a
  · subst hxa
    rw [q36 hane hane', q32 hr]
    have hpb1 : (q28 hr b + 1).val = pb + 1 := q41 hN (by omega)
    ext
    have hf1 : (f (q28 hr b + 1)).val = pa + 1 := by
      dsimp only [f]; rw [q48]; split_ifs <;> omega
    have hf2 : (f (q28 hr x)).val = pa := by
      dsimp only [f]; rw [q48]; split_ifs <;> omega
    rw [hf1, q41 hN (by omega), hf2]
  · by_cases hxb : x = b
    · subst hxb
      rw [q37 hbne hane', q32 hr]
      have hf2 : (f (q28 hr x)).val = pc := by
        dsimp only [f]; rw [q48]; split_ifs <;> omega
      by_cases hpc1 : pc + 1 = N
      · have hadd0 : q28 hr c + 1 = 0 := q42 hN (by omega)
        have hf1 : (f (q28 hr c + 1)).val = 0 := by
          rw [hadd0]; dsimp only [f]; rw [q48, Fin.val_zero]; split_ifs <;> omega
        have hf2_last : (f (q28 hr x)).val + 1 = N := by omega
        ext; rw [hf1, q42 hN hf2_last, Fin.val_zero]
      · have hval1 : (q28 hr c + 1).val = pc + 1 := q41 hN (by omega)
        have hf1 : (f (q28 hr c + 1)).val = pc + 1 := by
          dsimp only [f]; rw [q48]; split_ifs <;> omega
        ext; rw [hf1, q41 hN (by omega), hf2]
    · by_cases hxc : x = c
      · subst hxc
        rw [q38, q32 hr]
        have hval1 : (q28 hr a + 1).val = pa + 1 := q41 hN (by omega)
        have hf1 : (f (q28 hr a + 1)).val = pa + 1 + (pc - pb) := by
          dsimp only [f]; rw [q48]; split_ifs <;> omega
        have hf2 : (f (q28 hr x)).val = pa + (pc - pb) := by
          dsimp only [f]; rw [q48]; split_ifs <;> omega
        ext; rw [hf1, q41 hN (by omega), hf2]; omega
      · rw [q39 hxa hxb hxc, q32 hr]
        have hne_pa : (q28 hr x).val ≠ pa := fun he => hxa ((q28 hr).injective (Fin.ext he))
        have hne_pb : (q28 hr x).val ≠ pb := fun he => hxb ((q28 hr).injective (Fin.ext he))
        have hne_pc : (q28 hr x).val ≠ pc := fun he => hxc ((q28 hr).injective (Fin.ext he))
        by_cases hlast : (q28 hr x).val + 1 = N
        · have hadd0 : q28 hr x + 1 = 0 := q42 hN hlast
          have hf1 : (f (q28 hr x + 1)).val = 0 := by
            rw [hadd0]; dsimp only [f]; rw [q48, Fin.val_zero]; split_ifs <;> omega
          have hf2_last : (f (q28 hr x)).val + 1 = N := by
            dsimp only [f]; rw [q48]; split_ifs <;> omega
          ext; rw [hf1, q42 hN hf2_last, Fin.val_zero]
        · have hltN : (q28 hr x).val + 1 < N := by omega
          have hval1 : (q28 hr x + 1).val = (q28 hr x).val + 1 := q41 hN hltN
          have hf1 : (f (q28 hr x + 1)).val = (f (q28 hr x)).val + 1 := by
            dsimp only [f]; rw [q48, q48]; split_ifs <;> omega
          have hflt : (f (q28 hr x)).val + 1 < N := by
            have := (f (q28 hr x + 1)).isLt; omega
          ext; rw [hf1, q41 hN hflt]

/-! ### Part 4A: Orbits, cycle distances, splitting and merging -/

private lemma q50 {N : ℕ} [NeZero N] {r₁ r₂ : Perm (Fin N)} (hr₁ : q18 r₁)
    (hr₂ : q18 r₂) (h : r₁ = r₂) : q28 hr₁ = q28 hr₂ := by
  subst h; rfl

private lemma q51 {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r q : Perm (Fin N)} (hr : q18 r) (hq : q * r * q⁻¹ = finRotate N)
    (hq0 : q 0 = 0) : q28 hr = q := by
  have hp : q18 (q * r * q⁻¹) := by rw [hq]; exact q24 N hN
  have h1 : q28 hp = q28 hr * q⁻¹ := q34 hr hp hq0
  have h2 : q28 hp = 1 := by
    rw [q50 hp (q24 N hN) hq, q33 hN]
  rw [h2] at h1
  calc q28 hr = (q28 hr * q⁻¹) * q := by group
    _ = 1 * q := by rw [← h1]
    _ = q := one_mul q

private lemma q52 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : Perm (Fin N)}
    (hr : q18 r) {a b c : Fin N} (hab : q28 hr a < q28 hr b) (hbc : q28 hr b < q28 hr c) :
    let pa := (q28 hr a).val
    let pb := (q28 hr b).val
    let pc := (q28 hr c).val
    let h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hab, hbc, (q28 hr c).isLt⟩
    ∃ hr' : q18 (r * q35 a b c),
      q28 hr' = q47 pa pb pc h * q28 hr := by
  intro pa pb pc h
  set f := q47 pa pb pc h
  set q := f * q28 hr
  have hconj : q * (r * q35 a b c) * q⁻¹ = finRotate N :=
    q49 hN hr hab hbc
  have hr' : q18 (r * q35 a b c) := q25 hN hconj
  have hq0 : q 0 = 0 := by
    rw [Perm.mul_apply, q30]
    ext
    dsimp only [f]
    rw [q48, Fin.val_zero]
    split_ifs <;> omega
  exact ⟨hr', q51 hN hr' hconj hq0⟩

section ClassicalOrbits
open Classical

def q53 {N : ℕ} (s : Perm (Fin N)) (x : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (s.SameCycle x)

private lemma q54 {N : ℕ} {s : Perm (Fin N)} {x y : Fin N} :
    y ∈ q53 s x ↔ s.SameCycle x y := by
  simp [q53]

private lemma q55 {N : ℕ} (s : Perm (Fin N)) (x : Fin N) :
    x ∈ q53 s x :=
  q54.mpr (Perm.SameCycle.refl s x)

private lemma q56 {N : ℕ} {s : Perm (Fin N)} {x y : Fin N} :
    q53 s x = q53 s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have hx : x ∈ q53 s y := by rw [← h]; exact q55 s x
    exact (q54.mp hx).symm
  · intro h
    ext z
    simp only [q54]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

noncomputable def q57 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (s : Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∀ y, s.SameCycle x y → q28 hr x ≤ q28 hr y)

noncomputable def q58 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (s : Perm (Fin N)) (x : Fin N) : Fin N :=
  (q28 hr).symm (((q53 s x).image (q28 hr)).min'
    (Finset.Nonempty.image ⟨x, q55 s x⟩ (q28 hr)))

private lemma q59 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (s : Perm (Fin N)) (x : Fin N) : q58 hr s x ∈ q53 s x := by
  have hmem := Finset.min'_mem ((q53 s x).image (q28 hr))
    (Finset.Nonempty.image ⟨x, q55 s x⟩ (q28 hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
  have heq : q58 hr s x = y := by
    apply (q28 hr).injective
    dsimp only [q58]
    rw [Equiv.apply_symm_apply, hy_eq]
  rwa [heq]

private lemma q60 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (s : Perm (Fin N)) (x : Fin N) : s.SameCycle x (q58 hr s x) :=
  q54.mp (q59 hr s x)

private lemma q61 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {s : Perm (Fin N)} {x y : Fin N} (h : s.SameCycle x y) :
    q28 hr (q58 hr s x) ≤ q28 hr y := by
  dsimp only [q58]
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (q54.mpr h))

private lemma q62 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (s : Perm (Fin N)) (x : Fin N) : q58 hr s x ∈ q57 hr s := by
  simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y hy
  exact q61 hr ((q60 hr s x).trans hy)

private lemma q63 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {s : Perm (Fin N)} {x m : Fin N} (hm : m ∈ q57 hr s) (hxm : s.SameCycle x m) :
    q58 hr s x = m := by
  simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  apply (q28 hr).injective
  exact le_antisymm (q61 hr hxm)
    (hm (q58 hr s x) (hxm.symm.trans (q60 hr s x)))

private lemma q64 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {s : Perm (Fin N)} {m : Fin N} : m ∈ q57 hr s ↔ q58 hr s m = m :=
  ⟨fun hm => q63 hr hm (Perm.SameCycle.refl s m),
   fun h => by rw [← h]; exact q62 hr s m⟩

private lemma q65 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {s : Perm (Fin N)} {x y : Fin N} : q58 hr s x = q58 hr s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have h1 := q60 hr s x
    have h2 := q60 hr s y
    rw [h] at h1
    exact h1.trans h2.symm
  · intro h
    exact q63 hr (q62 hr s y)
      (h.trans (q60 hr s y))

private lemma q66 {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : q18 r)
    (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) (x : Fin N) :
    q58 hp (p * s * p⁻¹) (p x) = p (q58 hr s x) := by
  have hpos : ∀ z, q28 hp (p z) = q28 hr z := fun z => by
    rw [q34 hr hp hp0, Perm.mul_apply]; simp
  have hm : p (q58 hr s x) ∈ q57 hp (p * s * p⁻¹) := by
    simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    obtain ⟨w, rfl⟩ : ∃ w, p w = y := ⟨p⁻¹ y, by simp⟩
    have hsw : s.SameCycle (q58 hr s x) w := by
      have := Perm.sameCycle_conj.mp hy
      simpa using this
    rw [hpos, hpos]
    exact q61 hr ((q60 hr s x).trans hsw)
  exact q63 hp hm ((q60 hr s x).conj)

private lemma q67 {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : q18 r)
    (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) :
    q57 hp (p * s * p⁻¹) = (q57 hr s).image p := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
    refine Finset.mem_image.mpr ⟨q58 hr s x, q62 hr s x, ?_⟩
    rw [← q66 hr hp hp0 s x, q63 hp hy (Perm.SameCycle.refl _ _)]
  · intro hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    rw [q64] at hm ⊢
    rw [q66 hr hp hp0 s m, hm]

private lemma q68 {N : ℕ} [NeZero N] {r : Perm (Fin N)}
    (hr : q18 r) (s : Perm (Fin N)) :
    q19 s = (q57 hr s).card := by
  set O : Finset (Finset (Fin N)) := Finset.univ.image (q53 s)
  have hO_mins : O.card = (q57 hr s).card := by
    symm
    refine Finset.card_bij (fun m _ => q53 s m) ?_ ?_ ?_
    · intro m _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    · intro m₁ hm₁ m₂ hm₂ h
      rw [q56] at h
      rw [← q63 hr hm₁ (Perm.SameCycle.refl s m₁),
        q63 hr hm₂ h]
    · intro S hS
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨q58 hr s x, q62 hr s x,
        q56.mpr (q60 hr s x).symm⟩
  set A : Finset (Finset (Fin N)) := (Finset.univ \ s.support).image (fun x => ({x} : Finset (Fin N)))
  set B : Finset (Finset (Fin N)) := s.cycleFactorsFinset.image Perm.support
  have hO_eq : O = A ∪ B := by
    ext S
    simp only [O, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Perm.mem_support, ne_eq]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : s x = x
      · left
        refine ⟨x, fun hne => hne hx, ?_⟩
        ext y
        simp only [Finset.mem_singleton, q54]
        exact ⟨fun hy => by rw [hy], fun h => (h.eq_of_left hx).symm⟩
      · right
        refine ⟨s.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hx), ?_⟩
        ext y
        rw [Perm.mem_support_cycleOf_iff' hx, q54]
    · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨x, ?_⟩
        ext y
        simp only [Finset.mem_singleton, q54]
        exact ⟨fun h => (h.eq_of_left (not_not.mp hx)).symm, fun hy => by rw [hy]⟩
      · have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).left
        obtain ⟨a, ha⟩ := hcyc.nonempty_support
        have hc_eq : c = s.cycleOf a := Perm.cycle_is_cycleOf ha hc
        have hsa : s a ≠ a := by
          have : a ∈ s.support := Perm.support_cycleOf_le s a (hc_eq ▸ ha)
          exact Perm.mem_support.mp this
        refine ⟨a, ?_⟩
        ext y
        rw [q54, hc_eq, Perm.mem_support_cycleOf_iff' hsa]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hSA
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hSB
    have h2 : 2 ≤ c.support.card := (Perm.mem_cycleFactorsFinset_iff.mp hc).left.two_le_card_support
    rw [hce, Finset.card_singleton] at h2
    omega
  have hA : A.card = (Finset.univ \ s.support).card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hB : B.card = s.cycleFactorsFinset.card := by
    refine Finset.card_image_of_injOn ?_
    intro c₁ hc₁ c₂ hc₂ hsup
    obtain ⟨a, ha₁⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).left.nonempty_support
    have ha₂ : a ∈ c₂.support := hsup ▸ ha₁
    rw [Perm.cycle_is_cycleOf ha₁ hc₁, Perm.cycle_is_cycleOf ha₂ hc₂]
  rw [← hO_mins, hO_eq, Finset.card_union_of_disjoint hdisj, hA, hB]
  rfl

private lemma q69 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    ∃ k : ℕ, 0 < k ∧ (s ^ k) u = u := by
  obtain ⟨k, hk, _, hku⟩ := (Perm.SameCycle.refl s u).exists_pow_eq
  exact ⟨k, hk, hku⟩

noncomputable def q70 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) : ℕ :=
  Nat.find (q69 s u)

private lemma q71 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) : 0 < q70 s u :=
  (Nat.find_spec (q69 s u)).1

private lemma q72 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    (s ^ q70 s u) u = u :=
  (Nat.find_spec (q69 s u)).2

private lemma q73 {N : ℕ} {s : Perm (Fin N)} {u : Fin N} {k : ℕ}
    (hk : 0 < k) (hku : (s ^ k) u = u) : q70 s u ≤ k :=
  Nat.find_le ⟨hk, hku⟩

private lemma q74 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) (q r : ℕ) :
    (s ^ (q * q70 s u + r)) u = (s ^ r) u := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_assoc, add_comm (q70 s u) r, ← add_assoc, pow_add,
      Perm.mul_apply, q72, ih]

private lemma q75 {N : ℕ} (s : Perm (Fin N)) (u y : Fin N) :
    s.SameCycle u y ↔ ∃ k : ℕ, k < q70 s u ∧ (s ^ k) u = y := by
  constructor
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    refine ⟨m % q70 s u, Nat.mod_lt _ (q71 s u), ?_⟩
    have hdiv := Nat.div_add_mod m (q70 s u)
    rw [mul_comm] at hdiv
    conv_rhs => rw [← hm, ← hdiv, q74]
  · rintro ⟨k, _, rfl⟩
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s u)

private lemma q76 {N : ℕ} {s : Perm (Fin N)} {u : Fin N}
    {k₁ k₂ : ℕ} (hk₁ : k₁ < q70 s u) (hk₂ : k₂ < q70 s u)
    (heq : (s ^ k₁) u = (s ^ k₂) u) : k₁ = k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ heq.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hdiff : (s ^ (k₂ - k₁)) u = u := by
      apply (s ^ k₁).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    have hle_ord := q73 (Nat.sub_pos_of_lt hlt) hdiff
    omega

noncomputable def q77 {N : ℕ} (s : Perm (Fin N)) (u y : Fin N) : ℕ :=
  if h : s.SameCycle u y then Nat.find ((q75 s u y).mp h) else 0

private lemma q78 {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    q77 s u y < q70 s u := by
  dsimp only [q77]
  rw [dif_pos h]
  exact (Nat.find_spec ((q75 s u y).mp h)).1

private lemma q79 {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    (s ^ q77 s u y) u = y := by
  dsimp only [q77]
  rw [dif_pos h]
  exact (Nat.find_spec ((q75 s u y).mp h)).2

private lemma q80 {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} {k : ℕ}
    (hk : k < q70 s u) (hpow : (s ^ k) u = y) : q77 s u y = k := by
  have h : s.SameCycle u y := (q75 s u y).mpr ⟨k, hk, hpow⟩
  exact q76 (q78 h) hk (by rw [q79 h, hpow])

private lemma q81 {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    q77 s u u = 0 :=
  q80 (q71 s u) rfl

private lemma q82 {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    0 < q77 s u y ↔ y ≠ u := by
  constructor
  · intro hp he
    subst he
    rw [q81] at hp
    omega
  · intro hne
    by_contra hz
    have h0 : q77 s u y = 0 := by omega
    have := q79 h
    rw [h0, pow_zero, Perm.one_apply] at this
    exact hne this.symm

private lemma q83 {N : ℕ} {s : Perm (Fin N)} {u v : Fin N} (h : s.SameCycle u v) :
    q70 s v = q70 s u := by
  have h1 : (s ^ q70 s u) v = v := by
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [← hm, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, q72]
  have h2 : (s ^ q70 s v) u = u := by
    obtain ⟨m, _, _, hm⟩ := h.symm.exists_pow_eq
    rw [← hm, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, q72]
  exact le_antisymm (q73 (q71 s u) h1) (q73 (q71 s v) h2)

noncomputable def q84 {N : ℕ} (s : Perm (Fin N)) (u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun y => s.SameCycle u y ∧ 0 < q77 s u y ∧ q77 s u y < q77 s u v)

private lemma q85 {N : ℕ} {s : Perm (Fin N)} {u v y : Fin N} :
    y ∈ q84 s u v ↔ s.SameCycle u y ∧ 0 < q77 s u y ∧ q77 s u y < q77 s u v := by
  simp [q84]

private lemma q86 {N : ℕ} {s : Perm (Fin N)} {u a y : Fin N}
    (ha : s.SameCycle u a) (hy : s.SameCycle u y) (hle : q77 s u a ≤ q77 s u y) :
    q77 s a y = q77 s u y - q77 s u a := by
  have hlt : q77 s u y - q77 s u a < q70 s a := by
    rw [q83 ha]
    have := q78 hy
    omega
  apply q80 hlt
  have hsum := congrArg (s ^ (q77 s u y - q77 s u a)) (q79 ha)
  rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, q79 hy] at hsum
  exact hsum.symm

private lemma q87 {N : ℕ} (s' : Perm (Fin N)) (a : Fin N) (L : ℕ) (hL : 0 < L)
    (f : ℕ → Fin N) (hf0 : f 0 = a)
    (hstep : ∀ k < L, s' (f k) = if k + 1 < L then f (k + 1) else a) :
    (∀ k < L, (s' ^ k) a = f k) ∧ (s' ^ L) a = a ∧ q53 s' a = (Finset.range L).image f := by
  have hpow : ∀ k < L, (s' ^ k) a = f k := by
    intro k hk
    induction k with
    | zero => simpa using hf0.symm
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), hstep k (by omega)]
      simp [hk]
  have hLpow : (s' ^ L) a = a := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
    subst hm
    rw [pow_succ', Perm.mul_apply, hpow m (Nat.lt_succ_self m), hstep m (Nat.lt_succ_self m)]
    simp
  have hmul : ∀ q r : ℕ, (s' ^ (q * L + r)) a = (s' ^ r) a := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_assoc, add_comm L r, ← add_assoc, pow_add, Perm.mul_apply, hLpow, ih]
  refine ⟨hpow, hLpow, ?_⟩
  ext y
  simp only [q54, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    obtain ⟨m, _, _, hm⟩ := hy.exists_pow_eq
    refine ⟨m % L, Nat.mod_lt _ hL, ?_⟩
    have hdiv := Nat.div_add_mod m L
    rw [mul_comm] at hdiv
    rw [← hpow (m % L) (Nat.mod_lt _ hL), ← hmul (m / L) (m % L), hdiv, hm]
  · rintro ⟨k, hk, rfl⟩
    rw [← hpow k hk]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s' a)

private lemma q88 {N : ℕ} {s' : Perm (Fin N)} {a : Fin N} {L : ℕ} (hL : 0 < L)
    {f : ℕ → Fin N} (hf0 : f 0 = a)
    (hstep : ∀ k < L, s' (f k) = if k + 1 < L then f (k + 1) else a)
    (hinj : ∀ j k, j < L → k < L → f j = f k → j = k) :
    q53 s' a = (Finset.range L).image f ∧ q70 s' a = L ∧
      ∀ k < L, q77 s' a (f k) = k := by
  obtain ⟨hpow, hLpow, hset⟩ := q87 s' a L hL f hf0 hstep
  have hlen : q70 s' a = L := by
    refine le_antisymm (q73 hL hLpow) ?_
    by_contra hlt
    have hlt' : q70 s' a < L := by omega
    have heq := hpow (q70 s' a) hlt'
    have h_eq : f (q70 s' a) = f 0 := heq.symm.trans ((q72 s' a).trans hf0.symm)
    have := hinj (q70 s' a) 0 hlt' hL h_eq
    have := q71 s' a
    omega
  refine ⟨hset, hlen, fun k hk => q80 (by rw [hlen]; exact hk) (hpow k hk)⟩

private lemma q89 {N : ℕ} {s s' : Perm (Fin N)} {x : Fin N}
    (heq : ∀ y ∈ q53 s x, s' y = s y) :
    q53 s' x = q53 s x := by
  have hpow : ∀ k : ℕ, (s' ^ k) x = (s ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact heq _ (q54.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s x)))
  ext y
  simp only [q54]
  constructor
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [hpow m] at hm
    rw [← hm]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s x)
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [← hpow m] at hm
    rw [← hm]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s' x)

private lemma q90 {N : ℕ} (s : Perm (Fin N)) {c c' τ : Fin N}
    (hcτ : s.SameCycle c τ) (hc' : c' ∈ q84 s c τ) :
    let s' := s * q35 c τ c'
    let ord := q70 s c
    let d' := q77 s c c'
    let dτ := q77 s c τ
    (0 < d' ∧ d' < dτ ∧ dτ < ord) ∧
    (q53 s' c = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (q77 s c y = 0 ∨ dτ < q77 s c y))) ∧
    (q53 s' τ = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (q77 s c y = dτ ∨ (d' < q77 s c y ∧ q77 s c y < dτ)))) ∧
    (q53 s' c' = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (q77 s c y = d' ∨ (0 < q77 s c y ∧ q77 s c y < d')))) ∧
    (∀ x, ¬ s.SameCycle c x → q53 s' x = q53 s x) := by
  intro s' ord d' dτ
  obtain ⟨hc'sc, hd'_pos_raw, hd'_lt_raw⟩ := q85.mp hc'
  have hd'_pos : 0 < d' := hd'_pos_raw
  have hd'_lt : d' < dτ := hd'_lt_raw
  have hdτ_lt : dτ < ord := q78 hcτ
  have hne_cc' : c ≠ c' := fun e => by
    have : d' = 0 := by dsimp only [d']; rw [← e, q81]
    omega
  have hne_c'τ : c' ≠ τ := fun e => by
    have : d' = dτ := by dsimp only [d', dτ]; rw [e]
    omega
  have hne_cτ : c ≠ τ := fun e => by
    have : dτ = 0 := by dsimp only [dτ]; rw [← e, q81]
    omega
  have hdisj_x : ∀ y, s.SameCycle c y → q77 s c y ≠ 0 → q77 s c y ≠ d' →
      q77 s c y ≠ dτ → y ≠ c ∧ y ≠ τ ∧ y ≠ c' := by
    intro y _ h0 hd1 hd2
    refine ⟨fun e => h0 (e ▸ q81 s c),
      fun e => hd2 (e ▸ rfl),
      fun e => hd1 (e ▸ rfl)⟩
  have hstep_s : ∀ k, k < ord → s ((s ^ k) c) = if k + 1 < ord then (s ^ (k + 1)) c else c := by
    intro k hk
    rw [← Perm.mul_apply, ← pow_succ']
    by_cases h1 : k + 1 < ord
    · rw [if_pos h1]
    · have hkord : k + 1 = ord := by omega
      rw [if_neg h1, hkord, q72]
  -- Cycle 1: containing c
  let f₁ : ℕ → Fin N := fun k => if k = 0 then c else (s ^ (dτ + k)) c
  have hf₁ : q53 s' c = (Finset.range (ord - dτ)).image f₁ := by
    refine (q87 s' c (ord - dτ) (by omega) f₁ (by simp [f₁]) ?_).2.2
    intro k hk
    dsimp only [f₁, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, q36 hne_cτ hne_cc']
      have hpowτ : (s ^ dτ) c = τ := q79 hcτ
      rw [← hpowτ, hstep_s dτ hdτ_lt]
      by_cases h1 : dτ + 1 < ord
      · rw [if_pos h1, if_pos (by omega : 0 + 1 < ord - dτ), if_neg (by omega : (0 + 1 : ℕ) ≠ 0)]
      · have : ¬ (0 + 1 < ord - dτ) := by omega
        rw [if_neg h1, if_neg this]
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ (dτ + k)) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : q77 s c ((s ^ (dτ + k)) c) = dτ + k :=
        q80 (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [q39 h1 h2 h3, hstep_s (dτ + k) (by omega)]
      by_cases h4 : dτ + k + 1 < ord
      · rw [if_pos h4, if_pos (by omega : k + 1 < ord - dτ), if_neg (by omega : k + 1 ≠ 0), add_assoc]
      · rw [if_neg h4, if_neg (by omega : ¬ (k + 1 < ord - dτ))]
  -- Cycle 2: containing τ
  let f₂ : ℕ → Fin N := fun k => if k = 0 then τ else (s ^ (d' + k)) c
  have hf₂ : q53 s' τ = (Finset.range (dτ - d')).image f₂ := by
    refine (q87 s' τ (dτ - d') (by omega) f₂ (by simp [f₂]) ?_).2.2
    intro k hk
    dsimp only [f₂, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, q37 hne_c'τ.symm hne_cc']
      have hpowc' : (s ^ d') c = c' := q79 hc'sc
      rw [← hpowc', ← Perm.mul_apply, ← pow_succ']
      by_cases h1 : 0 + 1 < dτ - d'
      · rw [if_pos h1, if_neg (by omega : (0 + 1 : ℕ) ≠ 0)]
      · have h1eq : d' + 1 = dτ := by omega
        rw [if_neg h1, h1eq, q79 hcτ]
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ (d' + k)) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : q77 s c ((s ^ (d' + k)) c) = d' + k :=
        q80 (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [q39 h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
      by_cases h4 : k + 1 < dτ - d'
      · rw [if_pos h4, if_neg (by omega : k + 1 ≠ 0), add_assoc]
      · have h4eq : d' + k + 1 = dτ := by omega
        rw [if_neg h4, h4eq, q79 hcτ]
  -- Cycle 3: containing c'
  let f₃ : ℕ → Fin N := fun k => if k = 0 then c' else (s ^ k) c
  have hf₃ : q53 s' c' = (Finset.range d').image f₃ := by
    refine (q87 s' c' d' hd'_pos f₃ (by simp [f₃]) ?_).2.2
    intro k hk
    dsimp only [f₃, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, q38]
      by_cases h1 : 0 + 1 < d'
      · rw [if_pos h1, if_neg (by omega), pow_one]
      · have h1eq : (1 : ℕ) = d' := by omega
        have hsc : (s ^ 1) c = c' := by
          have : (s ^ d') c = c' := q79 hc'sc
          rwa [← h1eq] at this
        rw [if_neg h1]
        simpa using hsc
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ k) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : q77 s c ((s ^ k) c) = k := q80 (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [q39 h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
      by_cases h4 : k + 1 < d'
      · rw [if_pos h4, if_neg (by omega : k + 1 ≠ 0)]
      · have h4eq : k + 1 = d' := by omega
        rw [if_neg h4, h4eq, q79 hc'sc]
  refine ⟨⟨hd'_pos, hd'_lt, hdτ_lt⟩, ?_, ?_, ?_, ?_⟩
  · ext y
    rw [hf₁, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simp [f₁, Perm.SameCycle.refl]
        · simp only [f₁, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₁, q81]
        · right
          simp only [f₁, hk0, ↓reduceIte]
          have hdk : q77 s c ((s ^ (dτ + k)) c) = dτ + k := q80 (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, hcases⟩
      rcases hcases with h0 | hgt
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f₁, ↓reduceIte]
        have := q79 hy
        rwa [h0, pow_zero, Perm.one_apply] at this
      · refine ⟨q77 s c y - dτ, Finset.mem_range.mpr (by have := q78 hy; change _ < ord at this; omega), ?_⟩
        have hpos : q77 s c y - dτ ≠ 0 := by omega
        simp only [f₁, hpos, ↓reduceIte, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact q79 hy
  · ext y
    rw [hf₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simpa [f₂] using hcτ
        · simp only [f₂, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₂]; rfl
        · right
          simp only [f₂, hk0, ↓reduceIte]
          have hdk : q77 s c ((s ^ (d' + k)) c) = d' + k := q80 (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, heq | ⟨hlt1, hlt2⟩⟩
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f₂, ↓reduceIte]
        have hτ_eq : (s ^ dτ) c = τ := q79 hcτ
        rw [← q79 hy, heq, hτ_eq]
      · refine ⟨q77 s c y - d', Finset.mem_range.mpr (by omega), ?_⟩
        have hpos : q77 s c y - d' ≠ 0 := by omega
        simp only [f₂, hpos, ↓reduceIte, Nat.add_sub_cancel' (le_of_lt hlt1)]
        exact q79 hy
  · ext y
    rw [hf₃, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simpa [f₃] using hc'sc
        · simp only [f₃, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₃]; rfl
        · right
          simp only [f₃, hk0, ↓reduceIte]
          have hdk : q77 s c ((s ^ k) c) = k := q80 (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, heq | ⟨hlt1, hlt2⟩⟩
      · refine ⟨0, Finset.mem_range.mpr hd'_pos, ?_⟩
        simp only [f₃, ↓reduceIte]
        have hc'_eq : (s ^ d') c = c' := q79 hc'sc
        rw [← q79 hy, heq, hc'_eq]
      · refine ⟨q77 s c y, Finset.mem_range.mpr hlt2, ?_⟩
        have hpos : q77 s c y ≠ 0 := by omega
        simp only [f₃, hpos, ↓reduceIte]
        exact q79 hy
  · intro x hncx
    refine q89 ?_
    intro y hy
    have hncy : ¬ s.SameCycle c y := fun h => hncx (h.trans (q54.mp hy).symm)
    have hya : y ≠ c := fun e => hncy (e ▸ Perm.SameCycle.refl s c)
    have hyb : y ≠ τ := fun e => hncy (e ▸ hcτ)
    have hyc : y ≠ c' := fun e => hncy (e ▸ hc'sc)
    dsimp only [s', Perm.mul_apply]
    rw [q39 hya hyb hyc]

private lemma q91 {N : ℕ} (s : Perm (Fin N)) {a b c : Fin N}
    (hab : ¬ s.SameCycle a b) (hbc : ¬ s.SameCycle b c) (hac : ¬ s.SameCycle a c) :
    let s' := s * q35 a b c
    q53 s' a = q53 s a ∪ q53 s b ∪ q53 s c ∧
    q84 s' a c = q53 s b ∪ (q53 s c).erase c ∧
    (∀ x, ¬ s.SameCycle a x → ¬ s.SameCycle b x → ¬ s.SameCycle c x → q53 s' x = q53 s x) := by
  intro s'
  have hne_ab : a ≠ b := fun e => hab (by subst e; exact Perm.SameCycle.refl s a)
  have hne_bc : b ≠ c := fun e => hbc (by subst e; exact Perm.SameCycle.refl s b)
  have hne_ac : a ≠ c := fun e => hac (by subst e; exact Perm.SameCycle.refl s a)
  set oa := q70 s a
  set ob := q70 s b
  set oc := q70 s c
  have hoa : 0 < oa := q71 s a
  have hob : 0 < ob := q71 s b
  have hoc : 0 < oc := q71 s c
  let f : ℕ → Fin N := fun k =>
    if k < ob then (if k = 0 then a else (s ^ k) b)
    else if k < ob + oc then (if k = ob then b else (s ^ (k - ob)) c)
    else if k = ob + oc then c else (s ^ (k - (ob + oc))) a
  have hmem_a : ∀ j, (s ^ j) a ∈ q53 s a := fun j =>
    q54.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s a))
  have hmem_b : ∀ j, (s ^ j) b ∈ q53 s b := fun j =>
    q54.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s b))
  have hmem_c : ∀ j, (s ^ j) c ∈ q53 s c := fun j =>
    q54.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c))
  have hnot_in_b : ∀ j, 0 < j → j < ob →
      (s ^ j) b ≠ a ∧ (s ^ j) b ≠ b ∧ (s ^ j) b ≠ c := by
    intro j hj1 hj2
    have hsb := q54.mp (hmem_b j)
    refine ⟨fun e => hab (by rw [← e]; exact hsb.symm),
      fun e => ?_,
      fun e => hbc (by rw [← e]; exact hsb)⟩
    have := q80 hj2 e
    rw [q81] at this; omega
  have hnot_in_c : ∀ j, 0 < j → j < oc →
      (s ^ j) c ≠ a ∧ (s ^ j) c ≠ b ∧ (s ^ j) c ≠ c := by
    intro j hj1 hj2
    have hsc := q54.mp (hmem_c j)
    refine ⟨fun e => hac (by rw [← e]; exact hsc.symm),
      fun e => hbc (by rw [← e]; exact hsc.symm),
      fun e => ?_⟩
    have := q80 hj2 e
    rw [q81] at this; omega
  have hnot_in_a : ∀ j, 0 < j → j < oa →
      (s ^ j) a ≠ a ∧ (s ^ j) a ≠ b ∧ (s ^ j) a ≠ c := by
    intro j hj1 hj2
    have hsa := q54.mp (hmem_a j)
    refine ⟨fun e => ?_,
      fun e => hab (by rw [← e]; exact hsa),
      fun e => hac (by rw [← e]; exact hsa)⟩
    have := q80 hj2 e
    rw [q81] at this; omega
  have hstep : ∀ k < ob + oc + oa,
      s' (f k) = if k + 1 < ob + oc + oa then f (k + 1) else a := by
    intro k hk
    dsimp only [f, s', Perm.mul_apply]
    by_cases hk1 : k < ob
    · rw [if_pos hk1]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, q36 hne_ab hne_ac]
        have hltL : 0 + 1 < ob + oc + oa := by omega
        rw [if_pos hltL]
        by_cases hob1 : 1 < ob
        · simp [hob1]
        · have heq : ob = 1 := by omega
          simp only [heq, lt_self_iff_false, ↓reduceIte, zero_add,
            show (1 : ℕ) < 1 + oc by omega, ↓reduceIte]
          have : (s ^ 1) b = b := by rw [← heq]; exact q72 s b
          simpa using this
      · rw [if_neg hk0]
        obtain ⟨h1, h2, h3⟩ := hnot_in_b k (by omega) hk1
        rw [q39 h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
        have hltL : k + 1 < ob + oc + oa := by omega
        rw [if_pos hltL]
        by_cases hk1' : k + 1 < ob
        · simp [hk1']
        · have hkeq : k + 1 = ob := by omega
          rw [if_neg hk1', if_pos (by omega), if_pos hkeq, hkeq, q72]
    · rw [if_neg hk1]
      by_cases hk2 : k < ob + oc
      · rw [if_pos hk2]
        by_cases hkob : k = ob
        · subst hkob
          rw [if_pos rfl, q37 hne_bc hne_ac]
          have hltL : ob + 1 < ob + oc + oa := by omega
          rw [if_pos hltL, if_neg (by omega)]
          by_cases hoc1 : ob + 1 < ob + oc
          · rw [if_pos hoc1, if_neg (by omega), Nat.add_sub_cancel_left, pow_one]
          · have heq : oc = 1 := by omega
            rw [if_neg (by omega : ¬ (ob + 1 < ob + oc)), if_pos (by omega)]
            have : (s ^ 1) c = c := by rw [← heq]; exact q72 s c
            simpa using this
        · rw [if_neg hkob]
          obtain ⟨h1, h2, h3⟩ := hnot_in_c (k - ob) (by omega) (by omega)
          rw [q39 h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
          have hltL : k + 1 < ob + oc + oa := by omega
          rw [if_pos hltL, if_neg (by omega)]
          by_cases hk2' : k + 1 < ob + oc
          · rw [if_pos hk2', if_neg (by omega), show k + 1 - ob = k - ob + 1 by omega]
          · have heq : k - ob + 1 = oc := by omega
            rw [if_neg hk2', if_pos (by omega), heq, q72]
      · rw [if_neg hk2]
        by_cases hkobc : k = ob + oc
        · subst hkobc
          rw [if_pos rfl, q38]
          by_cases hltL : ob + oc + 1 < ob + oc + oa
          · rw [if_pos hltL, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp [show ob + oc + 1 - (ob + oc) = 1 by omega]
          · have heq : oa = 1 := by omega
            rw [if_neg hltL]
            have : (s ^ 1) a = a := by rw [← heq]; exact q72 s a
            simpa using this
        · rw [if_neg hkobc]
          obtain ⟨h1, h2, h3⟩ := hnot_in_a (k - (ob + oc)) (by omega) (by omega)
          rw [q39 h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
          by_cases hltL : k + 1 < ob + oc + oa
          · rw [if_pos hltL, if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show k + 1 - (ob + oc) = k - (ob + oc) + 1 by omega]
          · have heq : k - (ob + oc) + 1 = oa := by omega
            rw [if_neg hltL, heq, q72]
  have hf_mem : ∀ k, f k ∈ (if k < ob then if k = 0 then q53 s a else q53 s b
      else if k < ob + oc then if k = ob then q53 s b else q53 s c
      else if k = ob + oc then q53 s c else q53 s a) := by
    intro k
    dsimp only [f]
    by_cases h1 : k < ob
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : k = 0
      · rw [if_pos h2, if_pos h2]; exact q55 s a
      · rw [if_neg h2, if_neg h2]; exact hmem_b k
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k < ob + oc
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : k = ob
        · rw [if_pos h3, if_pos h3]; exact q55 s b
        · rw [if_neg h3, if_neg h3]; exact hmem_c _
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : k = ob + oc
        · rw [if_pos h3, if_pos h3]; exact q55 s c
        · rw [if_neg h3, if_neg h3]; exact hmem_a _
  have hinj : ∀ j k, j < ob + oc + oa → k < ob + oc + oa → f j = f k → j = k := by
    intro j k hj hk heq
    wlog hle : j ≤ k generalizing j k
    · exact (this k j hk hj heq.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      have hdisj_ab : ∀ x y, x ∈ q53 s a → y ∈ q53 s b → x ≠ y := fun x y hx hy e =>
        hab ((q54.mp hx).trans (e ▸ (q54.mp hy).symm))
      have hdisj_bc : ∀ x y, x ∈ q53 s b → y ∈ q53 s c → x ≠ y := fun x y hx hy e =>
        hbc ((q54.mp hx).trans (e ▸ (q54.mp hy).symm))
      have hdisj_ac : ∀ x y, x ∈ q53 s a → y ∈ q53 s c → x ≠ y := fun x y hx hy e =>
        hac ((q54.mp hx).trans (e ▸ (q54.mp hy).symm))
      by_cases hj1 : j < ob
      · by_cases hk1 : k < ob
        · dsimp only [f] at heq; rw [if_pos hj1, if_pos hk1] at heq
          by_cases hj0 : j = 0
          · subst hj0
            rw [if_pos rfl, if_neg (by omega)] at heq
            exact hdisj_ab a ((s ^ k) b) (q55 s a) (hmem_b k) heq
          · rw [if_neg hj0, if_neg (by omega)] at heq
            have := q76 hj1 hk1 heq
            omega
        · by_cases hk2 : k < ob + oc
          · dsimp only [f] at heq; rw [if_pos hj1, if_neg hk1, if_pos hk2] at heq
            by_cases hj0 : j = 0
            · rw [if_pos hj0] at heq
              by_cases hkob : k = ob
              · rw [if_pos hkob] at heq; exact hne_ab heq
              · rw [if_neg hkob] at heq; exact hdisj_ac a _ (q55 s a) (hmem_c _) heq
            · rw [if_neg hj0] at heq
              by_cases hkob : k = ob
              · rw [if_pos hkob] at heq
                have := q76 hj1 hob (by simpa using heq)
                omega
              · rw [if_neg hkob] at heq
                exact hdisj_bc _ _ (hmem_b j) (hmem_c _) heq
          · dsimp only [f] at heq; rw [if_pos hj1, if_neg hk1, if_neg hk2] at heq
            by_cases hj0 : j = 0
            · rw [if_pos hj0] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq; exact hne_ac heq
              · rw [if_neg hkobc] at heq
                have := q76 hoa (by omega) heq
                omega
            · rw [if_neg hj0] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq
                exact hdisj_bc _ c (hmem_b j) (q55 s c) heq
              · rw [if_neg hkobc] at heq
                exact hdisj_ab _ _ (hmem_a _) (hmem_b j) heq.symm
      · by_cases hj2 : j < ob + oc
        · by_cases hk2 : k < ob + oc
          · dsimp only [f] at heq
            rw [if_neg hj1, if_pos hj2, if_neg (by omega : ¬ k < ob), if_pos hk2] at heq
            by_cases hjob : j = ob
            · rw [if_pos hjob, if_neg (by omega)] at heq
              exact hdisj_bc b _ (q55 s b) (hmem_c _) heq
            · rw [if_neg hjob, if_neg (by omega)] at heq
              have := q76 (by omega : j - ob < oc) (by omega : k - ob < oc) heq
              omega
          · dsimp only [f] at heq
            rw [if_neg hj1, if_pos hj2, if_neg (by omega : ¬ k < ob), if_neg hk2] at heq
            by_cases hjob : j = ob
            · rw [if_pos hjob] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq; exact hne_bc heq
              · rw [if_neg hkobc] at heq; exact hdisj_ab _ b (hmem_a _) (q55 s b) heq.symm
            · rw [if_neg hjob] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq
                have := q76 (by omega : j - ob < oc) hoc (by simpa using heq)
                omega
              · rw [if_neg hkobc] at heq
                exact hdisj_ac _ _ (hmem_a _) (hmem_c _) heq.symm
        · dsimp only [f] at heq
          rw [if_neg hj1, if_neg hj2, if_neg (by omega : ¬ k < ob), if_neg (by omega : ¬ k < ob + oc)] at heq
          by_cases hjobc : j = ob + oc
          · rw [if_pos hjobc, if_neg (by omega)] at heq
            exact hdisj_ac _ c (hmem_a _) (q55 s c) heq.symm
          · rw [if_neg hjobc, if_neg (by omega)] at heq
            have := q76 (by omega : j - (ob + oc) < oa) (by omega : k - (ob + oc) < oa) heq
            omega
  have hf0 : f 0 = a := by simp [f, hob]
  obtain ⟨hset, hlen, hdist⟩ := q88 (by omega) hf0 hstep hinj
  have hfc : f (ob + oc) = c := by simp [f]
  have hfob : f ob = b := by
    dsimp only [f]; rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos rfl]
  have hdc : q77 s' a c = ob + oc := by rw [← hfc]; exact hdist (ob + oc) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    rw [hset, Finset.mem_image, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hm := hf_mem k
      split_ifs at hm
      · left; left; exact hm
      · left; right; exact hm
      · left; right; exact hm
      · right; exact hm
      · right; exact hm
      · left; left; exact hm
    · rintro ((hy | hy) | hy)
      · have hy' := q54.mp hy
        by_cases hya : y = a
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩; rw [hf0, hya]
        · have hpos := (q82 hy').mpr hya
          refine ⟨ob + oc + q77 s a y, Finset.mem_range.mpr (by have := q78 hy'; change _ < oa at this; omega), ?_⟩
          dsimp only [f]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show ob + oc + q77 s a y - (ob + oc) = q77 s a y by omega, q79 hy']
      · have hy' := q54.mp hy
        by_cases hyb : y = b
        · refine ⟨ob, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hfob, hyb]
        · have hpos := (q82 hy').mpr hyb
          have hlt := q78 hy'
          change q77 s b y < ob at hlt
          refine ⟨q77 s b y, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [f]
          rw [if_pos hlt, if_neg (by omega), q79 hy']
      · have hy' := q54.mp hy
        by_cases hyc : y = c
        · refine ⟨ob + oc, Finset.mem_range.mpr (by omega), ?_⟩; rw [hfc, hyc]
        · have hpos := (q82 hy').mpr hyc
          have hlt := q78 hy'
          change q77 s c y < oc at hlt
          refine ⟨ob + q77 s c y, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [f]
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
            Nat.add_sub_cancel_left, q79 hy']
  · ext y
    rw [q85, Finset.mem_union, Finset.mem_erase, hdc]
    constructor
    · rintro ⟨hy, hpos, hlt⟩
      have hy_img : y ∈ (Finset.range (ob + oc + oa)).image f := by
        rw [← hset]; exact q54.mpr hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy_img
      rw [Finset.mem_range] at hk
      rw [hdist k hk] at hpos hlt
      by_cases hk1 : k < ob
      · left; dsimp only [f]; rw [if_pos hk1, if_neg (by omega)]; exact hmem_b k
      · by_cases hkob : k = ob
        · left; subst hkob; dsimp only [f]; rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
          exact q55 s b
        · right
          dsimp only [f]; rw [if_neg hk1, if_pos hlt, if_neg hkob]
          refine ⟨fun e => ?_, hmem_c _⟩
          have hpow := q76 (by omega : k - ob < oc) hoc
            (by simpa [q72] using e)
          omega
    · rintro (hy | ⟨hyc, hy⟩)
      · have hy' := q54.mp hy
        by_cases hyb : y = b
        · rw [hyb, ← hfob, hdist ob (by omega)]
          exact ⟨q54.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
            hob, by omega⟩
        · have hpos := (q82 hy').mpr hyb
          have hlt := q78 hy'
          change q77 s b y < ob at hlt
          have hfy : f (q77 s b y) = y := by
            dsimp only [f]; rw [if_pos hlt, if_neg (by omega), q79 hy']
          rw [← hfy, hdist (q77 s b y) (by omega)]
          exact ⟨q54.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
            hpos, by omega⟩
      · have hy' := q54.mp hy
        have hpos := (q82 hy').mpr hyc
        have hlt := q78 hy'
        change q77 s c y < oc at hlt
        have hfy : f (ob + q77 s c y) = y := by
          dsimp only [f]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
            Nat.add_sub_cancel_left, q79 hy']
        rw [← hfy, hdist (ob + q77 s c y) (by omega)]
        exact ⟨q54.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
          by omega, by omega⟩
  · intro x hnax hnbx hncx
    refine q89 ?_
    intro y hy
    have hxy := q54.mp hy
    have hna : ¬ s.SameCycle a y := fun h => hnax (h.trans hxy.symm)
    have hnb : ¬ s.SameCycle b y := fun h => hnbx (h.trans hxy.symm)
    have hnc : ¬ s.SameCycle c y := fun h => hncx (h.trans hxy.symm)
    have hya : y ≠ a := fun e => hna (e ▸ Perm.SameCycle.refl s a)
    have hyb : y ≠ b := fun e => hnb (e ▸ Perm.SameCycle.refl s b)
    have hyc : y ≠ c := fun e => hnc (e ▸ Perm.SameCycle.refl s c)
    dsimp only [s', Perm.mul_apply]
    rw [q39 hya hyb hyc]

end ClassicalOrbits

/-! ### Part 4B: Chapuy forward and backward loops -/

section ClassicalChapuy
open Classical

private lemma q92 {N : ℕ} (p : Perm (Fin N)) (a b : Fin N) :
    p * Equiv.swap a b * p⁻¹ = Equiv.swap (p a) (p b) := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
  rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p x) = x by simp]
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.swap_apply_of_ne_of_ne (fun e => hxa (p.injective e)) (fun e => hxb (p.injective e))]

private lemma q93 {N : ℕ} (p : Perm (Fin N)) (a b c : Fin N) :
    p * q35 a b c * p⁻¹ = q35 (p a) (p b) (p c) := by
  dsimp only [q35]
  calc p * (Equiv.swap a b * Equiv.swap b c) * p⁻¹
      = (p * Equiv.swap a b * p⁻¹) * (p * Equiv.swap b c * p⁻¹) := by group
    _ = Equiv.swap (p a) (p b) * Equiv.swap (p b) (p c) := by rw [q92, q92]

private lemma q94 {N : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : Fin N}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) : q35 a₁ b₁ c₁ = q35 a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

private lemma q95 {N : ℕ} (p r : Perm (Fin N)) (m : ℕ) :
    (p * r * p⁻¹) ^ m = p * r ^ m * p⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', ih]; group

private lemma q96 {N : ℕ} (p s : Perm (Fin N)) (u : Fin N) :
    q70 (p * s * p⁻¹) (p u) = q70 s u := by
  have hiff : ∀ k, ((p * s * p⁻¹) ^ k) (p u) = p u ↔ (s ^ k) u = u := fun k => by
    rw [q95, Perm.mul_apply, Perm.mul_apply,
      show p⁻¹ (p u) = u by simp, p.injective.eq_iff]
  apply le_antisymm
  · exact q73 (q71 s u) ((hiff _).mpr (q72 s u))
  · exact q73 (q71 _ _) ((hiff _).mp (q72 _ _))

private lemma q97 {N : ℕ} (p s : Perm (Fin N)) (u y : Fin N) :
    q77 (p * s * p⁻¹) (p u) (p y) = q77 s u y := by
  by_cases h : s.SameCycle u y
  · have hlt : q77 s u y < q70 (p * s * p⁻¹) (p u) := by
      rw [q96]; exact q78 h
    apply q80 hlt
    rw [q95, Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p u) = u by simp, q79 h]
  · have h' : ¬ (p * s * p⁻¹).SameCycle (p u) (p y) := fun hc => by
      have := Perm.sameCycle_conj.mp hc
      simp only [show p⁻¹ (p u) = u by simp, show p⁻¹ (p y) = y by simp] at this
      exact h this
    dsimp only [q77]
    rw [dif_neg h, dif_neg h']

private lemma q98 {N : ℕ} (p s : Perm (Fin N)) (u v : Fin N) :
    q84 (p * s * p⁻¹) (p u) (p v) = (q84 s u v).image p := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
  simp only [q85, Finset.mem_image, p.injective.eq_iff, exists_eq_right,
    q97]
  constructor
  · rintro ⟨hsc, h1, h2⟩
    have := Perm.sameCycle_conj.mp hsc
    simp only [show p⁻¹ (p u) = u by simp, show p⁻¹ (p x) = x by simp] at this
    exact ⟨this, h1, h2⟩
  · rintro ⟨hsc, h1, h2⟩
    exact ⟨hsc.conj, h1, h2⟩

private lemma q99 {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : q18 r)
    (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) :
    q19 (p * s * p⁻¹) = q19 s := by
  rw [q68 hp, q68 hr,
    q67 hr hp hp0 s, Finset.card_image_of_injective _ p.injective]

noncomputable def q100 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (S : Finset (Fin N)) (hS : S.Nonempty) : Fin N :=
  (q28 hr).symm ((S.image (q28 hr)).min' (hS.image (q28 hr)))

private lemma q101 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) : q100 hr S hS ∈ S := by
  have hm := Finset.min'_mem (S.image (q28 hr)) (hS.image (q28 hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
  have heq : q100 hr S hS = y := (q28 hr).injective (by
    dsimp only [q100]; rw [Equiv.apply_symm_apply, hy_eq])
  rwa [heq]

private lemma q102 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {y : Fin N} (hy : y ∈ S) :
    q28 hr (q100 hr S hS) ≤ q28 hr y := by
  dsimp only [q100]; rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)

private lemma q103 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {m : Fin N} (hm : m ∈ S)
    (hle : ∀ y ∈ S, q28 hr m ≤ q28 hr y) : q100 hr S hS = m := by
  apply (q28 hr).injective
  exact le_antisymm (q102 hr hS hm) (hle _ (q101 hr hS))

private lemma q104 {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : q18 r)
    (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) {S S' : Finset (Fin N)}
    (hSeq : S' = S.image p) (hS : S.Nonempty) (hS' : S'.Nonempty) :
    q100 hp S' hS' = p (q100 hr S hS) := by
  subst hSeq
  have hpos : ∀ z, q28 hp (p z) = q28 hr z := fun z => by
    rw [q34 hr hp hp0, Perm.mul_apply]; simp
  refine q103 hp hS' (Finset.mem_image_of_mem p (q101 hr hS)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hpos, hpos]
  exact q102 hr hS hx

noncomputable def q105 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    (S : Finset (Fin N)) (hS : S.Nonempty) : Fin N :=
  (q28 hr).symm ((S.image (q28 hr)).max' (hS.image (q28 hr)))

private lemma q106 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) : q105 hr S hS ∈ S := by
  have hm := Finset.max'_mem (S.image (q28 hr)) (hS.image (q28 hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
  have heq : q105 hr S hS = y := (q28 hr).injective (by
    dsimp only [q105]; rw [Equiv.apply_symm_apply, hy_eq])
  rwa [heq]

private lemma q107 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {y : Fin N} (hy : y ∈ S) :
    q28 hr y ≤ q28 hr (q105 hr S hS) := by
  dsimp only [q105]; rw [Equiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)

private lemma q108 {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : q18 r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {m : Fin N} (hm : m ∈ S)
    (hge : ∀ y ∈ S, q28 hr y ≤ q28 hr m) : q105 hr S hS = m := by
  apply (q28 hr).injective
  exact le_antisymm (hge _ (q106 hr hS)) (q107 hr hS hm)

private lemma q109 {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : q18 r)
    (hp : q18 (p * r * p⁻¹)) (hp0 : p 0 = 0) {S S' : Finset (Fin N)}
    (hSeq : S' = S.image p) (hS : S.Nonempty) (hS' : S'.Nonempty) :
    q105 hp S' hS' = p (q105 hr S hS) := by
  subst hSeq
  have hpos : ∀ z, q28 hp (p z) = q28 hr z := fun z => by
    rw [q34 hr hp hp0, Perm.mul_apply]; simp
  refine q108 hp hS' (Finset.mem_image_of_mem p (q106 hr hS)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hpos, hpos]
  exact q107 hr hS hx

noncomputable def q110 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if hr : q18 r then
    let c := q58 hr s τ
    if _hτ : τ ≠ c then
      let S := (q84 s c τ).filter (fun u => q28 hr τ < q28 hr u)
      if hS : S.Nonempty then
        let c' := q100 hr S hS
        (r * q35 c τ c', s * q35 c τ c')
      else (r, s)
    else (r, s)
  else (r, s)

private lemma q111 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : q18 r) (hτ : τ ≠ q58 hr s τ)
    (hS : ((q84 s (q58 hr s τ) τ).filter (fun u => q28 hr τ < q28 hr u)).Nonempty) :
    let c := q58 hr s τ
    let S := (q84 s c τ).filter (fun u => q28 hr τ < q28 hr u)
    let c' := q100 hr S hS
    q110 r s τ = (r * q35 c τ c', s * q35 c τ c') := by
  dsimp only [q110]
  rw [dif_pos hr, dif_pos hτ, dif_pos hS]

private lemma q112 {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    q110 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (q110 r s τ).1 * p⁻¹, p * (q110 r s τ).2 * p⁻¹) := by
  by_cases hr : q18 r
  · have hp : q18 (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hc_eq : q58 hp (p * s * p⁻¹) (p τ) = p (q58 hr s τ) :=
      q66 hr hp hp0 s τ
    have hpos : ∀ z, q28 hp (p z) = q28 hr z := fun z => by
      rw [q34 hr hp hp0, Perm.mul_apply]; simp
    have hS_eq : (q84 (p * s * p⁻¹) (q58 hp (p * s * p⁻¹) (p τ)) (p τ)).filter
        (fun u => q28 hp (p τ) < q28 hp u) =
        ((q84 s (q58 hr s τ) τ).filter (fun u => q28 hr τ < q28 hr u)).image p := by
      rw [hc_eq, q98]
      ext y
      obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_image, p.injective.eq_iff, exists_eq_right, hpos]
    by_cases hτ : τ ≠ q58 hr s τ
    · have hτp : p τ ≠ q58 hp (p * s * p⁻¹) (p τ) := by
        rw [hc_eq]; exact fun e => hτ (p.injective e)
      set S := (q84 s (q58 hr s τ) τ).filter (fun u => q28 hr τ < q28 hr u)
      set Sp := (q84 (p * s * p⁻¹) (q58 hp (p * s * p⁻¹) (p τ)) (p τ)).filter
        (fun u => q28 hp (p τ) < q28 hp u)
      by_cases hS : S.Nonempty
      · have hSp : Sp.Nonempty := by rw [hS_eq]; exact hS.image p
        rw [q111 hp hτp hSp, q111 hr hτ hS]
        have hc' : q100 hp Sp hSp = p (q100 hr S hS) :=
          q104 hr hp hp0 hS_eq hS hSp
        have hcyc : q35 (q58 hp (p * s * p⁻¹) (p τ)) (p τ) (q100 hp Sp hSp) =
            p * q35 (q58 hr s τ) τ (q100 hr S hS) * p⁻¹ := by
          rw [q94 hc_eq rfl hc', q93]
        dsimp only [S, Sp] at hcyc
        ext1 <;> dsimp only <;> rw [hcyc] <;> group
      · have hSp : ¬ Sp.Nonempty := fun h => hS (by
          rw [hS_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
        dsimp only [q110]
        rw [dif_pos hp, dif_pos hτp, dif_neg hSp, dif_pos hr, dif_pos hτ, dif_neg hS]
    · have hτp : ¬ p τ ≠ q58 hp (p * s * p⁻¹) (p τ) := by
        rw [hc_eq]; intro hne; exact hτ (fun e => hne (congrArg p e))
      dsimp only [q110]
      rw [dif_pos hp, dif_neg hτp, dif_pos hr, dif_neg hτ]
  · have hp : ¬ q18 (p * r * p⁻¹) := fun h => hr (by
      have hr_eq : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [hr_eq]
      exact ⟨h.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact h.2 w⟩)
    dsimp only [q110]
    rw [dif_neg hp, dif_neg hr]

noncomputable def q113 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  (∃ hr : q18 r, τ ≠ q58 hr s τ) ∧ N - q19 (q110 r s τ).2 < N - q19 s

noncomputable def q114 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if h : q113 r s τ then
    let _ := h
    q114 (q110 r s τ).1 (q110 r s τ).2 τ
  else (r, s)
termination_by N - q19 s
decreasing_by exact h.2

private lemma q115 {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    q113 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) ↔ q113 r s τ := by
  dsimp only [q113]
  constructor
  · rintro ⟨⟨hp, hτp⟩, hlt⟩
    have hr : q18 r := by
      have : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [this]
      exact ⟨hp.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact hp.2 w⟩
    have hτ : τ ≠ q58 hr s τ := fun e => hτp (by
      rw [q66 hr hp hp0 s τ]; exact congrArg p e)
    rw [q112 hp0, q99 hr hp hp0, q99 hr hp hp0] at hlt
    exact ⟨⟨hr, hτ⟩, hlt⟩
  · rintro ⟨⟨hr, hτ⟩, hlt⟩
    have hp : q18 (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hτp : p τ ≠ q58 hp (p * s * p⁻¹) (p τ) := by
      rw [q66 hr hp hp0 s τ]; exact fun e => hτ (p.injective e)
    refine ⟨⟨hp, hτp⟩, ?_⟩
    rw [q112 hp0, q99 hr hp hp0, q99 hr hp hp0]
    exact hlt

private lemma q116 {N : ℕ} [NeZero N] (r s p : Perm (Fin N)) (hp0 : p 0 = 0) (τ : Fin N) :
    q114 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (q114 r s τ).1 * p⁻¹, p * (q114 r s τ).2 * p⁻¹) := by
  conv_lhs => rw [q114]
  conv_rhs => rw [q114]
  by_cases h : q113 r s τ
  · have hp : q113 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := (q115 hp0 τ).mpr h
    rw [dif_pos hp, dif_pos h, q112 hp0]
    exact q116 (q110 r s τ).1 (q110 r s τ).2 p hp0 τ
  · have hp : ¬ q113 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := by
      rw [q115 hp0 τ]; exact h
    rw [dif_neg hp, dif_neg h]
termination_by N - q19 s
decreasing_by exact h.2

noncomputable def q117 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if hr : q18 r then
    let mτ := q58 hr s τ
    let S₁ := (q57 hr s).erase mτ
    if h1 : S₁.Nonempty then
      let b := q105 hr S₁ h1
      let S₂ := S₁.erase b
      if h2 : S₂.Nonempty then
        let a := q105 hr S₂ h2
        (r * q35 a b τ, s * q35 a b τ)
      else (r, s)
    else (r, s)
  else (r, s)

private lemma q118 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : q18 r)
    (h1 : ((q57 hr s).erase (q58 hr s τ)).Nonempty)
    (h2 : (((q57 hr s).erase (q58 hr s τ)).erase
      (q105 hr ((q57 hr s).erase (q58 hr s τ)) h1)).Nonempty) :
    let mτ := q58 hr s τ
    let S₁ := (q57 hr s).erase mτ
    let b := q105 hr S₁ h1
    let S₂ := S₁.erase b
    let a := q105 hr S₂ h2
    q117 r s τ = (r * q35 a b τ, s * q35 a b τ) := by
  dsimp only [q117]
  rw [dif_pos hr, dif_pos h1, dif_pos h2]

private lemma q119 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset α) (x : α) :
    (S.image f).erase (f x) = (S.erase x).image f := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hy, ⟨a, ha, rfl⟩⟩
    exact ⟨a, ⟨fun e => hy (congrArg f e), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
    exact ⟨fun e => hax (hf e), ⟨a, ha, rfl⟩⟩

private lemma q120 {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    q117 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (q117 r s τ).1 * p⁻¹, p * (q117 r s τ).2 * p⁻¹) := by
  by_cases hr : q18 r
  · have hp : q18 (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hc_eq : q58 hp (p * s * p⁻¹) (p τ) = p (q58 hr s τ) :=
      q66 hr hp hp0 s τ
    have hmins_eq : q57 hp (p * s * p⁻¹) = (q57 hr s).image p :=
      q67 hr hp hp0 s
    set S₁ := (q57 hr s).erase (q58 hr s τ)
    set S₁p := (q57 hp (p * s * p⁻¹)).erase (q58 hp (p * s * p⁻¹) (p τ))
    have hS₁_eq : S₁p = S₁.image p := by
      dsimp only [S₁p, S₁]
      rw [hmins_eq, hc_eq, q119 p.injective]
    by_cases h1 : S₁.Nonempty
    · have h1p : S₁p.Nonempty := by rw [hS₁_eq]; exact h1.image p
      have hb_eq : q105 hp S₁p h1p = p (q105 hr S₁ h1) :=
        q109 hr hp hp0 hS₁_eq h1 h1p
      set S₂ := S₁.erase (q105 hr S₁ h1)
      set S₂p := S₁p.erase (q105 hp S₁p h1p)
      have hS₂_eq : S₂p = S₂.image p := by
        dsimp only [S₂p, S₂]
        rw [hb_eq, hS₁_eq, q119 p.injective]
      by_cases h2 : S₂.Nonempty
      · have h2p : S₂p.Nonempty := by rw [hS₂_eq]; exact h2.image p
        have ha_eq : q105 hp S₂p h2p = p (q105 hr S₂ h2) :=
          q109 hr hp hp0 hS₂_eq h2 h2p
        rw [q118 hp h1p h2p, q118 hr h1 h2]
        have hcyc : q35 (q105 hp S₂p h2p) (q105 hp S₁p h1p) (p τ) =
            p * q35 (q105 hr S₂ h2) (q105 hr S₁ h1) τ * p⁻¹ := by
          rw [q94 ha_eq hb_eq rfl, q93]
        dsimp only [S₁, S₂, S₁p, S₂p] at hcyc
        ext1 <;> dsimp only <;> rw [hcyc] <;> group
      · have h2p : ¬ S₂p.Nonempty := fun h => h2 (by
          rw [hS₂_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
        dsimp only [q117]
        rw [dif_pos hp, dif_pos h1p, dif_neg h2p, dif_pos hr, dif_pos h1, dif_neg h2]
    · have h1p : ¬ S₁p.Nonempty := fun h => h1 (by
        rw [hS₁_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
      dsimp only [q117]
      rw [dif_pos hp, dif_neg h1p, dif_pos hr, dif_neg h1]
  · have hp : ¬ q18 (p * r * p⁻¹) := fun h => hr (by
      have hr_eq : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [hr_eq]
      exact ⟨h.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact h.2 w⟩)
    dsimp only [q117]
    rw [dif_neg hp, dif_neg hr]

noncomputable def q121 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  q18 r ∧ 1 < q19 s ∧ q19 (q117 r s τ).2 < q19 s

noncomputable def q122 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if h : q121 r s τ then
    let _ := h
    q122 (q117 r s τ).1 (q117 r s τ).2 τ
  else (r, s)
termination_by q19 s
decreasing_by exact h.2.2

private lemma q123 {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    q121 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) ↔ q121 r s τ := by
  dsimp only [q121]
  constructor
  · rintro ⟨hp, hgt, hlt⟩
    have hr : q18 r := by
      have : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [this]
      exact ⟨hp.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact hp.2 w⟩
    rw [q120 hp0, q99 hr hp hp0, q99 hr hp hp0] at hlt
    rw [q99 hr hp hp0] at hgt
    exact ⟨hr, hgt, hlt⟩
  · rintro ⟨hr, hgt, hlt⟩
    have hp : q18 (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [q99 hr hp hp0]; exact hgt
    · rw [q120 hp0, q99 hr hp hp0, q99 hr hp hp0]; exact hlt

private lemma q124 {N : ℕ} [NeZero N] (r s p : Perm (Fin N)) (hp0 : p 0 = 0) (τ : Fin N) :
    q122 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (q122 r s τ).1 * p⁻¹, p * (q122 r s τ).2 * p⁻¹) := by
  conv_lhs => rw [q122]
  conv_rhs => rw [q122]
  by_cases h : q121 r s τ
  · have hp : q121 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := (q123 hp0 τ).mpr h
    rw [dif_pos hp, dif_pos h, q120 hp0]
    exact q124 (q117 r s τ).1 (q117 r s τ).2 p hp0 τ
  · have hp : ¬ q121 (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := by
      rw [q123 hp0 τ]; exact h
    rw [dif_neg hp, dif_neg h]
termination_by q19 s
decreasing_by exact h.2.2

def q125 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  ∃ hr : q18 r,
    2 ≤ N ∧
    Odd (q19 s) ∧
    τ ≠ 0 ∧
    (∀ m ∈ q57 hr s, m ≠ q58 hr s τ → q28 hr m < q28 hr (q58 hr s τ)) ∧
    (τ = q58 hr s τ ∨ q28 hr τ < q28 hr (s⁻¹ τ))

def q126 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  ∃ hr : q18 r,
    2 ≤ N ∧
    Odd (q19 s) ∧
    τ ≠ 0 ∧
    (∀ m ∈ q57 hr s, m ≠ q58 hr s τ → q28 hr m < q28 hr (q58 hr s τ)) ∧
    ((s⁻¹ τ = τ ∧ τ = q58 hr s τ) ∨ q28 hr τ < q28 hr (s⁻¹ τ))

private lemma q127 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : q125 r s τ) : q126 r s τ := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  refine ⟨hr, hN, hodd, hτ0, hord, ?_⟩
  rcases hdrop with heq | hlt
  · by_cases hsτ : s⁻¹ τ = τ
    · exact Or.inl ⟨hsτ, heq⟩
    · right
      have hsc : s.SameCycle τ (s⁻¹ τ) := Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl s τ)
      have hle : q28 hr τ ≤ q28 hr (s⁻¹ τ) := by
        conv_lhs => rw [heq]
        exact q61 hr hsc
      exact lt_of_le_of_ne hle (fun e => hsτ ((q28 hr).injective e).symm)
  · exact Or.inr hlt

private lemma q128 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : q18 r) (hτ : τ ≠ q58 hr s τ) (hlt : q28 hr τ < q28 hr (s⁻¹ τ)) :
    s⁻¹ τ ∈ q84 s (q58 hr s τ) τ := by
  set c := q58 hr s τ
  have hcτ : s.SameCycle c τ := (q60 hr s τ).symm
  have hsc : s.SameCycle c (s⁻¹ τ) := Perm.sameCycle_symm_apply_right.mpr hcτ
  have hne_c : s⁻¹ τ ≠ c := fun e => by
    have h1 : q28 hr c ≤ q28 hr τ := q61 hr (Perm.SameCycle.refl s τ)
    rw [e] at hlt
    exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
  have hpos : 0 < q77 s c (s⁻¹ τ) := (q82 hsc).mpr hne_c
  have hτ_pos : 0 < q77 s c τ := (q82 hcτ).mpr hτ
  have hpow : (s ^ (q77 s c τ - 1)) c = s⁻¹ τ := by
    apply s.injective
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hτ_pos, q79 hcτ]
    simp
  have hdist : q77 s c (s⁻¹ τ) = q77 s c τ - 1 :=
    q80 (by have := q78 hcτ; omega) hpow
  rw [q85]
  exact ⟨hsc, hpos, by omega⟩

private lemma q129 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : q125 r s τ) (hne : ∀ hr : q18 r, τ ≠ q58 hr s τ) :
    q113 r s τ ∧
      q125 (q110 r s τ).1 (q110 r s τ).2 τ ∧
      q121 (q110 r s τ).1 (q110 r s τ).2 τ ∧
      q117 (q110 r s τ).1 (q110 r s τ).2 τ = (r, s) := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  have hτ : τ ≠ q58 hr s τ := hne hr
  have hlt : q28 hr τ < q28 hr (s⁻¹ τ) := by
    rcases hdrop with heq | hlt
    · exact absurd heq hτ
    · exact hlt
  set c := q58 hr s τ
  set S := (q84 s c τ).filter (fun u => q28 hr τ < q28 hr u)
  have hS : S.Nonempty := ⟨s⁻¹ τ, Finset.mem_filter.mpr ⟨q128 hr hτ hlt, hlt⟩⟩
  set c' := q100 hr S hS
  have hc'_mem : c' ∈ S := q101 hr hS
  obtain ⟨hc'_bet, hτc'⟩ := Finset.mem_filter.mp hc'_mem
  have hcτ : s.SameCycle c τ := (q60 hr s τ).symm
  have hcτ_pos : q28 hr c < q28 hr τ :=
    lt_of_le_of_ne (q61 hr (Perm.SameCycle.refl s τ)) (fun e => hτ ((q28 hr).injective e).symm)
  set pa := (q28 hr c).val
  set pb := (q28 hr τ).val
  set pc := (q28 hr c').val
  have hpab : pa < pb := hcτ_pos
  have hpbc : pb < pc := hτc'
  have hpcN : pc < N := (q28 hr c').isLt
  set hb : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  set f := q47 pa pb pc hb
  obtain ⟨hr', hpos'⟩ := q52 hN hr hcτ_pos hτc'
  set r' := r * q35 c τ c'
  set s' := s * q35 c τ c'
  have hfwd_eq : q110 r s τ = (r', s') := q111 hr hτ hS
  have hpos_val : ∀ z, (q28 hr' z).val = (f (q28 hr z)).val := fun z => by
    rw [hpos', Perm.mul_apply]
  obtain ⟨⟨hd'_pos, hd'_lt, hdτ_lt⟩, horb_c, horb_τ, horb_c', horb_other⟩ :=
    q90 s hcτ hc'_bet
  have hc'min_val : ∀ y ∈ q53 s' c', (q28 hr' c').val ≤ (q28 hr' y).val ∧
      (y ≠ c' → (q28 hr' c').val < (q28 hr' y).val) := by
    intro y hy
    by_cases hyc' : y = c'
    · subst hyc'; exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have hc'pos : (q28 hr' c').val = pa + (pc - pb) := by
        rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
      rw [horb_c', Finset.mem_filter] at hy
      obtain ⟨_, hysc, hy0 | ⟨h0y, hyd'⟩⟩ := hy
      · exfalso
        have h1 := q79 hysc
        rw [hy0, q79 (q85.mp hc'_bet).1] at h1
        exact hyc' h1.symm
      · have hy_not_le : ¬ (q28 hr y).val ≤ pa := by
          have : pa ≤ (q28 hr y).val := q61 hr ((q60 hr s τ).trans hysc)
          have hyc : y ≠ c := fun e => by
            have : q77 s c y = 0 := by rw [e, q81]
            omega
          have hne_pa : (q28 hr y).val ≠ pa := fun e => hyc ((q28 hr).injective (Fin.ext e))
          omega
        have hy_lt_pb_or_gt_pc : (q28 hr y).val < pb ∨ pc < (q28 hr y).val := by
          have hy_bet : y ∈ q84 s c τ := q85.mpr ⟨hysc, h0y, lt_trans hyd' hd'_lt⟩
          have hy_ne_τ : y ≠ τ := fun e => by
            have : q77 s c y = q77 s c τ := by rw [e]
            omega
          have hne_pb : (q28 hr y).val ≠ pb := fun e => hy_ne_τ ((q28 hr).injective (Fin.ext e))
          by_contra hcon
          have h1 : pb < (q28 hr y).val := by omega
          have h2 : (q28 hr y).val ≤ pc := by omega
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy_bet, h1⟩
          have := q102 hr hS hyS
          change pc ≤ (q28 hr y).val at this
          have : (q28 hr y).val = pc := by omega
          exact hyc' ((q28 hr).injective (Fin.ext this))
        have hypos : pa + (pc - pb) < (q28 hr' y).val := by
          rw [hpos_val]; dsimp only [f]; rw [q48]
          rcases hy_lt_pb_or_gt_pc with hlt1 | hgt1 <;> split_ifs <;> omega
        rw [hc'pos]
        exact ⟨le_of_lt hypos, fun _ => hypos⟩
  have hc'_in_mins : c' ∈ q57 hr' s' := by
    simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    exact (hc'min_val y (q54.mpr hy)).1
  have hcmin_val : ∀ y ∈ q53 s' c, (q28 hr' c).val ≤ (q28 hr' y).val := by
    intro y hy
    rw [horb_c, Finset.mem_filter] at hy
    obtain ⟨_, hysc, _⟩ := hy
    have hle : pa ≤ (q28 hr y).val := q61 hr ((q60 hr s τ).trans hysc)
    rw [hpos_val, hpos_val]; dsimp only [f]; rw [q48, q48]
    split_ifs <;> omega
  have hc_in_mins : c ∈ q57 hr' s' := by
    simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    exact hcmin_val y (q54.mpr hy)
  set mτ' := q58 hr' s' τ
  have hmτ'_gt : (q28 hr' c').val < (q28 hr' mτ').val := by
    have hc'pos : (q28 hr' c').val = pa + (pc - pb) := by
      rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
    have hm_mem : mτ' ∈ q53 s' τ := q59 hr' s' τ
    rw [horb_τ, Finset.mem_filter] at hm_mem
    obtain ⟨_, hmsc, hmeq | ⟨hm1, hm2⟩⟩ := hm_mem
    · have hmτ : mτ' = τ := by
        have := q79 hmsc
        rw [hmeq, q79 hcτ] at this
        exact this.symm
      have hmpos : (q28 hr' mτ').val = pc := by
        rw [hmτ, hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
      rw [hc'pos, hmpos]; omega
    · have hm_bet : mτ' ∈ q84 s c τ := q85.mpr ⟨hmsc, lt_trans hd'_pos hm1, hm2⟩
      have hm_ne_c : mτ' ≠ c := fun e => by
        have : q77 s c mτ' = 0 := by rw [e, q81]
        omega
      have hm_ne_c' : mτ' ≠ c' := fun e => by
        have : q77 s c mτ' = q77 s c c' := by rw [e]
        omega
      have hm_ne_τ : mτ' ≠ τ := fun e => by
        have : q77 s c mτ' = q77 s c τ := by rw [e]
        omega
      have hpa_lt : pa < (q28 hr mτ').val :=
        lt_of_le_of_ne (q61 hr ((q60 hr s τ).trans hmsc))
          (fun e => hm_ne_c ((q28 hr).injective (Fin.ext e.symm)))
      have hne_pb : (q28 hr mτ').val ≠ pb := fun e => hm_ne_τ ((q28 hr).injective (Fin.ext e))
      have hm_lt_or_gt : (q28 hr mτ').val < pb ∨ pc < (q28 hr mτ').val := by
        by_contra hcon
        have h1 : pb < (q28 hr mτ').val := by omega
        have h2 : (q28 hr mτ').val ≤ pc := by omega
        have hmS : mτ' ∈ S := Finset.mem_filter.mpr ⟨hm_bet, h1⟩
        have := q102 hr hS hmS
        change pc ≤ (q28 hr mτ').val at this
        exact hm_ne_c' ((q28 hr).injective (Fin.ext (by omega)))
      have hmpos : pa + (pc - pb) < (q28 hr' mτ').val := by
        rw [hpos_val]; dsimp only [f]; rw [q48]
        rcases hm_lt_or_gt with h1 | h1 <;> split_ifs <;> omega
      rw [hc'pos]; exact hmpos
  have hc_pos' : (q28 hr' c).val = pa := by
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hc'_pos' : (q28 hr' c').val = pa + (pc - pb) := by
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hother_min : ∀ x, ¬ s.SameCycle c x →
      q58 hr' s' x = q58 hr s x ∧ (q28 hr' (q58 hr s x)).val < pa := by
    intro x hncx
    set mx := q58 hr s x
    have hne_c : mx ≠ c := fun e => hncx (by rw [← e]; exact (q60 hr s x).symm)
    have hmx_lt : (q28 hr mx).val < pa := hord mx (q62 hr s x) hne_c
    have hhorb := horb_other x hncx
    have hmx_in : mx ∈ q57 hr' s' := by
      simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      have hxs : s'.SameCycle x mx :=
        q54.mp (hhorb ▸ q54.mpr (q60 hr s x))
      have hy_s' : s'.SameCycle x y := hxs.trans hy
      have hy_s : s.SameCycle x y := q54.mp (hhorb ▸ q54.mpr hy_s')
      have hle : (q28 hr mx).val ≤ (q28 hr y).val := q61 hr hy_s
      change (q28 hr' mx).val ≤ (q28 hr' y).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [q48, q48]
      split_ifs <;> omega
    have hpos_mx : (q28 hr' mx).val = (q28 hr mx).val := by
      rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
    exact ⟨q63 hr' hmx_in (q54.mp (hhorb ▸ q54.mpr (q60 hr s x))),
      hpos_mx ▸ hmx_lt⟩
  have hmins_eq : q57 hr' s' = insert c' (insert mτ' (q57 hr s)) := by
    ext m
    rw [Finset.mem_insert, Finset.mem_insert, q64 hr', q64 hr]
    constructor
    · intro hm
      by_cases hmc : s.SameCycle c m
      · have htot : m ∈ q53 s' c ∨ m ∈ q53 s' τ ∨ m ∈ q53 s' c' := by
          rw [horb_c, horb_τ, horb_c', Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          set dm := q77 s c m
          by_cases h0 : dm = 0
          · left; exact ⟨Finset.mem_univ _, hmc, Or.inl h0⟩
          · by_cases hlt1 : dm < q77 s c c'
            · right; right; exact ⟨Finset.mem_univ _, hmc, Or.inr ⟨by omega, hlt1⟩⟩
            · by_cases heq1 : dm = q77 s c c'
              · right; right; exact ⟨Finset.mem_univ _, hmc, Or.inl heq1⟩
              · by_cases hlt2 : dm < q77 s c τ
                · right; left; exact ⟨Finset.mem_univ _, hmc, Or.inr ⟨by omega, hlt2⟩⟩
                · by_cases heq2 : dm = q77 s c τ
                  · right; left; exact ⟨Finset.mem_univ _, hmc, Or.inl heq2⟩
                  · left; exact ⟨Finset.mem_univ _, hmc, Or.inr (by omega)⟩
        rcases htot with h1 | h1 | h1
        · right; right
          have hmc' : m = c := by
            rw [← hm]
            exact q63 hr' hc_in_mins (q54.mp h1).symm
          rw [hmc']
          exact q63 hr (q62 hr s τ) (Perm.SameCycle.refl s c)
        · right; left
          have hmeq : q58 hr' s' m = mτ' := (q65 hr').mpr (q54.mp h1).symm
          rw [← hm, hmeq]
        · left
          have hmeq : q58 hr' s' m = c' :=
            q63 hr' hc'_in_mins (q54.mp h1).symm
          rw [← hm, hmeq]
      · right; right
        have := (hother_min m hmc).1
        rw [← this, hm]
    · rintro (rfl | rfl | hm)
      · exact (q64 hr').mp hc'_in_mins
      · exact (q64 hr').mp (q62 hr' s' τ)
      · by_cases hmc : s.SameCycle c m
        · have hmeq : m = c :=
            hm.symm.trans ((q65 hr).mpr (hmc.symm.trans (q60 hr s τ).symm))
          rw [hmeq]; exact (q64 hr').mp hc_in_mins
        · have := (hother_min m hmc).1
          rw [this, hm]
  have hmins_le_pa : ∀ m ∈ q57 hr s, (q28 hr' m).val ≤ pa := by
    intro m hm
    by_cases hmc : m = c
    · rw [hmc, hc_pos']
    · have hlt_m : (q28 hr m).val < pa := hord m hm hmc
      rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hmτ'_not_in : mτ' ∉ q57 hr s := fun hm => by
    have := hmins_le_pa mτ' hm
    omega
  have hc'_not_in : c' ∉ insert mτ' (q57 hr s) := fun hm => by
    rcases Finset.mem_insert.mp hm with hc'_eq | hm
    · have heq : (q28 hr' c').val = (q28 hr' mτ').val :=
        congrArg (fun z => (q28 hr' z).val) hc'_eq
      omega
    · have := hmins_le_pa c' hm
      omega
  have hcard_s' : q19 s' = q19 s + 2 := by
    rw [q68 hr', q68 hr, hmins_eq,
      Finset.card_insert_of_notMem hc'_not_in, Finset.card_insert_of_notMem hmτ'_not_in]
  have hcard_le : q19 s' ≤ N := by
    rw [q68 hr']
    simpa [Fintype.card_fin] using Finset.card_le_univ (q57 hr' s')
  have hpos_card : 0 < q19 s := by
    rw [q68 hr]
    exact Finset.card_pos.mpr ⟨c, q62 hr s τ⟩
  have hfwd_cond : q113 r s τ := ⟨⟨hr, hτ⟩, by rw [hfwd_eq, hcard_s']; omega⟩
  have hodd' : Odd (q19 s') := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by rw [hcard_s', hk]; ring⟩
  have hord' : ∀ m ∈ q57 hr' s', m ≠ mτ' → q28 hr' m < q28 hr' mτ' := by
    intro m hm hne_m
    rw [hmins_eq, Finset.mem_insert, Finset.mem_insert] at hm
    rcases hm with rfl | rfl | hm
    · exact hmτ'_gt
    · exact absurd rfl hne_m
    · have := hmins_le_pa m hm
      change (q28 hr' m).val < (q28 hr' mτ').val
      omega
  have hdrop' : τ = mτ' ∨ q28 hr' τ < q28 hr' (s'⁻¹ τ) := by
    have hne_cτ : c ≠ τ := hτ.symm
    have hne_c'τ : c' ≠ τ := fun e => by rw [e] at hτc'; exact lt_irrefl _ hτc'
    have hne_cc' : c ≠ c' := fun e => by rw [e] at hcτ_pos; exact lt_irrefl _ (lt_trans hcτ_pos hτc')
    have hs'inv : s'⁻¹ = q35 c c' τ * s⁻¹ := by
      dsimp only [s']; rw [_root_.mul_inv_rev, q40 hne_cτ hne_c'τ.symm hne_cc']
    by_cases hinv_c' : s⁻¹ τ = c'
    · left
      have hfix : s'⁻¹ τ = τ := by
        rw [hs'inv, Perm.mul_apply, hinv_c', q37 hne_c'τ hne_cτ]
      have hsτ : s' τ = τ := by
        have := congrArg s' hfix
        simpa using this.symm
      have horb_τ_1 : q53 s' τ = {τ} := by
        ext y
        simp only [q54, Finset.mem_singleton]
        exact ⟨fun h => (h.eq_of_left hsτ).symm, fun hy => by rw [hy]⟩
      have hm_in := q59 hr' s' τ
      rw [horb_τ_1, Finset.mem_singleton] at hm_in
      exact hm_in.symm
    · right
      have hmem_S : s⁻¹ τ ∈ S := Finset.mem_filter.mpr ⟨q128 hr hτ hlt, hlt⟩
      have hpc_lt : pc < (q28 hr (s⁻¹ τ)).val := by
        have hle := q102 hr hS hmem_S
        change pc ≤ (q28 hr (s⁻¹ τ)).val at hle
        have hne_pc : (q28 hr (s⁻¹ τ)).val ≠ pc := fun e => hinv_c' ((q28 hr).injective (Fin.ext e))
        omega
      have hnot_c : s⁻¹ τ ≠ c := fun e => by rw [e] at hpc_lt; omega
      have hnot_τ : s⁻¹ τ ≠ τ := fun e => by rw [e] at hpc_lt; omega
      have hsinv_eq : s'⁻¹ τ = s⁻¹ τ := by
        rw [hs'inv, Perm.mul_apply, q39 hnot_c hinv_c' hnot_τ]
      rw [hsinv_eq]
      change (q28 hr' τ).val < (q28 hr' (s⁻¹ τ)).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [q48, q48]
      split_ifs <;> omega
  have hbwd_eq : q117 r' s' τ = (r, s) := by
    set S₁' := (q57 hr' s').erase mτ'
    have hS₁'_eq : S₁' = insert c' (q57 hr s) := by
      dsimp only [S₁']
      ext m
      simp only [hmins_eq, Finset.mem_erase, Finset.mem_insert]
      have hc'ne : c' ≠ mτ' := fun e => by rw [e] at hmτ'_gt; exact lt_irrefl _ hmτ'_gt
      constructor
      · rintro ⟨hmne, rfl | rfl | hm⟩
        · exact Or.inl rfl
        · exact absurd rfl hmne
        · exact Or.inr hm
      · rintro (rfl | hm)
        · exact ⟨hc'ne, Or.inl rfl⟩
        · exact ⟨fun e => hmτ'_not_in (e ▸ hm), Or.inr (Or.inr hm)⟩
    have h1' : S₁'.Nonempty := ⟨c', by rw [hS₁'_eq]; exact Finset.mem_insert_self _ _⟩
    have hc'_not_mins : c' ∉ q57 hr s := fun h => hc'_not_in (Finset.mem_insert_of_mem h)
    have hb_eq : q105 hr' S₁' h1' = c' := by
      refine q108 hr' h1' (by rw [hS₁'_eq]; exact Finset.mem_insert_self _ _) ?_
      intro y hy
      rw [hS₁'_eq, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact le_rfl
      · change (q28 hr' y).val ≤ (q28 hr' c').val
        have := hmins_le_pa y hy
        omega
    set S₂' := S₁'.erase (q105 hr' S₁' h1')
    have hS₂'_eq : S₂' = q57 hr s := by
      dsimp only [S₂']
      rw [hb_eq, hS₁'_eq, Finset.erase_insert hc'_not_mins]
    have h2' : S₂'.Nonempty := ⟨c, by rw [hS₂'_eq]; exact q62 hr s τ⟩
    have ha_eq : q105 hr' S₂' h2' = c := by
      refine q108 hr' h2' (by rw [hS₂'_eq]; exact q62 hr s τ) ?_
      intro y hy
      rw [hS₂'_eq] at hy
      change (q28 hr' y).val ≤ (q28 hr' c).val
      have := hmins_le_pa y hy
      omega
    rw [q118 hr' h1' h2']
    have hcyc : q35 (q105 hr' S₂' h2') (q105 hr' S₁' h1') τ = q35 c c' τ :=
      q94 ha_eq hb_eq rfl
    have hne_cτ : c ≠ τ := hτ.symm
    have hne_c'τ : c' ≠ τ := fun e => by rw [e] at hτc'; exact lt_irrefl _ hτc'
    have hne_cc' : c ≠ c' := fun e => by rw [e] at hcτ_pos; exact lt_irrefl _ (lt_trans hcτ_pos hτc')
    have hinv_c : q35 c τ c' * q35 c c' τ = 1 := by
      rw [← q40 hne_cτ hne_c'τ.symm hne_cc']
      exact mul_inv_cancel _
    ext1 <;> dsimp only [r', s'] <;> rw [hcyc, mul_assoc, hinv_c, mul_one]
  have hbwd_cond : q121 r' s' τ := by
    refine ⟨hr', by omega, ?_⟩
    rw [hbwd_eq]
    change q19 s < q19 s'
    omega
  rw [hfwd_eq]
  exact ⟨hfwd_cond, ⟨hr', hN, hodd', hτ0, hord', hdrop'⟩, hbwd_cond, hbwd_eq⟩

private lemma q130 {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : q126 r s τ) (hgt : 1 < q19 s) :
    q121 r s τ ∧
      q126 (q117 r s τ).1 (q117 r s τ).2 τ ∧
      q113 (q117 r s τ).1 (q117 r s τ).2 τ ∧
      q110 (q117 r s τ).1 (q117 r s τ).2 τ = (r, s) := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  have h3 : 3 ≤ q19 s := by
    obtain ⟨k, hk⟩ := hodd
    omega
  set mτ := q58 hr s τ
  set S₁ := (q57 hr s).erase mτ
  have hmτ_in : mτ ∈ q57 hr s := q62 hr s τ
  have hcard_S₁ : 2 ≤ S₁.card := by
    dsimp only [S₁]
    rw [Finset.card_erase_of_mem hmτ_in, ← q68 hr]
    omega
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  set b := q105 hr S₁ h1
  have hb_mem : b ∈ S₁ := q106 hr h1
  set S₂ := S₁.erase b
  have hcard_S₂ : 1 ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_erase_of_mem hb_mem]
    omega
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  set a := q105 hr S₂ h2
  have ha_mem : a ∈ S₂ := q106 hr h2
  have ha_S₁ : a ∈ S₁ := Finset.mem_of_mem_erase ha_mem
  have ha_ne_b : a ≠ b := Finset.ne_of_mem_erase ha_mem
  have ha_mins : a ∈ q57 hr s := Finset.mem_of_mem_erase ha_S₁
  have ha_ne_mτ : a ≠ mτ := Finset.ne_of_mem_erase ha_S₁
  have hb_mins : b ∈ q57 hr s := Finset.mem_of_mem_erase hb_mem
  have hb_ne_mτ : b ≠ mτ := Finset.ne_of_mem_erase hb_mem
  have hab_pos : q28 hr a < q28 hr b :=
    lt_of_le_of_ne (q107 hr h1 ha_S₁) (fun e => ha_ne_b ((q28 hr).injective e))
  have hbm_pos : q28 hr b < q28 hr mτ := hord b hb_mins hb_ne_mτ
  have hmτ_pos : q28 hr mτ ≤ q28 hr τ := q61 hr (Perm.SameCycle.refl s τ)
  have hbτ_pos : q28 hr b < q28 hr τ := lt_of_lt_of_le hbm_pos hmτ_pos
  have haτ_pos : q28 hr a < q28 hr τ := lt_trans hab_pos hbτ_pos
  have hab_sc : ¬ s.SameCycle a b := fun h =>
    ha_ne_b (by rw [← q63 hr ha_mins (Perm.SameCycle.refl s a),
      q63 hr hb_mins h])
  have hbc_sc : ¬ s.SameCycle b τ := fun h =>
    hb_ne_mτ (q63 hr hb_mins h.symm |>.symm)
  have hac_sc : ¬ s.SameCycle a τ := fun h =>
    ha_ne_mτ (q63 hr ha_mins h.symm |>.symm)
  set pa := (q28 hr a).val
  set pb := (q28 hr b).val
  set pc := (q28 hr τ).val
  have hpab : pa < pb := hab_pos
  have hpbc : pb < pc := hbτ_pos
  have hpcN : pc < N := (q28 hr τ).isLt
  set hb : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  set f := q47 pa pb pc hb
  obtain ⟨hr', hpos'⟩ := q52 hN hr hab_pos hbτ_pos
  set r' := r * q35 a b τ
  set s' := s * q35 a b τ
  have hbwd_eq : q117 r s τ = (r', s') := q118 hr h1 h2
  have hpos_val : ∀ z, (q28 hr' z).val = (f (q28 hr z)).val := fun z => by
    rw [hpos', Perm.mul_apply]
  obtain ⟨horb_a, hbet_a, horb_other⟩ := q91 s hab_sc hbc_sc hac_sc
  have ha_pos' : (q28 hr' a).val = pa := by
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have ha_in_mins' : a ∈ q57 hr' s' := by
    simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    have hy' : y ∈ q53 s' a := q54.mpr hy
    rw [horb_a, Finset.mem_union, Finset.mem_union] at hy'
    change (q28 hr' a).val ≤ (q28 hr' y).val
    rw [ha_pos']
    have hle_y : pa ≤ (q28 hr y).val := by
      rcases hy' with (hy_a | hy_b) | hy_τ
      · have := q61 hr (q54.mp hy_a)
        rw [(q64 hr).mp ha_mins] at this
        exact this
      · have := q61 hr (q54.mp hy_b)
        rw [(q64 hr).mp hb_mins] at this
        change pb ≤ (q28 hr y).val at this
        omega
      · have := q61 hr (q54.mp hy_τ)
        exact le_trans (le_of_lt (lt_trans hpab hbm_pos)) this
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have ha_min_τ : q58 hr' s' τ = a := by
    refine q63 hr' ha_in_mins' ?_
    have hy_mem : τ ∈ q53 s' a := by
      rw [horb_a, Finset.mem_union]
      exact Or.inr (q55 s τ)
    exact (q54.mp hy_mem).symm
  have ha_min_b : q58 hr' s' b = a := by
    refine q63 hr' ha_in_mins' ?_
    have hy_mem : b ∈ q53 s' a := by
      rw [horb_a, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr (q55 s b))
    exact (q54.mp hy_mem).symm
  have hother_min : ∀ x, ¬ s.SameCycle a x → ¬ s.SameCycle b x → ¬ s.SameCycle τ x →
      q58 hr' s' x = q58 hr s x ∧ (q28 hr' (q58 hr s x)).val < pa := by
    intro x hnax hnbx hnτx
    set mx := q58 hr s x
    have hne_a : mx ≠ a := fun e => hnax (e ▸ (q60 hr s x).symm)
    have hne_b : mx ≠ b := fun e => hnbx (e ▸ (q60 hr s x).symm)
    have hne_mτ : mx ≠ mτ := fun e => hnτx ((q60 hr s τ).trans
      (show s.SameCycle mτ x from e ▸ (q60 hr s x).symm))
    have hmx_S₂ : mx ∈ S₂ := Finset.mem_erase.mpr ⟨hne_b, Finset.mem_erase.mpr ⟨hne_mτ, q62 hr s x⟩⟩
    have hmx_lt : (q28 hr mx).val < pa := lt_of_le_of_ne (q107 hr h2 hmx_S₂) (fun e => hne_a ((q28 hr).injective (Fin.ext e)))
    have hhorb := horb_other x hnax hnbx hnτx
    have hxs_set : mx ∈ q53 s' x := by
      rw [hhorb]
      exact q54.mpr (q60 hr s x)
    have hmx_in : mx ∈ q57 hr' s' := by
      simp only [q57, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      have hy_s' : s'.SameCycle x y := (q54.mp hxs_set).trans hy
      have hy_s : s.SameCycle x y := by
        have : y ∈ q53 s x := by rw [← hhorb]; exact q54.mpr hy_s'
        exact q54.mp this
      have hle : (q28 hr mx).val ≤ (q28 hr y).val := q61 hr hy_s
      change (q28 hr' mx).val ≤ (q28 hr' y).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [q48, q48]
      split_ifs <;> omega
    have hpos_mx : (q28 hr' mx).val = (q28 hr mx).val := by
      rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
    exact ⟨q63 hr' hmx_in (q54.mp hxs_set), hpos_mx ▸ hmx_lt⟩
  have hmins_eq : q57 hr' s' = S₂ := by
    ext m
    rw [q64 hr']
    constructor
    · intro hm
      by_cases htot : s.SameCycle a m ∨ s.SameCycle b m ∨ s.SameCycle τ m
      · have hsm : s'.SameCycle a m := by
          apply q54.mp
          rw [horb_a, Finset.mem_union, Finset.mem_union]
          simp only [q54]
          rcases htot with h1 | h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
        have := q63 hr' ha_in_mins' hsm.symm
        rw [← hm, this]
        exact ha_mem
      · push Not at htot
        obtain ⟨h1m, _⟩ := hother_min m htot.1 htot.2.1 htot.2.2
        have hm_mins : m ∈ q57 hr s := (q64 hr).mpr (by rw [← h1m, hm])
        have hne_mτ : m ≠ mτ := fun e => htot.2.2 (by rw [e]; exact q60 hr s τ)
        have hne_b : m ≠ b := fun e => htot.2.1 (e ▸ Perm.SameCycle.refl s b)
        exact Finset.mem_erase.mpr ⟨hne_b, Finset.mem_erase.mpr ⟨hne_mτ, hm_mins⟩⟩
    · intro hm
      by_cases hma : m = a
      · rw [hma]; exact (q64 hr').mp ha_in_mins'
      · have hm_S₁ : m ∈ S₁ := Finset.mem_of_mem_erase hm
        have hm_mins : m ∈ q57 hr s := Finset.mem_of_mem_erase hm_S₁
        have hm_b : m ≠ b := Finset.ne_of_mem_erase hm
        have hm_mτ : m ≠ mτ := Finset.ne_of_mem_erase hm_S₁
        have hna : ¬ s.SameCycle a m := fun h => hma (by
          rw [← q63 hr hm_mins h, (q64 hr).mp ha_mins])
        have hnb : ¬ s.SameCycle b m := fun h => hm_b (by
          rw [← q63 hr hm_mins h, (q64 hr).mp hb_mins])
        have hnτ : ¬ s.SameCycle τ m := fun h => hm_mτ (by
          rw [← q63 hr hm_mins h])
        rw [(hother_min m hna hnb hnτ).1]
        exact (q64 hr).mp hm_mins
  have hcard_s' : q19 s' = q19 s - 2 := by
    rw [q68 hr', q68 hr, hmins_eq]
    dsimp only [S₂, S₁]
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem hmτ_in]
    omega
  have hbwd_cond : q121 r s τ := ⟨hr, hgt, by rw [hbwd_eq, hcard_s']; omega⟩
  have hodd' : Odd (q19 s') := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by rw [hcard_s', hk]; omega⟩
  have hord' : ∀ m ∈ q57 hr' s', m ≠ a → q28 hr' m < q28 hr' a := by
    intro m hm hne_a
    rw [hmins_eq] at hm
    have hm_lt : (q28 hr m).val < pa := lt_of_le_of_ne (q107 hr h2 hm)
      (fun e => hne_a ((q28 hr).injective (Fin.ext e)))
    change (q28 hr' m).val < (q28 hr' a).val
    rw [ha_pos', hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hτ_pos' : (q28 hr' τ).val = pa + (pc - pb) := by
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hb_pos' : (q28 hr' b).val = pc := by
    rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hdrop' : q28 hr' τ < q28 hr' (s'⁻¹ τ) := by
    have hne_ab : a ≠ b := ha_ne_b
    have hne_bτ : b ≠ τ := fun e => hbc_sc (e ▸ Perm.SameCycle.refl s b)
    have hne_aτ : a ≠ τ := fun e => hac_sc (e ▸ Perm.SameCycle.refl s a)
    have hs'inv : s'⁻¹ = q35 a τ b * s⁻¹ := by
      dsimp only [s']; rw [_root_.mul_inv_rev, q40 hne_ab hne_bτ hne_aτ]
    change (q28 hr' τ).val < (q28 hr' (s'⁻¹ τ)).val
    rw [hτ_pos']
    rcases hdrop with ⟨hsτ_fix, _⟩ | hlt
    · rw [hs'inv, Perm.mul_apply, hsτ_fix, q37 hne_bτ.symm hne_ab, hb_pos']
      omega
    · have hpc_lt : pc < (q28 hr (s⁻¹ τ)).val := hlt
      have hna : s⁻¹ τ ≠ a := fun e => by rw [e] at hpc_lt; omega
      have hnb : s⁻¹ τ ≠ b := fun e => by rw [e] at hpc_lt; omega
      have hnτ : s⁻¹ τ ≠ τ := fun e => by rw [e] at hpc_lt; omega
      rw [hs'inv, Perm.mul_apply, q39 hna hnτ hnb, hpos_val]
      dsimp only [f]; rw [q48]; split_ifs <;> omega
  have hfwd_eq : q110 r' s' τ = (r, s) := by
    have hτ_ne_a : τ ≠ a := fun e => hac_sc (e ▸ Perm.SameCycle.refl s τ)
    have hτ_ne_min : τ ≠ q58 hr' s' τ := by rw [ha_min_τ]; exact hτ_ne_a
    set S' := (q84 s' (q58 hr' s' τ) τ).filter (fun u => q28 hr' τ < q28 hr' u)
    have hb_in_bet : b ∈ q84 s' (q58 hr' s' τ) τ := by
      rw [ha_min_τ, hbet_a, Finset.mem_union]
      exact Or.inl (q55 s b)
    have hb_gt_τ : q28 hr' τ < q28 hr' b := by
      change (q28 hr' τ).val < (q28 hr' b).val; rw [hτ_pos', hb_pos']; omega
    have hS' : S'.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb_in_bet, hb_gt_τ⟩⟩
    have hc'_eq : q100 hr' S' hS' = b := by
      refine q103 hr' hS' (Finset.mem_filter.mpr ⟨hb_in_bet, hb_gt_τ⟩) ?_
      intro u hu
      obtain ⟨hu_bet, hu_gt⟩ := Finset.mem_filter.mp hu
      rw [ha_min_τ, hbet_a, Finset.mem_union, Finset.mem_erase] at hu_bet
      change (q28 hr' b).val ≤ (q28 hr' u).val
      rw [hb_pos']
      change (q28 hr' τ).val < (q28 hr' u).val at hu_gt
      rw [hτ_pos'] at hu_gt
      have hu_gt_pb : pb ≤ (q28 hr u).val := by
        rcases hu_bet with hub | ⟨_, huτ⟩
        · have := q61 hr (q54.mp hub)
          rw [(q64 hr).mp hb_mins] at this
          exact this
        · have := q61 hr (q54.mp huτ)
          exact le_trans (le_of_lt hbm_pos) this
      have h_or : (q28 hr u).val = pb ∨ pc < (q28 hr u).val := by
        rw [hpos_val] at hu_gt; dsimp only [f] at hu_gt; rw [q48] at hu_gt
        by_contra hcon
        by_cases hle_pc : (q28 hr u).val ≤ pc
        · split_ifs at hu_gt <;> omega
        · omega
      rcases h_or with heq | hgt_pc
      · rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
      · rw [hpos_val]; dsimp only [f]; rw [q48]; split_ifs <;> omega
    have hcyc : q35 (q58 hr' s' τ) τ (q100 hr' S' hS') = q35 a τ b :=
      q94 ha_min_τ rfl hc'_eq
    dsimp only [S'] at hcyc
    rw [q111 hr' hτ_ne_min hS']
    have hne_ab : a ≠ b := ha_ne_b
    have hne_bτ : b ≠ τ := fun e => hbc_sc (e ▸ Perm.SameCycle.refl s b)
    have hne_aτ : a ≠ τ := fun e => hac_sc (e ▸ Perm.SameCycle.refl s a)
    have hinv_a : q35 a b τ * q35 a τ b = 1 := by
      rw [← q40 hne_ab hne_bτ hne_aτ]
      exact mul_inv_cancel _
    ext1 <;> dsimp only [r', s'] <;> rw [hcyc, mul_assoc, hinv_a, mul_one]
  have hfwd_cond : q113 r' s' τ := by
    refine ⟨⟨hr', ?_⟩, ?_⟩
    · rw [ha_min_τ]; exact fun e => hac_sc (e ▸ Perm.SameCycle.refl s τ)
    · rw [hfwd_eq, hcard_s']
      have hleN : q19 s ≤ N := by
        rw [q68 hr]
        simpa [Fintype.card_fin] using Finset.card_le_univ (q57 hr s)
      change N - q19 s < N - (q19 s - 2)
      omega
  rw [hbwd_eq]
  refine ⟨hbwd_cond, ⟨hr', hN, hodd', hτ0, ?_, Or.inr hdrop'⟩, hfwd_cond, hfwd_eq⟩
  intro m hm hne_m
  change m ∈ q57 hr' s' at hm
  change m ≠ q58 hr' s' τ at hne_m
  change q28 hr' m < q28 hr' (q58 hr' s' τ)
  rw [ha_min_τ] at hne_m ⊢
  exact hord' m hm hne_m

private lemma q131 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) (h : q125 r s τ) :
    q125 (q114 r s τ).1 (q114 r s τ).2 τ ∧
      (∀ hr : q18 (q114 r s τ).1,
        τ = q58 hr (q114 r s τ).2 τ) := by
  rw [q114]
  by_cases hτ : ∀ hr : q18 r, τ = q58 hr s τ
  · have hnc : ¬ q113 r s τ := fun hc => by
      obtain ⟨hr, hne⟩ := hc.1
      exact hne (hτ hr)
    rw [dif_neg hnc]
    exact ⟨h, hτ⟩
  · push Not at hτ
    have hτ' : ∀ hr : q18 r, τ ≠ q58 hr s τ := fun hr => by
      obtain ⟨hr0, hne0⟩ := hτ
      have : hr = hr0 := Subsingleton.elim _ _
      subst this; exact hne0
    obtain ⟨hc, hinv', _, _⟩ := q129 h hτ'
    rw [dif_pos hc]
    exact q131 (q110 r s τ).1 (q110 r s τ).2 τ hinv'
termination_by N - q19 s
decreasing_by exact hc.2

private lemma q132 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) (h : q126 r s τ) :
    q126 (q122 r s τ).1 (q122 r s τ).2 τ ∧
      q19 (q122 r s τ).2 = 1 := by
  rw [q122]
  by_cases h1 : q19 s = 1
  · have hnc : ¬ q121 r s τ := fun hc => by have := hc.2.1; omega
    rw [dif_neg hnc]
    exact ⟨h, h1⟩
  · have hgt : 1 < q19 s := by
      rcases h with ⟨hr, _, _, _, _, _⟩
      have hpos : 0 < q19 s := by
        rw [q68 hr]
        exact Finset.card_pos.mpr ⟨q58 hr s τ, q62 hr s τ⟩
      omega
    obtain ⟨hc, hinv', _, _⟩ := q130 h hgt
    rw [dif_pos hc]
    exact q132 (q117 r s τ).1 (q117 r s τ).2 τ hinv'
termination_by q19 s
decreasing_by exact hc.2.2

private lemma q133 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N)
    (h : q125 r s τ) :
    q122 (q114 r s τ).1 (q114 r s τ).2 τ = q122 r s τ := by
  rw [q114]
  by_cases hc : q113 r s τ
  · have hτ' : ∀ hr : q18 r, τ ≠ q58 hr s τ := fun hr => by
      obtain ⟨hr0, hne0⟩ := hc.1
      have : hr = hr0 := Subsingleton.elim _ _
      subst this; exact hne0
    obtain ⟨_, hinv', hbc, hbe⟩ := q129 h hτ'
    rw [dif_pos hc]
    have ih := q133 (q110 r s τ).1 (q110 r s τ).2 τ hinv'
    rw [ih]
    conv_lhs => rw [q122, dif_pos hbc, hbe]
  · rw [dif_neg hc]
termination_by N - q19 s
decreasing_by exact hc.2

private lemma q134 {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N)
    (h : q126 r s τ) :
    q114 (q122 r s τ).1 (q122 r s τ).2 τ = q114 r s τ := by
  rw [q122]
  by_cases hc : q121 r s τ
  · have hgt : 1 < q19 s := hc.2.1
    obtain ⟨_, hinv', hfc, hfe⟩ := q130 h hgt
    rw [dif_pos hc]
    have ih := q134 (q117 r s τ).1 (q117 r s τ).2 τ hinv'
    rw [ih]
    conv_lhs => rw [q114, dif_pos hfc, hfe]
  · rw [dif_neg hc]
termination_by q19 s
decreasing_by exact hc.2.2

end ClassicalChapuy

/-! ### Part 5: Chapuy bijection and exact enumeration -/

section ClassicalEnum
open Classical

private lemma q135 {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (q110 r s τ).2 = α * (q110 r s τ).1 := by
  dsimp only [q110]
  by_cases hr : q18 r
  · rw [dif_pos hr]
    by_cases hτ : τ ≠ q58 hr s τ
    · rw [dif_pos hτ]
      by_cases hS : ((q84 s (q58 hr s τ) τ).filter
          (fun u => q28 hr τ < q28 hr u)).Nonempty
      · rw [dif_pos hS]; simp [hs, mul_assoc]
      · rw [dif_neg hS]; exact hs
    · rw [dif_neg hτ]; exact hs
  · rw [dif_neg hr]; exact hs

private lemma q136 {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (q114 r s τ).2 = α * (q114 r s τ).1 := by
  rw [q114]
  by_cases h : q113 r s τ
  · rw [dif_pos h]
    exact q136 α (q110 r s τ).1 (q110 r s τ).2 τ (q135 α r s τ hs)
  · rw [dif_neg h]; exact hs
termination_by N - q19 s
decreasing_by exact h.2

private lemma q137 {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (q117 r s τ).2 = α * (q117 r s τ).1 := by
  dsimp only [q117]
  by_cases hr : q18 r
  · rw [dif_pos hr]
    by_cases h1 : ((q57 hr s).erase (q58 hr s τ)).Nonempty
    · rw [dif_pos h1]
      by_cases h2 : (((q57 hr s).erase (q58 hr s τ)).erase
          (q105 hr ((q57 hr s).erase (q58 hr s τ)) h1)).Nonempty
      · rw [dif_pos h2]; simp [hs, mul_assoc]
      · rw [dif_neg h2]; exact hs
    · rw [dif_neg h1]; exact hs
  · rw [dif_neg hr]; exact hs

private lemma q138 {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (q122 r s τ).2 = α * (q122 r s τ).1 := by
  rw [q122]
  by_cases h : q121 r s τ
  · rw [dif_pos h]
    exact q138 α (q117 r s τ).1 (q117 r s τ).2 τ (q137 α r s τ hs)
  · rw [dif_neg h]; exact hs
termination_by q19 s
decreasing_by exact h.2.2

def q139 (g : ℕ) : Type :=
  Σ α : MapInvol g, { τ : Fin (4 * (g + 1)) // τ ∈ q22 α.1 }

def q140 (g : ℕ) : Type :=
  { α : q0 (4 * (g + 1)) // ¬ q18 (α.1 * finRotate (4 * (g + 1))) }

private lemma q141 {g : ℕ} {p₁ p₂ : q139 g}
    (h1 : p₁.1 = p₂.1) (h2 : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨a₁, ⟨t₁, ht₁⟩⟩
  rcases p₂ with ⟨a₂, ⟨t₂, ht₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2
  rfl

private lemma q142 (g : ℕ) (p : q139 g) :
    q125 (finRotate (4 * (g + 1))) (p.1.1 * finRotate (4 * (g + 1))) p.2.1 := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  set hr₀ := q24 (4 * (g + 1)) hN
  set s₀ := p.1.1 * finRotate (4 * (g + 1))
  have hs₀_full : q18 s₀ := ⟨p.1.2.2.2.1, p.1.2.2.2.2⟩
  have hcnt1 : q19 s₀ = 1 := (q21 hN s₀).mpr hs₀_full
  have hcard1 : (q57 hr₀ s₀).card = 1 := by
    rw [← q68 hr₀, hcnt1]
  have hmem := Finset.mem_filter.mp p.2.2
  refine ⟨hr₀, hN, ?_, hmem.2.1, ?_, Or.inr ?_⟩
  · rw [hcnt1]; exact odd_one
  · intro m hm hm_ne
    exfalso
    have hsub : {m, q58 hr₀ s₀ p.2.1} ⊆ q57 hr₀ s₀ :=
      Finset.insert_subset_iff.mpr ⟨hm, Finset.singleton_subset_iff.mpr
        (q62 hr₀ s₀ p.2.1)⟩
    have h2 : 2 ≤ (q57 hr₀ s₀).card := by
      simpa [Finset.card_pair hm_ne] using Finset.card_le_card hsub
    omega
  · rw [q33 hN, Perm.one_apply, Perm.one_apply]
    exact hmem.2.2

private noncomputable def q143 (g : ℕ) (p : q139 g) : q140 g :=
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  let r₀ := finRotate (4 * (g + 1))
  let s₀ := p.1.1 * r₀
  let hloop := q131 r₀ s₀ p.2.1 (q142 g p)
  let hr_f : q18 (q114 r₀ s₀ p.2.1).1 := hloop.1.choose
  let q := q28 hr_f
  let α_out : Perm (Fin (4 * (g + 1))) := q * p.1.1 * q⁻¹
  have hinv_α : α_out * α_out = 1 := by
    dsimp only [α_out]
    calc (q * p.1.1 * q⁻¹) * (q * p.1.1 * q⁻¹)
        = q * (p.1.1 * p.1.1) * q⁻¹ := by group
      _ = q * 1 * q⁻¹ := by rw [p.1.2.1]
      _ = 1 := by group
  have hfpf_α : ∀ x, α_out x ≠ x := fun x => by
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    dsimp only [α_out]
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact p.1.2.2.1 w
  have hsf : (q114 r₀ s₀ p.2.1).2 = p.1.1 * (q114 r₀ s₀ p.2.1).1 :=
    q136 p.1.1 r₀ s₀ p.2.1 rfl
  have hconj_s : α_out * r₀ = q * (q114 r₀ s₀ p.2.1).2 * q⁻¹ := by
    dsimp only [α_out, q]
    calc (q28 hr_f * p.1.1 * (q28 hr_f)⁻¹) * r₀
        = (q28 hr_f * p.1.1 * (q28 hr_f)⁻¹) * (q28 hr_f * (q114 r₀ s₀ p.2.1).1 * (q28 hr_f)⁻¹) := by
          congr 1; exact (q31 hr_f).symm
      _ = q28 hr_f * (p.1.1 * (q114 r₀ s₀ p.2.1).1) * (q28 hr_f)⁻¹ := by group
      _ = q28 hr_f * (q114 r₀ s₀ p.2.1).2 * (q28 hr_f)⁻¹ := by rw [← hsf]
  have hτ0 : p.2.1 ≠ 0 := hloop.1.choose_spec.2.2.1
  have hτ_min : p.2.1 = q58 hr_f (q114 r₀ s₀ p.2.1).2 p.2.1 := hloop.2 hr_f
  have h0_min : q58 hr_f (q114 r₀ s₀ p.2.1).2 0 = 0 := by
    apply (q28 hr_f).injective
    apply Fin.ext
    have hle : (q28 hr_f (q58 hr_f (q114 r₀ s₀ p.2.1).2 0)).val ≤ (q28 hr_f 0).val :=
      q61 hr_f (Perm.SameCycle.refl _ 0)
    rw [q30 hr_f, Fin.val_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  have h0_in : (0 : Fin (4 * (g + 1))) ∈ q57 hr_f (q114 r₀ s₀ p.2.1).2 := by
    rw [q64 hr_f]; exact h0_min
  have hτ_in : p.2.1 ∈ q57 hr_f (q114 r₀ s₀ p.2.1).2 := by
    rw [q64 hr_f]; exact hτ_min.symm
  have h2_card : 2 ≤ (q57 hr_f (q114 r₀ s₀ p.2.1).2).card := by
    have hsub : {p.2.1, (0 : Fin (4 * (g + 1)))} ⊆ q57 hr_f (q114 r₀ s₀ p.2.1).2 :=
      Finset.insert_subset_iff.mpr ⟨hτ_in, Finset.singleton_subset_iff.mpr h0_in⟩
    simpa [Finset.card_pair hτ0] using Finset.card_le_card hsub
  have hcnt_sf : 2 ≤ q19 (q114 r₀ s₀ p.2.1).2 := by
    rw [q68 hr_f]; exact h2_card
  have hnon : ¬ q18 (α_out * r₀) := by
    have hp_r : q18 (q * (q114 r₀ s₀ p.2.1).1 * q⁻¹) := by
      rw [q31 hr_f]; exact q24 (4 * (g + 1)) hN
    intro hfull
    have hcnt1 : q19 (α_out * r₀) = 1 := (q21 hN _).mpr hfull
    rw [hconj_s, q99 hr_f hp_r (q30 hr_f)] at hcnt1
    omega
  ⟨⟨α_out, hinv_α, hfpf_α⟩, hnon⟩

private lemma q144 (g : ℕ) (α : q140 g) :
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    let hr₀ := q24 (4 * (g + 1)) (by omega)
    let s₀ := α.1.1 * finRotate (4 * (g + 1))
    let S₀ := q57 hr₀ s₀
    ∃ hS₀ : S₀.Nonempty,
      q126 (finRotate (4 * (g + 1))) s₀ (q105 hr₀ S₀ hS₀) := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  set hr₀ := q24 (4 * (g + 1)) hN
  set s₀ := α.1.1 * finRotate (4 * (g + 1))
  set S₀ := q57 hr₀ s₀
  have hodd : Odd (q19 s₀) := q20 g α.1 (finRotate (4 * (g + 1))) hr₀
  have hne1 : q19 s₀ ≠ 1 := fun h1 => α.2 ((q21 hN s₀).mp h1)
  have h3 : 3 ≤ S₀.card := by
    rw [← q68 hr₀]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hS₀, ?_⟩
  set τ₀ := q105 hr₀ S₀ hS₀
  have hτ₀_in : τ₀ ∈ S₀ := q106 hr₀ hS₀
  have hτ₀_min : q58 hr₀ s₀ τ₀ = τ₀ := (q64 hr₀).mp hτ₀_in
  have h0_in : (0 : Fin (4 * (g + 1))) ∈ S₀ := by
    rw [q64 hr₀]
    apply (q28 hr₀).injective
    apply Fin.ext
    have hle : (q28 hr₀ (q58 hr₀ s₀ 0)).val ≤ (q28 hr₀ 0).val :=
      q61 hr₀ (Perm.SameCycle.refl _ 0)
    rw [q30 hr₀, Fin.val_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  have hτ₀_ne0 : τ₀ ≠ 0 := by
    have hcard_er : 2 ≤ (S₀.erase 0).card := by
      rw [Finset.card_erase_of_mem h0_in]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (S₀.erase 0).card)
    have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
    have hmS : m ∈ S₀ := Finset.mem_of_mem_erase hm
    have hm_pos : q28 hr₀ 0 < q28 hr₀ m := by
      rw [q30 hr₀]
      exact Fin.pos_of_ne_zero (fun e => hm0 ((q28 hr₀).injective (by rw [e, q30 hr₀])))
    have hle := q107 hr₀ hS₀ hmS
    have hlt : q28 hr₀ 0 < q28 hr₀ τ₀ := lt_of_lt_of_le hm_pos hle
    exact fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  refine ⟨hr₀, hN, hodd, hτ₀_ne0, ?_, ?_⟩
  · intro m hm hm_ne
    rw [hτ₀_min] at hm_ne ⊢
    exact lt_of_le_of_ne (q107 hr₀ hS₀ hm) (fun e => hm_ne ((q28 hr₀).injective e))
  · by_cases hfix : s₀⁻¹ τ₀ = τ₀
    · exact Or.inl ⟨hfix, hτ₀_min.symm⟩
    · right
      have hsc : s₀.SameCycle τ₀ (s₀⁻¹ τ₀) :=
        Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl s₀ τ₀)
      have hle : q28 hr₀ τ₀ ≤ q28 hr₀ (s₀⁻¹ τ₀) := by
        conv_lhs => rw [← hτ₀_min]
        exact q61 hr₀ hsc
      exact lt_of_le_of_ne hle (fun e => hfix ((q28 hr₀).injective e).symm)

private noncomputable def q145 (g : ℕ) (α : q140 g) : q139 g :=
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  let r₀ := finRotate (4 * (g + 1))
  let hr₀ := q24 (4 * (g + 1)) hN
  let s₀ := α.1.1 * r₀
  let S₀ := q57 hr₀ s₀
  let spec := q144 g α
  let hS₀ := spec.choose
  let τ₀ := q105 hr₀ S₀ hS₀
  let hloop := q132 r₀ s₀ τ₀ spec.choose_spec
  let hr_b : q18 (q122 r₀ s₀ τ₀).1 := hloop.1.choose
  let q := q28 hr_b
  let α_rec : Perm (Fin (4 * (g + 1))) := q * α.1.1 * q⁻¹
  have hinv_α : α_rec * α_rec = 1 := by
    dsimp only [α_rec]
    calc (q * α.1.1 * q⁻¹) * (q * α.1.1 * q⁻¹)
        = q * (α.1.1 * α.1.1) * q⁻¹ := by group
      _ = q * 1 * q⁻¹ := by rw [α.1.2.1]
      _ = 1 := by group
  have hfpf_α : ∀ x, α_rec x ≠ x := fun x => by
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    dsimp only [α_rec]
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact α.1.2.2 w
  have hsb : (q122 r₀ s₀ τ₀).2 = α.1.1 * (q122 r₀ s₀ τ₀).1 :=
    q138 α.1.1 r₀ s₀ τ₀ rfl
  have hconj_s : α_rec * r₀ = q * (q122 r₀ s₀ τ₀).2 * q⁻¹ := by
    dsimp only [α_rec, q]
    calc (q28 hr_b * α.1.1 * (q28 hr_b)⁻¹) * r₀
        = (q28 hr_b * α.1.1 * (q28 hr_b)⁻¹) * (q28 hr_b * (q122 r₀ s₀ τ₀).1 * (q28 hr_b)⁻¹) := by
          congr 1; exact (q31 hr_b).symm
      _ = q28 hr_b * (α.1.1 * (q122 r₀ s₀ τ₀).1) * (q28 hr_b)⁻¹ := by group
      _ = q28 hr_b * (q122 r₀ s₀ τ₀).2 * (q28 hr_b)⁻¹ := by rw [← hsb]
  have hsb_full : q18 (q122 r₀ s₀ τ₀).2 :=
    (q21 hN _).mp hloop.2
  have hfull_rec : q18 (α_rec * r₀) := by
    rw [hconj_s]
    refine ⟨hsb_full.1.conj, fun x => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact hsb_full.2 w
  have hτ0_b : τ₀ ≠ 0 := hloop.1.choose_spec.2.2.1
  have hτ_rec0 : q τ₀ ≠ 0 := by
    intro e
    apply hτ0_b
    apply q.injective
    rw [e, q30 hr_b]
  have hsτ_ne : (q122 r₀ s₀ τ₀).2⁻¹ τ₀ ≠ τ₀ := by
    intro e
    apply hsb_full.2 τ₀
    have := congrArg (q122 r₀ s₀ τ₀).2 e
    simpa using this.symm
  have hdrop_b : q28 hr_b τ₀ < q28 hr_b ((q122 r₀ s₀ τ₀).2⁻¹ τ₀) := by
    rcases hloop.1.choose_spec.2.2.2.2 with ⟨hfix, _⟩ | hlt
    · exact absurd hfix hsτ_ne
    · exact hlt
  have hτ_drop : q τ₀ < (α_rec * r₀)⁻¹ (q τ₀) := by
    have hinv_eq : (α_rec * r₀)⁻¹ (q τ₀) = q ((q122 r₀ s₀ τ₀).2⁻¹ τ₀) := by
      rw [hconj_s, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
      simp only [Perm.mul_apply]
      rw [show q⁻¹ (q τ₀) = τ₀ by simp]
    rw [hinv_eq]
    exact hdrop_b
  have hmem_drop : q τ₀ ∈ q22 α_rec :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_rec0, hτ_drop⟩
  ⟨⟨α_rec, hinv_α, hfpf_α, hfull_rec.1, hfull_rec.2⟩, ⟨q τ₀, hmem_drop⟩⟩

private noncomputable def q146 (g : ℕ) : q139 g ≃ q140 g where
  toFun := q143 g
  invFun := q145 g
  left_inv p := by
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    have hN : 2 ≤ 4 * (g + 1) := by omega
    set r₀ := finRotate (4 * (g + 1))
    set s₀ := p.1.1 * r₀
    set hloop_f := q131 r₀ s₀ p.2.1 (q142 g p)
    set hr_f : q18 (q114 r₀ s₀ p.2.1).1 := hloop_f.1.choose
    set qf := q28 hr_f
    set α_out := q143 g p
    have hα_out : α_out.1.1 = qf * p.1.1 * qf⁻¹ := rfl
    have hsf : (q114 r₀ s₀ p.2.1).2 = p.1.1 * (q114 r₀ s₀ p.2.1).1 :=
      q136 p.1.1 r₀ s₀ p.2.1 rfl
    have hr₀_eq : r₀ = qf * (q114 r₀ s₀ p.2.1).1 * qf⁻¹ := (q31 hr_f).symm
    have hs₀_out : α_out.1.1 * r₀ = qf * (q114 r₀ s₀ p.2.1).2 * qf⁻¹ := by
      calc α_out.1.1 * r₀
          = (qf * p.1.1 * qf⁻¹) * (qf * (q114 r₀ s₀ p.2.1).1 * qf⁻¹) := by
            rw [hα_out]; congr 1
        _ = qf * (p.1.1 * (q114 r₀ s₀ p.2.1).1) * qf⁻¹ := by group
        _ = qf * (q114 r₀ s₀ p.2.1).2 * qf⁻¹ := by rw [← hsf]
    set hr₀ := q24 (4 * (g + 1)) hN
    set spec_b := q144 g α_out
    set hS₀ := spec_b.choose
    set τ₀ := q105 hr₀ (q57 hr₀ (α_out.1.1 * r₀)) hS₀
    have hτ₀_eq : τ₀ = qf p.2.1 := by
      have hp_r : q18 (qf * (q114 r₀ s₀ p.2.1).1 * qf⁻¹) := by
        rw [← hr₀_eq]; exact hr₀
      have hmins_img : q57 hr₀ (α_out.1.1 * r₀) =
          (q57 hr_f (q114 r₀ s₀ p.2.1).2).image qf := by
        rw [hs₀_out, ← q67 hr_f hp_r (q30 hr_f)]
        congr 1
      have hpos_qf : ∀ z, q28 hr₀ (qf z) = q28 hr_f z := fun z => by
        have h1 := q34 hr_f hp_r (q30 hr_f)
        rw [q50 hp_r hr₀ hr₀_eq.symm] at h1
        rw [h1, Perm.mul_apply]; simp
      have hτ_min := hloop_f.2 hr_f
      have hτ_in : p.2.1 ∈ q57 hr_f (q114 r₀ s₀ p.2.1).2 := by
        rw [q64 hr_f]; exact hτ_min.symm
      have hord_f := hloop_f.1.choose_spec.2.2.2.1
      refine q108 hr₀ hS₀ (by rw [hmins_img]; exact Finset.mem_image_of_mem qf hτ_in) ?_
      intro y hy
      rw [hmins_img, Finset.mem_image] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      rw [hpos_qf, hpos_qf]
      by_cases hmτ : m = p.2.1
      · rw [hmτ]
      · have hm_ne : m ≠ q58 hr_f (q114 r₀ s₀ p.2.1).2 p.2.1 := by
          rw [← hτ_min]; exact hmτ
        exact le_of_lt (hord_f m hm hm_ne |>.trans_eq (by rw [← hτ_min]))
    have hbwd_end : q122 r₀ (α_out.1.1 * r₀) τ₀ = (qf * r₀ * qf⁻¹, qf * s₀ * qf⁻¹) := by
      rw [hτ₀_eq, hs₀_out]
      conv_lhs => arg 1; rw [hr₀_eq]
      rw [q124 _ _ qf (q30 hr_f), q133 r₀ s₀ p.2.1 (q142 g p)]
      have hcnt1 : q19 s₀ = 1 :=
        (q21 hN s₀).mpr ⟨p.1.2.2.2.1, p.1.2.2.2.2⟩
      have hbwd_base : q122 r₀ s₀ p.2.1 = (r₀, s₀) := by
        rw [q122, dif_neg (fun hc => by have := hc.2.1; omega)]
      rw [hbwd_base]
    set hloop_b := q132 r₀ (α_out.1.1 * r₀) τ₀ spec_b.choose_spec
    set hr_b : q18 (q122 r₀ (α_out.1.1 * r₀) τ₀).1 := hloop_b.1.choose
    set qb := q28 hr_b
    have hqb_eq : qb = qf⁻¹ := by
      have hr_b_eq : (q122 r₀ (α_out.1.1 * r₀) τ₀).1 = qf * r₀ * qf⁻¹ := by
        rw [hbwd_end]
      have hp_b : q18 (qf * r₀ * qf⁻¹) := by
        rw [← hr_b_eq]; exact hr_b
      have h1 := q34 hr₀ hp_b (q30 hr_f)
      rw [q33 hN, one_mul] at h1
      rw [← h1]
      exact q50 hr_b hp_b hr_b_eq
    refine q141 (Subtype.ext ?_) ?_
    · change qb * α_out.1.1 * qb⁻¹ = p.1.1
      rw [hqb_eq, hα_out]
      group
    · change qb τ₀ = p.2.1
      rw [hqb_eq, hτ₀_eq]
      simp
  right_inv α := by
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    have hN : 2 ≤ 4 * (g + 1) := by omega
    set r₀ := finRotate (4 * (g + 1))
    set hr₀ := q24 (4 * (g + 1)) hN
    set s₀ := α.1.1 * r₀
    set spec_b := q144 g α
    set hS₀ := spec_b.choose
    set τ₀ := q105 hr₀ (q57 hr₀ s₀) hS₀
    set hloop_b := q132 r₀ s₀ τ₀ spec_b.choose_spec
    set hr_b : q18 (q122 r₀ s₀ τ₀).1 := hloop_b.1.choose
    set qb := q28 hr_b
    set p_rec := q145 g α
    have hα_rec : p_rec.1.1 = qb * α.1.1 * qb⁻¹ := rfl
    have hτ_rec : p_rec.2.1 = qb τ₀ := rfl
    have hsb : (q122 r₀ s₀ τ₀).2 = α.1.1 * (q122 r₀ s₀ τ₀).1 :=
      q138 α.1.1 r₀ s₀ τ₀ rfl
    have hr₀_eq : r₀ = qb * (q122 r₀ s₀ τ₀).1 * qb⁻¹ := (q31 hr_b).symm
    have hs₀_rec : p_rec.1.1 * r₀ = qb * (q122 r₀ s₀ τ₀).2 * qb⁻¹ := by
      calc p_rec.1.1 * r₀
          = (qb * α.1.1 * qb⁻¹) * (qb * (q122 r₀ s₀ τ₀).1 * qb⁻¹) := by
            rw [hα_rec]; congr 1
        _ = qb * (α.1.1 * (q122 r₀ s₀ τ₀).1) * qb⁻¹ := by group
        _ = qb * (q122 r₀ s₀ τ₀).2 * qb⁻¹ := by rw [← hsb]
    have hfwd_end : q114 r₀ (p_rec.1.1 * r₀) p_rec.2.1 = (qb * r₀ * qb⁻¹, qb * s₀ * qb⁻¹) := by
      rw [hτ_rec, hs₀_rec]
      conv_lhs => arg 1; rw [hr₀_eq]
      rw [q116 _ _ qb (q30 hr_b), q134 r₀ s₀ τ₀ spec_b.choose_spec]
      have hτ₀_min : τ₀ = q58 hr₀ s₀ τ₀ :=
        ((q64 hr₀).mp (q106 hr₀ hS₀)).symm
      have hfwd_base : q114 r₀ s₀ τ₀ = (r₀, s₀) := by
        rw [q114, dif_neg (fun hc => by
          obtain ⟨hr0, hne⟩ := hc.1
          have : hr0 = hr₀ := Subsingleton.elim _ _
          subst this
          exact hne hτ₀_min)]
      rw [hfwd_base]
    set hloop_f := q131 r₀ (p_rec.1.1 * r₀) p_rec.2.1 (q142 g p_rec)
    set hr_f : q18 (q114 r₀ (p_rec.1.1 * r₀) p_rec.2.1).1 := hloop_f.1.choose
    set qf := q28 hr_f
    have hqf_eq : qf = qb⁻¹ := by
      have hr_f_eq : (q114 r₀ (p_rec.1.1 * r₀) p_rec.2.1).1 = qb * r₀ * qb⁻¹ := by
        rw [hfwd_end]
      have hp_f : q18 (qb * r₀ * qb⁻¹) := by
        rw [← hr_f_eq]; exact hr_f
      have h1 := q34 hr₀ hp_f (q30 hr_b)
      rw [q33 hN, one_mul] at h1
      rw [← h1]
      exact q50 hr_f hp_f hr_f_eq
    apply Subtype.ext
    apply Subtype.ext
    change qf * p_rec.1.1 * qf⁻¹ = α.1.1
    rw [hqf_eq, hα_rec]
    group

private noncomputable def q147 (g : ℕ) :
    q139 g ≃ MapInvol g × Fin (2 * (g + 1)) :=
  (Equiv.sigmaCongrRight fun α => Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; exact q23 g α)).trans (Equiv.sigmaEquivProd _ _)

private noncomputable def q148 (g : ℕ) :
    q0 (4 * (g + 1)) ≃ MapInvol g ⊕ q140 g :=
  let e1 : q0 (4 * (g + 1)) ≃
      { α : q0 (4 * (g + 1)) // q18 (α.1 * finRotate (4 * (g + 1))) } ⊕ q140 g :=
    (Equiv.sumCompl (fun α : q0 (4 * (g + 1)) =>
      q18 (α.1 * finRotate (4 * (g + 1))))).symm
  let e2 : { α : q0 (4 * (g + 1)) // q18 (α.1 * finRotate (4 * (g + 1))) } ≃ MapInvol g :=
    { toFun := fun α => ⟨α.1.1, α.1.2.1, α.1.2.2, α.2.1, α.2.2⟩
      invFun := fun α => ⟨⟨α.1, α.2.1, α.2.2.1⟩, ⟨α.2.2.2.1, α.2.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  e1.trans (Equiv.sumCongr e2 (Equiv.refl _))

noncomputable instance (g : ℕ) : Fintype (MapInvol g) :=
  inferInstanceAs (Fintype { α : Perm (Fin (4 * (g + 1))) //
    α * α = 1 ∧ (∀ x, α x ≠ x) ∧
    (α * finRotate (4 * (g + 1))).IsCycle ∧ ∀ x, (α * finRotate (4 * (g + 1))) x ≠ x })

noncomputable instance (g : ℕ) : Fintype (q140 g) :=
  inferInstanceAs (Fintype { α : q0 (4 * (g + 1)) //
    ¬ q18 (α.1 * finRotate (4 * (g + 1))) })

private lemma q149 (g : ℕ) :
    mapCount (g + 1) * (2 * (g + 1) + 1) = oddDoubleFact (4 * (g + 1) - 1) := by
  have h1 : Nat.card (q0 (4 * (g + 1))) =
      Nat.card (MapInvol g) + Nat.card (q140 g) := by
    rw [Nat.card_congr (q148 g), Nat.card_sum]
  have h2 : Nat.card (q140 g) = Nat.card (MapInvol g) * (2 * (g + 1)) := by
    rw [← Nat.card_congr (q146 g), Nat.card_congr (q147 g),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (2 * (g + 1))), Fintype.card_fin]
  have h3 : Nat.card (q0 (4 * (g + 1))) = oddDoubleFact (4 * (g + 1) - 1) := by
    rw [show 4 * (g + 1) = 2 * (2 * (g + 1)) by ring, q15]
  dsimp only [mapCount]
  rw [← h3, h1, h2]
  ring

private lemma q150 :
    ∀ n : ℕ,
      mapCount n = (4 * n).factorial / (2 ^ (2 * n) * (2 * n + 1).factorial) ∧
        mapCount n = oddDoubleFact (4 * n - 1) / (2 * n + 1)
  | 0 => by
    simp [mapCount, oddDoubleFact]
  | g + 1 => by
    have hm := q149 g
    have h2 : mapCount (g + 1) = oddDoubleFact (4 * (g + 1) - 1) / (2 * (g + 1) + 1) := by
      rw [← hm, Nat.mul_div_cancel _ (by omega)]
    have hodd := q16 (2 * (g + 1))
    have h4 : 2 * (2 * (g + 1)) = 4 * (g + 1) := by ring
    rw [h4] at hodd
    have hmul : mapCount (g + 1) * (2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial) =
        (4 * (g + 1)).factorial := by
      rw [Nat.factorial_succ (2 * (g + 1))]
      calc mapCount (g + 1) * (2 ^ (2 * (g + 1)) * ((2 * (g + 1) + 1) * (2 * (g + 1)).factorial))
          = (mapCount (g + 1) * (2 * (g + 1) + 1)) * (2 ^ (2 * (g + 1)) * (2 * (g + 1)).factorial) := by ring
        _ = oddDoubleFact (4 * (g + 1) - 1) * (2 ^ (2 * (g + 1)) * (2 * (g + 1)).factorial) := by rw [hm]
        _ = (4 * (g + 1)).factorial := hodd
    have hpos : 0 < 2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial :=
      mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
    have h1 : mapCount (g + 1) =
        (4 * (g + 1)).factorial / (2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial) :=
      Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmul
    exact ⟨h1, h2⟩

end ClassicalEnum

end OMA.P_oeis_a035319

theorem OMA.solution : type_of% @OMA.S_oeis_a035319.main :=
  OMA.P_oeis_a035319.q150
