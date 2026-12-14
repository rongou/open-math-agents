import OMAStatements.S_oeis_a000425

-- This proof uses permutation bijections from commit 2cba2303ff9b83791d9577e12c977af976bb24ef.

namespace A425W

open Finset Equiv

def ext {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) : Perm (Fin (n+1)) :=
  c.cycleRange.symm * (Perm.decomposeFin.symm (0, q)) * r.cycleRange

theorem ext_r {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) : ext r c q r = c := by
  simp [ext, Perm.mul_apply, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero]

theorem ext_sa {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) (j : Fin n) :
    ext r c q (r.succAbove j) = c.succAbove (q j) := by
  simp [ext, Perm.mul_apply, Perm.decomposeFin_symm_apply_succ]

theorem decompose_fst {n : ℕ} (p : Perm (Fin (n+1))) :
    (Perm.decomposeFin p).1 = p 0 := by
  simpa using
    (Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin p).1 (Perm.decomposeFin p).2).symm

theorem ext_surj {n : ℕ} (r c : Fin (n+1)) (p : Perm (Fin (n+1))) (hp : p r = c) :
    ∃ q, ext r c q = p := by
  let q := c.cycleRange * p * r.cycleRange.symm
  have h : (Perm.decomposeFin q).1 = 0 := by
    rw [decompose_fst]
    simp [q, Perm.mul_apply, hp, Fin.cycleRange_self]
  refine ⟨(Perm.decomposeFin q).2, ?_⟩
  rw [ext, ← h, Prod.mk.eta, Equiv.symm_apply_apply]
  simp [q, ← Perm.inv_def, ← mul_assoc]

theorem remove_card {n : ℕ} (r c : Fin (n+1)) (F : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel F] :
    (univ.filter (fun p : Perm (Fin (n+1)) => p r = c ∧ ∀ i, i ≠ r → ¬ F i (p i))).card =
    (univ.filter (fun q : Perm (Fin n) => ∀ i, ¬ F (r.succAbove i) (c.succAbove (q i)))).card := by
  symm
  apply Finset.card_bij (fun q _ => ext r c q)
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨ext_r r c q, ?_⟩
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [ext_sa]
    exact hq j
  · intro q1 _ q2 _ h
    apply Equiv.ext
    intro j
    have := congrArg (fun p : Perm (Fin (n+1)) => p (r.succAbove j)) h
    simp only [ext_sa] at this
    exact Fin.succAbove_right_injective this
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨q, hq⟩ := ext_surj r c p hp.1
    refine ⟨q, ?_, hq⟩
    simp only [mem_filter, mem_univ, true_and]
    intro j
    have := hp.2 (r.succAbove j) (Fin.succAbove_ne r j)
    rw [← hq, ext_sa] at this
    exact this


def Bd {m : ℕ} (x v : Fin m) : Prop := (v : ℕ) = x ∨ (v : ℕ) + 1 = x

instance {m : ℕ} : DecidableRel (@Bd m) := fun x v => by unfold Bd; infer_instance

def U (m : ℕ) : ℕ := (univ.filter (fun e : Perm (Fin m) => ∀ x, ¬ Bd x (e x))).card

def W (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => ∀ x, x ≠ k → ¬ Bd x (e x))).card

def T (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => Bd k (e k) ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def T0 (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => e k = k ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def Tm (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => (e k : ℕ) + 1 = k ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def R0 (m k : ℕ) : ℕ :=
  (univ.filter (fun q : Perm (Fin m) =>
    ∀ i, ¬ ((q i : ℕ) = i ∨ ((q i : ℕ) + 1 = i ∧ (i : ℕ) ≠ k)))).card

def R1 (m j : ℕ) : ℕ :=
  (univ.filter (fun q : Perm (Fin m) =>
    ∀ i, ¬ ((q i : ℕ) + 1 = i ∨ ((q i : ℕ) = i ∧ (i : ℕ) ≠ j)))).card

theorem split_card {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] : (univ.filter P).card =
      (univ.filter (fun a => P a ∧ Q a)).card + (univ.filter (fun a => P a ∧ ¬ Q a)).card := by
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

theorem fcard_congr {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) : (univ.filter P).card = (univ.filter Q).card := by
  rw [filter_congr (fun a _ => h a)]

theorem sa_val {n : ℕ} (k : Fin (n+1)) (i : Fin n) :
    (k.succAbove i : ℕ) = if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1 := by
  simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

theorem W_split (m : ℕ) (k : Fin m) : W m k = U m + T m k := by
  unfold W U T
  rw [split_card _ (fun e : Perm (Fin m) => ¬ Bd k (e k))]
  congr 1
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x = k
      · subst hx; exact h2
      · exact h1 x hx
    · intro h; exact ⟨fun x _ => h x, h k⟩
  · apply fcard_congr
    intro e
    simp [and_comm]

theorem T_split (m : ℕ) (k : Fin m) : T m k = T0 m k + Tm m k := by
  unfold T T0 Tm
  rw [split_card _ (fun e : Perm (Fin m) => e k = k)]
  congr 1 <;> apply fcard_congr <;> intro e <;> simp only [Bd, Fin.ext_iff]
  · tauto
  · have : (e k : ℕ) + 1 = k → (e k : ℕ) ≠ k := by omega
    tauto

theorem Tm_zero (m : ℕ) (k : Fin m) (hk : (k : ℕ) = 0) : Tm m k = 0 := by
  unfold Tm
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e _ h
  omega

/-- Relaxing one row condition adds exactly the permutations whose only hit is in that row
and has an allowed image. -/
theorem relax_count {m : ℕ} (F : Fin m → Fin m → Prop) [DecidableRel F] (r : Fin m)
    (S : Fin m → Prop) [DecidablePred S] (hS : ∀ v, S v → F r v) :
    (univ.filter (fun p : Perm (Fin m) => ∀ i, ¬ (F i (p i) ∧ ¬ (i = r ∧ S (p i))))).card =
      (univ.filter (fun p : Perm (Fin m) => ∀ i, ¬ F i (p i))).card +
      (univ.filter (fun p : Perm (Fin m) => S (p r) ∧ ∀ i, i ≠ r → ¬ F i (p i))).card := by
  rw [split_card _ (fun p : Perm (Fin m) => ∀ i, ¬ F i (p i))]
  congr 1
  · exact fcard_congr _ _ (fun p => ⟨And.right, fun h => ⟨fun i hi => h i hi.1, h⟩⟩)
  · apply fcard_congr
    intro p
    constructor
    · rintro ⟨h, hit⟩
      push Not at hit
      obtain ⟨i, hi⟩ := hit
      have hr : i = r ∧ S (p i) := by
        by_contra hn
        exact h i ⟨hi, hn⟩
      exact ⟨hr.1 ▸ hr.2, fun j hj hF => h j ⟨hF, fun he => hj he.1⟩⟩
    · rintro ⟨hs, h⟩
      refine ⟨fun i hi => ?_, fun clean => clean r (hS _ hs)⟩
      by_cases he : i = r
      · exact hi.2 ⟨he, he.symm ▸ hs⟩
      · exact h i he hi.1

theorem R0_fin (m : ℕ) (k : Fin m) : R0 m k = U m + Tm m k := by
  unfold R0 U Tm
  rw [← relax_count Bd k (fun v => (v : ℕ) + 1 = k) (fun _ h => Or.inr h)]
  apply fcard_congr
  intro p
  apply forall_congr'
  intro i
  simp only [Bd, Fin.ext_iff]
  omega

theorem R0_boundary (m k : ℕ) (hk : k = 0 ∨ m ≤ k) : R0 m k = U m := by
  unfold R0 U
  apply fcard_congr
  intro p
  apply forall_congr'
  intro i
  have hi := i.isLt
  dsimp [Bd]
  omega

theorem R1_fin (m : ℕ) (k : Fin m) : R1 m k = U m + T0 m k := by
  unfold R1 U T0
  rw [← relax_count Bd k (fun v => v = k) (fun _ h => Or.inl (congrArg Fin.val h))]
  apply fcard_congr
  intro p
  apply forall_congr'
  intro i
  simp only [Bd, Fin.ext_iff]
  omega

theorem T0_rem (n : ℕ) (k : Fin (n+1)) : T0 (n+1) k = R0 n k := by
  unfold T0 R0
  rw [remove_card k k Bd]
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  apply not_congr
  unfold Bd
  rw [sa_val, sa_val]
  split_ifs <;> omega

theorem Tm_rem (n : ℕ) (j : Fin n) : Tm (n+1) j.succ = R1 n j := by
  unfold Tm R1
  calc _ = (univ.filter (fun p : Perm (Fin (n+1)) =>
        p j.succ = j.castSucc ∧ ∀ i, i ≠ j.succ → ¬ Bd i (p i))).card := by
          apply fcard_congr
          intro e
          rw [Fin.ext_iff]
          simp only [Fin.val_succ, Fin.val_castSucc]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    _ = _ := remove_card _ _ _
    _ = _ := by
          apply fcard_congr
          intro q
          apply forall_congr'
          intro i
          apply not_congr
          unfold Bd
          rw [sa_val, sa_val]
          simp only [Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega


theorem contr_iff {m : ℕ} (c : Fin m) (e : Perm (Fin m)) :
    (∀ x : Fin (m+1), ¬ Bd x (Perm.decomposeFin.symm (c.succ, e) x)) ↔
    ∀ y : Fin m, (e y = c → (y : ℕ) ≠ 0) ∧ (e y ≠ c → ¬ Bd y (e y)) := by
  rw [Fin.forall_fin_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  have h0 : ¬ Bd (0 : Fin (m+1)) c.succ := by
    simp [Bd] <;> omega
  rw [and_iff_right h0]
  apply forall_congr'
  intro y
  by_cases hc : e y = c
  · rw [hc, swap_apply_right]
    simp [Bd] <;> omega
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hc (Fin.succ_injective _ h))]
    simp [Bd, hc] <;> omega

theorem contr_row {m : ℕ} (k : Fin m) (e : Perm (Fin m)) :
    (∀ x : Fin (m+1), ¬ Bd x (Perm.decomposeFin.symm ((e k).succ, e) x)) ↔
      (k : ℕ) ≠ 0 ∧ ∀ x, x ≠ k → ¬ Bd x (e x) := by
  rw [contr_iff]
  refine ⟨fun h => ⟨(h k).1 rfl, fun x hx => (h x).2 (fun he => hx (e.injective he))⟩, ?_⟩
  rintro ⟨hk, h⟩ x
  exact ⟨fun he => (e.injective he).symm ▸ hk, fun he => h x (fun hx => he (congrArg e hx))⟩

/-- The decomposition of a permutation at zero marks the row where its smaller
permutation may violate the board condition. -/
theorem contr (m : ℕ) : U (m+1) = ∑ k : Fin m, if (k : ℕ) = 0 then 0 else W m k := by
  have h : U (m+1) = (univ.filter (fun ke : Fin m × Perm (Fin m) =>
      (ke.1 : ℕ) ≠ 0 ∧ ∀ x, x ≠ ke.1 → ¬ Bd x (ke.2 x))).card := by
    unfold U
    symm
    apply Finset.card_bij (fun ke _ => Perm.decomposeFin.symm ((ke.2 ke.1).succ, ke.2))
    · intro ke hke
      simpa only [mem_filter, mem_univ, true_and, contr_row] using hke
    · rintro ⟨k, e⟩ _ ⟨l, f⟩ _ he
      have h := Perm.decomposeFin.symm.injective he
      simp only [Prod.mk.injEq] at h
      obtain ⟨hkl, rfl⟩ := h
      exact Prod.ext (e.injective (Fin.succ_injective _ hkl)) rfl
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      have hn : (Perm.decomposeFin p).1 ≠ 0 := by
        rw [decompose_fst]
        intro he
        simpa [Bd, he] using hp 0
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr hn
      let e := (Perm.decomposeFin p).2
      have he : Perm.decomposeFin.symm ((e (e.symm c)).succ, e) = p := by
        simp only [apply_symm_apply, e]
        rw [hc, Prod.mk.eta, Equiv.symm_apply_apply]
      refine ⟨(e.symm c, e), ?_, he⟩
      simp only [mem_filter, mem_univ, true_and, ← contr_row, he]
      exact hp
  rw [h, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · simp only [W, card_filter, ne_eq, hk, not_false_eq_true, true_and, if_false]

theorem recA (n : ℕ) : U (n+2) = n * U (n+1) + ∑ j : Fin n, T (n+1) j.succ := by
  simp only [contr (n+1), Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
    if_true, if_false, zero_add, W_split, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

def E (m : ℕ) : ℕ := ∑ k : Fin m, T m k

theorem recB (n : ℕ) : ∑ j : Fin n, T (n+1) j.succ = 2 * n * U n + E n := by
  have h1 : ∀ j : Fin n, T (n+1) j.succ = R0 n ((j : ℕ) + 1) + R1 n j := by
    intro j; rw [T_split, T0_rem, Tm_rem, Fin.val_succ]
  have h2 : ∑ j : Fin n, R0 n ((j : ℕ) + 1) = ∑ j : Fin n, R0 n j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => R0 n (j+1)), Fin.sum_univ_eq_sum_range (fun j => R0 n j)]
    have := Finset.sum_range_succ' (fun j => R0 n j) n
    rw [Finset.sum_range_succ, R0_boundary _ _ (Or.inr le_rfl),
      R0_boundary _ _ (Or.inl rfl)] at this
    omega
  rw [sum_congr rfl (fun j _ => h1 j), sum_add_distrib, h2]
  unfold E
  simp only [R0_fin, R1_fin, T_split, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem recC (n : ℕ) : E (n+1) = U n + ∑ j : Fin n, T (n+1) j.succ := by
  unfold E
  rw [Fin.sum_univ_succ, T_split, T0_rem, Tm_zero _ _ (by simp), Fin.val_zero,
    R0_boundary _ _ (Or.inl rfl), add_zero]

theorem U_rec (n : ℕ) : U (n+3) = (n+2) * U (n+2) + (n+2) * U (n+1) + U n := by
  have a1 := recA (n+1)
  have a0 := recA n
  have b1 := recB (n+1)
  have c := recC n
  generalize ∑ j : Fin (n+1), T (n+1+1) j.succ = S2 at a1 b1
  generalize ∑ j : Fin n, T (n+1) j.succ = S1 at a0 c
  generalize E (n+1) = E1 at b1 c
  zify at a1 a0 b1 c ⊢
  linear_combination a1 + b1 + c - a0



end A425W

namespace A425W

open Finset Equiv OMA.S_oeis_a000425

theorem hit_iff {m : ℕ} (x y : Fin (m+1)) : y.val = (x.val + 1) % (m+1) ↔ y = x + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

def one {m : ℕ} (s : Perm (Fin (m+1))) (k : Fin (m+1)) : Prop :=
  ∀ i, (s i = i ∨ s i = i + 1) ↔ i = k

instance {m : ℕ} (s : Perm (Fin (m+1))) : DecidablePred (one s) := fun k => by
  unfold one; infer_instance

theorem a_sum (m : ℕ) :
    (univ.filter (fun s : Perm (Fin (m+1)) => hits s = 1)).card =
      ∑ k : Fin (m+1), (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← card_filter]
  set Hs := univ.filter (fun i : Fin (m+1) => s i = i ∨ (s i).val = (i.val + 1) % (m+1)) with hHs
  have hone : ∀ k, one s k ↔ Hs = {k} := by
    intro k
    rw [Finset.ext_iff]
    unfold one
    apply forall_congr'
    intro i
    rw [hHs, mem_filter, mem_singleton, hit_iff]
    simp
  have hh : hits s = Hs.card := rfl
  rw [hh]
  by_cases h : Hs.card = 1
  · rw [if_pos h]
    obtain ⟨k0, hk0⟩ := card_eq_one.mp h
    have : univ.filter (fun k => one s k) = {k0} := by
      ext k
      simp [hone, hk0, eq_comm]
    rw [this, card_singleton]
  · rw [if_neg h, eq_comm, card_eq_zero, filter_eq_empty_iff]
    intro k _ hk
    rw [hone] at hk
    rw [hk, card_singleton] at h
    exact h rfl

theorem one_shift {m : ℕ} (s : Perm (Fin (m+1))) (k d : Fin (m+1)) :
    one s k ↔ one (permCongr (Equiv.addRight d) s) (k + d) := by
  have key : ∀ j, ((permCongr (Equiv.addRight d) s (j + d) = j + d ∨
      permCongr (Equiv.addRight d) s (j + d) = j + d + 1) ↔ j + d = k + d) ↔
      ((s j = j ∨ s j = j + 1) ↔ j = k) := by
    intro j
    have : (permCongr (Equiv.addRight d) s) (j + d) = s j + d := by simp
    rw [this, add_right_comm j d 1, add_left_inj, add_left_inj, add_left_inj]
  unfold one
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ : ∃ j, i = j + d := ⟨i - d, (sub_add_cancel i d).symm⟩
    exact (key j).2 (h j)
  · intro h j
    exact (key j).1 (h (j + d))

theorem one_card_eq {m : ℕ} (k : Fin (m+1)) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card =
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card := by
  apply Finset.card_equiv (Equiv.permCongr (Equiv.addRight (Fin.last m - k)))
  intro s
  simp only [mem_filter, mem_univ, true_and]
  have hk : k + (Fin.last m - k) = Fin.last m := by abel
  rw [one_shift s k (Fin.last m - k), hk]

theorem UA (m : ℕ) : U m = A000271 m := by
  unfold U A000271
  apply Finset.card_equiv (Equiv.inv (Perm (Fin m)))
  intro e
  simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply]
  unfold Bd
  constructor
  · intro h i
    have := h (e⁻¹ i)
    have e1 : e (e⁻¹ i) = i := by simp
    rw [e1] at this
    omega
  · intro h x
    have := h (e x)
    have e1 : e⁻¹ (e x) = x := by simp
    rw [e1] at this
    omega

def Hc {m : ℕ} (i v : Fin (m+1)) : Prop := v = i ∨ v = i + 1

instance {m : ℕ} : DecidableRel (@Hc m) := fun i v => by unfold Hc; infer_instance

theorem part1 (m : ℕ) : (univ.filter (fun p : Perm (Fin (m+1)) => p (Fin.last m) = Fin.last m ∧
    ∀ i, i ≠ Fin.last m → ¬ Hc i (p i))).card = A000271 m := by
  rw [remove_card]
  unfold A000271
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  simp only [Fin.succAbove_last]
  unfold Hc
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
  simp only [Fin.val_castSucc]
  omega

theorem part2 (m : ℕ) : (univ.filter (fun p : Perm (Fin (m+1)) => p (Fin.last m) = 0 ∧
    ∀ i, i ≠ Fin.last m → ¬ Hc i (p i))).card = U m := by
  rw [remove_card]
  unfold U
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  simp only [Fin.succAbove_last, Fin.succAbove_zero]
  unfold Hc Bd
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

theorem one_iff {m : ℕ} (s : Perm (Fin (m+1))) (k : Fin (m+1)) :
    one s k ↔ Hc k (s k) ∧ ∀ i, i ≠ k → ¬ Hc i (s i) := by
  change (∀ i, Hc i (s i) ↔ i = k) ↔ _
  constructor
  · exact fun h => ⟨(h k).2 rfl, fun i hi hh => hi ((h i).1 hh)⟩
  · rintro ⟨hh, h⟩ i
    exact ⟨fun hi => by_contra (fun hne => h i hne hi), fun he => he.symm ▸ hh⟩

theorem one_last (m : ℕ) (hm : 1 ≤ m) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card = A000271 m + U m := by
  have hl0 : Fin.last m ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rw [split_card _ (fun s : Perm (Fin (m+1)) => s (Fin.last m) = Fin.last m), ← part1, ← part2]
  congr 1 <;> apply fcard_congr <;> intro s <;>
    simp only [one_iff, Hc, Fin.last_add_one]
  · tauto
  · have : s (Fin.last m) = 0 → s (Fin.last m) ≠ Fin.last m :=
      fun h he => hl0 (he.symm.trans h)
    tauto

theorem a_formula (n : ℕ) (hn : 1 ≤ n) : a n = 2 * n * A000271 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    unfold a
    rw [if_pos rfl]
    unfold A000271
    rfl
  · unfold a
    rw [if_neg (by omega), a_sum, sum_congr rfl (fun k _ => one_card_eq k), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, one_last m hm, UA, Nat.add_sub_cancel]
    ring

end A425W

open A425W OMA.S_oeis_a000425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000425.main := by
  refine ⟨?_, a_formula⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_formula _ (by omega), a_formula _ (by omega), a_formula _ (by omega), a_formula _ (by omega)]
  have h1 : k + 4 - 1 = k + 3 := by omega
  have h2 : k + 4 - 2 = k + 2 := by omega
  have h3 : k + 4 - 3 = k + 1 := by omega
  have h4 : k + 2 - 1 = k + 1 := by omega
  have h5 : k + 3 - 1 = k + 2 := by omega
  have h6 : k + 1 - 1 = k := by omega
  simp only [h1, h2, h3, h4, h5, h6]
  have hr := U_rec k
  simp only [UA] at hr
  zify at hr
  push_cast
  linear_combination (2 * ((k:ℤ) + 4) * ((k:ℤ) + 3) * ((k:ℤ) + 1)) * hr
