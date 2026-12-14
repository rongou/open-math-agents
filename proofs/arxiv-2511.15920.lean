import OMAStatements.S_arxiv_2511_15920
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_arxiv_2511_15920

noncomputable section

open Classical
open OMA.S_arxiv_2511_15920

/-! ### Section 1: Inversions, Lehmer codes, adjacent swaps, and `AvoidsFour ↔ Cond1 ∧ Cond2` -/

private def invSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Cell n) :=
  (Finset.univ : Finset (Cell n)).filter fun c => c.1 < c.2 ∧ w c.2 < w c.1

private lemma mem_invSet {n : ℕ} {w : Equiv.Perm (Fin n)} {c : Cell n} :
    c ∈ invSet w ↔ c.1 < c.2 ∧ w c.2 < w c.1 := by
  simp [invSet]

private lemma zz0w {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w = (invSet w).card := by
  unfold inversions invSet
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private def lehmer {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ w j < w i).card

private lemma zz08 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w = ∑ i : Fin n, lehmer w i := by
  rw [zz0w]
  have hcard : (invSet w).card =
      ((Finset.univ : Finset (Fin n)).sigma fun i =>
        (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ w j < w i).card := by
    refine Finset.card_bij (fun c _ => ⟨c.1, c.2⟩) ?_ ?_ ?_
    · intro c hc
      rw [mem_invSet] at hc
      simp [hc]
    · intro c₁ _ c₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hij
      exact ⟨(i, j), mem_invSet.mpr hij, rfl⟩
  rw [hcard, Finset.card_sigma]
  rfl

private lemma zz06 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w = 0 ↔ w = 1 := by
  rw [zz0w, Finset.card_eq_zero]
  constructor
  · intro h
    have hmono : StrictMono w := by
      intro a b hab
      by_contra hle
      have hlt : w b < w a := lt_of_le_of_ne (not_lt.mp hle) (fun heq => hab.ne (w.injective heq).symm)
      have hm : (a, b) ∈ invSet w := mem_invSet.mpr ⟨hab, hlt⟩
      rw [h] at hm
      exact Finset.notMem_empty _ hm
    have hge : ∀ x : Fin n, x.val ≤ (w x).val := by
      intro x
      obtain ⟨v, hv⟩ := x
      induction v with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_lt hv
        have hlt : (w ⟨k, hk⟩).val < (w ⟨k + 1, hv⟩).val :=
          hmono (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hv⟩ from Fin.lt_def.mpr (Nat.lt_succ_self k))
        have h1 : k ≤ (w ⟨k, hk⟩).val := ih hk
        dsimp at hlt ⊢
        omega
    have hid : ∀ x : Fin n, w x = x := by
      intro x
      by_contra hne
      have hlt : x.val < (w x).val := lt_of_le_of_ne (hge x) fun heq => hne (Fin.ext heq.symm)
      have hsum_eq : ∑ y : Fin n, (w y).val = ∑ y : Fin n, y.val :=
        Fintype.sum_equiv w _ _ (fun _ => rfl)
      have hsum_lt : ∑ y : Fin n, y.val < ∑ y : Fin n, (w y).val :=
        Finset.sum_lt_sum (fun y _ => hge y) ⟨x, Finset.mem_univ x, hlt⟩
      omega
    ext x
    exact congrArg Fin.val (hid x)
  · rintro rfl
    ext ⟨a, b⟩
    simp only [mem_invSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    exact lt_asymm h1 h2

private def adjSwap {n : ℕ} (k : ℕ) (hk : k + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩

private lemma adjSwap_sq {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk * adjSwap k hk = 1 :=
  Equiv.swap_mul_self _ _

private lemma zz0q {n : ℕ} (k : ℕ) (hk : k + 1 < n) (x : Fin n) :
    adjSwap k hk (adjSwap k hk x) = x :=
  Equiv.swap_apply_self _ _ x

private lemma zz02 {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ :=
  Equiv.swap_apply_left _ _

private lemma zz01 {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk ⟨k + 1, hk⟩ = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  Equiv.swap_apply_right _ _

private lemma zz00 {n : ℕ} (k : ℕ) (hk : k + 1 < n) {x : Fin n}
    (h1 : x.val ≠ k) (h2 : x.val ≠ k + 1) : adjSwap k hk x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))

private lemma adjSwap_lt_of_ne {n : ℕ} (k : ℕ) (hk : k + 1 < n) {a b : Fin n}
    (hab : a < b) (hne : (a, b) ≠ (⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)) :
    adjSwap k hk a < adjSwap k hk b := by
  have ha : a.val < b.val := hab
  by_cases ha1 : a.val = k
  · have hne2 : b.val ≠ k + 1 := fun hb => hne (Prod.ext (Fin.ext ha1) (Fin.ext hb))
    have hsa : (adjSwap k hk a).val = k + 1 := by
      rw [show a = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext ha1, zz02]
    have hsb : (adjSwap k hk b).val = b.val := by
      rw [zz00 k hk (by omega) hne2]
    exact Fin.lt_def.mpr (by omega)
  · by_cases ha2 : a.val = k + 1
    · have hsa : (adjSwap k hk a).val = k := by
        rw [show a = ⟨k + 1, hk⟩ from Fin.ext ha2, zz01]
      have hsb : (adjSwap k hk b).val = b.val := by
        rw [zz00 k hk (by omega) (by omega)]
      exact Fin.lt_def.mpr (by omega)
    · have hsa : (adjSwap k hk a).val = a.val := by
        rw [zz00 k hk ha1 ha2]
      by_cases hb1 : b.val = k
      · have hsb : (adjSwap k hk b).val = k + 1 := by
          rw [show b = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext hb1, zz02]
        exact Fin.lt_def.mpr (by omega)
      · by_cases hb2 : b.val = k + 1
        · have hsb : (adjSwap k hk b).val = k := by
            rw [show b = ⟨k + 1, hk⟩ from Fin.ext hb2, zz01]
          exact Fin.lt_def.mpr (by omega)
        · have hsb : (adjSwap k hk b).val = b.val := by
            rw [zz00 k hk hb1 hb2]
          exact Fin.lt_def.mpr (by omega)

private lemma zz0o {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hlt : w ⟨k, Nat.lt_of_succ_lt hk⟩ < w ⟨k + 1, hk⟩) :
    inversions (w * adjSwap k hk) = inversions w + 1 := by
  rw [zz0w, zz0w]
  let s := adjSwap k hk
  let p₀ : Cell n := (⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)
  have hp₀_mem : p₀ ∈ invSet (w * s) := by
    rw [mem_invSet]
    refine ⟨Fin.lt_def.mpr (Nat.lt_succ_self k), ?_⟩
    show w (s ⟨k + 1, hk⟩) < w (s ⟨k, Nat.lt_of_succ_lt hk⟩)
    rw [zz01, zz02]
    exact hlt
  rw [← Finset.card_erase_add_one hp₀_mem]
  congr 1
  refine Finset.card_bij (fun c _ => (s c.1, s c.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_erase, mem_invSet] at hab
    rw [mem_invSet]
    exact ⟨adjSwap_lt_of_ne k hk hab.2.1 hab.1, hab.2.2⟩
  · intro c₁ _ c₂ _ heq
    exact Prod.ext (s.injective (congrArg Prod.fst heq)) (s.injective (congrArg Prod.snd heq))
  · intro ⟨a, b⟩ hab
    rw [mem_invSet] at hab
    have hne : (a, b) ≠ p₀ := by
      intro heq
      have h1 : a = ⟨k, Nat.lt_of_succ_lt hk⟩ := congrArg Prod.fst heq
      have h2 : b = ⟨k + 1, hk⟩ := congrArg Prod.snd heq
      subst h1; subst h2; exact lt_asymm hlt hab.2
    refine ⟨(s a, s b), ?_, Prod.ext (zz0q k hk a) (zz0q k hk b)⟩
    rw [Finset.mem_erase, mem_invSet]
    refine ⟨?_, adjSwap_lt_of_ne k hk hab.1 hne, ?_⟩
    · intro heq
      have h1 : s a = ⟨k, Nat.lt_of_succ_lt hk⟩ := congrArg Prod.fst heq
      have h2 : s b = ⟨k + 1, hk⟩ := congrArg Prod.snd heq
      have ha' : a = ⟨k + 1, hk⟩ := by
        have := congrArg s h1
        rw [zz0q, zz02] at this; exact this
      have hb' : b = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        have := congrArg s h2
        rw [zz0q, zz01] at this; exact this
      have : a.val < b.val := hab.1
      rw [ha', hb'] at this; simp at this
    · show w (s (s b)) < w (s (s a))
      rw [zz0q, zz0q]
      exact hab.2

private lemma zz0x {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hgt : w ⟨k + 1, hk⟩ < w ⟨k, Nat.lt_of_succ_lt hk⟩) :
    inversions (w * adjSwap k hk) + 1 = inversions w := by
  have hlt : (w * adjSwap k hk) ⟨k, Nat.lt_of_succ_lt hk⟩ < (w * adjSwap k hk) ⟨k + 1, hk⟩ := by
    simp only [Equiv.Perm.mul_apply, zz02, zz01]
    exact hgt
  have h := zz0o (w * adjSwap k hk) k hk hlt
  rw [mul_assoc, adjSwap_sq, mul_one] at h
  exact h.symm

/-- Subadditivity and exact additivity criterion for inversions of a product `u * v`. -/
private lemma zz0b {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    inversions (u * v) ≤ inversions u + inversions v ∧
    (inversions (u * v) = inversions u + inversions v ↔
      (∀ a b : Fin n, a < b → v b < v a → u (v b) < u (v a)) ∧
      (∀ a b : Fin n, a < b → u b < u a → v⁻¹ a < v⁻¹ b)) := by
  rw [zz0w, zz0w, zz0w]
  let A := (invSet (u * v)).filter fun c => v c.1 < v c.2
  let B := (invSet (u * v)).filter fun c => v c.2 < v c.1
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [A, B, Finset.mem_filter] at hc1 hc2
    exact lt_asymm hc1.2 hc2.2
  have hAB_union : A ∪ B = invSet (u * v) := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, mem_invSet]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (fun heq => h.1.ne (v.injective heq)) with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_uv : (invSet (u * v)).card = A.card + B.card := by
    rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
  let A' := A.image fun c => (v c.1, v c.2)
  have hA_card : A.card = A'.card := by
    refine (Finset.card_image_of_injective A ?_).symm
    intro c₁ c₂ heq
    exact Prod.ext (v.injective (congrArg Prod.fst heq)) (v.injective (congrArg Prod.snd heq))
  have hA'_sub : A' ⊆ invSet u := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [A, Finset.mem_filter, mem_invSet, Equiv.Perm.mul_apply] at hab ⊢
    exact ⟨hab.2, hab.1.2⟩
  have hB_sub : B ⊆ invSet v := by
    intro ⟨a, b⟩ hab
    simp only [B, Finset.mem_filter, mem_invSet] at hab ⊢
    exact ⟨hab.1.1, hab.2⟩
  have hAle : A.card ≤ (invSet u).card := by rw [hA_card]; exact Finset.card_le_card hA'_sub
  have hBle : B.card ≤ (invSet v).card := Finset.card_le_card hB_sub
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hA'_eq : A' = invSet u := Finset.eq_of_subset_of_card_le hA'_sub (by omega)
    have hB_eq : B = invSet v := Finset.eq_of_subset_of_card_le hB_sub (by omega)
    constructor
    · intro a b hab hvba
      have hm : (a, b) ∈ B := by rw [hB_eq]; exact mem_invSet.mpr ⟨hab, hvba⟩
      simp only [B, Finset.mem_filter, mem_invSet, Equiv.Perm.mul_apply] at hm
      exact hm.1.2
    · intro a b hab huba
      have hm : (a, b) ∈ A' := by rw [hA'_eq]; exact mem_invSet.mpr ⟨hab, huba⟩
      rcases Finset.mem_image.mp hm with ⟨⟨x, y⟩, hxy, hpair⟩
      have hx : x = v⁻¹ a := by
        have h1 : v x = a := congrArg Prod.fst hpair
        have := congrArg (v⁻¹ : Equiv.Perm (Fin n)) h1
        simpa using this
      have hy : y = v⁻¹ b := by
        have h2 : v y = b := congrArg Prod.snd hpair
        have := congrArg (v⁻¹ : Equiv.Perm (Fin n)) h2
        simpa using this
      simp only [A, Finset.mem_filter, mem_invSet] at hxy
      rw [← hx, ← hy]
      exact hxy.1.1
  · rintro ⟨h1, h2⟩
    have hB_eq : B = invSet v := by
      refine Finset.Subset.antisymm hB_sub fun ⟨a, b⟩ hab => ?_
      rw [mem_invSet] at hab
      simp only [B, Finset.mem_filter, mem_invSet, Equiv.Perm.mul_apply]
      exact ⟨⟨hab.1, h1 a b hab.1 hab.2⟩, hab.2⟩
    have hA'_eq : A' = invSet u := by
      refine Finset.Subset.antisymm hA'_sub fun ⟨a, b⟩ hab => ?_
      rw [mem_invSet] at hab
      rw [Finset.mem_image]
      refine ⟨(v⁻¹ a, v⁻¹ b), ?_, by simp⟩
      simp only [A, Finset.mem_filter, mem_invSet, Equiv.Perm.mul_apply]
      have hvv : ∀ x, v (v⁻¹ x) = x := fun x => Equiv.apply_symm_apply v x
      rw [hvv, hvv]
      exact ⟨⟨h2 a b hab.1 hab.2, hab.2⟩, hab.1⟩
    rw [hcard_uv, hA_card, hA'_eq, hB_eq]

private def Cond1 {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → lehmer w j ≤ lehmer w i + 1

private def Cond2 {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i k j : Fin n, i < k → k < j → lehmer w k < lehmer w i → lehmer w k < lehmer w j →
    i.val + lehmer w i < j.val + lehmer w k

private lemma zz1d {n : ℕ} (w : Equiv.Perm (Fin n)) (a b c d : Fin n)
    (p : Fin 4 → Fin 4)
    (h01 : w a < w b ↔ p 0 < p 1) (h02 : w a < w c ↔ p 0 < p 2) (h03 : w a < w d ↔ p 0 < p 3)
    (h12 : w b < w c ↔ p 1 < p 2) (h13 : w b < w d ↔ p 1 < p 3) (h23 : w c < w d ↔ p 2 < p 3)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp_inj : Function.Injective p) :
    ∀ x y : Fin 4, w (![a, b, c, d] x) < w (![a, b, c, d] y) ↔ p x < p y := by
  have flip : ∀ {u v : Fin n} {r s : Fin 4}, u ≠ v → r ≠ s →
      (w u < w v ↔ r < s) → (w v < w u ↔ s < r) := by
    intro u v r s huv hrs hiff
    have hwu : w u ≠ w v := fun h => huv (w.injective h)
    constructor
    · intro hlt
      rcases lt_or_gt_of_ne hrs with h | h
      · exact absurd (hiff.mpr h) (lt_asymm hlt)
      · exact h
    · intro hlt
      rcases lt_or_gt_of_ne hwu with h | h
      · exact absurd (hiff.mp h) (lt_asymm hlt)
      · exact h
  intro x y
  fin_cases x <;> fin_cases y
  · simp
  · exact h01
  · exact h02
  · exact h03
  · exact flip hab (fun h => by cases hp_inj h) h01
  · simp
  · exact h12
  · exact h13
  · exact flip hac (fun h => by cases hp_inj h) h02
  · exact flip hbc (fun h => by cases hp_inj h) h12
  · simp
  · exact h23
  · exact flip had (fun h => by cases hp_inj h) h03
  · exact flip hbd (fun h => by cases hp_inj h) h13
  · exact flip hcd (fun h => by cases hp_inj h) h23
  · simp

private lemma zz1f {n : ℕ} {a b c d : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    StrictMono (![a, b, c, d] : Fin 4 → Fin n) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;>
    first | exact h1 | exact h2 | exact h3
          | exact lt_trans h1 h2 | exact lt_trans h2 h3 | exact lt_trans (lt_trans h1 h2) h3

private lemma avoids14_iff_cond1 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∀ p ∈ ([![0, 3, 2, 1], ![0, 3, 1, 2]] : List (Fin 4 → Fin 4)),
      ¬ ∃ e : Fin 4 → Fin n, StrictMono e ∧ ∀ i j : Fin 4, w (e i) < w (e j) ↔ p i < p j) ↔
    Cond1 w := by
  constructor
  · intro hav i j hij
    by_contra hgt
    have hge : lehmer w i + 2 ≤ lehmer w j := by omega
    have hwi_lt_wj : w i < w j := by
      by_contra hle
      have hwji : w j < w i := lt_of_le_of_ne (not_lt.mp hle) (fun h => hij.ne (w.injective h).symm)
      have hsub : (Finset.univ.filter fun t : Fin n => j < t ∧ w t < w j) ⊆
          (Finset.univ.filter fun t : Fin n => i < t ∧ w t < w i) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨lt_trans hij ht.1, lt_trans ht.2 hwji⟩
      have := Finset.card_le_card hsub
      unfold lehmer at hge
      omega
    let S := (Finset.univ : Finset (Fin n)).filter fun t => j < t ∧ w i < w t ∧ w t < w j
    have hS_card : 2 ≤ S.card := by
      let Sj := (Finset.univ : Finset (Fin n)).filter fun t => j < t ∧ w t < w j
      let Si := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ w t < w i
      have hsub : Sj ⊆ S ∪ Si := by
        intro t ht
        simp only [Sj, S, Si, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases lt_or_gt_of_ne (fun h => (lt_trans hij ht.1).ne (w.injective h).symm) with hlt | hgt'
        · exact Or.inr ⟨lt_trans hij ht.1, hlt⟩
        · exact Or.inl ⟨ht.1, hgt', ht.2⟩
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le S Si)
      have hSj : Sj.card = lehmer w j := rfl
      have hSi : Si.card = lehmer w i := rfl
      omega
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hpair : ∃ a b : Fin n, j < a ∧ a < b ∧ w i < w a ∧ w a < w j ∧ w i < w b ∧ w b < w j := by
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact ⟨t₁, t₂, ht₁.1, hlt, ht₁.2.1, ht₁.2.2, ht₂.2.1, ht₂.2.2⟩
      · exact ⟨t₂, t₁, ht₂.1, hgt', ht₂.2.1, ht₂.2.2, ht₁.2.1, ht₁.2.2⟩
    rcases hpair with ⟨a, b, hja, hab, hia, haj, hib, hbj⟩
    rcases lt_or_gt_of_ne (fun h => hab.ne (w.injective h)) with hwab | hwba
    · apply hav ![0, 3, 1, 2] (by simp)
      refine ⟨![i, j, a, b], zz1f hij hja hab,
        zz1d w i j a b ![0, 3, 1, 2]
          (by simp [hwi_lt_wj]) (by simp [hia]) (by simp [hib])
          (by simp [not_lt_of_gt haj]) (by simp [not_lt_of_gt hbj]) (by simp [hwab])
          hij.ne (lt_trans hij hja).ne (lt_trans (lt_trans hij hja) hab).ne
          hja.ne (lt_trans hja hab).ne hab.ne (by decide)⟩
    · apply hav ![0, 3, 2, 1] (by simp)
      refine ⟨![i, j, a, b], zz1f hij hja hab,
        zz1d w i j a b ![0, 3, 2, 1]
          (by simp [hwi_lt_wj]) (by simp [hia]) (by simp [hib])
          (by simp [not_lt_of_gt haj]) (by simp [not_lt_of_gt hbj]) (by simp [not_lt_of_gt hwba])
          hij.ne (lt_trans hij hja).ne (lt_trans (lt_trans hij hja) hab).ne
          hja.ne (lt_trans hja hab).ne hab.ne (by decide)⟩
  · intro hc1 p hp ⟨e, he_mono, hpat⟩
    have hrel : w (e 0) < w (e 2) ∧ w (e 2) < w (e 1) ∧ w (e 0) < w (e 3) ∧ w (e 3) < w (e 1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨(hpat 0 2).mpr (by decide), (hpat 2 1).mpr (by decide),
               (hpat 0 3).mpr (by decide), (hpat 3 1).mpr (by decide)⟩
    let I := (Finset.univ : Finset (Fin n)).filter fun m => e 0 ≤ m ∧ m < e 1
    have hI_ne : I.Nonempty := ⟨e 0, by simp [I, he_mono (show (0 : Fin 4) < 1 by decide)]⟩
    obtain ⟨m, hmI, hm_min⟩ := Finset.exists_min_image I w hI_ne
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hmI
    have hwm_le : w m ≤ w (e 0) := hm_min (e 0) (by simp [I, he_mono (show (0 : Fin 4) < 1 by decide)])
    let Sm := (Finset.univ : Finset (Fin n)).filter fun t => m < t ∧ w t < w m
    let Sj := (Finset.univ : Finset (Fin n)).filter fun t => e 1 < t ∧ w t < w (e 1)
    have hsub : insert (e 2) (insert (e 3) Sm) ⊆ Sj := by
      intro t ht
      simp only [Finset.mem_insert, Sm, Sj, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with rfl | rfl | ⟨hmt, hwtm⟩
      · exact ⟨he_mono (show (1 : Fin 4) < 2 by decide), hrel.2.1⟩
      · exact ⟨he_mono (show (1 : Fin 4) < 3 by decide), hrel.2.2.2⟩
      · refine ⟨?_, lt_trans (lt_of_lt_of_le hwtm hwm_le) (lt_trans hrel.1 hrel.2.1)⟩
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · exact not_lt_of_ge (le_trans hwm_le (le_of_lt (lt_trans hrel.1 hrel.2.1))) hwtm
        · have htI : t ∈ I := by simp [I, le_trans hmI.1 (le_of_lt hmt), hlt]
          exact not_le_of_gt hwtm (hm_min t htI)
    have he2_ne_e3 : e 2 ≠ e 3 := (he_mono (show (2 : Fin 4) < 3 by decide)).ne
    have he2_not : e 2 ∉ Sm := by
      simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      intro _; exact le_trans hwm_le (le_of_lt hrel.1)
    have he3_not : e 3 ∉ Sm := by
      simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      intro _; exact le_trans hwm_le (le_of_lt hrel.2.2.1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [he2_ne_e3, he2_not]),
        Finset.card_insert_of_notMem he3_not] at hcard
    have hbound := hc1 m (e 1) hmI.2
    have hSm : Sm.card = lehmer w m := rfl
    have hSj : Sj.card = lehmer w (e 1) := rfl
    omega

private lemma zz0i {n : ℕ} (w : Equiv.Perm (Fin n)) :
    AvoidsFour w ↔ Cond1 w ∧ Cond2 w := by
  have hsplit : AvoidsFour w ↔
      (∀ p ∈ ([![0, 3, 2, 1], ![0, 3, 1, 2]] : List (Fin 4 → Fin 4)),
        ¬ ∃ e : Fin 4 → Fin n, StrictMono e ∧ ∀ i j : Fin 4, w (e i) < w (e j) ↔ p i < p j) ∧
      (∀ p ∈ ([![3, 0, 2, 1], ![2, 0, 3, 1]] : List (Fin 4 → Fin 4)),
        ¬ ∃ e : Fin 4 → Fin n, StrictMono e ∧ ∀ i j : Fin 4, w (e i) < w (e j) ↔ p i < p j) := by
    unfold AvoidsFour
    constructor
    · intro h
      refine ⟨fun p hp => h p ?_, fun p hp => h p ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro ⟨h1, h2⟩
      dsimp only
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h1 _ (by simp)
      · exact h1 _ (by simp)
      · exact h2 _ (by simp)
      · exact h2 _ (by simp)
  rw [hsplit, avoids14_iff_cond1]
  refine ⟨fun ⟨hc1, h41⟩ => ⟨hc1, ?_⟩, fun ⟨hc1, hc2⟩ => ⟨hc1, ?_⟩⟩
  · intro i k j hik hkj hki hkj_l
    by_contra hge
    have hge' : j.val + lehmer w k ≤ i.val + lehmer w i := not_lt.mp hge
    have hlj_eq : lehmer w j = lehmer w k + 1 := by
      have := hc1 k j hkj; omega
    have hwk_lt_wj : w k < w j := by
      by_contra hle
      have hwjk : w j < w k := lt_of_le_of_ne (not_lt.mp hle) (fun h => hkj.ne (w.injective h).symm)
      have hsub : (Finset.univ.filter fun t : Fin n => j < t ∧ w t < w j) ⊆
          (Finset.univ.filter fun t : Fin n => k < t ∧ w t < w k) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨lt_trans hkj ht.1, lt_trans ht.2 hwjk⟩
      have := Finset.card_le_card hsub
      unfold lehmer at hlj_eq; omega
    let Smid := (Finset.univ : Finset (Fin n)).filter fun t => j < t ∧ w k < w t ∧ w t < w j
    have hSmid_ne : Smid.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : (Finset.univ.filter fun t : Fin n => j < t ∧ w t < w j) ⊆
          (Finset.univ.filter fun t : Fin n => k < t ∧ w t < w k) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        refine ⟨lt_trans hkj ht.1, ?_⟩
        rcases lt_or_gt_of_ne (fun h => (lt_trans hkj ht.1).ne (w.injective h).symm) with hlt | hgt'
        · exact hlt
        · have : t ∈ Smid := by simp [Smid, ht.1, hgt', ht.2]
          rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
      have := Finset.card_le_card hsub
      unfold lehmer at hlj_eq; omega
    obtain ⟨l, hl⟩ := hSmid_ne
    simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hwl_lt_wi : w l < w i := by
      by_contra hle
      have hwi_lt_wl : w i < w l := lt_of_le_of_ne (not_lt.mp hle)
        (fun h => (lt_trans hik (lt_trans hkj hl.1)).ne (w.injective h))
      let Si := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ w t < w i
      let Sm := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ t < j
      let Sk := (Finset.univ : Finset (Fin n)).filter fun t => k < t ∧ w t < w k
      have hsub : Si ⊆ Sm ∪ Sk := by
        intro t ht
        simp only [Si, Sm, Sk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        by_cases htj : t < j
        · exact Or.inl ⟨ht.1, htj⟩
        · have hjt : j < t := lt_of_le_of_ne (not_lt.mp htj) fun heq => by
            subst heq; exact not_lt_of_gt (lt_trans hwi_lt_wl hl.2.2) ht.2
          refine Or.inr ⟨lt_trans hkj hjt, ?_⟩
          rcases lt_or_gt_of_ne (fun h => (lt_trans hkj hjt).ne (w.injective h).symm) with hlt | hgt'
          · exact hlt
          · have hne_tl : t ≠ l := fun h => by subst h; exact lt_asymm hwi_lt_wl ht.2
            have hav14 := (avoids14_iff_cond1 w).mpr hc1
            have hpair : ∃ a b : Fin n, j < a ∧ a < b ∧ w k < w a ∧ w a < w j ∧ w k < w b ∧ w b < w j := by
              rcases lt_or_gt_of_ne hne_tl with h1 | h1
              · exact ⟨t, l, hjt, h1, hgt', lt_trans ht.2 (lt_trans hwi_lt_wl hl.2.2), hl.2.1, hl.2.2⟩
              · exact ⟨l, t, hl.1, h1, hl.2.1, hl.2.2, hgt', lt_trans ht.2 (lt_trans hwi_lt_wl hl.2.2)⟩
            rcases hpair with ⟨a, b, hja, hab, hka, haj, hkb, hbj⟩
            rcases lt_or_gt_of_ne (fun h => hab.ne (w.injective h)) with hwab | hwba
            · exfalso; apply hav14 ![0, 3, 1, 2] (by simp)
              refine ⟨![k, j, a, b], zz1f hkj hja hab,
                zz1d w k j a b ![0, 3, 1, 2]
                  (by simp [hwk_lt_wj]) (by simp [hka]) (by simp [hkb])
                  (by simp [not_lt_of_gt haj]) (by simp [not_lt_of_gt hbj]) (by simp [hwab])
                  hkj.ne (lt_trans hkj hja).ne (lt_trans (lt_trans hkj hja) hab).ne
                  hja.ne (lt_trans hja hab).ne hab.ne (by decide)⟩
            · exfalso; apply hav14 ![0, 3, 2, 1] (by simp)
              refine ⟨![k, j, a, b], zz1f hkj hja hab,
                zz1d w k j a b ![0, 3, 2, 1]
                  (by simp [hwk_lt_wj]) (by simp [hka]) (by simp [hkb])
                  (by simp [not_lt_of_gt haj]) (by simp [not_lt_of_gt hbj]) (by simp [not_lt_of_gt hwba])
                  hkj.ne (lt_trans hkj hja).ne (lt_trans (lt_trans hkj hja) hab).ne
                  hja.ne (lt_trans hja hab).ne hab.ne (by decide)⟩
      have hSm_card : Sm.card ≤ j.val - 1 - i.val := by
        have hsub2 : Sm.image Fin.val ⊆ Finset.Ico (i.val + 1) j.val := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_Ico]
          exact ⟨ht.1, ht.2⟩
        have h1 := Finset.card_le_card hsub2
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
        omega
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le Sm Sk)
      have hSi : Si.card = lehmer w i := rfl
      have hSk : Sk.card = lehmer w k := rfl
      have h1 : i.val < k.val := hik
      have h2 : k.val < j.val := hkj
      omega
    have hwk_lt_wi : w k < w i := lt_trans hl.2.1 hwl_lt_wi
    rcases lt_or_gt_of_ne (fun h => (lt_trans hik hkj).ne (w.injective h)) with hwij | hwji
    · apply h41 ![2, 0, 3, 1] (by simp)
      refine ⟨![i, k, j, l], zz1f hik hkj hl.1,
        zz1d w i k j l ![2, 0, 3, 1]
          (by simp [not_lt_of_gt hwk_lt_wi]) (by simp [hwij]) (by simp [not_lt_of_gt hwl_lt_wi])
          (by simp [hwk_lt_wj]) (by simp [hl.2.1]) (by simp [not_lt_of_gt hl.2.2])
          hik.ne (lt_trans hik hkj).ne (lt_trans (lt_trans hik hkj) hl.1).ne
          hkj.ne (lt_trans hkj hl.1).ne hl.1.ne (by decide)⟩
    · apply h41 ![3, 0, 2, 1] (by simp)
      refine ⟨![i, k, j, l], zz1f hik hkj hl.1,
        zz1d w i k j l ![3, 0, 2, 1]
          (by simp [not_lt_of_gt hwk_lt_wi]) (by simp [not_lt_of_gt hwji]) (by simp [not_lt_of_gt hwl_lt_wi])
          (by simp [hwk_lt_wj]) (by simp [hl.2.1]) (by simp [not_lt_of_gt hl.2.2])
          hik.ne (lt_trans hik hkj).ne (lt_trans (lt_trans hik hkj) hl.1).ne
          hkj.ne (lt_trans hkj hl.1).ne hl.1.ne (by decide)⟩
  · intro p hp ⟨e, he_mono, hpat⟩
    have hquad_exists : ∃ q : Fin n × Fin n × Fin n × Fin n,
        q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
        w q.2.1 < w q.2.2.2 ∧ w q.2.2.2 < w q.1 ∧ w q.2.2.2 < w q.2.2.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      refine ⟨(e 0, e 1, e 2, e 3), he_mono (by decide), he_mono (by decide), he_mono (by decide), ?_⟩
      rcases hp with rfl | rfl <;>
        exact ⟨(hpat 1 3).mpr (by decide), (hpat 3 0).mpr (by decide), (hpat 3 2).mpr (by decide)⟩
    let Q := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun q =>
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      w q.2.1 < w q.2.2.2 ∧ w q.2.2.2 < w q.1 ∧ w q.2.2.2 < w q.2.2.1
    have hQ_ne : Q.Nonempty := by
      rcases hquad_exists with ⟨q, hq⟩; exact ⟨q, by simp [Q, hq]⟩
    obtain ⟨⟨i, k, j, l⟩, hq_mem, hq_min⟩ :=
      Finset.exists_min_image Q (fun q => q.2.2.1.val - q.1.val) hQ_ne
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq_mem
    rcases hq_mem with ⟨hik, hkj, hjl, hwkl, hwli, hwlj⟩
    have hmid_lt : ∀ t : Fin n, i < t → t < j → w t < w l := by
      intro t hit htj
      by_contra hle
      have hwlt : w l < w t := lt_of_le_of_ne (not_lt.mp hle)
        (fun h => (lt_trans htj hjl).ne (w.injective h).symm)
      rcases lt_trichotomy t k with htk | rfl | hkt
      · have hm : (t, k, j, l) ∈ Q := by simp [Q, htk, hkj, hjl, hwkl, hwlt, hwlj]
        have hmin := hq_min _ hm
        dsimp only at hmin
        have h1 : i.val < t.val := hit; have h2 : t.val < j.val := htj
        omega
      · exact lt_asymm hwkl hwlt
      · have hm : (i, k, t, l) ∈ Q := by simp [Q, hik, hkt, lt_trans htj hjl, hwkl, hwli, hwlt]
        have hmin := hq_min _ hm
        dsimp only at hmin
        have h1 : i.val < t.val := hit; have h2 : t.val < j.val := htj
        omega
    let Mid := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ t < j
    have hMid_ne : Mid.Nonempty := ⟨k, by simp [Mid, hik, hkj]⟩
    obtain ⟨k', hk'M, hk'_min⟩ := Finset.exists_min_image Mid w hMid_ne
    simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk'M
    have hwk'l : w k' < w l := hmid_lt k' hk'M.1 hk'M.2
    let Sk' := (Finset.univ : Finset (Fin n)).filter fun t => k' < t ∧ w t < w k'
    let Si := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ w t < w i
    let Sj := (Finset.univ : Finset (Fin n)).filter fun t => j < t ∧ w t < w j
    have hSk'_gt_j : ∀ t ∈ Sk', j < t := by
      intro t ht
      simp only [Sk', Finset.mem_filter, Finset.mem_univ, true_and] at ht
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · exact lt_asymm (lt_trans hwk'l hwlj) ht.2
      · exact not_le_of_gt ht.2 (hk'_min t (by simp [Mid, lt_trans hk'M.1 ht.1, hlt]))
    have hl_not : l ∉ Sk' := by
      simp only [Sk', Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      intro _; exact le_of_lt hwk'l
    have hlk'_lt_lj : lehmer w k' < lehmer w j := by
      have hsub : insert l Sk' ⊆ Sj := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp [Sj, hjl, hwlj]
        · have hjt := hSk'_gt_j t ht'
          simp only [Sk', Sj, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
          exact ⟨hjt, lt_trans ht'.2 (lt_trans hwk'l hwlj)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hl_not] at hcard
      have hSk'_c : Sk'.card = lehmer w k' := rfl
      have hSj_c : Sj.card = lehmer w j := rfl
      omega
    have hsub_i : Mid ∪ insert l Sk' ⊆ Si := by
      intro t ht
      rcases Finset.mem_union.mp ht with htM | htS
      · simp only [Mid, Si, Finset.mem_filter, Finset.mem_univ, true_and] at htM ⊢
        exact ⟨htM.1, lt_trans (hmid_lt t htM.1 htM.2) hwli⟩
      · rcases Finset.mem_insert.mp htS with rfl | ht'
        · simp [Si, lt_trans (lt_trans hk'M.1 hk'M.2) hjl, hwli]
        · have hjt := hSk'_gt_j t ht'
          simp only [Sk', Si, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
          exact ⟨lt_trans (lt_trans hk'M.1 hk'M.2) hjt, lt_trans ht'.2 (lt_trans hwk'l hwli)⟩
    have hdisj : Disjoint Mid (insert l Sk') := by
      rw [Finset.disjoint_left]
      intro t htM htS
      simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and] at htM
      rcases Finset.mem_insert.mp htS with rfl | ht'
      · exact lt_asymm htM.2 hjl
      · exact lt_asymm htM.2 (hSk'_gt_j t ht')
    have hMid_card : Mid.card = j.val - 1 - i.val := by
      have himg : Mid.image Fin.val = Finset.Ico (i.val + 1) j.val := by
        ext x
        simp only [Finset.mem_image, Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, lt_trans h2 j.isLt⟩, ⟨h1, h2⟩, rfl⟩
      have h1 := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
      omega
    have hcard_i := Finset.card_le_card hsub_i
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hl_not, hMid_card] at hcard_i
    have hSk'_c : Sk'.card = lehmer w k' := rfl
    have hSi_c : Si.card = lehmer w i := rfl
    have h1 : i.val < k'.val := hk'M.1
    have h2 : k'.val < j.val := hk'M.2
    have hlk'_lt_li : lehmer w k' < lehmer w i := by omega
    have hcond2 := hc2 i k' j hk'M.1 hk'M.2 hlk'_lt_li hlk'_lt_lj
    omega

/-! ### Section 2: NilCoxeter algebra, Fomin–Kirillov divided differences, & uniqueness -/

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
private abbrev NC (n : ℕ) := Equiv.Perm (Fin n) → Poly n

private def actU {n : ℕ} (k : ℕ) (hk : k + 1 < n) (f : NC n) : NC n :=
  fun w => if w ⟨k + 1, hk⟩ < w ⟨k, Nat.lt_of_succ_lt hk⟩ then f (w * adjSwap k hk) else 0

private lemma actU_add {n : ℕ} (k : ℕ) (hk : k + 1 < n) (f g : NC n) :
    actU k hk (f + g) = actU k hk f + actU k hk g := by
  funext w; simp only [actU, Pi.add_apply]; split_ifs <;> simp

private lemma actU_smul {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p : Poly n) (f : NC n) :
    actU k hk (p • f) = p • actU k hk f := by
  funext w; simp only [actU, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma actU_sq {n : ℕ} (k : ℕ) (hk : k + 1 < n) (f : NC n) :
    actU k hk (actU k hk f) = 0 := by
  funext w
  simp only [actU, Pi.zero_apply]
  split_ifs with h1 h2
  · simp only [Equiv.Perm.mul_apply, zz02, zz01] at h2
    exact absurd h2 (not_lt_of_gt h1)
  · rfl
  · rfl

private lemma adjSwap_comm {n : ℕ} {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l) :
    adjSwap k hk * adjSwap l hl = adjSwap l hl * adjSwap k hk := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x.val = k
  · rw [show x = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext h1,
        zz00 l hl (by dsimp; omega) (by dsimp; omega), zz02,
        zz00 l hl (by dsimp; omega) (by dsimp; omega)]
  · by_cases h2 : x.val = k + 1
    · rw [show x = ⟨k + 1, hk⟩ from Fin.ext h2,
          zz00 l hl (by dsimp; omega) (by dsimp; omega), zz01,
          zz00 l hl (by dsimp; omega) (by dsimp; omega)]
    · by_cases h3 : x.val = l
      · rw [show x = ⟨l, Nat.lt_of_succ_lt hl⟩ from Fin.ext h3,
            zz02, zz00 k hk (by dsimp; omega) (by dsimp; omega),
            zz00 k hk (by dsimp; omega) (by dsimp; omega), zz02]
      · by_cases h4 : x.val = l + 1
        · rw [show x = ⟨l + 1, hl⟩ from Fin.ext h4,
              zz01, zz00 k hk (by dsimp; omega) (by dsimp; omega),
              zz00 k hk (by dsimp; omega) (by dsimp; omega), zz01]
        · rw [zz00 l hl h3 h4, zz00 k hk h1 h2,
              zz00 l hl h3 h4]

private lemma actU_comm {n : ℕ} {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l)
    (f : NC n) : actU k hk (actU l hl f) = actU l hl (actU k hk f) := by
  funext w
  simp only [actU]
  have h1 : (w * adjSwap k hk) ⟨l + 1, hl⟩ = w ⟨l + 1, hl⟩ := by
    simp only [Equiv.Perm.mul_apply]; rw [zz00 k hk (by dsimp; omega) (by dsimp; omega)]
  have h2 : (w * adjSwap k hk) ⟨l, Nat.lt_of_succ_lt hl⟩ = w ⟨l, Nat.lt_of_succ_lt hl⟩ := by
    simp only [Equiv.Perm.mul_apply]; rw [zz00 k hk (by dsimp; omega) (by dsimp; omega)]
  have h3 : (w * adjSwap l hl) ⟨k + 1, hk⟩ = w ⟨k + 1, hk⟩ := by
    simp only [Equiv.Perm.mul_apply]; rw [zz00 l hl (by dsimp; omega) (by dsimp; omega)]
  have h4 : (w * adjSwap l hl) ⟨k, Nat.lt_of_succ_lt hk⟩ = w ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    simp only [Equiv.Perm.mul_apply]; rw [zz00 l hl (by dsimp; omega) (by dsimp; omega)]
  rw [h1, h2, h3, h4]
  split_ifs
  · rw [mul_assoc, mul_assoc, adjSwap_comm hk hl hkl]
  · rfl
  · rfl
  · rfl

private lemma adjSwap_braid {n : ℕ} {k : ℕ} (hk : k + 2 < n) :
    adjSwap k (by omega) * adjSwap (k + 1) hk * adjSwap k (by omega) =
    adjSwap (k + 1) hk * adjSwap k (by omega) * adjSwap (k + 1) hk := by
  have hk1 : k + 1 < n := by omega
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let b : Fin n := ⟨k + 1, hk1⟩
  let c : Fin n := ⟨k + 2, hk⟩
  have hka : adjSwap k hk1 a = b := zz02 k hk1
  have hkb : adjSwap k hk1 b = a := zz01 k hk1
  have hkc : adjSwap k hk1 c = c := zz00 k hk1 (by dsimp [c]; omega) (by dsimp [c]; omega)
  have hla : adjSwap (k + 1) hk a = a := zz00 (k + 1) hk (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hlb : adjSwap (k + 1) hk b = c := zz02 (k + 1) hk
  have hlc : adjSwap (k + 1) hk c = b := zz01 (k + 1) hk
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h0 : x.val = k
  · rw [show x = a from Fin.ext h0, hka, hlb, hkc, hla, hka, hlb]
  · by_cases h1 : x.val = k + 1
    · rw [show x = b from Fin.ext h1, hkb, hla, hka, hlb, hkc, hlc]
    · by_cases h2 : x.val = k + 2
      · rw [show x = c from Fin.ext h2, hkc, hlc, hkb, hla]
      · rw [zz00 k hk1 h0 h1, zz00 (k + 1) hk h1 h2,
            zz00 k hk1 h0 h1, zz00 (k + 1) hk h1 h2]

private lemma actU_braid {n : ℕ} {k : ℕ} (hk : k + 2 < n) (f : NC n) :
    actU k (by omega) (actU (k + 1) hk (actU k (by omega) f)) =
    actU (k + 1) hk (actU k (by omega) (actU (k + 1) hk f)) := by
  have hk1 : k + 1 < n := by omega
  funext w
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let b : Fin n := ⟨k + 1, hk1⟩
  let c : Fin n := ⟨k + 2, hk⟩
  have hsk : ∀ v : Equiv.Perm (Fin n),
      (v * adjSwap k hk1) a = v b ∧
      (v * adjSwap k hk1) b = v a ∧
      (v * adjSwap k hk1) c = v c := fun v =>
    ⟨by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz02 k hk1),
     by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz01 k hk1),
     by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz00 k hk1 (by dsimp [c]; omega) (by dsimp [c]; omega))⟩
  have hsl : ∀ v : Equiv.Perm (Fin n),
      (v * adjSwap (k + 1) hk) a = v a ∧
      (v * adjSwap (k + 1) hk) b = v c ∧
      (v * adjSwap (k + 1) hk) c = v b := fun v =>
    ⟨by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz00 (k + 1) hk (by dsimp [a]; omega) (by dsimp [a]; omega)),
     by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz02 (k + 1) hk),
     by simp only [Equiv.Perm.mul_apply]; exact congrArg v (zz01 (k + 1) hk)⟩
  change (if w b < w a then
    if (w * adjSwap k hk1) c < (w * adjSwap k hk1) b then
      if (w * adjSwap k hk1 * adjSwap (k + 1) hk) b <
         (w * adjSwap k hk1 * adjSwap (k + 1) hk) a then
        f (w * adjSwap k hk1 * adjSwap (k + 1) hk * adjSwap k hk1)
      else 0
    else 0
  else 0) =
  (if w c < w b then
    if (w * adjSwap (k + 1) hk) b < (w * adjSwap (k + 1) hk) a then
      if (w * adjSwap (k + 1) hk * adjSwap k hk1) c <
         (w * adjSwap (k + 1) hk * adjSwap k hk1) b then
        f (w * adjSwap (k + 1) hk * adjSwap k hk1 * adjSwap (k + 1) hk)
      else 0
    else 0
  else 0)
  rw [(hsk w).2.2, (hsk w).2.1,
      (hsl (w * adjSwap k hk1)).2.1, (hsl (w * adjSwap k hk1)).1,
      (hsk w).2.2, (hsk w).1,
      (hsl w).2.1, (hsl w).1,
      (hsk (w * adjSwap (k + 1) hk)).2.2, (hsk (w * adjSwap (k + 1) hk)).2.1,
      (hsl w).2.2, (hsl w).1]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [mul_assoc w, mul_assoc w, adjSwap_braid hk, ← mul_assoc w, ← mul_assoc w]
  all_goals rfl

private def actH {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p : Poly n) (f : NC n) : NC n :=
  f + p • actU k hk f

private lemma actH_add {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p : Poly n) (f g : NC n) :
    actH k hk p (f + g) = actH k hk p f + actH k hk p g := by
  simp only [actH, actU_add, smul_add]; abel

private lemma actH_smul {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p q : Poly n) (f : NC n) :
    actH k hk p (q • f) = q • actH k hk p f := by
  simp only [actH, actU_smul, smul_add, smul_smul, mul_comm p q]

private lemma actH_comm {n : ℕ} {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l)
    (p q : Poly n) (f : NC n) :
    actH k hk p (actH l hl q f) = actH l hl q (actH k hk p f) := by
  simp only [actH, actU_add, actU_smul, smul_add, smul_smul, mul_comm p q, actU_comm hk hl hkl]
  abel

private lemma actH_add_param {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p q : Poly n) (f : NC n) :
    actH k hk q (actH k hk p f) = actH k hk (p + q) f := by
  simp only [actH, actU_add, actU_smul, actU_sq, smul_zero, add_zero]
  funext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma actH_yangBaxter {n : ℕ} {k : ℕ} (hk : k + 2 < n) (p q : Poly n) (f : NC n) :
    actH (k + 1) hk q (actH k (by omega) p (actH (k + 1) hk (p - q) f)) =
    actH k (by omega) (p - q) (actH (k + 1) hk p (actH k (by omega) q f)) := by
  simp only [actH, actU_add, actU_smul, actU_sq, smul_add, smul_zero, add_zero, smul_smul]
  rw [actU_braid hk]
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def applySwaps {n : ℕ} (p : Poly n) (ks : List ℕ) (f : NC n) : NC n :=
  ks.foldl (fun acc k => if h : k + 1 < n then actH k h p acc else acc) f

private lemma applySwaps_nil {n : ℕ} (p : Poly n) (f : NC n) : applySwaps p [] f = f := rfl

private lemma zz0l {n : ℕ} (p : Poly n) (k : ℕ) (ks : List ℕ) (f : NC n) :
    applySwaps p (k :: ks) f =
      applySwaps p ks (if h : k + 1 < n then actH k h p f else f) := rfl

private lemma applySwaps_append {n : ℕ} (p : Poly n) (ks ls : List ℕ) (f : NC n) :
    applySwaps p (ks ++ ls) f = applySwaps p ls (applySwaps p ks f) :=
  List.foldl_append

private lemma applySwaps_add {n : ℕ} (p : Poly n) (ks : List ℕ) (f g : NC n) :
    applySwaps p ks (f + g) = applySwaps p ks f + applySwaps p ks g := by
  induction ks generalizing f g with
  | nil => rfl
  | cons k rest ih =>
    simp only [zz0l]
    split_ifs with hk
    · rw [actH_add, ih]
    · exact ih _ _

private lemma applySwaps_smul {n : ℕ} (p q : Poly n) (ks : List ℕ) (f : NC n) :
    applySwaps p ks (q • f) = q • applySwaps p ks f := by
  induction ks generalizing f with
  | nil => rfl
  | cons k rest ih =>
    simp only [zz0l]
    split_ifs with hk
    · rw [actH_smul, ih]
    · exact ih _

private lemma applySwaps_actH_comm_right {n : ℕ} (p q : Poly n) {m : ℕ} (hm : m + 1 < n)
    {ks : List ℕ} (hfar : ∀ k ∈ ks, k + 2 ≤ m) (f : NC n) :
    applySwaps p ks (actH m hm q f) = actH m hm q (applySwaps p ks f) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k rest ih =>
    simp only [zz0l]
    have hkfar : k + 2 ≤ m := hfar k (by simp)
    have hrest : ∀ x ∈ rest, x + 2 ≤ m := fun x hx => hfar x (by simp [hx])
    split_ifs with hk
    · rw [actH_comm hk hm hkfar, ih hrest]
    · exact ih hrest f

private lemma applySwaps_actU_comm_left {n : ℕ} (p : Poly n) {m : ℕ} (hm : m + 1 < n)
    {ks : List ℕ} (hfar : ∀ k ∈ ks, m + 2 ≤ k) (f : NC n) :
    applySwaps p ks (actU m hm f) = actU m hm (applySwaps p ks f) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k rest ih =>
    simp only [zz0l]
    have hkfar : m + 2 ≤ k := hfar k (by simp)
    have hrest : ∀ x ∈ rest, m + 2 ≤ x := fun x hx => hfar x (by simp [hx])
    split_ifs with hk
    · have hstep : actH k hk p (actU m hm f) = actU m hm (actH k hk p f) := by
        simp only [actH, actU_add, actU_smul, actU_comm hm hk hkfar]
      rw [hstep, ih hrest]
    · exact ih hrest f

private def descList (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | len + 1 => (i + len) :: descList i len

private lemma descList_succ_start (i len : ℕ) :
    descList i (len + 1) = descList (i + 1) len ++ [i] := by
  induction len with
  | zero => simp [descList]
  | succ m ih =>
    rw [descList, ih, descList, List.cons_append]
    congr 1; omega

private lemma mem_descList {i len k : ℕ} : k ∈ descList i len ↔ i ≤ k ∧ k < i + len := by
  induction len with
  | zero => simp [descList]
  | succ m ih =>
    simp only [descList, List.mem_cons, ih]
    omega

private lemma applySwaps_descList_push {n : ℕ} (p q : Poly n) :
    ∀ (len i : ℕ) (h : i + len + 1 < n) (f : NC n),
      applySwaps q (descList i (len + 1)) (applySwaps p (descList i len) (actH (i + len) h (p - q) f)) =
      applySwaps p (descList i (len + 1)) (applySwaps q (descList i len) f)
  | 0, i, h, f => by
    simp only [descList, applySwaps_nil, zz0l, Nat.add_zero, dif_pos h]
    rw [actH_add_param, sub_add_cancel]
  | len + 1, i, h, f => by
    have htop : (i + len) + 1 + 1 < n := by omega
    have hmid : (i + len) + 1 < n := by omega
    have hfar : ∀ k ∈ descList i len, k + 2 ≤ (i + len) + 1 := fun k hk => by
      have := (mem_descList.mp hk).2; omega
    have hact_eq : actH (i + (len + 1)) h (p - q) f = actH ((i + len) + 1) htop (p - q) f := by
      have : i + (len + 1) = (i + len) + 1 := by omega
      cases this; rfl
    change applySwaps q ((i + (len + 1)) :: descList i (len + 1))
        (applySwaps p ((i + len) :: descList i len) (actH (i + (len + 1)) h (p - q) f)) =
      applySwaps p ((i + (len + 1)) :: descList i (len + 1))
        (applySwaps q ((i + len) :: descList i len) f)
    rw [hact_eq, show i + (len + 1) = (i + len) + 1 by omega]
    simp only [zz0l, dif_pos htop, dif_pos hmid]
    rw [← applySwaps_actH_comm_right p q htop hfar]
    rw [actH_yangBaxter (k := i + len) htop p q f]
    rw [applySwaps_descList_push p q len i hmid (actH ((i + len) + 1) htop p (actH (i + len) hmid q f))]
    rw [applySwaps_actH_comm_right q p htop hfar]

private lemma zz17 (i len : ℕ) :
    descList i (len + 1) = (i + len) :: descList i len := rfl

private lemma applySwaps_descList_comm {n : ℕ} (p q : Poly n) :
    ∀ (len i : ℕ), i + len < n → ∀ f : NC n,
      applySwaps q (descList i len) (applySwaps p (descList i len) f) =
      applySwaps p (descList i len) (applySwaps q (descList i len) f) := by
  intro len i h f
  cases len with
  | zero => simp only [descList, applySwaps_nil]
  | succ len =>
    have htop : i + len + 1 < n := by omega
    have h1 : actH (i + len) htop (p - q) (actH (i + len) htop q f) = actH (i + len) htop p f := by
      rw [actH_add_param]; congr 1; ext m; simp
    have hstep := applySwaps_descList_push p q len i htop (actH (i + len) htop q f)
    rw [h1] at hstep
    have hinner_p : applySwaps p (descList i (len + 1)) f =
        applySwaps p (descList i len) (actH (i + len) htop p f) := by
      rw [zz17, zz0l, dif_pos htop]
    have hinner_q : applySwaps q (descList i (len + 1)) f =
        applySwaps q (descList i len) (actH (i + len) htop q f) := by
      rw [zz17, zz0l, dif_pos htop]
    rw [hinner_p, hinner_q]
    exact hstep

private lemma applySwaps_twoRow_swap {n : ℕ} (p q : Poly n) {i len : ℕ}
    (h : i + len + 1 < n) (f : NC n) :
    applySwaps q (descList (i + 1) len) (applySwaps p (descList i (len + 1)) f) -
    applySwaps p (descList (i + 1) len) (applySwaps q (descList i (len + 1)) f) =
    (p - q) • actU i (by omega)
      (applySwaps q (descList (i + 1) len) (applySwaps p (descList i (len + 1)) f)) := by
  have hi : i + 1 < n := by omega
  have hcomm := applySwaps_descList_comm p q (len + 1) i (by omega) f
  rw [descList_succ_start i len, applySwaps_append, applySwaps_append,
      zz0l, applySwaps_nil, dif_pos hi,
      zz0l, applySwaps_nil, dif_pos hi] at hcomm
  let X := applySwaps q (descList (i + 1) len) (applySwaps p (descList i (len + 1)) f)
  let Y := applySwaps p (descList (i + 1) len) (applySwaps q (descList i (len + 1)) f)
  have hXY : actH i hi q X = actH i hi p Y := by
    simpa only [X, Y, descList_succ_start, applySwaps_append, zz0l, applySwaps_nil, dif_pos hi] using hcomm
  have hUXY : actU i hi X = actU i hi Y := by
    have h1 := congrArg (actU i hi) hXY
    simpa only [actH, actU_add, actU_smul, actU_sq, smul_zero, add_zero] using h1
  simp only [actH] at hXY
  rw [← hUXY] at hXY
  funext w
  have hw := congrFun hXY w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
  linear_combination hw

/-! ### Connecting `applyCells` to `schubert` -/

private def unitNC (n : ℕ) : NC n := fun w => if w = 1 then 1 else 0

private def applyCells {n : ℕ} (cs : List (Cell n)) (f : NC n) : NC n :=
  cs.foldl (fun acc c =>
    if h : c.1.val + c.2.val + 1 < n then
      actH (c.1.val + c.2.val) h (MvPolynomial.X c.1) acc
    else acc) f

private lemma applyCells_cons {n : ℕ} (c : Cell n) (cs : List (Cell n)) (f : NC n) :
    applyCells (c :: cs) f =
      applyCells cs (if h : c.1.val + c.2.val + 1 < n then
        actH (c.1.val + c.2.val) h (MvPolynomial.X c.1) f else f) := rfl

private lemma applyCells_append {n : ℕ} (cs ds : List (Cell n)) (f : NC n) :
    applyCells (cs ++ ds) f = applyCells ds (applyCells cs f) :=
  List.foldl_append

private lemma applyCells_add {n : ℕ} (cs : List (Cell n)) (f g : NC n) :
    applyCells cs (f + g) = applyCells cs f + applyCells cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c rest ih =>
    simp only [applyCells_cons]
    split_ifs with h
    · rw [actH_add, ih]
    · exact ih _ _

private lemma applyCells_smul {n : ℕ} (cs : List (Cell n)) (p : Poly n) (f : NC n) :
    applyCells cs (p • f) = p • applyCells cs f := by
  induction cs generalizing f with
  | nil => rfl
  | cons c rest ih =>
    simp only [applyCells_cons]
    split_ifs with h
    · rw [actH_smul, ih]
    · exact ih _

private def applyCellU {n : ℕ} (cs : List (Cell n)) (f : NC n) : NC n :=
  cs.foldl (fun acc c =>
    if h : c.1.val + c.2.val + 1 < n then
      actU (c.1.val + c.2.val) h acc
    else acc) f

private lemma applyCellU_unitNC {n : ℕ} (cs : List (Cell n)) (hst : ∀ c ∈ cs, InStaircase c)
    (w : Equiv.Perm (Fin n)) :
    applyCellU cs (unitNC n) w =
      if cs.length = inversions w ∧ (cs.map cellSwap).prod = w then 1 else 0 := by
  induction cs using List.reverseRecOn generalizing w with
  | nil =>
    simp only [applyCellU, List.foldl_nil, unitNC, List.length_nil, List.map_nil, List.prod_nil]
    by_cases hw : w = 1
    · subst hw; simp [(zz06 (1 : Equiv.Perm (Fin n))).mpr rfl]
    · have hne : 0 ≠ inversions w := fun h => hw ((zz06 w).mp h.symm)
      simp [hw, hne]
  | append_singleton init c ih =>
    have hc : c.1.val + c.2.val + 1 < n := hst c (by simp)
    have hinit : ∀ x ∈ init, InStaircase x := fun x hx => hst x (by simp [hx])
    have hfold : applyCellU (init ++ [c]) (unitNC n) w =
        actU (c.1.val + c.2.val) hc (applyCellU init (unitNC n)) w := by
      simp only [applyCellU, List.foldl_append, List.foldl_cons, List.foldl_nil, dif_pos hc]
    rw [hfold]
    simp only [actU]
    have hcs : cellSwap c = adjSwap (c.1.val + c.2.val) hc := by
      unfold cellSwap adjSwap
      rw [dif_pos hc]
    have hprod : ((init ++ [c]).map cellSwap).prod =
        (init.map cellSwap).prod * adjSwap (c.1.val + c.2.val) hc := by
      simp [hcs]
    rw [hprod, List.length_append, List.length_singleton]
    by_cases hgt : w ⟨c.1.val + c.2.val + 1, hc⟩ < w ⟨c.1.val + c.2.val, Nat.lt_of_succ_lt hc⟩
    · rw [if_pos hgt, ih hinit (w * adjSwap (c.1.val + c.2.val) hc)]
      have hinv := zz0x w (c.1.val + c.2.val) hc hgt
      have hsq := adjSwap_sq (c.1.val + c.2.val) hc
      have heq_iff :
          (init.length = inversions (w * adjSwap (c.1.val + c.2.val) hc) ∧
            (init.map cellSwap).prod = w * adjSwap (c.1.val + c.2.val) hc) ↔
          (init.length + 1 = inversions w ∧
            (init.map cellSwap).prod * adjSwap (c.1.val + c.2.val) hc = w) := by
        constructor
        · rintro ⟨hl, hp⟩
          exact ⟨by omega, by rw [hp, mul_assoc, hsq, mul_one]⟩
        · rintro ⟨hl, hp⟩
          exact ⟨by omega, by rw [← hp, mul_assoc, hsq, mul_one]⟩
      simp [heq_iff]
    · rw [if_neg hgt]
      symm
      rw [if_neg]
      rintro ⟨hl, hp⟩
      have hlt : w ⟨c.1.val + c.2.val, Nat.lt_of_succ_lt hc⟩ < w ⟨c.1.val + c.2.val + 1, hc⟩ :=
        lt_of_le_of_ne (not_lt.mp hgt) fun heq => by
          have := w.injective heq
          simp [Fin.ext_iff] at this
      have hinv := zz0o w (c.1.val + c.2.val) hc hlt
      have hle : ∀ (l : List (Cell n)), (∀ x ∈ l, InStaircase x) →
          inversions (l.map cellSwap).prod ≤ l.length := by
        intro l
        induction l with
        | nil => intro _; simp [(zz06 (1 : Equiv.Perm (Fin n))).mpr rfl]
        | cons a as iha =>
          intro has
          have ha : a.1.val + a.2.val + 1 < n := has a (by simp)
          have has' : ∀ x ∈ as, InStaircase x := fun x hx => has x (by simp [hx])
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          have h1 := (zz0b (cellSwap a) (as.map cellSwap).prod).1
          have h2 : inversions (cellSwap a) = 1 := by
            have hcsa : cellSwap a = 1 * adjSwap (a.1.val + a.2.val) ha := by
              unfold cellSwap adjSwap; rw [dif_pos ha, one_mul]
            rw [hcsa, zz0o 1 _ ha (by simp [Fin.lt_def])]
            have h0 : inversions (1 : Equiv.Perm (Fin n)) = 0 := (zz06 1).mpr rfl
            omega
          have h3 := iha has'
          omega
      have h4 := hle init hinit
      have hsq := adjSwap_sq (c.1.val + c.2.val) hc
      have h5 : (init.map cellSwap).prod = w * adjSwap (c.1.val + c.2.val) hc := by
        rw [← hp, mul_assoc, hsq, mul_one]
      rw [h5, hinv] at h4
      omega

private lemma applyCells_expand {n : ℕ} (cs : List (Cell n)) (hnd : cs.Nodup)
    (hst : ∀ c ∈ cs, InStaircase c) (f : NC n) :
    applyCells cs f =
      ∑ D ∈ cs.toFinset.powerset,
        (∏ c ∈ D, (MvPolynomial.X c.1 : Poly n)) • applyCellU (cs.filter (· ∈ D)) f := by
  induction cs generalizing f with
  | nil =>
    simp [applyCells, applyCellU]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a.1.val + a.2.val + 1 < n := hst a (by simp)
    have hrest : ∀ c ∈ rest, InStaircase c := fun c hc => hst c (by simp [hc])
    rw [applyCells_cons, dif_pos ha]
    simp only [actH]
    rw [applyCells_add, applyCells_smul, ih hnd.2 hrest f, ih hnd.2 hrest (actU _ ha f)]
    have ha_not : a ∉ rest.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      · refine Finset.sum_congr rfl fun D hD => ?_
        have haD : a ∉ D := fun h => ha_not (Finset.mem_powerset.mp hD h)
        simp [haD]
      · rw [Finset.smul_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun D hD => ?_
          have haD : a ∉ D := fun h => ha_not (Finset.mem_powerset.mp hD h)
          rw [Finset.prod_insert haD, smul_smul]
          congr 1
          have hfilt : (a :: rest).filter (· ∈ insert a D) = a :: rest.filter (· ∈ D) := by
            simp only [List.filter_cons, decide_eq_true (Finset.mem_insert_self a D), ↓reduceIte]
            congr 1
            refine List.filter_congr fun x hx => ?_
            have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
            simp [Finset.mem_insert, hxa]
          rw [hfilt]
          simp only [applyCellU, List.foldl_cons, dif_pos ha]
        · intro D₁ hD₁ D₂ hD₂ heq
          have ha1 : a ∉ D₁ := fun h => ha_not (Finset.mem_powerset.mp hD₁ h)
          have ha2 : a ∉ D₂ := fun h => ha_not (Finset.mem_powerset.mp hD₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha1, ha2]
          · have := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hxa] using this
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨D, _, rfl⟩
      exact ha_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a D))

private def staircaseList (n : ℕ) : List (Cell n) :=
  (readingOrder n).filter fun c => decide (InStaircase c)

private lemma readingOrder_nodup (n : ℕ) : (readingOrder n).Nodup := by
  unfold readingOrder
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_reverse.mpr (List.nodup_finRange n)).map fun _ _ h => (Prod.mk.inj h).2)
  · exact (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => by
      intro x hx1 hx2
      simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hx1 hx2
      rcases hx1 with ⟨_, rfl⟩
      rcases hx2 with ⟨_, h2⟩
      exact hij (Prod.mk.inj h2).1.symm

private lemma mem_readingOrder {n : ℕ} (c : Cell n) : c ∈ readingOrder n := by
  unfold readingOrder
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_reverse, true_and]
  exact ⟨c.1, c.2, rfl⟩

private lemma staircaseList_toFinset (n : ℕ) :
    (staircaseList n).toFinset = (Finset.univ : Finset (Cell n)).filter InStaircase := by
  ext c
  simp [staircaseList, mem_readingOrder]

private lemma applyCells_staircase_eq_schubert {n : ℕ} (w : Equiv.Perm (Fin n)) :
    applyCells (staircaseList n) (unitNC n) w = schubert w := by
  have hnd : (staircaseList n).Nodup := (readingOrder_nodup n).filter _
  have hst : ∀ c ∈ staircaseList n, InStaircase c := fun c hc => by
    simp [staircaseList] at hc; exact hc.2
  rw [applyCells_expand (staircaseList n) hnd hst (unitNC n)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [staircaseList_toFinset]
  unfold schubert
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD_st : ∀ c ∈ D, InStaircase c := fun c hc => by
    have := Finset.mem_powerset.mp hD hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hfilt_eq : (staircaseList n).filter (· ∈ D) = (readingOrder n).filter (· ∈ D) := by
    unfold staircaseList
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    by_cases hc : c ∈ D
    · simp [hc, hD_st c hc]
    · simp [hc]
  rw [hfilt_eq]
  have hfilt_st : ∀ c ∈ (readingOrder n).filter (· ∈ D), InStaircase c := fun c hc => by
    simp only [List.mem_filter, decide_eq_true_eq] at hc
    exact hD_st c hc.2
  rw [applyCellU_unitNC _ hfilt_st w]
  have hlen_eq : ((readingOrder n).filter (· ∈ D)).length = D.card := by
    have hnd' : ((readingOrder n).filter (· ∈ D)).Nodup := (readingOrder_nodup n).filter _
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1
    ext c
    simp [mem_readingOrder]
  rw [hlen_eq]
  split_ifs <;> simp

private lemma applyCells_row_eq_applySwaps {n : ℕ} (i : Fin n) (f : NC n) :
    applyCells (((List.finRange n).reverse.map fun j => (i, j)).filter fun c => decide (InStaircase c)) f =
    applySwaps (MvPolynomial.X i) (descList i.val (n - 1 - i.val)) f := by
  have hmap : ∀ (cs : List (Cell n)), (∀ c ∈ cs, c.1 = i) → ∀ g : NC n,
      applyCells cs g = applySwaps (MvPolynomial.X i) (cs.map fun c => c.1.val + c.2.val) g := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c rest ih =>
      intro hci g
      rcases c with ⟨r, j⟩
      have h1 : r = i := hci (r, j) (by simp)
      subst h1
      have h2 : ∀ x ∈ rest, x.1 = r := fun x hx => hci x (by simp [hx])
      simp only [applyCells_cons, List.map_cons, zz0l]
      exact ih h2 _
  rw [hmap]
  · congr 1
    have h1 : ((((List.finRange n).reverse.map fun j => (i, j)).filter fun c => decide (InStaircase c)).map
        fun c => c.1.val + c.2.val) =
        (((List.range n).reverse.filter fun j => decide (i.val + j + 1 < n)).map fun j => i.val + j) := by
      have hfr : (List.finRange n).map Fin.val = List.range n := by
        apply List.ext_getElem <;> simp
      rw [← hfr, ← List.map_reverse]
      rw [List.filter_map, List.map_map, List.filter_map, List.map_map]
      congr 1
      refine List.filter_congr fun j _ => ?_
      simp only [InStaircase]
      exact decide_eq_decide.mpr Iff.rfl
    rw [h1]
    have haux : ∀ m : ℕ, (((List.range m).reverse.filter fun j => decide (i.val + j + 1 < n)).map
        fun j => i.val + j) = descList i.val (min m (n - 1 - i.val)) := by
      intro m
      induction m with
      | zero => simp [descList]
      | succ m ih =>
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.filter_cons]
        by_cases hm : i.val + m + 1 < n
        · simp only [decide_eq_true hm, ↓reduceIte, List.map_cons, ih]
          have hmin1 : min (m + 1) (n - 1 - i.val) = m + 1 := by omega
          have hmin2 : min m (n - 1 - i.val) = m := by omega
          rw [hmin1, hmin2, descList]
        · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte, ih]
          have hmin : min (m + 1) (n - 1 - i.val) = min m (n - 1 - i.val) := by omega
          rw [hmin]
    rw [haux n, Nat.min_eq_right (by omega)]
  · intro c hc
    simp only [List.mem_filter, List.mem_map] at hc
    rcases hc.1 with ⟨j, _, rfl⟩
    rfl

private def swapVar {n : ℕ} (k : ℕ) (hk : k + 1 < n) : Poly n →ₐ[ℤ] Poly n :=
  MvPolynomial.rename (adjSwap k hk)

private lemma swapVar_X_left {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    swapVar k hk (MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩) = MvPolynomial.X ⟨k + 1, hk⟩ := by
  simp [swapVar, zz02]

private lemma swapVar_X_right {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    swapVar k hk (MvPolynomial.X ⟨k + 1, hk⟩) = MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [swapVar, zz01]

private lemma swapVar_X_ne {n : ℕ} (k : ℕ) (hk : k + 1 < n) {x : Fin n}
    (h1 : x.val ≠ k) (h2 : x.val ≠ k + 1) :
    swapVar k hk (MvPolynomial.X x) = MvPolynomial.X x := by
  simp [swapVar, zz00 k hk h1 h2]

private def swapNC {n : ℕ} (k : ℕ) (hk : k + 1 < n) (f : NC n) : NC n :=
  fun w => swapVar k hk (f w)

private lemma swapNC_actU {n : ℕ} (k : ℕ) (hk : k + 1 < n) (l : ℕ) (hl : l + 1 < n) (f : NC n) :
    swapNC k hk (actU l hl f) = actU l hl (swapNC k hk f) := by
  funext w; simp only [swapNC, actU]; split_ifs <;> simp

private lemma swapNC_actH {n : ℕ} (k : ℕ) (hk : k + 1 < n) (l : ℕ) (hl : l + 1 < n)
    (p : Poly n) (f : NC n) :
    swapNC k hk (actH l hl p f) = actH l hl (swapVar k hk p) (swapNC k hk f) := by
  funext w
  simp only [swapNC, actH, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  rw [← swapNC_actU k hk l hl f]
  rfl

private lemma swapNC_applySwaps {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (p : Poly n) (ks : List ℕ) (f : NC n) :
    swapNC k hk (applySwaps p ks f) = applySwaps (swapVar k hk p) ks (swapNC k hk f) := by
  induction ks generalizing f with
  | nil => rfl
  | cons l rest ih =>
    simp only [zz0l]
    split_ifs with hl
    · rw [ih, swapNC_actH]
    · exact ih _

private lemma swapNC_unitNC {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    swapNC k hk (unitNC n) = unitNC n := by
  funext w; simp only [swapNC, unitNC]; split_ifs <;> simp

private def applyRows {n : ℕ} (rs : List (Fin n)) (f : NC n) : NC n :=
  rs.foldl (fun acc r => applySwaps (MvPolynomial.X r) (descList r.val (n - 1 - r.val)) acc) f

private lemma applyRows_nil {n : ℕ} (f : NC n) : applyRows [] f = f := rfl

private lemma zz0u {n : ℕ} (r : Fin n) (rs : List (Fin n)) (f : NC n) :
    applyRows (r :: rs) f =
      applyRows rs (applySwaps (MvPolynomial.X r) (descList r.val (n - 1 - r.val)) f) := rfl

private lemma applyRows_append {n : ℕ} (rs ts : List (Fin n)) (f : NC n) :
    applyRows (rs ++ ts) f = applyRows ts (applyRows rs f) := List.foldl_append

private lemma zz1c {n : ℕ} (k : ℕ) (hk : k + 1 < n) (w : Equiv.Perm (Fin n)) :
    schubert w - swapVar k hk (schubert w) =
      (MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩ - MvPolynomial.X ⟨k + 1, hk⟩) *
        (if w ⟨k + 1, hk⟩ < w ⟨k, Nat.lt_of_succ_lt hk⟩ then schubert (w * adjSwap k hk) else 0) := by
  have hrows_eq : ∀ (rs : List (Fin n)) (f : NC n),
      applyCells ((rs.flatMap fun i => (List.finRange n).reverse.map fun j => (i, j)).filter
        fun c => decide (InStaircase c)) f = applyRows rs f := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro f
      simp only [List.flatMap_cons, List.filter_append, applyCells_append, zz0u]
      rw [applyCells_row_eq_applySwaps r f, ih]
  have hfull : applyRows (List.finRange n) (unitNC n) = applyCells (staircaseList n) (unitNC n) :=
    (hrows_eq (List.finRange n) (unitNC n)).symm
  let pref := (List.finRange n).take k
  let suff := (List.finRange n).drop (k + 2)
  have hfin_split : List.finRange n = pref ++ [⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩] ++ suff := by
    apply List.ext_getElem
    · simp [pref, suff]; omega
    · intro idx h1 h2
      simp only [List.getElem_finRange]
      have hlen_p : pref.length = k := by simp [pref]; omega
      by_cases hi1 : idx < k
      · rw [List.getElem_append_left (by simp [hlen_p]; omega),
            List.getElem_append_left (by omega)]
        simp [pref]
      · by_cases hi2 : idx = k
        · subst hi2
          rw [List.getElem_append_left (by simp [hlen_p]),
              List.getElem_append_right (by omega)]
          simp [hlen_p]
        · by_cases hi3 : idx = k + 1
          · subst hi3
            rw [List.getElem_append_left (by simp [hlen_p]),
                List.getElem_append_right (by omega)]
            simp [hlen_p]
          · rw [List.getElem_append_right (by simp [hlen_p]; omega)]
            simp [suff, hlen_p]; omega
  have hpref_fix : swapNC k hk (applyRows pref (unitNC n)) = applyRows pref (unitNC n) := by
    have haux : ∀ (rs : List (Fin n)), (∀ r ∈ rs, r.val ≠ k ∧ r.val ≠ k + 1) →
        ∀ f, swapNC k hk f = f → swapNC k hk (applyRows rs f) = applyRows rs f := by
      intro rs hrs
      induction rs with
      | nil => intro f hf; exact hf
      | cons r rest ih =>
        intro f hf
        rw [zz0u]
        apply ih (fun x hx => hrs x (by simp [hx]))
        rw [swapNC_applySwaps, hf, swapVar_X_ne k hk (hrs r (by simp)).1 (hrs r (by simp)).2]
    apply haux pref _ (unitNC n) (swapNC_unitNC k hk)
    intro r hr
    rcases List.getElem_of_mem hr with ⟨idx, hidx, rfl⟩
    simp only [pref, List.getElem_take, List.getElem_finRange]
    have : idx < k := by
      have : idx < ((List.finRange n).take k).length := hidx
      simp at this; omega
    dsimp; omega
  have hsuff_far : ∀ r ∈ suff, k + 2 ≤ r.val := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨idx, hidx, rfl⟩
    simp only [suff, List.getElem_drop, List.getElem_finRange]
    dsimp; omega
  have hsuff_swap : ∀ (rs : List (Fin n)), (∀ r ∈ rs, k + 2 ≤ r.val) →
      ∀ f, swapNC k hk (applyRows rs f) = applyRows rs (swapNC k hk f) := by
    intro rs hrs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro f
      have hr : k + 2 ≤ r.val := hrs r (by simp)
      rw [zz0u, zz0u, ih (fun x hx => hrs x (by simp [hx])),
          swapNC_applySwaps, swapVar_X_ne k hk (by omega) (by omega)]
  have hsuff_actU : ∀ (rs : List (Fin n)), (∀ r ∈ rs, k + 2 ≤ r.val) →
      ∀ f, applyRows rs (actU k hk f) = actU k hk (applyRows rs f) := by
    intro rs hrs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro f
      have hr : k + 2 ≤ r.val := hrs r (by simp)
      have hfar : ∀ m ∈ descList r.val (n - 1 - r.val), k + 2 ≤ m := fun m hm => by
        have := (mem_descList.mp hm).1; omega
      rw [zz0u, zz0u, applySwaps_actU_comm_left _ hk hfar,
          ih (fun x hx => hrs x (by simp [hx]))]
  have hsuff_add : ∀ (rs : List (Fin n)) (f g : NC n),
      applyRows rs (f + g) = applyRows rs f + applyRows rs g := by
    intro rs
    induction rs with
    | nil => intro _ _; rfl
    | cons r rest ih =>
      intro f g; rw [zz0u, zz0u, zz0u, applySwaps_add, ih]
  have hsuff_sub : ∀ (rs : List (Fin n)) (f g : NC n),
      applyRows rs (f - g) = applyRows rs f - applyRows rs g := by
    intro rs f g
    have h1 := hsuff_add rs (f - g) g
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have hsuff_smul : ∀ (rs : List (Fin n)) (p : Poly n) (f : NC n),
      applyRows rs (p • f) = p • applyRows rs f := by
    intro rs p
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro f; rw [zz0u, zz0u, applySwaps_smul, ih]
  let F := applyRows (List.finRange n) (unitNC n)
  let base := applyRows pref (unitNC n)
  have hF_eq : F = applyRows suff
      (applySwaps (MvPolynomial.X ⟨k + 1, hk⟩) (descList (k + 1) (n - 1 - (k + 1)))
        (applySwaps (MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩) (descList k (n - 1 - k)) base)) := by
    simp only [F, base, hfin_split, applyRows_append, zz0u, applyRows_nil]
  have hswapF : swapNC k hk F = applyRows suff
      (applySwaps (MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩) (descList (k + 1) (n - 1 - (k + 1)))
        (applySwaps (MvPolynomial.X ⟨k + 1, hk⟩) (descList k (n - 1 - k)) base)) := by
    rw [hF_eq, hsuff_swap suff hsuff_far, swapNC_applySwaps, swapNC_applySwaps,
        hpref_fix, swapVar_X_left, swapVar_X_right]
  have hlen_k : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
  have hdiff : F - swapNC k hk F =
      ((MvPolynomial.X (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) : Poly n) -
       (MvPolynomial.X (⟨k + 1, hk⟩ : Fin n) : Poly n)) • actU k hk F := by
    rw [hswapF, hF_eq, ← hsuff_sub, hlen_k]
    rw [applySwaps_twoRow_swap (MvPolynomial.X (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) : Poly n)
          (MvPolynomial.X (⟨k + 1, hk⟩ : Fin n) : Poly n) (by omega) base]
    rw [hsuff_smul, hsuff_actU suff hsuff_far, ← hlen_k, ← hF_eq]
  have hw := congrFun hdiff w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, swapNC, actU, F, hfull,
    applyCells_staircase_eq_schubert] at hw
  exact hw

private lemma mvpoly_eq_of_swap_diff_eq {n : ℕ} (hn : 0 < n) {F G : Poly n}
    (hF_last : ∀ m ∈ F.support, m ⟨n - 1, by omega⟩ = 0)
    (hG_last : ∀ m ∈ G.support, m ⟨n - 1, by omega⟩ = 0)
    (hconst : F.coeff 0 = G.coeff 0)
    (hdiff : ∀ k (hk : k + 1 < n), F - swapVar k hk F = G - swapVar k hk G) :
    F = G := by
  let H := F - G
  have hH_sym : ∀ k (hk : k + 1 < n), swapVar k hk H = H := by
    intro k hk
    have hd := hdiff k hk
    have hmap : swapVar k hk H = swapVar k hk F - swapVar k hk G := map_sub _ _ _
    rw [hmap]
    linear_combination -hd
  have hH_last : ∀ m ∈ H.support, m ⟨n - 1, by omega⟩ = 0 := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    by_cases h1 : m ∈ F.support
    · exact hF_last m h1
    · by_cases h2 : m ∈ G.support
      · exact hG_last m h2
      · rw [MvPolynomial.mem_support_iff, not_not] at h1 h2
        exact absurd (by simp [H, h1, h2]) hm
  have hH_zero_coord : ∀ d : ℕ, ∀ (i : Fin n), i.val = n - 1 - d →
      ∀ m ∈ H.support, m i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi m hm
      rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by omega)]
      exact hH_last m hm
    | succ d ih =>
      intro i hi m hm
      by_cases hd : n - 1 ≤ d
      · exact ih i (by omega) m hm
      · have hk : i.val + 1 < n := by omega
        have hs := hH_sym i.val hk
        let s := adjSwap i.val hk
        let m' := m.mapDomain s
        have hm'_map : m'.mapDomain s = m := by
          dsimp only [m']
          rw [← Finsupp.mapDomain_comp]
          have hss : (s ∘ s) = id := by
            funext x; exact Equiv.swap_apply_self _ _ x
          rw [hss, Finsupp.mapDomain_id]
        have hcoeff : H.coeff m = H.coeff m' := by
          conv_lhs => rw [← hs, ← hm'_map]
          exact MvPolynomial.coeff_rename_mapDomain s s.injective H m'
        have hm'_supp : m' ∈ H.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rwa [← hcoeff]
        have hm'_zero : m' ⟨i.val + 1, hk⟩ = 0 := ih ⟨i.val + 1, hk⟩ (by dsimp; omega) m' hm'_supp
        have hval : m' ⟨i.val + 1, hk⟩ = m i := by
          have hi' : s i = ⟨i.val + 1, hk⟩ := by
            simpa [s] using zz02 i.val hk
          rw [← hi']
          exact Finsupp.mapDomain_apply s.injective m i
        omega
  have hH_zero : H = 0 := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [H, hconst]
    · by_contra hne
      have hsupp : m ∈ H.support := MvPolynomial.mem_support_iff.mpr (by simpa using hne)
      apply hm0
      ext i
      exact hH_zero_coord (n - 1 - i.val) i (by omega) m hsupp
  exact sub_eq_zero.mp hH_zero

/-! ### Section 3: Pipe-dream structure, reduction identities, and Direction 1 -/

private def staircase (n : ℕ) : Finset (Cell n) :=
  (Finset.univ : Finset (Cell n)).filter InStaircase

private def pdSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Finset (Cell n)) :=
  (staircase n).powerset.filter fun D =>
    D.card = inversions w ∧ (((readingOrder n).filter (· ∈ D)).map cellSwap).prod = w

private def rowCounts {n : ℕ} (D : Finset (Cell n)) : Fin n →₀ ℕ :=
  D.sum fun c => Finsupp.single c.1 1

private lemma zz0k {n : ℕ} (D : Finset (Cell n)) (i : Fin n) :
    rowCounts D i = (D.filter fun c => c.1 = i).card := by
  classical
  simp only [rowCounts, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.card_filter]

private lemma sum_rowCounts {n : ℕ} (D : Finset (Cell n)) :
    ∑ i : Fin n, rowCounts D i = D.card := by
  classical
  simp only [zz0k, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma rowCounts_eq_zero_iff {n : ℕ} (D : Finset (Cell n)) :
    rowCounts D = 0 ↔ D = ∅ := by
  constructor
  · intro h
    have hc : D.card = 0 := by rw [← sum_rowCounts, h]; simp
    exact Finset.card_eq_zero.mp hc
  · rintro rfl; simp [rowCounts]

private lemma zz15 {n : ℕ} (D : Finset (Cell n)) :
    (∏ c ∈ D, (MvPolynomial.X c.1 : Poly n)) = MvPolynomial.monomial (rowCounts D) 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [rowCounts]
  | @insert a s ha ih =>
    have hrc : rowCounts (insert a s) = Finsupp.single a.1 1 + rowCounts s := by
      unfold rowCounts; exact Finset.sum_insert ha
    rw [Finset.prod_insert ha, ih, hrc]
    change MvPolynomial.monomial (Finsupp.single a.1 1) (1 : ℤ) * MvPolynomial.monomial (rowCounts s) 1 = _
    rw [MvPolynomial.monomial_mul, mul_one]

private lemma zz13 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    schubert w = ∑ D ∈ pdSet w, MvPolynomial.monomial (rowCounts D) 1 := by
  unfold schubert pdSet staircase
  refine Finset.sum_congr rfl fun D _ => zz15 D

private lemma zz09 {n : ℕ} (w : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    (schubert w).coeff m = (((pdSet w).filter fun D => rowCounts D = m).card : ℤ) := by
  classical
  rw [zz13, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h : rowCounts D = m <;> simp [h]

private lemma zz0y {n : ℕ} (w : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    0 ≤ (schubert w).coeff m := by
  rw [zz09]; exact Nat.cast_nonneg _

private lemma schubert_one (n : ℕ) : schubert (1 : Equiv.Perm (Fin n)) = 1 := by
  have hpd : pdSet (1 : Equiv.Perm (Fin n)) = {∅} := by
    ext D
    simp only [pdSet, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : inversions (1 : Equiv.Perm (Fin n)) = 0 := (zz06 1).mpr rfl
      exact Finset.card_eq_zero.mp (h.2.1.trans h0)
    · rintro rfl
      refine ⟨Finset.empty_subset _, ?_, ?_⟩
      · simp [(zz06 1).mpr rfl]
      · simp
  rw [zz13, hpd, Finset.sum_singleton]
  simp [rowCounts]

private lemma schubert_last_var_zero {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    ∀ m ∈ (schubert w).support, m ⟨n - 1, by omega⟩ = 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, zz09] at hm
  have hne : ((pdSet w).filter fun D => rowCounts D = m).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨D, hD⟩ := hne
  simp only [Finset.mem_filter, pdSet, Finset.mem_powerset, staircase] at hD
  rw [← hD.2, zz0k, Finset.card_eq_zero]
  ext c
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hcD hcr
  have hst : InStaircase c := (Finset.mem_filter.mp (hD.1.1 hcD)).2
  unfold InStaircase at hst
  have : c.1.val = n - 1 := congrArg Fin.val hcr
  omega

private lemma schubert_const {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (schubert w).coeff 0 = if w = 1 then 1 else 0 := by
  by_cases hw : w = 1
  · subst hw; rw [schubert_one, if_pos rfl]; simp
  · rw [if_neg hw, zz09, Nat.cast_eq_zero, Finset.card_eq_zero]
    ext D
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hD hrc
    have hDe : D = ∅ := (rowCounts_eq_zero_iff D).mp hrc
    subst hDe
    simp only [pdSet, Finset.mem_filter] at hD
    have h0 : inversions w = 0 := hD.2.1.symm
    exact hw ((zz06 w).mp h0)

private lemma elementary_zero (n m : ℕ) : elementary n m 0 = 1 := by
  unfold elementary
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

private lemma elementary_self {n m : ℕ} (hm : m ≤ n) :
    elementary n m m =
      ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m), MvPolynomial.X i := by
  unfold elementary
  let S := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m
  have hcard : S.card = m := by
    have hbij : S.card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp [S] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hps : S.powersetCard m = {S} := by
    rw [← hcard, Finset.powersetCard_self]
  change ∑ A ∈ S.powersetCard m, ∏ i ∈ A, MvPolynomial.X i = _
  rw [hps, Finset.sum_singleton]

private def setExp {n : ℕ} (A : Finset (Fin n)) : Fin n →₀ ℕ :=
  A.sum fun i => Finsupp.single i 1

private lemma zz0r {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    setExp A i = if i ∈ A then 1 else 0 := by
  classical
  simp only [setExp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hi : i ∈ A
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro h; exact absurd hi h
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro b hb
    have hbi : b ≠ i := fun h => hi (h ▸ hb)
    simp [hbi]

private lemma zz19 {n : ℕ} (A : Finset (Fin n)) :
    (∏ i ∈ A, (MvPolynomial.X i : Poly n)) = MvPolynomial.monomial (setExp A) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [setExp]
  | @insert a s ha ih =>
    have hse : setExp (insert a s) = Finsupp.single a 1 + setExp s := by
      unfold setExp; exact Finset.sum_insert ha
    rw [Finset.prod_insert ha, ih, hse]
    change MvPolynomial.monomial (Finsupp.single a 1) (1 : ℤ) * MvPolynomial.monomial (setExp s) 1 = _
    rw [MvPolynomial.monomial_mul, mul_one]

private lemma setExp_injective {n : ℕ} : Function.Injective (@setExp n) := by
  intro A B h
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) i
  simp only [zz0r] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] at hi ⊢

private lemma zz0t {n m r : ℕ} (e : Fin n →₀ ℕ) :
    (elementary n m r).coeff e =
      if ∃ A ∈ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)).powersetCard r,
          setExp A = e
      then 1 else 0 := by
  classical
  unfold elementary
  have hsum : ∑ A ∈ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)).powersetCard r,
        (∏ i ∈ A, (MvPolynomial.X i : Poly n)) =
      ∑ A ∈ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)).powersetCard r,
        MvPolynomial.monomial (setExp A) (1 : ℤ) :=
    Finset.sum_congr rfl fun A _ => zz19 A
  rw [hsum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rcases h with ⟨A, hA, rfl⟩
    rw [Finset.sum_eq_single A]
    · simp
    · intro B _ hBA
      have hne : setExp B ≠ setExp A := fun heq => hBA (setExp_injective heq)
      simp [hne]
    · intro hnot; exact absurd hA hnot
  · rw [Finset.sum_eq_zero]
    intro A hA
    have hne : setExp A ≠ e := fun heq => h ⟨A, hA, heq⟩
    simp [hne]

private lemma zz04 (n m r : ℕ) (e : Fin n →₀ ℕ) :
    0 ≤ (elementary n m r).coeff e := by
  rw [zz0t]; split_ifs <;> omega

private lemma zz0g {n m r : ℕ} {e : Fin n →₀ ℕ}
    (he : e ∈ (elementary n m r).support) :
    (∀ i : Fin n, m ≤ i.val → e i = 0) ∧ (∀ i : Fin n, e i ≤ 1) ∧ (∑ i : Fin n, e i = r) := by
  rw [MvPolynomial.mem_support_iff, zz0t] at he
  have hex : ∃ A ∈ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)).powersetCard r,
      setExp A = e := by
    by_contra h; rw [if_neg h] at he; exact he rfl
  rcases hex with ⟨A, hA, rfl⟩
  rw [Finset.mem_powersetCard] at hA
  refine ⟨?_, ?_, ?_⟩
  · intro i him
    rw [zz0r, if_neg]
    intro hiA
    have := (Finset.mem_filter.mp (hA.1 hiA)).2
    omega
  · intro i
    rw [zz0r]; split_ifs <;> omega
  · simp only [zz0r, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hA.2

private lemma elementary_const {n m r : ℕ} (hr : 1 ≤ r) :
    (elementary n m r).coeff 0 = 0 := by
  by_contra hne
  have hsupp : (0 : Fin n →₀ ℕ) ∈ (elementary n m r).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hsum := (zz0g hsupp).2.2
  simp at hsum; omega

private lemma elementary_pascal {n m r : ℕ} (hm : m < n) (hr : 1 ≤ r) :
    elementary n (m + 1) r =
      elementary n m r + MvPolynomial.X ⟨m, hm⟩ * elementary n m (r - 1) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m
  let S' := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m + 1
  let xm : Fin n := ⟨m, hm⟩
  have hxm_not : xm ∉ S := by simp [S, xm]
  have hS'_eq : S' = insert xm S := by
    ext i; simp only [S', S, xm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  unfold elementary
  change ∑ A ∈ S'.powersetCard r, ∏ i ∈ A, (MvPolynomial.X i : Poly n) =
    (∑ A ∈ S.powersetCard r, ∏ i ∈ A, (MvPolynomial.X i : Poly n)) +
      MvPolynomial.X xm * ∑ A ∈ S.powersetCard (r - 1), ∏ i ∈ A, (MvPolynomial.X i : Poly n)
  rw [← Finset.sum_filter_add_sum_filter_not (S'.powersetCard r) (fun A => xm ∉ A)]
  have h1 : (S'.powersetCard r).filter (fun A => xm ∉ A) = S.powersetCard r := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, hS'_eq]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨fun x hx => ?_, hcard⟩
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
      · exact absurd hx hnot
      · exact hxS
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub.trans (Finset.subset_insert xm S), hcard⟩, fun h => hxm_not (hsub h)⟩
  rw [h1]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun A _ => A.erase xm) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard, hS'_eq] at hA ⊢
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
      rcases Finset.mem_insert.mp (hA.1.1 hxA) with rfl | hxS
      · exact absurd rfl hne
      · exact hxS
    · rw [Finset.card_erase_of_mem hA.2, hA.1.2]
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_filter, not_not] at hA₁ hA₂
    rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hnot : xm ∉ B := fun h => hxm_not (hB.1 h)
    refine ⟨insert xm B, ?_, Finset.erase_insert hnot⟩
    simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard, hS'_eq, Finset.mem_insert_self,
      and_true]
    exact ⟨Finset.insert_subset_insert xm hB.1, by rw [Finset.card_insert_of_notMem hnot, hB.2]; omega⟩
  · intro A hA
    simp only [Finset.mem_filter, not_not] at hA
    exact (Finset.mul_prod_erase A (fun i => (MvPolynomial.X i : Poly n)) hA.2).symm

private lemma zz0m {n m r k : ℕ} (hk : k + 1 < n)
    (hkm : k + 1 < m ∨ m ≤ k) :
    swapVar k hk (elementary n m r) = elementary n m r := by
  classical
  let s := adjSwap k hk
  let S := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m
  have hs_S : ∀ x : Fin n, s x ∈ S ↔ x ∈ S := by
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : x.val = k
    · have : s x = ⟨k + 1, hk⟩ := by rw [show x = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext h1]; exact zz02 k hk
      rw [this]; dsimp; omega
    · by_cases h2 : x.val = k + 1
      · have : s x = ⟨k, Nat.lt_of_succ_lt hk⟩ := by rw [show x = ⟨k + 1, hk⟩ from Fin.ext h2]; exact zz01 k hk
        rw [this]; dsimp; omega
      · rw [zz00 k hk h1 h2]
  unfold elementary
  rw [map_sum]
  refine Finset.sum_bij (fun A _ => A.image s) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
      exact (hs_S x).mpr (hA.1 hxA)
    · rw [Finset.card_image_of_injective A s.injective, hA.2]
  · intro A₁ _ A₂ _ heq
    ext x
    have hx : s x ∈ A₁.image s ↔ s x ∈ A₂.image s := by rw [heq]
    simpa [s.injective.eq_iff] using hx
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    refine ⟨B.image s, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun y hy => ?_, ?_⟩
      · rcases Finset.mem_image.mp hy with ⟨x, hxB, rfl⟩
        exact (hs_S x).mpr (hB.1 hxB)
      · rw [Finset.card_image_of_injective B s.injective, hB.2]
    · ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨x, hxB, rfl⟩, rfl⟩
        simpa [s, zz0q] using hxB
      · intro hyB
        exact ⟨s y, ⟨y, hyB, rfl⟩, zz0q k hk y⟩
  · intro A _
    rw [map_prod, Finset.prod_image (fun _ _ _ _ h => s.injective h)]
    exact Finset.prod_congr rfl fun x _ => MvPolynomial.rename_X s x

private lemma elementary_swap_boundary {n m r : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hr : 1 ≤ r) :
    elementary n m r - swapVar (m - 1) (by omega) (elementary n m r) =
      (MvPolynomial.X ⟨m - 1, by omega⟩ - MvPolynomial.X ⟨m, hmn⟩) *
        elementary n (m - 1) (r - 1) := by
  have hmeq : (m - 1) + 1 = m := by omega
  have hpas := elementary_pascal (n := n) (m := m - 1) (r := r) (by omega) hr
  rw [hmeq] at hpas
  have hfix1 := zz0m (n := n) (m := m - 1) (r := r) (k := m - 1)
    (by omega) (Or.inr le_rfl)
  have hfix2 := zz0m (n := n) (m := m - 1) (r := r - 1) (k := m - 1)
    (by omega) (Or.inr le_rfl)
  have hX : swapVar (m - 1) (by omega) (MvPolynomial.X ⟨m - 1, by omega⟩) =
      MvPolynomial.X ⟨m, hmn⟩ := by
    have := swapVar_X_left (n := n) (m - 1) (by omega)
    simpa [show (⟨(m - 1) + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ from Fin.ext (by omega)] using this
  rw [hpas, map_add, map_mul, hfix1, hfix2, hX]
  ring

/-! ### Row splitting, decreasing swap products, and cycles -/

private lemma zz11 {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : g (g⁻¹ x) = x :=
  Equiv.apply_symm_apply g x

private lemma perm_inv_apply {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : g⁻¹ (g x) = x :=
  Equiv.symm_apply_apply g x

private lemma inversions_mul_adjSwap_le {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n) :
    inversions (w * adjSwap k hk) ≤ inversions w + 1 := by
  rcases lt_or_gt_of_ne (fun h => (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ from by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega) (w.injective h)) with hlt | hgt
  · rw [zz0o w k hk hlt]
  · have := zz0x w k hk hgt; omega

private lemma zz1g {n : ℕ} (cs : List (Cell n)) :
    inversions ((cs.map cellSwap).prod) ≤ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [(zz06 1).mpr rfl]
  | append_singleton l c ih =>
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, List.length_append,
        List.length_singleton]
    by_cases hc : c.1.val + c.2.val + 1 < n
    · have hcs : cellSwap c = adjSwap (c.1.val + c.2.val) hc := dif_pos hc
      rw [hcs]
      exact (inversions_mul_adjSwap_le _ _ hc).trans (by omega)
    · have hcs : cellSwap c = 1 := dif_neg hc
      rw [hcs, mul_one]; omega

private def rowCells (n : ℕ) (i : Fin n) : List (Cell n) :=
  (List.finRange n).reverse.map fun j => (i, j)

private def rowProd {n : ℕ} (D : Finset (Cell n)) (i : Fin n) : Equiv.Perm (Fin n) :=
  (((rowCells n i).filter (· ∈ D)).map cellSwap).prod

private def rowsProd {n : ℕ} (D : Finset (Cell n)) (rs : List (Fin n)) : Equiv.Perm (Fin n) :=
  (rs.map (rowProd D)).prod

private lemma rowsProd_nil {n : ℕ} (D : Finset (Cell n)) : rowsProd D [] = 1 := rfl

private lemma zz0d {n : ℕ} (D : Finset (Cell n)) (r : Fin n) (rs : List (Fin n)) :
    rowsProd D (r :: rs) = rowProd D r * rowsProd D rs := by
  simp [rowsProd]

private lemma zz0p {n : ℕ} (D : Finset (Cell n)) (rs ts : List (Fin n)) :
    rowsProd D (rs ++ ts) = rowsProd D rs * rowsProd D ts := by
  simp [rowsProd]

private lemma rowsProd_eq_flatMap {n : ℕ} (D : Finset (Cell n)) (rs : List (Fin n)) :
    rowsProd D rs = (((rs.flatMap (rowCells n)).filter (· ∈ D)).map cellSwap).prod := by
  induction rs with
  | nil => simp [rowsProd]
  | cons r rest ih =>
    simp only [zz0d, List.flatMap_cons, List.filter_append, List.map_append, List.prod_append,
      ih, rowProd]

private lemma zz05 {n : ℕ} (D : Finset (Cell n)) :
    (((readingOrder n).filter (· ∈ D)).map cellSwap).prod = rowsProd D (List.finRange n) :=
  (rowsProd_eq_flatMap D (List.finRange n)).symm

private lemma filter_rowCells_length {n : ℕ} (D : Finset (Cell n)) (i : Fin n) :
    ((rowCells n i).filter (· ∈ D)).length = rowCounts D i := by
  have hnd : ((rowCells n i).filter (· ∈ D)).Nodup := by
    apply List.Nodup.filter
    exact (List.nodup_reverse.mpr (List.nodup_finRange n)).map fun _ _ h => (Prod.mk.inj h).2
  rw [← List.toFinset_card_of_nodup hnd, zz0k]
  congr 1
  ext ⟨r, j⟩
  simp only [List.mem_toFinset, List.mem_filter, rowCells, List.mem_map, List.mem_reverse,
    List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_filter]
  constructor
  · rintro ⟨⟨j', hpair⟩, hcD⟩
    exact ⟨hcD, (Prod.mk.inj hpair).1.symm⟩
  · rintro ⟨hcD, rfl⟩
    exact ⟨⟨j, rfl⟩, hcD⟩

private lemma inversions_rowsProd_le {n : ℕ} (D : Finset (Cell n)) (rs : List (Fin n)) :
    inversions (rowsProd D rs) ≤ (rs.map (rowCounts D)).sum := by
  induction rs with
  | nil => simp [rowsProd, (zz06 1).mpr rfl]
  | cons r rest ih =>
    rw [zz0d, List.map_cons, List.sum_cons]
    have h1 := (zz0b (rowProd D r) (rowsProd D rest)).1
    have h2 : inversions (rowProd D r) ≤ rowCounts D r := by
      rw [← filter_rowCells_length]
      exact zz1g _
    omega

private lemma sum_rowCounts_finRange {n : ℕ} (D : Finset (Cell n)) :
    ((List.finRange n).map (rowCounts D)).sum = D.card := by
  rw [← sum_rowCounts]
  have h1 : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← h1, List.sum_toFinset _ (List.nodup_finRange n)]

private lemma zz1a {n : ℕ} {w : Equiv.Perm (Fin n)} {D : Finset (Cell n)}
    (hD : D ∈ pdSet w) {rs₁ rs₂ : List (Fin n)} (hsplit : List.finRange n = rs₁ ++ rs₂) :
    w = rowsProd D rs₁ * rowsProd D rs₂ ∧
    inversions (rowsProd D rs₁) = (rs₁.map (rowCounts D)).sum ∧
    inversions (rowsProd D rs₂) = (rs₂.map (rowCounts D)).sum ∧
    inversions w = inversions (rowsProd D rs₁) + inversions (rowsProd D rs₂) := by
  simp only [pdSet, Finset.mem_filter] at hD
  have hw : w = rowsProd D rs₁ * rowsProd D rs₂ := by
    rw [← zz0p, ← hsplit, ← zz05, hD.2.2]
  have hsum : (rs₁.map (rowCounts D)).sum + (rs₂.map (rowCounts D)).sum = inversions w := by
    rw [← List.sum_append, ← List.map_append, ← hsplit, sum_rowCounts_finRange, hD.2.1]
  have hle1 := inversions_rowsProd_le D rs₁
  have hle2 := inversions_rowsProd_le D rs₂
  have hsub := (zz0b (rowsProd D rs₁) (rowsProd D rs₂)).1
  rw [← hw] at hsub
  exact ⟨hw, by omega, by omega, by omega⟩

private def swapListProd {n : ℕ} (ks : List ℕ) : Equiv.Perm (Fin n) :=
  (ks.map fun k => if h : k + 1 < n then adjSwap k h else 1).prod

private lemma swapListProd_nil (n : ℕ) : swapListProd (n := n) [] = 1 := rfl

private lemma zz07 {n : ℕ} (k : ℕ) (ks : List ℕ) :
    swapListProd (n := n) (k :: ks) =
      (if h : k + 1 < n then adjSwap k h else 1) * swapListProd ks := by
  simp [swapListProd]

private lemma swapListProd_append {n : ℕ} (ks ls : List ℕ) :
    swapListProd (n := n) (ks ++ ls) = swapListProd ks * swapListProd ls := by
  simp [swapListProd]

private lemma swapListProd_fix_lt {n : ℕ} {ks : List ℕ} {r : ℕ}
    (hks : ∀ k ∈ ks, r ≤ k) {x : Fin n} (hx : x.val < r) :
    swapListProd ks x = x := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    rw [zz07, Equiv.Perm.mul_apply, ih (fun a ha => hks a (by simp [ha]))]
    split_ifs with hk
    · have := hks k (by simp)
      exact zz00 k hk (by omega) (by omega)
    · rfl

private lemma zz1h {n : ℕ} {ks : List ℕ} {r : ℕ}
    (hks : ∀ k ∈ ks, k < r) {x : Fin n} (hx : r < x.val) :
    swapListProd ks x = x := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    rw [zz07, Equiv.Perm.mul_apply, ih (fun a ha => hks a (by simp [ha]))]
    split_ifs with hk
    · have := hks k (by simp)
      exact zz00 k hk (by omega) (by omega)
    · rfl

private lemma swapListProd_ge_pred {n : ℕ} {ks : List ℕ}
    (hdec : ks.Pairwise (· > ·)) (hlt : ∀ k ∈ ks, k + 1 < n) (x : Fin n) :
    x.val ≤ (swapListProd ks x).val + 1 ∧
    (x.val = (swapListProd ks x).val + 1 → (swapListProd ks x).val ∈ ks) := by
  induction ks with
  | nil => simp [swapListProd]
  | cons k rest ih =>
    rw [List.pairwise_cons] at hdec
    have hk : k + 1 < n := hlt k (by simp)
    have hrest_lt : ∀ a ∈ rest, a + 1 < n := fun a ha => hlt a (by simp [ha])
    specialize ih hdec.2 hrest_lt
    rw [zz07, dif_pos hk, Equiv.Perm.mul_apply]
    let y := swapListProd (n := n) rest x
    by_cases hy1 : y.val = k + 1
    · have hfix : swapListProd (n := n) rest ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ :=
        zz1h (r := k) (fun a ha => hdec.1 a ha) (by dsimp; omega)
      have hx : x = ⟨k + 1, hk⟩ := (swapListProd (n := n) rest).injective (by
        rw [hfix]; exact Fin.ext hy1)
      have hsy : adjSwap k hk y = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        rw [show y = ⟨k + 1, hk⟩ from Fin.ext hy1]; exact zz01 k hk
      change x.val ≤ (adjSwap k hk y).val + 1 ∧
        (x.val = (adjSwap k hk y).val + 1 → (adjSwap k hk y).val ∈ k :: rest)
      rw [hsy, hx]; simp
    · by_cases hy2 : y.val = k
      · have hsy : adjSwap k hk y = ⟨k + 1, hk⟩ := by
          rw [show y = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext hy2]; exact zz02 k hk
        change x.val ≤ (adjSwap k hk y).val + 1 ∧
          (x.val = (adjSwap k hk y).val + 1 → (adjSwap k hk y).val ∈ k :: rest)
        rw [hsy]; dsimp; omega
      · have hsy : adjSwap k hk y = y := zz00 k hk hy2 hy1
        change x.val ≤ (adjSwap k hk y).val + 1 ∧
          (x.val = (adjSwap k hk y).val + 1 → (adjSwap k hk y).val ∈ k :: rest)
        rw [hsy]
        exact ⟨ih.1, fun h => List.mem_cons_of_mem k (ih.2 h)⟩

private def cyc (n r t : ℕ) : Equiv.Perm (Fin n) :=
  swapListProd (descList r t)

private lemma cyc_apply {n r t : ℕ} (hrt : r + t < n) (x : Fin n) :
    (cyc n r t x).val =
      if x.val < r then x.val
      else if x.val = r then r + t
      else if x.val ≤ r + t then x.val - 1
      else x.val := by
  induction t with
  | zero =>
    simp only [cyc, descList, swapListProd_nil, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
    split_ifs <;> omega
  | succ t ih =>
    have htop : r + t + 1 < n := by omega
    rw [cyc, zz17, zz07, dif_pos htop, Equiv.Perm.mul_apply]
    change (adjSwap (r + t) htop (cyc n r t x)).val = _
    have hprev := ih (by omega)
    by_cases h1 : x.val < r
    · rw [if_pos h1] at hprev ⊢
      rw [zz00 (r + t) htop (by omega) (by omega), hprev]
    · by_cases h2 : x.val = r
      · rw [if_neg h1, if_pos h2] at hprev ⊢
        have hcy : cyc n r t x = ⟨r + t, Nat.lt_of_succ_lt htop⟩ := Fin.ext hprev
        rw [hcy, zz02]; dsimp; omega
      · by_cases h3 : x.val ≤ r + t
        · rw [if_neg h1, if_neg h2, if_pos h3] at hprev
          rw [if_neg h1, if_neg h2, if_pos (by omega)]
          rw [zz00 (r + t) htop (by omega) (by omega), hprev]
        · by_cases h4 : x.val = r + t + 1
          · rw [if_neg h1, if_neg h2, if_neg h3] at hprev
            rw [if_neg h1, if_neg h2, if_pos (by omega)]
            have hcy : cyc n r t x = ⟨r + t + 1, htop⟩ := Fin.ext (by dsimp; omega)
            rw [hcy, zz01]; dsimp; omega
          · rw [if_neg h1, if_neg h2, if_neg h3] at hprev
            rw [if_neg h1, if_neg h2, if_neg (by omega)]
            rw [zz00 (r + t) htop (by omega) (by omega), hprev]

private lemma zz0s {n r t : ℕ} (hrt : r + t < n) (x : Fin n) :
    ((cyc n r t)⁻¹ x).val =
      if x.val < r then x.val
      else if x.val < r + t then x.val + 1
      else if x.val = r + t then r
      else x.val := by
  let y : Fin n :=
    if h1 : x.val < r then x
    else if h2 : x.val < r + t then ⟨x.val + 1, by omega⟩
    else if h3 : x.val = r + t then ⟨r, by omega⟩
    else x
  have hcy : cyc n r t y = x := by
    apply Fin.ext
    rw [cyc_apply hrt y]
    dsimp only [y]
    split_ifs <;> (try dsimp only at *) <;> omega
  have heq : (cyc n r t)⁻¹ x = y := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact hcy.symm
  rw [heq]; dsimp only [y]; split_ifs <;> rfl

private lemma descList_pairwise (r t : ℕ) : (descList r t).Pairwise (· > ·) := by
  induction t with
  | zero => simp [descList]
  | succ t ih =>
    rw [zz17, List.pairwise_cons]
    exact ⟨fun a ha => by have := (mem_descList.mp ha).2; omega, ih⟩

private lemma zz1l {n r : ℕ} {ks : List ℕ}
    (hdec : ks.Pairwise (· > ·)) (hbd : ∀ k ∈ ks, r ≤ k ∧ k + 1 < n)
    (hnoinv : ∀ a b : Fin n, r < a.val → a < b → swapListProd ks a < swapListProd ks b) :
    ks = descList r ks.length := by
  induction ks with
  | nil => simp [descList]
  | cons k rest ih =>
    rw [List.pairwise_cons] at hdec
    have hk_ge : r ≤ k := (hbd k (by simp)).1
    have hk_lt : k + 1 < n := (hbd k (by simp)).2
    have hrest_bd : ∀ a ∈ rest, r ≤ a ∧ a + 1 < n := fun a ha => hbd a (by simp [ha])
    let q' := swapListProd (n := n) rest
    have hq_eq : swapListProd (n := n) (k :: rest) = adjSwap k hk_lt * q' := by
      rw [zz07, dif_pos hk_lt]
    have hq'_fix_k1 : q' ⟨k + 1, hk_lt⟩ = ⟨k + 1, hk_lt⟩ :=
      zz1h (r := k) (fun a ha => hdec.1 a ha) (by dsimp; omega)
    let x := q'⁻¹ ⟨k, Nat.lt_of_succ_lt hk_lt⟩
    have hx_le : x.val ≤ k := by
      by_contra hgt
      have hgt' : k < x.val := by omega
      have hfix := zz1h (r := k) (fun a ha => hdec.1 a ha) hgt'
      change q' x = x at hfix
      have hq'x : q' x = ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := zz11 q' _
      rw [hq'x] at hfix
      have := congrArg Fin.val hfix; dsimp at this; omega
    have hx_ge : r ≤ x.val := by
      by_contra hlt
      have hfix := swapListProd_fix_lt (r := r) (fun a ha => (hrest_bd a ha).1) (by omega : x.val < r)
      change q' x = x at hfix
      have hq'x : q' x = ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := zz11 q' _
      rw [hq'x] at hfix
      have := congrArg Fin.val hfix; dsimp at this; omega
    have hx_eq : x.val = r := by
      by_contra hne
      have hrx : r < x.val := by omega
      have hxk1 : x < ⟨k + 1, hk_lt⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hinc := hnoinv x ⟨k + 1, hk_lt⟩ hrx hxk1
      rw [hq_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hq'_fix_k1, zz01] at hinc
      have hq'x : q' x = ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := Equiv.apply_symm_apply q' _
      rw [hq'x, zz02] at hinc
      exact lt_asymm hinc (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have hq'_r : q' ⟨r, by omega⟩ = ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := by
      have : (⟨r, by omega⟩ : Fin n) = x := Fin.ext hx_eq.symm
      rw [this]; exact Equiv.apply_symm_apply q' _
    have hnoinv' : ∀ a b : Fin n, r < a.val → a < b → q' a < q' b := by
      intro a b hra hab
      have hinc := hnoinv a b hra hab
      rw [hq_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hinc
      have ha_ne : q' a ≠ ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := by
        intro heq; rw [← hq'_r] at heq
        have := congrArg Fin.val (q'.injective heq); dsimp at this; omega
      have hb_ne : q' b ≠ ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := by
        intro heq; rw [← hq'_r] at heq
        have := congrArg Fin.val (q'.injective heq); dsimp at this; have : a.val < b.val := hab; omega
      by_contra hle
      have hgt : q' b < q' a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (q'.injective h).symm)
      have hne_pair : (q' b, q' a) ≠ (⟨k, Nat.lt_of_succ_lt hk_lt⟩, ⟨k + 1, hk_lt⟩) := fun h =>
        hb_ne (congrArg Prod.fst h)
      exact lt_asymm hinc (adjSwap_lt_of_ne k hk_lt hgt hne_pair)
    have hrest_eq : rest = descList r rest.length := ih hdec.2 hrest_bd hnoinv'
    have hlen_lt : r + rest.length < n := by
      cases hrl : rest.length with
      | zero => omega
      | succ m =>
        have hmem : r + m ∈ rest := by
          rw [hrest_eq, hrl, mem_descList]; omega
        have := hdec.1 (r + m) hmem
        omega
    have hq'_r2 : (q' ⟨r, by omega⟩).val = r + rest.length := by
      have : q' = cyc n r rest.length := by
        change swapListProd rest = swapListProd (descList r rest.length)
        conv_lhs => rw [hrest_eq]
      rw [this, cyc_apply hlen_lt]; dsimp; simp
    have hk_eq : k = r + rest.length := by
      have := congrArg Fin.val hq'_r
      dsimp at this; omega
    rw [List.length_cons, zz17, ← hk_eq, ← hrest_eq]

private def rowSwapList {n : ℕ} (D : Finset (Cell n)) (i : Fin n) : List ℕ :=
  ((rowCells n i).filter (· ∈ D)).map fun c => c.1.val + c.2.val

private lemma zz0c {n : ℕ} {D : Finset (Cell n)} (_hD : D ⊆ staircase n)
    (i : Fin n) :
    rowProd D i = swapListProd (rowSwapList D i) := by
  unfold rowProd swapListProd rowSwapList
  rw [List.map_map]
  rfl

private lemma zz0j {n : ℕ} {D : Finset (Cell n)} (hD : D ⊆ staircase n) (i : Fin n) :
    (rowSwapList D i).Pairwise (· > ·) ∧
    (∀ k ∈ rowSwapList D i, i.val ≤ k ∧ k + 1 < n) ∧
    (rowSwapList D i).length = rowCounts D i ∧
    (∀ k : ℕ, k ∈ rowSwapList D i ↔ ∃ j : Fin n, (i, j) ∈ D ∧ i.val + j.val = k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rowSwapList rowCells
    rw [List.filter_map, List.map_map]
    have hrev : (List.finRange n).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      have : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b _ hb hab
        simp only [List.getElem_finRange]
        exact Fin.lt_def.mpr hab
      exact this
    have hfilt := hrev.filter (fun j => decide ((i, j) ∈ D))
    rw [List.pairwise_map]
    exact hfilt.imp fun {a b} hab => by
      have : b.val < a.val := hab
      dsimp; omega
  · intro k hk
    simp only [rowSwapList, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
    rcases hk with ⟨c, ⟨hcm, hcD⟩, rfl⟩
    simp only [rowCells, List.mem_map] at hcm
    rcases hcm with ⟨j, _, rfl⟩
    have hst : InStaircase (i, j) := (Finset.mem_filter.mp (hD hcD)).2
    unfold InStaircase at hst
    dsimp at hst ⊢
    omega
  · rw [rowSwapList, List.length_map, filter_rowCells_length]
  · intro k
    simp only [rowSwapList, List.mem_map, List.mem_filter, rowCells, List.mem_reverse,
      List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨⟨j, rfl⟩, hcD⟩, rfl⟩
      exact ⟨j, hcD, rfl⟩
    · rintro ⟨j, hjD, rfl⟩
      exact ⟨(i, j), ⟨⟨j, rfl⟩, hjD⟩, rfl⟩

private lemma zz0z {n M : ℕ} {w : Equiv.Perm (Fin n)} {D : Finset (Cell n)}
    (hD : D ∈ pdSet w) (htail : ∀ j : Fin n, M ≤ j.val → lehmer w j = 0) :
    ∀ c ∈ D, c.1.val < M := by
  have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hsplit : List.finRange n = (List.finRange n).take M ++ (List.finRange n).drop M :=
    (List.take_append_drop M (List.finRange n)).symm
  rcases zz1a hD hsplit with ⟨hw, _, hinv2, hadd⟩
  let u := rowsProd D ((List.finRange n).take M)
  let v := rowsProd D ((List.finRange n).drop M)
  have hv_fix : ∀ x : Fin n, x.val < M → v x = x := by
    have haux : ∀ (rs : List (Fin n)), (∀ r ∈ rs, M ≤ r.val) →
        ∀ x : Fin n, x.val < M → rowsProd D rs x = x := by
      intro rs hrs
      induction rs with
      | nil => intro x _; rfl
      | cons r rest ih =>
        intro x hx
        rw [zz0d, Equiv.Perm.mul_apply, ih (fun a ha => hrs a (by simp [ha])) x hx]
        rw [zz0c hDsub r]
        have hrM : M ≤ r.val := hrs r (by simp)
        exact swapListProd_fix_lt (r := M) (fun k hk => by
          have := (zz0j hDsub r).2.1 k hk; omega) hx
    apply haux ((List.finRange n).drop M)
    intro r hr
    rcases List.getElem_of_mem hr with ⟨idx, _, rfl⟩
    simp
  have hv_inv0 : inversions v = 0 := by
    rw [zz0w, Finset.card_eq_zero]
    ext ⟨a, b⟩
    simp only [mem_invSet, Finset.notMem_empty, iff_false, not_and]
    intro hab hvba
    have hcond := ((zz0b u v).2.mp (by rw [← hw]; exact hadd)).1
    have hwba : w b < w a := by rw [hw]; exact hcond a b hab hvba
    by_cases haM : a.val < M
    · have hva : v a = a := hv_fix a haM
      rw [hva] at hvba
      by_cases hbM : b.val < M
      · rw [hv_fix b hbM] at hvba; exact lt_asymm hab hvba
      · have hlt : (v b).val < M := lt_trans hvba haM
        have hfix := hv_fix (v b) hlt
        have hb_eq : b = v b := v.injective hfix.symm
        omega
    · have h0 : lehmer w a = 0 := htail a (by omega)
      unfold lehmer at h0
      rw [Finset.card_eq_zero] at h0
      have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ w j < w a := by
        simp [hab, hwba]
      rw [h0] at hm; exact Finset.notMem_empty _ hm
  have hsum0 : (((List.finRange n).drop M).map (rowCounts D)).sum = 0 := by
    change inversions v = _ at hinv2; omega
  intro c hcD
  by_contra hge
  have hc_mem : c.1 ∈ (List.finRange n).drop M := by
    rw [List.mem_iff_getElem]
    refine ⟨c.1.val - M, by simp; omega, ?_⟩
    simp only [List.getElem_drop, List.getElem_finRange]
    exact Fin.ext (by simp only [Fin.val_cast]; omega)
  have hrc_pos : 0 < rowCounts D c.1 := by
    rw [zz0k]
    exact Finset.card_pos.mpr ⟨c, by simp [hcD]⟩
  have hrc_zero : rowCounts D c.1 = 0 := by
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := rowCounts D) hc_mem)
    omega
  omega

private lemma zz0v {n r : ℕ} (hr : r < n) {w : Equiv.Perm (Fin n)}
    {D : Finset (Cell n)} (hD : D ∈ pdSet w)
    (htail : ∀ j : Fin n, r < j.val → lehmer w j = 0) :
    rowSwapList D ⟨r, hr⟩ = descList r (rowCounts D ⟨r, hr⟩) ∧
    rowProd D ⟨r, hr⟩ = cyc n r (rowCounts D ⟨r, hr⟩) ∧
    rowCounts D ⟨r, hr⟩ ≤ lehmer w ⟨r, hr⟩ ∧
    (∀ j : Fin n, (⟨r, hr⟩, j) ∈ D ↔ j.val < rowCounts D ⟨r, hr⟩) := by
  have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hspec := zz0j hDsub ⟨r, hr⟩
  have hsplit : List.finRange n = (List.finRange n).take r ++ (List.finRange n).drop r :=
    (List.take_append_drop r (List.finRange n)).symm
  rcases zz1a hD hsplit with ⟨hw, _, _, hadd⟩
  have hdrop : (List.finRange n).drop r = ⟨r, hr⟩ :: (List.finRange n).drop (r + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
        exact Fin.ext (by simp only [Fin.val_cast]; omega)
  have htail_empty : ∀ c ∈ D, c.1.val < r + 1 :=
    zz0z hD (fun j hj => htail j (by omega))
  have hrest_one : rowsProd D ((List.finRange n).drop (r + 1)) = 1 := by
    have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r + 1 ≤ x.val) → rowsProd D rs = 1 := by
      intro rs hrs
      induction rs with
      | nil => rfl
      | cons x rest ih =>
        rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
        have hx : r + 1 ≤ x.val := hrs x (by simp)
        have hf : (rowCells n x).filter (· ∈ D) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [rowCells, List.mem_map] at hc
          rcases hc with ⟨j, _, rfl⟩
          simp only [decide_eq_true_eq]
          intro hcD; have := htail_empty (x, j) hcD; dsimp at this; omega
        simp [rowProd, hf]
    apply haux
    intro x hx
    rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩
    simp
  have hdrop_eq : rowsProd D ((List.finRange n).drop r) = rowProd D ⟨r, hr⟩ := by
    rw [hdrop, zz0d, hrest_one, mul_one]
  rw [hdrop_eq] at hw hadd
  have hcond := ((zz0b (rowsProd D ((List.finRange n).take r))
    (rowProd D ⟨r, hr⟩)).2.mp (by rw [← hw]; exact hadd)).1
  have hnoinv : ∀ a b : Fin n, r < a.val → a < b →
      swapListProd (rowSwapList D ⟨r, hr⟩) a < swapListProd (rowSwapList D ⟨r, hr⟩) b := by
    intro a b hra hab
    rw [← zz0c hDsub ⟨r, hr⟩]
    by_contra hle
    have hgt : rowProd D ⟨r, hr⟩ b < rowProd D ⟨r, hr⟩ a :=
      lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne ((rowProd D ⟨r, hr⟩).injective h).symm)
    have hwba : w b < w a := by rw [hw]; exact hcond a b hab hgt
    have h0 := htail a hra
    unfold lehmer at h0
    rw [Finset.card_eq_zero] at h0
    have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ w j < w a := by
      simp [hab, hwba]
    rw [h0] at hm; exact Finset.notMem_empty _ hm
  have hlist : rowSwapList D ⟨r, hr⟩ = descList r (rowCounts D ⟨r, hr⟩) := by
    have := zz1l hspec.1 hspec.2.1 hnoinv
    rwa [hspec.2.2.1] at this
  have hprod : rowProd D ⟨r, hr⟩ = cyc n r (rowCounts D ⟨r, hr⟩) := by
    rw [zz0c hDsub ⟨r, hr⟩, hlist]; rfl
  have hrt : r + rowCounts D ⟨r, hr⟩ < n := by
    cases hrc : rowCounts D ⟨r, hr⟩ with
    | zero => omega
    | succ m =>
      have hmem : r + m ∈ rowSwapList D ⟨r, hr⟩ := by
        rw [hlist, hrc, mem_descList]; omega
      have := (hspec.2.1 (r + m) hmem).2; omega
  have hle_leh : rowCounts D ⟨r, hr⟩ ≤ lehmer w ⟨r, hr⟩ := by
    let T := (Finset.univ : Finset (Fin n)).filter fun j =>
      r < j.val ∧ j.val ≤ r + rowCounts D ⟨r, hr⟩
    have hT_sub : T ⊆ (Finset.univ : Finset (Fin n)).filter fun j =>
        (⟨r, hr⟩ : Fin n) < j ∧ w j < w ⟨r, hr⟩ := by
      intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨Fin.lt_def.mpr hj.1, ?_⟩
      rw [hw]
      apply hcond ⟨r, hr⟩ j (Fin.lt_def.mpr hj.1)
      rw [hprod]
      exact Fin.lt_def.mpr (by rw [cyc_apply hrt, cyc_apply hrt]; simp [hj.2]; split_ifs <;> omega)
    have hT_card : T.card = rowCounts D ⟨r, hr⟩ := by
      have hbij : T.card = (Finset.range (rowCounts D ⟨r, hr⟩)).card := by
        refine Finset.card_bij (fun j _ => j.val - (r + 1)) ?_ ?_ ?_
        · intro j hj; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp; omega
        · intro a ha b hb heq
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact ⟨⟨r + 1 + k, by omega⟩, by simp [T]; omega, by dsimp; omega⟩
      rw [hbij, Finset.card_range]
    rw [← hT_card]
    exact Finset.card_le_card hT_sub
  refine ⟨hlist, hprod, hle_leh, ?_⟩
  intro j
  constructor
  · intro hjD
    have hmem : r + j.val ∈ rowSwapList D ⟨r, hr⟩ := (hspec.2.2.2 (r + j.val)).mpr ⟨j, hjD, rfl⟩
    rw [hlist, mem_descList] at hmem
    omega
  · intro hjlt
    have hmem : r + j.val ∈ rowSwapList D ⟨r, hr⟩ := by
      rw [hlist, mem_descList]; omega
    rcases (hspec.2.2.2 (r + j.val)).mp hmem with ⟨j', hj'D, hj'eq⟩
    have : j' = j := Fin.ext (by dsimp at hj'eq; omega)
    rwa [← this]

private lemma lehmer_lt_sub {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    i.val + lehmer w i < n := by
  have hsub : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ w j < w i) ⊆
      (Finset.univ : Finset (Fin n)).filter fun j => i < j := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card = n - 1 - i.val := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card =
        (Finset.range (n - 1 - i.val)).card := by
      refine Finset.card_bij (fun j _ => j.val - (i.val + 1)) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : i.val < j.val := hj
        simp; omega
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have : i.val < a.val := ha; have : i.val < b.val := hb
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨i.val + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.lt_def.mpr (by dsimp; omega)
    rw [hbij, Finset.card_range]
  have := Finset.card_le_card hsub
  unfold lehmer
  omega

private lemma zz1k {n r : ℕ} (hr : r < n) (w : Equiv.Perm (Fin n))
    (htail : ∀ j : Fin n, r < j.val → lehmer w j = 0) :
    let k := lehmer w ⟨r, hr⟩
    let v := w * (cyc n r k)⁻¹
    r + k < n ∧
    (∀ i : Fin n, i.val < r → lehmer v i = lehmer w i) ∧
    (∀ j : Fin n, r ≤ j.val → lehmer v j = 0) ∧
    inversions w = inversions v + k := by
  intro k v
  have hrk : r + k < n := lehmer_lt_sub w ⟨r, hr⟩
  have hmono_tail : ∀ a b : Fin n, r < a.val → a < b → w a < w b := by
    intro a b hra hab
    by_contra hle
    have hgt : w b < w a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (w.injective h).symm)
    have h0 := htail a hra
    unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
    have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ w j < w a := by
      simp [hab, hgt]
    rw [h0] at hm; exact Finset.notMem_empty _ hm
  have hlt_iff : ∀ j : Fin n, r < j.val → (w j < w ⟨r, hr⟩ ↔ j.val ≤ r + k) := by
    intro j hrj
    let S := (Finset.univ : Finset (Fin n)).filter fun t => (⟨r, hr⟩ : Fin n) < t ∧ w t < w ⟨r, hr⟩
    have hS_down : ∀ a b : Fin n, r < a.val → a < b → b ∈ S → a ∈ S := by
      intro a b hra hab hbS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbS ⊢
      exact ⟨Fin.lt_def.mpr hra, lt_trans (hmono_tail a b hra hab) hbS.2⟩
    have hS_eq : S = (Finset.univ : Finset (Fin n)).filter fun t => r < t.val ∧ t.val ≤ r + k := by
      have hcard_rhs : ((Finset.univ : Finset (Fin n)).filter fun t => r < t.val ∧ t.val ≤ r + k).card = k := by
        have hbij : ((Finset.univ : Finset (Fin n)).filter fun t => r < t.val ∧ t.val ≤ r + k).card =
            (Finset.range k).card := by
          refine Finset.card_bij (fun t _ => t.val - (r + 1)) ?_ ?_ ?_
          · intro t ht; simp at ht ⊢; omega
          · intro a ha b hb heq; simp at ha hb; exact Fin.ext (by omega)
          · intro m hm; simp at hm
            exact ⟨⟨r + 1 + m, by omega⟩, by simp; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      by_cases hk0 : k = 0
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp hk0
        rw [hS0]; ext t; simp; omega
      · have hne : S.Nonempty := Finset.card_pos.mp (by
          have : S.card = k := rfl
          omega)
        obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S Fin.val hne
        have hm_gt : r < m.val := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS; exact hmS.1
        have hS_int : S = (Finset.univ : Finset (Fin n)).filter fun t => r < t.val ∧ t.val ≤ m.val := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro htS
            have hrt : r < t.val := (Finset.mem_filter.mp htS).2.1
            exact ⟨hrt, hm_max t htS⟩
          · rintro ⟨hrt, htm⟩
            rcases eq_or_lt_of_le htm with hteq | htlt
            · rw [show t = m from Fin.ext hteq]; exact hmS
            · exact hS_down t m hrt (Fin.lt_def.mpr htlt) hmS
        have hcard_m : S.card = m.val - r := by
          rw [hS_int]
          have hbij : ((Finset.univ : Finset (Fin n)).filter fun t => r < t.val ∧ t.val ≤ m.val).card =
              (Finset.range (m.val - r)).card := by
            refine Finset.card_bij (fun t _ => t.val - (r + 1)) ?_ ?_ ?_
            · intro t ht; simp at ht ⊢; omega
            · intro a ha b hb heq; simp at ha hb; exact Fin.ext (by omega)
            · intro j' hj'; simp at hj'
              exact ⟨⟨r + 1 + j', by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp; omega⟩
          rw [hbij, Finset.card_range]
        have hm_eq : m.val = r + k := by
          have : S.card = k := rfl
          omega
        rw [hS_int, hm_eq]
    have hmem := Finset.ext_iff.mp hS_eq j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hmem
    simpa [hrj] using hmem
  have hv_tail : ∀ a b : Fin n, r ≤ a.val → a < b → v a < v b := by
    intro a b hra hab
    have habv : a.val < b.val := hab
    show w ((cyc n r k)⁻¹ a) < w ((cyc n r k)⁻¹ b)
    have ha' := zz0s hrk a
    have hb' := zz0s hrk b
    by_cases ha1 : a.val < r + k
    · by_cases hb1 : b.val < r + k
      · apply hmono_tail _ _ (by rw [ha']; split_ifs <;> omega)
        exact Fin.lt_def.mpr (by rw [ha', hb']; split_ifs <;> omega)
      · by_cases hb2 : b.val = r + k
        · have hb_eq : (cyc n r k)⁻¹ b = ⟨r, hr⟩ := Fin.ext (by rw [hb']; dsimp; split_ifs <;> omega)
          rw [hb_eq]
          exact (hlt_iff _ (by rw [ha']; split_ifs <;> omega)).mpr (by rw [ha']; split_ifs <;> omega)
        · apply hmono_tail _ _ (by rw [ha']; split_ifs <;> omega)
          exact Fin.lt_def.mpr (by rw [ha', hb']; split_ifs <;> omega)
    · by_cases ha2 : a.val = r + k
      · have ha_eq : (cyc n r k)⁻¹ a = ⟨r, hr⟩ := Fin.ext (by rw [ha']; dsimp; split_ifs <;> omega)
        rw [ha_eq]
        have hnot : ¬ (w ((cyc n r k)⁻¹ b) < w ⟨r, hr⟩) := by
          rw [hlt_iff _ (by rw [hb']; split_ifs <;> omega)]
          rw [hb']; split_ifs <;> omega
        exact lt_of_le_of_ne (not_lt.mp hnot) fun heq => by
          have := congrArg Fin.val (w.injective heq)
          rw [hb'] at this; split_ifs at this <;> dsimp at this <;> omega
      · apply hmono_tail _ _ (by rw [ha']; split_ifs <;> omega)
        exact Fin.lt_def.mpr (by rw [ha', hb']; split_ifs <;> omega)
  have hv_leh_tail : ∀ j : Fin n, r ≤ j.val → lehmer v j = 0 := by
    intro j hrj
    unfold lehmer; rw [Finset.card_eq_zero]
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro hjt hvt
    exact lt_asymm (hv_tail j t hrj hjt) hvt
  have hv_leh_pref : ∀ i : Fin n, i.val < r → lehmer v i = lehmer w i := by
    intro i hir
    have hvi : v i = w i := by
      show w ((cyc n r k)⁻¹ i) = w i
      congr 1; exact Fin.ext (by rw [zz0s hrk]; simp [hir])
    unfold lehmer
    refine Finset.card_bij (fun j _ => (cyc n r k)⁻¹ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hij : i.val < j.val := hj.1
      have h1 : i.val < ((cyc n r k)⁻¹ j).val := by rw [zz0s hrk]; split_ifs <;> omega
      refine ⟨Fin.lt_def.mpr h1, ?_⟩
      rw [← hvi]; exact hj.2
    · intro a _ b _ heq; exact (cyc n r k)⁻¹.injective heq
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hit : i.val < t.val := ht.1
      refine ⟨cyc n r k t, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : i.val < (cyc n r k t).val := by rw [cyc_apply hrk]; split_ifs <;> omega
      exact ⟨Fin.lt_def.mpr h1, by simpa [v, hvi] using ht.2⟩
  have hinv_eq : inversions w = inversions v + k := by
    rw [zz08, zz08]
    have hsplit_sum : ∀ f : Fin n → ℕ, (∑ i : Fin n, f i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), f i) +
        f ⟨r, hr⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => r < i.val), f i) := by
      intro f
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i => i.val < r) f).symm
      rw [h1, add_assoc]
      congr 1
      have hmem : (⟨r, hr⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < r) := by simp
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
      omega
    rw [hsplit_sum (lehmer w), hsplit_sum (lehmer v)]
    have hpref_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), lehmer w i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), lehmer v i :=
      Finset.sum_congr rfl fun i hi => (hv_leh_pref i (Finset.mem_filter.mp hi).2).symm
    have htail_w : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r < i.val), lehmer w i = 0 :=
      Finset.sum_eq_zero fun i hi => htail i (Finset.mem_filter.mp hi).2
    have htail_v : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r < i.val), lehmer v i = 0 :=
      Finset.sum_eq_zero fun i hi => hv_leh_tail i (by have := (Finset.mem_filter.mp hi).2; omega)
    have hvr : lehmer v ⟨r, hr⟩ = 0 := hv_leh_tail ⟨r, hr⟩ le_rfl
    rw [hpref_sum, htail_w, htail_v, hvr]; omega
  exact ⟨hrk, hv_leh_pref, hv_leh_tail, hinv_eq⟩

/-! ### Identity 2 (`schubert_lead_coeff`) and bottom pipe dream (`zz0n`) -/

private lemma schubert_lead_coeff {n r : ℕ} (hr : r < n) (w : Equiv.Perm (Fin n))
    (htail : ∀ j : Fin n, r < j.val → lehmer w j = 0) (m : Fin n →₀ ℕ) (hmr : m ⟨r, hr⟩ = 0) :
    (schubert w).coeff (m + Finsupp.single ⟨r, hr⟩ (lehmer w ⟨r, hr⟩)) =
      (schubert (w * (cyc n r (lehmer w ⟨r, hr⟩))⁻¹)).coeff m := by
  classical
  let k := lehmer w ⟨r, hr⟩
  let v := w * (cyc n r k)⁻¹
  rcases zz1k hr w htail with ⟨hrk, _, hv_tail, hinv_eq⟩
  rw [zz09, zz09]
  congr 1
  let rowR : Finset (Cell n) :=
    (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k) |>.image fun j => (⟨r, hr⟩, j)
  have hrowR_st : rowR ⊆ staircase n := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [staircase, Finset.mem_filter, Finset.mem_univ, true_and, InStaircase]
    omega
  have hrowR_card : rowR.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp at hj ⊢; exact hj
      · intro a _ b _ h; exact Fin.ext h
      · intro t ht; simp at ht; exact ⟨⟨t, by omega⟩, by simp [ht], rfl⟩
    rw [hbij, Finset.card_range]
  have hrowR_counts : rowCounts rowR = Finsupp.single ⟨r, hr⟩ k := by
    ext i
    rw [zz0k, Finsupp.single_apply]
    by_cases hi : ⟨r, hr⟩ = i
    · subst hi
      rw [if_pos rfl]
      have : rowR.filter (fun c => c.1 = ⟨r, hr⟩) = rowR := by
        rw [Finset.filter_eq_self]
        intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; rfl
      rw [this, hrowR_card]
    · rw [if_neg hi, Finset.card_eq_zero]
      ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hc hci
      rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
      exact hi hci
  refine Finset.card_bij (fun D _ => D.filter fun c => c.1 ≠ ⟨r, hr⟩) ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_filter] at hD
    rcases hD with ⟨hDpd, hDrc⟩
    have hDr : rowCounts D ⟨r, hr⟩ = k := by
      have := congrFun (congrArg DFunLike.coe hDrc) ⟨r, hr⟩
      simp [hmr] at this; exact this
    rcases zz0v hr hDpd htail with ⟨_, hprodR, _, hmemR⟩
    rw [hDr] at hprodR hmemR
    have hD_tail : ∀ c ∈ D, c.1.val < r + 1 := zz0z hDpd (fun j hj => htail j (by omega))
    let D' := D.filter fun c => c.1 ≠ ⟨r, hr⟩
    have hD_eq : D = D' ∪ rowR := by
      ext ⟨i, j⟩
      simp only [D', Finset.mem_union, Finset.mem_filter, rowR, Finset.mem_image, Finset.mem_univ,
        true_and]
      by_cases hi : i = ⟨r, hr⟩
      · subst hi
        simp only [ne_eq, not_true_eq_false, and_false, false_or]
        rw [hmemR j]
        constructor
        · intro hj; exact ⟨j, hj, rfl⟩
        · rintro ⟨j', hj', hpair⟩; rwa [← (Prod.mk.inj hpair).2]
      · constructor
        · intro h; exact Or.inl ⟨h, hi⟩
        · rintro (⟨h, _⟩ | ⟨j', _, hpair⟩)
          · exact h
          · exact absurd (Prod.mk.inj hpair).1.symm hi
    have hdisj : Disjoint D' rowR := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc2 with ⟨j, _, rfl⟩
      exact (Finset.mem_filter.mp hc1).2 rfl
    have hD'_rc : rowCounts D' = m := by
      have hrc_union : rowCounts D = rowCounts D' + rowCounts rowR := by
        rw [hD_eq]; unfold rowCounts; exact Finset.sum_union hdisj
      rw [hDrc, hrowR_counts] at hrc_union
      exact add_right_cancel hrc_union.symm
    have hD'_card : D'.card = inversions v := by
      have hc : D.card = D'.card + rowR.card := by rw [hD_eq]; exact Finset.card_union_of_disjoint hdisj
      have hDc : D.card = inversions w := (Finset.mem_filter.mp hDpd).2.1
      change inversions w = inversions v + k at hinv_eq
      omega
    have hD'_prod : (((readingOrder n).filter (· ∈ D')).map cellSwap).prod = v := by
      rw [zz05]
      have hsplit : List.finRange n = (List.finRange n).take r ++ (List.finRange n).drop r :=
        (List.take_append_drop r (List.finRange n)).symm
      rw [hsplit, zz0p]
      have htake_eq : rowsProd D' ((List.finRange n).take r) = rowsProd D ((List.finRange n).take r) := by
        unfold rowsProd; congr 1
        refine List.map_congr_left fun i hi => ?_
        rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < r := by
          have : idx < ((List.finRange n).take r).length := hidx; simp at this; omega
        unfold rowProd; congr 2
        refine List.filter_congr fun c hc => ?_
        simp only [rowCells, List.mem_map] at hc
        rcases hc with ⟨j, _, rfl⟩
        have hne : (⟨idx, by omega⟩ : Fin n) ≠ ⟨r, hr⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [D', Finset.mem_filter, List.getElem_take, List.getElem_finRange]
        exact decide_eq_decide.mpr ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
      have hdrop_one : rowsProd D' ((List.finRange n).drop r) = 1 := by
        have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r ≤ x.val) → rowsProd D' rs = 1 := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons x rest ih =>
            rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
            have hx : r ≤ x.val := hrs x (by simp)
            have hf : (rowCells n x).filter (· ∈ D') = [] := by
              rw [List.filter_eq_nil_iff]
              intro c hc
              simp only [rowCells, List.mem_map] at hc
              rcases hc with ⟨j, _, rfl⟩
              simp only [decide_eq_true_eq, D', Finset.mem_filter]
              rintro ⟨hcD, hne⟩
              have := hD_tail (x, j) hcD
              exact hne (Fin.ext (by dsimp at this ⊢; omega))
            simp [rowProd, hf]
        apply haux
        intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
      rw [htake_eq, hdrop_one, mul_one]
      have hw_split : w = rowsProd D ((List.finRange n).take r) * cyc n r k := by
        have hw0 : w = rowsProd D ((List.finRange n).take r) * rowsProd D ((List.finRange n).drop r) := by
          rw [← zz0p, ← hsplit, ← zz05]
          exact (Finset.mem_filter.mp hDpd).2.2.symm
        have hdrop : (List.finRange n).drop r = ⟨r, hr⟩ :: (List.finRange n).drop (r + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx _ _
            cases idx with
            | zero => simp
            | succ idx =>
              simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
              exact Fin.ext (by simp only [Fin.val_cast]; omega)
        have hrest_one : rowsProd D ((List.finRange n).drop (r + 1)) = 1 := by
          have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r + 1 ≤ x.val) → rowsProd D rs = 1 := by
            intro rs hrs
            induction rs with
            | nil => rfl
            | cons x rest ih =>
              rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
              have hx : r + 1 ≤ x.val := hrs x (by simp)
              have hf : (rowCells n x).filter (· ∈ D) = [] := by
                rw [List.filter_eq_nil_iff]
                intro c hc; simp only [rowCells, List.mem_map] at hc
                rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
                intro hcD; have := hD_tail (x, j) hcD; dsimp at this; omega
              simp [rowProd, hf]
          apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
        rw [hw0, hdrop, zz0d, hrest_one, mul_one, hprodR]
      simp only [v, hw_split, mul_inv_cancel_right]
    change D' ∈ (pdSet v).filter fun E => rowCounts E = m
    simp only [Finset.mem_filter, pdSet, Finset.mem_powerset]
    exact ⟨⟨(Finset.filter_subset _ D).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hDpd).1),
      hD'_card, hD'_prod⟩, hD'_rc⟩
  · intro D₁ hD₁ D₂ hD₂ heq
    simp only [Finset.mem_filter] at hD₁ hD₂
    have hD₁r : rowCounts D₁ ⟨r, hr⟩ = k := by
      have := congrFun (congrArg DFunLike.coe hD₁.2) ⟨r, hr⟩; simp [hmr] at this; exact this
    have hD₂r : rowCounts D₂ ⟨r, hr⟩ = k := by
      have := congrFun (congrArg DFunLike.coe hD₂.2) ⟨r, hr⟩; simp [hmr] at this; exact this
    have hm1 := (zz0v hr hD₁.1 htail).2.2.2
    have hm2 := (zz0v hr hD₂.1 htail).2.2.2
    rw [hD₁r] at hm1; rw [hD₂r] at hm2
    ext ⟨i, j⟩
    by_cases hi : i = ⟨r, hr⟩
    · subst hi; rw [hm1 j, hm2 j]
    · have h := Finset.ext_iff.mp heq (i, j)
      simpa [Finset.mem_filter, hi] using h
  · intro D' hD'
    simp only [Finset.mem_filter] at hD'
    rcases hD' with ⟨hD'pd, hD'rc⟩
    have hD'_lt : ∀ c ∈ D', c.1.val < r := zz0z hD'pd hv_tail
    have hdisj : Disjoint D' rowR := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc2 with ⟨j, _, rfl⟩
      have := hD'_lt _ hc1; dsimp at this; omega
    let D := D' ∪ rowR
    have hD_filt : D.filter (fun c => c.1 ≠ ⟨r, hr⟩) = D' := by
      ext c
      simp only [D, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hc1 | hc2, hne⟩
        · exact hc1
        · rcases Finset.mem_image.mp hc2 with ⟨j, _, rfl⟩; exact absurd rfl hne
      · intro hc1
        have := hD'_lt c hc1
        exact ⟨Or.inl hc1, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    refine ⟨D, ?_, hD_filt⟩
    have hD_sub : D ⊆ staircase n :=
      Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hD'pd).1) hrowR_st
    have hD_card : D.card = inversions w := by
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_filter.mp hD'pd).2.1, hrowR_card, hinv_eq]
    have hD_rc : rowCounts D = m + Finsupp.single ⟨r, hr⟩ k := by
      have : rowCounts D = rowCounts D' + rowCounts rowR := by
        unfold rowCounts; exact Finset.sum_union hdisj
      rw [this, hD'rc, hrowR_counts]
    have hD_prod : (((readingOrder n).filter (· ∈ D)).map cellSwap).prod = w := by
      rw [zz05]
      have hsplit : List.finRange n = (List.finRange n).take r ++ (List.finRange n).drop r :=
        (List.take_append_drop r (List.finRange n)).symm
      rw [hsplit, zz0p]
      have htake_eq : rowsProd D ((List.finRange n).take r) = rowsProd D' ((List.finRange n).take r) := by
        unfold rowsProd; congr 1
        refine List.map_congr_left fun i hi => ?_
        rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < r := by
          have : idx < ((List.finRange n).take r).length := hidx; simp at this; omega
        unfold rowProd; congr 2
        refine List.filter_congr fun c hc => ?_
        simp only [rowCells, List.mem_map] at hc
        rcases hc with ⟨j, _, rfl⟩
        simp only [D, Finset.mem_union, List.getElem_take, List.getElem_finRange]
        refine decide_eq_decide.mpr ⟨fun h => h.resolve_right fun hR => ?_, Or.inl⟩
        rcases Finset.mem_image.mp hR with ⟨j', _, hpair⟩
        have := congrArg Fin.val (Prod.mk.inj hpair).1; dsimp at this; omega
      have hD'_take : rowsProd D' ((List.finRange n).take r) = v := by
        have hdrop' : rowsProd D' ((List.finRange n).drop r) = 1 := by
          have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r ≤ x.val) → rowsProd D' rs = 1 := by
            intro rs hrs
            induction rs with
            | nil => rfl
            | cons x rest ih =>
              rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
              have hx := hrs x (by simp)
              have hf : (rowCells n x).filter (· ∈ D') = [] := by
                rw [List.filter_eq_nil_iff]
                intro c hc; simp only [rowCells, List.mem_map] at hc
                rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
                intro hcD'; have := hD'_lt (x, j) hcD'; dsimp at this; omega
              simp [rowProd, hf]
          apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
        have hv0 := (Finset.mem_filter.mp hD'pd).2.2
        rw [zz05, hsplit, zz0p, hdrop', mul_one] at hv0
        exact hv0
      have hdrop : (List.finRange n).drop r = ⟨r, hr⟩ :: (List.finRange n).drop (r + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx _ _
          cases idx with
          | zero => simp
          | succ idx =>
            simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
            exact Fin.ext (by simp only [Fin.val_cast]; omega)
      have hrest_one : rowsProd D ((List.finRange n).drop (r + 1)) = 1 := by
        have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r + 1 ≤ x.val) → rowsProd D rs = 1 := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons x rest ih =>
            rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
            have hx := hrs x (by simp)
            have hf : (rowCells n x).filter (· ∈ D) = [] := by
              rw [List.filter_eq_nil_iff]
              intro c hc; simp only [rowCells, List.mem_map] at hc
              rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq, D, Finset.mem_union]
              rintro (hc1 | hc2)
              · have := hD'_lt (x, j) hc1; dsimp at this; omega
              · rcases Finset.mem_image.mp hc2 with ⟨j', _, hpair⟩
                have := congrArg Fin.val (Prod.mk.inj hpair).1; dsimp at this; omega
            simp [rowProd, hf]
        apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
      have hrowR_prod : rowProd D ⟨r, hr⟩ = cyc n r k := by
        rw [zz0c hD_sub ⟨r, hr⟩]
        have hlist : rowSwapList D ⟨r, hr⟩ = descList r k := by
          have hspec := zz0j hD_sub ⟨r, hr⟩
          have hmem_iff : ∀ a : ℕ, a ∈ rowSwapList D ⟨r, hr⟩ ↔ r ≤ a ∧ a < r + k := by
            intro a
            rw [hspec.2.2.2]
            constructor
            · rintro ⟨j, hjD, rfl⟩
              rcases Finset.mem_union.mp hjD with h1 | h2
              · have := hD'_lt _ h1; dsimp at this; omega
              · rcases Finset.mem_image.mp h2 with ⟨j', hj', hpair⟩
                have hj_eq : j' = j := (Prod.mk.inj hpair).2
                subst hj_eq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
                dsimp; omega
            · rintro ⟨h1, h2⟩
              refine ⟨⟨a - r, by omega⟩, Finset.mem_union.mpr (Or.inr ?_), by dsimp; omega⟩
              exact Finset.mem_image.mpr ⟨⟨a - r, by omega⟩, by simp; omega, rfl⟩
          have hlen : (rowSwapList D ⟨r, hr⟩).length = k := by
            rw [hspec.2.2.1, hD_rc]; simp [hmr]
          have hnodup_eq : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
              (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
            intro l₁
            induction l₁ with
            | nil =>
              intro l₂ _ _ hiff
              cases l₂ with
              | nil => rfl
              | cons b _ => exact absurd ((hiff b).mpr (by simp)) (by simp)
            | cons a t₁ ih =>
              intro l₂ hp1 hp2 hiff
              cases l₂ with
              | nil => exact absurd ((hiff a).mp (by simp)) (by simp)
              | cons b t₂ =>
                rw [List.pairwise_cons] at hp1 hp2
                have hab : a = b := by
                  have ha2 := (hiff a).mp (by simp)
                  have hb1 := (hiff b).mpr (by simp)
                  simp only [List.mem_cons] at ha2 hb1
                  rcases ha2 with rfl | ha_t2
                  · rfl
                  · rcases hb1 with rfl | hb_t1
                    · rfl
                    · have := hp1.1 b hb_t1; have := hp2.1 a ha_t2; omega
                subst hab
                congr 1
                apply ih t₂ hp1.2 hp2.2
                intro x
                have hxa : x ∈ a :: t₁ ↔ x ∈ a :: t₂ := hiff x
                simp only [List.mem_cons] at hxa
                constructor
                · intro hx
                  have hne : x ≠ a := fun h => by subst h; have := hp1.1 x hx; omega
                  exact (hxa.mp (Or.inr hx)).resolve_left hne
                · intro hx
                  have hne : x ≠ a := fun h => by subst h; have := hp2.1 x hx; omega
                  exact (hxa.mpr (Or.inr hx)).resolve_left hne
          exact hnodup_eq _ _ hspec.1 (descList_pairwise r k) fun a => by
            rw [hmem_iff, mem_descList]
        rw [hlist]; rfl
      rw [htake_eq, hD'_take, hdrop, zz0d, hrest_one, mul_one, hrowR_prod]
      simp [v]
    simp only [Finset.mem_filter, pdSet, Finset.mem_powerset]
    exact ⟨⟨hD_sub, hD_card, hD_prod⟩, hD_rc⟩

private def lehmerFinsupp {n : ℕ} (w : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i (lehmer w i)

private lemma zz0a {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    lehmerFinsupp w i = lehmer w i := by
  simp [lehmerFinsupp, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma zz0n {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (schubert w).coeff (lehmerFinsupp w) = 1 := by
  have haux : ∀ M : ℕ, ∀ u : Equiv.Perm (Fin n),
      (∀ j : Fin n, M ≤ j.val → lehmer u j = 0) →
      (schubert u).coeff (lehmerFinsupp u) = 1 := by
    intro M
    induction M with
    | zero =>
      intro u hu
      have h0 : inversions u = 0 := by
        rw [zz08]
        exact Finset.sum_eq_zero fun i _ => hu i (Nat.zero_le _)
      have hu1 : u = 1 := (zz06 u).mp h0
      subst hu1
      have hlf : lehmerFinsupp (1 : Equiv.Perm (Fin n)) = 0 := by
        ext i; rw [zz0a]; simp [hu i (Nat.zero_le _)]
      rw [hlf, schubert_one]; simp
    | succ M ih =>
      intro u hu
      by_cases hMn : M < n
      · let k := lehmer u ⟨M, hMn⟩
        let v := u * (cyc n M k)⁻¹
        have htail : ∀ j : Fin n, M < j.val → lehmer u j = 0 := fun j hj => hu j (by omega)
        rcases zz1k hMn u htail with ⟨_, hv_pref, hv_tail, _⟩
        have hlf_eq : lehmerFinsupp u = lehmerFinsupp v + Finsupp.single ⟨M, hMn⟩ k := by
          ext i
          rw [Finsupp.add_apply, zz0a, zz0a, Finsupp.single_apply]
          by_cases h1 : i.val < M
          · have hne : (⟨M, hMn⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rw [if_neg hne, hv_pref i h1, add_zero]
          · by_cases h2 : i.val = M
            · have heq : (⟨M, hMn⟩ : Fin n) = i := Fin.ext h2.symm
              subst heq; rw [if_pos rfl, hv_tail ⟨M, hMn⟩ le_rfl, zero_add]
            · have hne : (⟨M, hMn⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg hne, hv_tail i (by omega), htail i (by omega), add_zero]
        have hvm : lehmerFinsupp v ⟨M, hMn⟩ = 0 := by
          rw [zz0a]; exact hv_tail ⟨M, hMn⟩ le_rfl
        rw [hlf_eq, schubert_lead_coeff hMn u htail (lehmerFinsupp v) hvm]
        exact ih v hv_tail
      · exact ih u (fun j _ => hu j (by omega))
  exact haux n w (fun j hj => by omega)

/-! ### Identity 1 (`zz10`) -/

private lemma cyc0_conj_adjSwap {n k : ℕ} (hk : k + 2 < n) :
    (cyc n 0 (n - 1))⁻¹ * adjSwap k (by omega) * cyc n 0 (n - 1) = adjSwap (k + 1) hk := by
  have hn : 0 + (n - 1) < n := by omega
  ext x
  simp only [Equiv.Perm.mul_apply]
  have hcx := cyc_apply hn x
  by_cases h1 : x.val = k + 1
  · have hcx_eq : cyc n 0 (n - 1) x = ⟨k, by omega⟩ := Fin.ext (by rw [hcx]; dsimp; split_ifs <;> omega)
    rw [hcx_eq, zz02]
    rw [show x = ⟨k + 1, by omega⟩ from Fin.ext h1, zz02]
    rw [zz0s hn]; dsimp; split_ifs <;> omega
  · by_cases h2 : x.val = k + 2
    · have hcx_eq : cyc n 0 (n - 1) x = ⟨k + 1, by omega⟩ := Fin.ext (by rw [hcx]; dsimp; split_ifs <;> omega)
      rw [hcx_eq, zz01]
      rw [show x = ⟨k + 2, hk⟩ from Fin.ext h2, zz01]
      rw [zz0s hn]; dsimp; split_ifs <;> omega
    · have hne1 : (cyc n 0 (n - 1) x).val ≠ k := by rw [hcx]; split_ifs <;> omega
      have hne2 : (cyc n 0 (n - 1) x).val ≠ k + 1 := by rw [hcx]; split_ifs <;> omega
      rw [zz00 k (by omega) hne1 hne2, perm_inv_apply]
      rw [zz00 (k + 1) hk h1 h2]

private lemma zz14 {n : ℕ} (hn : 2 ≤ n) {u : Equiv.Perm (Fin n)}
    (hfix : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) {D' : Finset (Cell n)} (hD' : D' ∈ pdSet u) :
    ∀ c ∈ D', c.1.val + c.2.val + 2 < n := by
  have hD'sub : D' ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hD').1
  have hcard : D'.card = inversions u := (Finset.mem_filter.mp hD').2.1
  have hprod : (((readingOrder n).filter (· ∈ D')).map cellSwap).prod = u :=
    (Finset.mem_filter.mp hD').2.2
  have hlen : ((readingOrder n).filter (· ∈ D')).length = inversions u := by
    have hnd : ((readingOrder n).filter (· ∈ D')).Nodup := (readingOrder_nodup n).filter _
    rw [← List.toFinset_card_of_nodup hnd, ← hcard]
    congr 1; ext c; simp [mem_readingOrder]
  intro c hcD'
  have hst : c.1.val + c.2.val + 1 < n := (Finset.mem_filter.mp (hD'sub hcD')).2
  by_contra hnot
  have heq : c.1.val + c.2.val = n - 2 := by omega
  let cs := (readingOrder n).filter (· ∈ D')
  have hcs_mem : c ∈ cs := by simp [cs, mem_readingOrder, hcD']
  -- Find the last occurrence of any cell with `a.1 + a.2 = n - 2` in `cs`
  have hex_last : ∃ (pref suff : List (Cell n)) (a : Cell n),
      cs = pref ++ a :: suff ∧ a.1.val + a.2.val = n - 2 ∧
      ∀ b ∈ suff, b.1.val + b.2.val + 2 < n := by
    have haux : ∀ l : List (Cell n), (∀ b ∈ l, b.1.val + b.2.val + 1 < n) →
        (∃ x ∈ l, x.1.val + x.2.val = n - 2) →
        ∃ (pref suff : List (Cell n)) (a : Cell n),
          l = pref ++ a :: suff ∧ a.1.val + a.2.val = n - 2 ∧
          ∀ b ∈ suff, b.1.val + b.2.val + 2 < n := by
      intro l
      induction l with
      | nil => intro _ ⟨x, hx, _⟩; cases hx
      | cons hd tl ih =>
        intro hlt ⟨x, hx, hxeq⟩
        by_cases htl : ∃ y ∈ tl, y.1.val + y.2.val = n - 2
        · rcases ih (fun b hb => hlt b (by simp [hb])) htl with ⟨p, s, a, hls, ha, hs⟩
          exact ⟨hd :: p, s, a, by rw [hls]; rfl, ha, hs⟩
        · push Not at htl
          have hhd : hd.1.val + hd.2.val = n - 2 := by
            rcases List.mem_cons.mp hx with rfl | hxtl
            · exact hxeq
            · exact absurd hxeq (htl x hxtl)
          refine ⟨[], tl, hd, rfl, hhd, fun b hb => ?_⟩
          have h1 := hlt b (by simp [hb]); have h2 := htl b hb; omega
    apply haux cs
    · intro b hb
      simp only [cs, List.mem_filter, decide_eq_true_eq] at hb
      exact (Finset.mem_filter.mp (hD'sub hb.2)).2
    · exact ⟨c, hcs_mem, heq⟩
  rcases hex_last with ⟨pref, suff, a, hcs_eq, ha_eq, hsuff⟩
  let P := (pref.map cellSwap).prod
  let Q := (suff.map cellSwap).prod
  let sn2 : Equiv.Perm (Fin n) := adjSwap (n - 2) (by omega)
  have ha_swap : cellSwap a = sn2 := by
    unfold cellSwap
    rw [dif_pos (by omega)]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  have hu_eq : u = P * (sn2 * Q) := by
    rw [← hprod]; change ((cs.map cellSwap).prod) = _
    rw [hcs_eq, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ha_swap]
  have hQ_fix : Q ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have haux : ∀ l : List (Cell n), (∀ b ∈ l, b.1.val + b.2.val + 2 < n) →
        (l.map cellSwap).prod ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      intro l hl
      induction l with
      | nil => rfl
      | cons b rest ih =>
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih (fun x hx => hl x (by simp [hx]))]
        have hb := hl b (by simp)
        unfold cellSwap
        rw [dif_pos (by omega)]
        exact zz00 _ (by omega) (by dsimp; omega) (by dsimp; omega)
    exact haux suff hsuff
  have hinv_add : inversions u = inversions P + inversions (sn2 * Q) := by
    have hlen_split : inversions u = pref.length + (1 + suff.length) := by
      rw [← hlen]; change cs.length = _
      rw [hcs_eq, List.length_append, List.length_cons]; omega
    have hP_le : inversions P ≤ pref.length := zz1g pref
    have hAQ_le : inversions (sn2 * Q) ≤ 1 + suff.length := by
      have : sn2 * Q = ((a :: suff).map cellSwap).prod := by
        rw [List.map_cons, List.prod_cons, ha_swap]
      rw [this]; simpa [Nat.add_comm] using zz1g (a :: suff)
    have hsub := (zz0b P (sn2 * Q)).1
    rw [← hu_eq] at hsub
    omega
  let x := Q⁻¹ ⟨n - 2, by omega⟩
  have hQx : Q x = ⟨n - 2, by omega⟩ := zz11 Q _
  have hx_lt : x < ⟨n - 1, by omega⟩ := by
    have hne : x ≠ ⟨n - 1, by omega⟩ := by
      intro heq
      have h1 := congrArg Q heq
      rw [hQx, hQ_fix] at h1
      have := congrArg Fin.val h1; dsimp at this; omega
    exact lt_of_le_of_ne (Nat.le_sub_one_of_lt x.isLt) hne
  have hAQ_inv : (sn2 * Q) ⟨n - 1, by omega⟩ < (sn2 * Q) x := by
    simp only [Equiv.Perm.mul_apply, hQ_fix, hQx]
    have h1 : sn2 ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
      have heq1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1]; exact zz01 (n - 2) (by omega)
    have h2 : sn2 ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := by
      have heq1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1]; exact zz02 (n - 2) (by omega)
    rw [h1, h2]
    exact Fin.lt_def.mpr (by dsimp; omega)
  have hcond := ((zz0b P (sn2 * Q)).2.mp
    (by rw [← hu_eq]; exact hinv_add)).1
  have hu_inv : u ⟨n - 1, by omega⟩ < u x := by
    rw [hu_eq]; exact hcond x ⟨n - 1, by omega⟩ hx_lt hAQ_inv
  rw [hfix] at hu_inv
  have : (u x).val < n := (u x).isLt
  have : n - 1 < (u x).val := hu_inv
  omega

private lemma zz10 {n M : ℕ} (hM0 : 0 < M) (hMn : M < n)
    (w : Equiv.Perm (Fin n))
    (hpos : ∀ i : Fin n, i.val < M → 1 ≤ lehmer w i)
    (htail : ∀ j : Fin n, M ≤ j.val → lehmer w j = 0) :
    let u := cyc n 0 (n - 1) * (w * cyc n 0 M) * (cyc n 0 (n - 1))⁻¹
    (∀ i : Fin n, i.val < M → lehmer u i + 1 = lehmer w i) ∧
    (∀ j : Fin n, M ≤ j.val → lehmer u j = 0) ∧
    inversions u + M = inversions w ∧
    schubert w = elementary n M M * schubert u := by
  classical
  intro u
  have hn2 : 2 ≤ n := by omega
  have h0n : 0 + (n - 1) < n := by omega
  have h0M : 0 + M < n := by omega
  let c := cyc n 0 (n - 1)
  have hwM0 : w ⟨M, hMn⟩ = ⟨0, by omega⟩ := by
    let x := w⁻¹ ⟨0, by omega⟩
    have hwx : w x = ⟨0, by omega⟩ := Equiv.apply_symm_apply w _
    have hx_ge : M ≤ x.val := by
      by_contra hlt
      have h1 := hpos x (by omega)
      unfold lehmer at h1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hwx] at hj
      exact Nat.not_lt_zero _ hj.2
    have hx_le : x.val ≤ M := by
      by_contra hgt
      have h0 := htail ⟨M, hMn⟩ le_rfl
      unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
      have hwM_pos : ⟨0, by omega⟩ < w ⟨M, hMn⟩ := by
        have hne : w ⟨M, hMn⟩ ≠ ⟨0, by omega⟩ := fun h => by
          rw [← hwx] at h; have := congrArg Fin.val (w.injective h); dsimp at this; omega
        exact lt_of_le_of_ne (Nat.zero_le _) hne.symm
      have hm : x ∈ (Finset.univ : Finset (Fin n)).filter fun j => (⟨M, hMn⟩ : Fin n) < j ∧ w j < w ⟨M, hMn⟩ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwx]
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), hwM_pos⟩
      rw [h0] at hm; exact Finset.notMem_empty _ hm
    have : (⟨M, hMn⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    rw [this, hwx]
  have hw_pos_of_ne : ∀ x : Fin n, x.val ≠ M → 0 < (w x).val := by
    intro x hx
    have hne : w x ≠ ⟨0, by omega⟩ := fun h => by
      rw [← hwM0] at h
      have hval := congrArg Fin.val (w.injective h)
      dsimp at hval; exact hx hval
    exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext (by dsimp; omega))
  have hu_apply : ∀ x : Fin n, (u x).val =
      if x.val < M then (w x).val - 1
      else if h : x.val < n - 1 then (w ⟨x.val + 1, by omega⟩).val - 1
      else n - 1 := by
    intro x
    show (c (w (cyc n 0 M (c⁻¹ x)))).val = _
    have hcinv := zz0s h0n x
    by_cases hx1 : x.val < M
    · have h1 : c⁻¹ x = ⟨x.val + 1, by omega⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
      have h2 : cyc n 0 M ⟨x.val + 1, by omega⟩ = x := Fin.ext (by
        rw [cyc_apply h0M]; dsimp; split_ifs <;> omega)
      rw [h1, h2, cyc_apply h0n, if_neg (Nat.not_lt_zero _)]
      have hwx := hw_pos_of_ne x (by omega)
      rw [if_neg (by omega), if_pos (by omega), if_pos hx1]
    · by_cases hx2 : x.val < n - 1
      · have h1 : c⁻¹ x = ⟨x.val + 1, by omega⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
        have h2 : cyc n 0 M ⟨x.val + 1, by omega⟩ = ⟨x.val + 1, by omega⟩ := Fin.ext (by
          rw [cyc_apply h0M]; dsimp; split_ifs <;> omega)
        rw [h1, h2, cyc_apply h0n, if_neg (Nat.not_lt_zero _)]
        have hwx := hw_pos_of_ne ⟨x.val + 1, by omega⟩ (by dsimp; omega)
        rw [if_neg (by omega), if_pos (by omega), if_neg hx1, dif_pos hx2]
      · have h1 : c⁻¹ x = ⟨0, by omega⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
        have h2 : cyc n 0 M ⟨0, by omega⟩ = ⟨M, hMn⟩ := Fin.ext (by
          rw [cyc_apply h0M]; dsimp; omega)
        rw [h1, h2, hwM0, cyc_apply h0n]
        simp [hx1, hx2]
  have hu_fix_last : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
    Fin.ext (by rw [hu_apply]; dsimp; split_ifs <;> omega)
  have hu_leh_pref : ∀ i : Fin n, i.val < M → lehmer u i + 1 = lehmer w i := by
    intro i hiM
    let Si := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ w j < w i
    let Su := (Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ u j < u i
    have hM_mem : (⟨M, hMn⟩ : Fin n) ∈ Si := by
      simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hwM0]
      exact ⟨hiM, hw_pos_of_ne i (by omega)⟩
    have hbij : Su.card = (Si.erase ⟨M, hMn⟩).card := by
      refine Finset.card_bij (fun j hj => if h : j.val < M then j else ⟨j.val + 1, by
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra hge
          have hju : (u j).val = n - 1 := by rw [hu_apply]; split_ifs <;> omega
          have hiu : (u i).val = (w i).val - 1 := by rw [hu_apply, if_pos hiM]
          have : (u j).val < (u i).val := hj.2
          omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_lt : j.val < n - 1 := by
          by_contra hge
          have hju : (u j).val = n - 1 := by rw [hu_apply]; split_ifs <;> omega
          have hiu : (u i).val = (w i).val - 1 := by rw [hu_apply, if_pos hiM]
          have : (u j).val < (u i).val := hj.2
          omega
        have hiu : (u i).val = (w i).val - 1 := by rw [hu_apply, if_pos hiM]
        have hwi_pos : 0 < (w i).val := hw_pos_of_ne i (by omega)
        simp only [Finset.mem_erase, Si, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hjM
        · have hju : (u j).val = (w j).val - 1 := by rw [hu_apply, if_pos hjM]
          have hwj_pos : 0 < (w j).val := hw_pos_of_ne j (by omega)
          have hlt : (u j).val < (u i).val := hj.2
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hj.1,
            Fin.lt_def.mpr (by omega)⟩
        · have hju : (u j).val = (w ⟨j.val + 1, by omega⟩).val - 1 := by
            rw [hu_apply, if_neg hjM, dif_pos hj_lt]
          have hwj_pos : 0 < (w ⟨j.val + 1, by omega⟩).val := hw_pos_of_ne _ (by dsimp; omega)
          have hlt : (u j).val < (u i).val := hj.2
          have hij : i.val < j.val := hj.1
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by omega)⟩
      · intro a ha b hb heq
        by_cases haM : a.val < M <;> by_cases hbM : b.val < M
        · simpa [dif_pos haM, dif_pos hbM] using heq
        · simp only [dif_pos haM, dif_neg hbM] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · simp only [dif_neg haM, dif_pos hbM] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · simp only [dif_neg haM, dif_neg hbM] at heq
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_erase, Si, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have htM : t.val ≠ M := fun h => ht.1 (Fin.ext h)
        have hwi_pos : 0 < (w i).val := hw_pos_of_ne i (by omega)
        have hwt_pos : 0 < (w t).val := hw_pos_of_ne t htM
        have hlt : (w t).val < (w i).val := ht.2.2
        have hit : i.val < t.val := ht.2.1
        by_cases h1 : t.val < M
        · refine ⟨t, ?_, by simp [h1]⟩
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ht.2.1, Fin.lt_def.mpr ?_⟩
          rw [hu_apply, hu_apply, if_pos h1, if_pos hiM]; omega
        · refine ⟨⟨t.val - 1, by omega⟩, ?_, ?_⟩
          · simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_⟩
            rw [hu_apply, hu_apply, if_neg (by dsimp; omega), dif_pos (by dsimp; omega), if_pos hiM]
            have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            rw [hteq]; omega
          · rw [dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
    have hcard_Si : (Si.erase ⟨M, hMn⟩).card + 1 = Si.card := Finset.card_erase_add_one hM_mem
    have : Su.card = lehmer u i := rfl
    have : Si.card = lehmer w i := rfl
    omega
  have hu_leh_tail : ∀ j : Fin n, M ≤ j.val → lehmer u j = 0 := by
    intro j hjM
    unfold lehmer; rw [Finset.card_eq_zero]
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hjt hut
    have hjtv : j.val < t.val := hjt
    have hjlt : j.val < n - 1 := by omega
    have hju : (u j).val = (w ⟨j.val + 1, by omega⟩).val - 1 := by
      rw [hu_apply, if_neg (by omega), dif_pos hjlt]
    by_cases htlt : t.val < n - 1
    · have htu : (u t).val = (w ⟨t.val + 1, by omega⟩).val - 1 := by
        rw [hu_apply, if_neg (by omega), dif_pos htlt]
      have hwj_pos : 0 < (w ⟨j.val + 1, by omega⟩).val := hw_pos_of_ne _ (by dsimp; omega)
      have hwt_pos : 0 < (w ⟨t.val + 1, by omega⟩).val := hw_pos_of_ne _ (by dsimp; omega)
      have hutv : (u t).val < (u j).val := hut
      have hwtj : w ⟨t.val + 1, by omega⟩ < w ⟨j.val + 1, by omega⟩ := Fin.lt_def.mpr (by omega)
      have h0 := htail ⟨j.val + 1, by omega⟩ (by dsimp; omega)
      unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
      have hm : (⟨t.val + 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter
          fun x => (⟨j.val + 1, by omega⟩ : Fin n) < x ∧ w x < w ⟨j.val + 1, by omega⟩ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), hwtj⟩
      rw [h0] at hm; exact Finset.notMem_empty _ hm
    · have htu : (u t).val = n - 1 := by rw [hu_apply, if_neg (by omega), dif_neg htlt]
      have hutv : (u t).val < (u j).val := hut
      omega
  have hu_inv : inversions u + M = inversions w := by
    rw [zz08, zz08]
    have hMcard : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).card = M := by
      have hbij : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).card =
          (Finset.range M).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp at hi ⊢; exact hi
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
      rw [hbij, Finset.card_range]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.val < M) (lehmer u),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.val < M) (lehmer w)]
    have htail_u : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < M), lehmer u i = 0 :=
      Finset.sum_eq_zero fun i hi => hu_leh_tail i (by have := (Finset.mem_filter.mp hi).2; omega)
    have htail_w : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < M), lehmer w i = 0 :=
      Finset.sum_eq_zero fun i hi => htail i (by have := (Finset.mem_filter.mp hi).2; omega)
    rw [htail_u, htail_w, add_zero, add_zero]
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < M), (lehmer u i + 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < M), lehmer w i :=
      Finset.sum_congr rfl fun i hi => hu_leh_pref i (Finset.mem_filter.mp hi).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hMcard] at hsum1
    exact hsum1
  -- Pipe-dream bijection: `D ∈ pdSet w` ↔ `col0 ∪ shiftCol D'` for `D' ∈ pdSet u`
  let col0 : Finset (Cell n) :=
    ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).image fun i => (i, ⟨0, by omega⟩)
  let shiftCell : Cell n → Cell n := fun p =>
    (p.1, if h : p.2.val + 1 < n then ⟨p.2.val + 1, h⟩ else p.2)
  have hcol0_card : col0.card = M := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).card =
        (Finset.range M).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hcol0_sub : col0 ⊆ staircase n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [staircase, Finset.mem_filter, Finset.mem_univ, true_and, InStaircase]
    dsimp; omega
  have hpd_col0 : ∀ D ∈ pdSet w, col0 ⊆ D := by
    intro D hD
    have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hD_lt : ∀ p ∈ D, p.1.val < M := zz0z hD htail
    let pos : ℕ → Fin n := fun r => rowsProd D ((List.finRange n).drop r) ⟨M, hMn⟩
    have hpos0 : (pos 0).val = 0 := by
      have h1 : rowsProd D ((List.finRange n).drop 0) = w := by
        simp only [List.drop_zero, ← zz05]
        exact (Finset.mem_filter.mp hD).2.2
      simp only [pos, h1, hwM0]
    have hposM : (pos M).val = M := by
      have hdropM : rowsProd D ((List.finRange n).drop M) = 1 := by
        have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, M ≤ x.val) → rowsProd D rs = 1 := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons x rest ih =>
            rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
            have hx := hrs x (by simp)
            have hf : (rowCells n x).filter (· ∈ D) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; simp only [rowCells, List.mem_map] at hp
              rcases hp with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
              intro hpD; have := hD_lt (x, j) hpD; dsimp at this; omega
            simp [rowProd, hf]
        apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
      simp [pos, hdropM]
    have hstep : ∀ r : ℕ, (hr : r < M) →
        (pos (r + 1)).val ≤ (pos r).val + 1 ∧
        ((pos (r + 1)).val = (pos r).val + 1 → (pos r).val ∈ rowSwapList D ⟨r, by omega⟩) := by
      intro r hr
      have hdrop : (List.finRange n).drop r = ⟨r, by omega⟩ :: (List.finRange n).drop (r + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx _ _
          cases idx with
          | zero => simp
          | succ idx =>
            simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
            exact Fin.ext (by simp only [Fin.val_cast]; omega)
      have hpr : pos r = swapListProd (rowSwapList D ⟨r, by omega⟩) (pos (r + 1)) := by
        simp only [pos, hdrop, zz0d, Equiv.Perm.mul_apply, zz0c hDsub]
      have hspec := zz0j hDsub ⟨r, by omega⟩
      have hge := swapListProd_ge_pred hspec.1 (fun k hk => (hspec.2.1 k hk).2) (pos (r + 1))
      rwa [← hpr] at hge
    have hle_up : ∀ r ≤ M, (pos r).val ≤ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        have h1 := ih (by omega)
        have h2 := (hstep r (by omega)).1
        omega
    have hge_down : ∀ d ≤ M, M - d ≤ (pos (M - d)).val := by
      intro d hd
      induction d with
      | zero => simp [hposM]
      | succ d ih =>
        have h1 := ih (by omega)
        have hr : M - (d + 1) < M := by omega
        have h2 := (hstep (M - (d + 1)) hr).1
        have heq : M - (d + 1) + 1 = M - d := by omega
        rw [heq] at h2
        omega
    have hpos_eq : ∀ r ≤ M, (pos r).val = r := by
      intro r hr
      have h1 := hle_up r hr
      have h2 := hge_down (M - r) (by omega)
      have heq : M - (M - r) = r := by omega
      rw [heq] at h2
      omega
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have heq_step : (pos (i.val + 1)).val = (pos i.val).val + 1 := by
      rw [hpos_eq (i.val + 1) (by omega), hpos_eq i.val (by omega)]
    have hmem_swap : i.val ∈ rowSwapList D i := by
      have h1 := (hstep i.val hi).2 heq_step
      rwa [hpos_eq i.val (by omega)] at h1
    rcases ((zz0j hDsub i).2.2.2 i.val).mp hmem_swap with ⟨j, hjD, hjeq⟩
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [← hj0]
  -- Conjugation identity for `D = col0 ∪ D'.image shiftCell`
  have hshift_prod : ∀ (D' : Finset (Cell n)),
      (∀ p ∈ D', p.1.val < M ∧ p.1.val + p.2.val + 2 < n) →
      let D := col0 ∪ D'.image shiftCell
      (((readingOrder n).filter (· ∈ D)).map cellSwap).prod =
        (c⁻¹ * (((readingOrder n).filter (· ∈ D')).map cellSwap).prod * c) * (cyc n 0 M)⁻¹ := by
    intro D' hD' D
    have hD'_sub : D' ⊆ staircase n := by
      intro p hp
      have := (hD' p hp).2
      simp only [staircase, Finset.mem_filter, Finset.mem_univ, true_and, InStaircase]; omega
    have hD_sub : D ⊆ staircase n := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hcol0_sub h1
      · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
        have hq2 := (hD' q hq).2
        simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega), staircase, Finset.mem_filter,
          Finset.mem_univ, true_and, InStaircase]
        omega
    have hrow_eq : ∀ (r : ℕ) (hr : r < M),
        rowProd D ⟨r, by omega⟩ =
          (c⁻¹ * rowProd D' ⟨r, by omega⟩ * c) * adjSwap r (by omega) := by
      intro r hr
      have hrn : r < n := by omega
      rw [zz0c hD_sub ⟨r, hrn⟩, zz0c hD'_sub ⟨r, hrn⟩]
      have hlist : rowSwapList D ⟨r, hrn⟩ = (rowSwapList D' ⟨r, hrn⟩).map (· + 1) ++ [r] := by
        have hspecD := zz0j hD_sub ⟨r, hrn⟩
        have hspecD' := zz0j hD'_sub ⟨r, hrn⟩
        have hpw_rhs : ((rowSwapList D' ⟨r, hrn⟩).map (· + 1) ++ [r]).Pairwise (· > ·) := by
          rw [List.pairwise_append]
          refine ⟨List.pairwise_map.mpr (hspecD'.1.imp fun {a b} h => by omega), by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_map] at ha
          rcases ha with ⟨x, hx, rfl⟩
          have := (hspecD'.2.1 x hx).1; dsimp at this; omega
        have hmem_iff : ∀ a : ℕ, a ∈ rowSwapList D ⟨r, hrn⟩ ↔
            a ∈ (rowSwapList D' ⟨r, hrn⟩).map (· + 1) ++ [r] := by
          intro a
          rw [hspecD.2.2.2, List.mem_append, List.mem_map, List.mem_singleton]
          constructor
          · rintro ⟨j, hjD, rfl⟩
            rcases Finset.mem_union.mp hjD with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i', _, hpair⟩
              have hj0 : j = ⟨0, by omega⟩ := (Prod.mk.inj hpair).2.symm
              rw [hj0]; exact Or.inr (by dsimp)
            · rcases Finset.mem_image.mp h2 with ⟨q, hqD', hpair⟩
              have hq2 := (hD' q hqD').2
              simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega)] at hpair
              have hq1 : q.1 = ⟨r, hrn⟩ := (Prod.mk.inj hpair).1
              have hjv : j.val = q.2.val + 1 := congrArg Fin.val (Prod.mk.inj hpair).2.symm
              refine Or.inl ⟨r + q.2.val, ?_, by dsimp; omega⟩
              exact (hspecD'.2.2.2 (r + q.2.val)).mpr ⟨q.2, hq1 ▸ hqD', rfl⟩
          · rintro (⟨x, hx, rfl⟩ | ha)
            · rcases (hspecD'.2.2.2 x).mp hx with ⟨j', hj'D', rfl⟩
              have hj'2 := (hD' (⟨r, hrn⟩, j') hj'D').2
              refine ⟨⟨j'.val + 1, by dsimp at hj'2; omega⟩, Finset.mem_union.mpr (Or.inr ?_), by dsimp; omega⟩
              refine Finset.mem_image.mpr ⟨(⟨r, hrn⟩, j'), hj'D', ?_⟩
              simp [shiftCell, dif_pos (show j'.val + 1 < n by dsimp at hj'2; omega)]
            · rw [ha]
              refine ⟨⟨0, by omega⟩, Finset.mem_union.mpr (Or.inl ?_), by dsimp⟩
              exact Finset.mem_image.mpr ⟨⟨r, hrn⟩, by simp [hr], rfl⟩
        have hnodup_eq : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
            (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ _ _ hiff
            cases l₂ with
            | nil => rfl
            | cons b _ => exact absurd ((hiff b).mpr (by simp)) (by simp)
          | cons a t₁ ih =>
            intro l₂ hp1 hp2 hiff
            cases l₂ with
            | nil => exact absurd ((hiff a).mp (by simp)) (by simp)
            | cons b t₂ =>
              rw [List.pairwise_cons] at hp1 hp2
              have hab : a = b := by
                have ha2 := (hiff a).mp (by simp); have hb1 := (hiff b).mpr (by simp)
                simp only [List.mem_cons] at ha2 hb1
                rcases ha2 with rfl | ha_t2
                · rfl
                · rcases hb1 with rfl | hb_t1
                  · rfl
                  · have := hp1.1 b hb_t1; have := hp2.1 a ha_t2; omega
              subst hab; congr 1
              apply ih t₂ hp1.2 hp2.2
              intro x
              have hxa := hiff x; simp only [List.mem_cons] at hxa
              constructor
              · intro hx
                have hne : x ≠ a := fun h => by subst h; have := hp1.1 x hx; omega
                exact (hxa.mp (Or.inr hx)).resolve_left hne
              · intro hx
                have hne : x ≠ a := fun h => by subst h; have := hp2.1 x hx; omega
                exact (hxa.mpr (Or.inr hx)).resolve_left hne
        exact hnodup_eq _ _ hspecD.1 hpw_rhs hmem_iff
      rw [hlist, swapListProd_append, zz07, swapListProd_nil, dif_pos (by omega), mul_one]
      congr 1
      have hconj : ∀ ks : List ℕ, (∀ k ∈ ks, k + 2 < n) →
          swapListProd (n := n) (ks.map (· + 1)) = c⁻¹ * swapListProd (n := n) ks * c := by
        intro ks hks
        induction ks with
        | nil => simp [swapListProd]
        | cons k rest ih =>
          have hk := hks k (by simp)
          rw [List.map_cons, zz07, zz07, dif_pos (by omega), dif_pos (by omega),
              ih (fun a ha => hks a (by simp [ha])), ← cyc0_conj_adjSwap hk]
          simp only [c, mul_assoc, mul_inv_cancel_left]
      apply hconj
      intro k hk
      rcases ((zz0j hD'_sub ⟨r, hrn⟩).2.2.2 k).mp hk with ⟨j', hj'D', rfl⟩
      exact (hD' (⟨r, hrn⟩, j') hj'D').2
    have htake : ∀ k ≤ M,
        rowsProd D ((List.finRange n).take k) =
          (c⁻¹ * rowsProd D' ((List.finRange n).take k) * c) * (cyc n 0 k)⁻¹ := by
      intro k hk
      induction k with
      | zero => simp [rowsProd, cyc, descList, swapListProd]
      | succ k ih =>
        have htk : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            by_cases hlt : idx < k
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              have hlen : ((List.finRange n).take k).length = k := by simp; omega
              have hidx : idx = k := by simp at h1; omega
              subst hidx; simp [hlen]
        rw [htk, zz0p, zz0p, zz0d, rowsProd_nil, mul_one,
            zz0d, rowsProd_nil, mul_one, ih (by omega), hrow_eq k (by omega)]
        -- `(cyc n 0 k)⁻¹` commutes with `c⁻¹ * rowProd D' ⟨k, _⟩ * c`!
        let A := c⁻¹ * rowProd D' ⟨k, by omega⟩ * c
        have hcomm : (cyc n 0 k)⁻¹ * A = A * (cyc n 0 k)⁻¹ := by
          have hA_fix : ∀ x : Fin n, x.val ≤ k → A x = x := by
            intro x hxk
            have hA_eq : A = swapListProd (n := n) ((rowSwapList D' ⟨k, by omega⟩).map (· + 1)) := by
              dsimp only [A]
              rw [zz0c hD'_sub ⟨k, by omega⟩]
              have hconj : ∀ ks : List ℕ, (∀ m ∈ ks, m + 2 < n) →
                  swapListProd (n := n) (ks.map (· + 1)) = c⁻¹ * swapListProd (n := n) ks * c := by
                intro ks hks
                induction ks with
                | nil => simp [swapListProd]
                | cons m rest ih =>
                  have hm := hks m (by simp)
                  rw [List.map_cons, zz07, zz07, dif_pos (by omega), dif_pos (by omega),
                      ih (fun a ha => hks a (by simp [ha])), ← cyc0_conj_adjSwap hm]
                  simp only [c, mul_assoc, mul_inv_cancel_left]
              symm; apply hconj
              intro m hm
              rcases ((zz0j hD'_sub ⟨k, by omega⟩).2.2.2 m).mp hm with ⟨j', hj'D', rfl⟩
              exact (hD' (⟨k, by omega⟩, j') hj'D').2
            rw [hA_eq]
            apply swapListProd_fix_lt (r := k + 1) _ (by omega)
            intro m hm
            rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
            have := ((zz0j hD'_sub ⟨k, by omega⟩).2.1 m' hm').1
            dsimp at this; omega
          have hcyc_fix : ∀ x : Fin n, k < x.val → (cyc n 0 k)⁻¹ x = x := by
            intro x hxk
            have h0k : 0 + k < n := by omega
            exact Fin.ext (by rw [zz0s h0k]; split_ifs <;> omega)
          ext x
          simp only [Equiv.Perm.mul_apply]
          by_cases hxk : x.val ≤ k
          · have h0k : 0 + k < n := by omega
            have hcx_le : ((cyc n 0 k)⁻¹ x).val ≤ k := by rw [zz0s h0k]; split_ifs <;> omega
            rw [hA_fix x hxk, hA_fix _ hcx_le]
          · have hAx_gt : k < (A x).val := by
              by_contra hle
              have hfix := hA_fix (A x) (by omega)
              have : x = A x := A.injective hfix.symm
              omega
            rw [hcyc_fix x (by omega), hcyc_fix (A x) hAx_gt]
        have hcyc_step : (cyc n 0 k)⁻¹ * adjSwap k (by omega) = (cyc n 0 (k + 1))⁻¹ := by
          have hk1 : k + 1 < n := by omega
          have h1 : cyc n 0 (k + 1) = adjSwap k hk1 * cyc n 0 k := by
            simp only [cyc, zz17, Nat.zero_add, zz07, dif_pos hk1]
          rw [h1, mul_inv_rev]
          have hs : (adjSwap k hk1)⁻¹ = adjSwap k hk1 := Equiv.symm_swap _ _
          rw [hs]
        calc
          c⁻¹ * rowsProd D' ((List.finRange n).take k) * c * (cyc n 0 k)⁻¹ * (A * adjSwap k (by omega))
              = c⁻¹ * rowsProd D' ((List.finRange n).take k) * c * ((cyc n 0 k)⁻¹ * A) * adjSwap k (by omega) := by
                  simp only [mul_assoc]
          _ = c⁻¹ * rowsProd D' ((List.finRange n).take k) * c * (A * (cyc n 0 k)⁻¹) * adjSwap k (by omega) := by
                  rw [hcomm]
          _ = (c⁻¹ * (rowsProd D' ((List.finRange n).take k) * rowProd D' ⟨k, by omega⟩) * c) *
                ((cyc n 0 k)⁻¹ * adjSwap k (by omega)) := by
                  simp only [A, mul_assoc, mul_inv_cancel_left]
          _ = (c⁻¹ * (rowsProd D' ((List.finRange n).take k) * rowProd D' ⟨k, by omega⟩) * c) *
                (cyc n 0 (k + 1))⁻¹ := by rw [hcyc_step]
    have hdrop_one : ∀ (E : Finset (Cell n)), (∀ p ∈ E, p.1.val < M) →
        rowsProd E ((List.finRange n).drop M) = 1 := by
      intro E hE
      have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, M ≤ x.val) → rowsProd E rs = 1 := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons x rest ih =>
          rw [zz0d, ih (fun a ha => hrs a (by simp [ha])), mul_one]
          have hx := hrs x (by simp)
          have hf : (rowCells n x).filter (· ∈ E) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; simp only [rowCells, List.mem_map] at hp
            rcases hp with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
            intro hpE; have := hE (x, j) hpE; dsimp at this; omega
          simp [rowProd, hf]
      apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
    have hD_lt : ∀ p ∈ D, p.1.val < M := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
        exact (hD' q hq).1
    have hsplit : List.finRange n = (List.finRange n).take M ++ (List.finRange n).drop M :=
      (List.take_append_drop M (List.finRange n)).symm
    rw [zz05, zz05, hsplit,
        zz0p, zz0p, hdrop_one D hD_lt,
        hdrop_one D' (fun p hp => (hD' p hp).1), mul_one, mul_one]
    exact htake M le_rfl
  -- Now establish `schubert w = elementary n M M * schubert u`
  have hpoly : schubert w = elementary n M M * schubert u := by
    rw [elementary_self (by omega), zz13, zz13, Finset.mul_sum]
    have helem_mon : (∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < M),
        (MvPolynomial.X i : Poly n)) = MvPolynomial.monomial (rowCounts col0) 1 := by
      rw [← zz15 col0]
      symm
      rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    rw [helem_mon]
    symm
    refine Finset.sum_bij (fun D' _ => col0 ∪ D'.image shiftCell) ?_ ?_ ?_ ?_
    · intro D' hD'
      have hD'_lt : ∀ p ∈ D', p.1.val < M := zz0z hD' hu_leh_tail
      have hD'_gap : ∀ p ∈ D', p.1.val + p.2.val + 2 < n := zz14 hn2 hu_fix_last hD'
      have hdisj : Disjoint col0 (D'.image shiftCell) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨q, hq, hpair⟩
        have hq2 := hD'_gap q hq
        simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega)] at hpair
        have := congrArg Fin.val (Prod.mk.inj hpair).2; dsimp at this; omega
      have hinj : Set.InjOn shiftCell (D' : Set (Cell n)) := by
        intro a ha b hb heq
        have ha2 := hD'_gap a ha; have hb2 := hD'_gap b hb
        simp only [shiftCell, dif_pos (show a.2.val + 1 < n by omega),
          dif_pos (show b.2.val + 1 < n by omega)] at heq
        exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega))
      simp only [pdSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.union_subset hcol0_sub ?_
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        have hq2 := hD'_gap q hq
        simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega), staircase, Finset.mem_filter,
          Finset.mem_univ, true_and, InStaircase]
        omega
      · rw [Finset.card_union_of_disjoint hdisj, hcol0_card, Finset.card_image_of_injOn hinj,
            (Finset.mem_filter.mp hD').2.1]
        omega
      · rw [hshift_prod D' (fun p hp => ⟨hD'_lt p hp, hD'_gap p hp⟩),
            (Finset.mem_filter.mp hD').2.2]
        simp only [u, c, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    · intro D₁ hD₁ D₂ hD₂ heq
      have hgap1 := zz14 hn2 hu_fix_last hD₁
      have hgap2 := zz14 hn2 hu_fix_last hD₂
      ext p
      have hiff : ∀ (D' : Finset (Cell n)), (∀ q ∈ D', q.1.val + q.2.val + 2 < n) →
          ∀ q : Cell n, (hq : q.2.val + 1 < n) →
            ((q.1, ⟨q.2.val + 1, hq⟩) ∈ col0 ∪ D'.image shiftCell ↔ q ∈ D') := by
        intro D' hgap q hq
        simp only [Finset.mem_union, col0, Finset.mem_image]
        constructor
        · rintro (⟨i, _, hpair⟩ | ⟨r, hrD', hpair⟩)
          · have := congrArg Fin.val (Prod.mk.inj hpair).2; dsimp at this; omega
          · have hr2 := hgap r hrD'
            simp only [shiftCell, dif_pos (show r.2.val + 1 < n by omega)] at hpair
            have hrq : r = q := Prod.ext (Prod.mk.inj hpair).1
              (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj hpair).2; dsimp at this; omega))
            rwa [← hrq]
        · intro hqD'
          refine Or.inr ⟨q, hqD', ?_⟩
          simp [shiftCell, dif_pos hq]
      by_cases hp : p.2.val + 1 < n
      · rw [← hiff D₁ hgap1 p hp, ← hiff D₂ hgap2 p hp, heq]
      · constructor
        · intro hp1; have := hgap1 p hp1; omega
        · intro hp2; have := hgap2 p hp2; omega
    · intro D hD
      have hcol_sub : col0 ⊆ D := hpd_col0 D hD
      have hD_lt : ∀ p ∈ D, p.1.val < M := zz0z hD htail
      have hD_sub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
      let D' : Finset (Cell n) :=
        (D \ col0).image fun p => (p.1, ⟨p.2.val - 1, by omega⟩)
      have hD'_spec : ∀ p ∈ D', p.1.val < M ∧ p.1.val + p.2.val + 2 < n := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rw [Finset.mem_sdiff] at hq
        have hq_lt := hD_lt q hq.1
        have hq_st : q.1.val + q.2.val + 1 < n := (Finset.mem_filter.mp (hD_sub hq.1)).2
        have hq2_pos : 0 < q.2.val := by
          by_contra h0
          have hq20 : q.2 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          apply hq.2
          exact Finset.mem_image.mpr ⟨q.1, by simp [hq_lt], Prod.ext rfl hq20.symm⟩
        dsimp; omega
      have hD_recon : col0 ∪ D'.image shiftCell = D := by
        ext p
        simp only [Finset.mem_union, Finset.mem_image, D', Finset.mem_sdiff]
        constructor
        · rintro (hp1 | ⟨q, ⟨r, ⟨hrD, hrnot⟩, rfl⟩, rfl⟩)
          · exact hcol_sub hp1
          · have hr_lt := hD_lt r hrD
            have hr2_pos : 0 < r.2.val := by
              by_contra h0
              apply hrnot
              exact Finset.mem_image.mpr ⟨r.1, by simp [hr_lt], Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
            have hsc : shiftCell (r.1, ⟨r.2.val - 1, by omega⟩) = r := by
              simp only [shiftCell, dif_pos (show r.2.val - 1 + 1 < n by omega)]
              exact Prod.ext rfl (Fin.ext (by dsimp; omega))
            rwa [hsc]
        · intro hpD
          by_cases hp0 : p ∈ col0
          · exact Or.inl hp0
          · refine Or.inr ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ⟨p, ⟨hpD, hp0⟩, rfl⟩, ?_⟩
            have hp_lt := hD_lt p hpD
            have hp2_pos : 0 < p.2.val := by
              by_contra h0
              apply hp0
              exact Finset.mem_image.mpr ⟨p.1, by simp [hp_lt], Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
            simp only [shiftCell, dif_pos (show p.2.val - 1 + 1 < n by omega)]
            exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      refine ⟨D', ?_, hD_recon⟩
      have hdisj : Disjoint col0 (D'.image shiftCell) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨q, hq, hpair⟩
        have hq2 := (hD'_spec q hq).2
        simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega)] at hpair
        have := congrArg Fin.val (Prod.mk.inj hpair).2; dsimp at this; omega
      have hinj : Set.InjOn shiftCell (D' : Set (Cell n)) := by
        intro a ha b hb heq
        have ha2 := (hD'_spec a ha).2; have hb2 := (hD'_spec b hb).2
        simp only [shiftCell, dif_pos (show a.2.val + 1 < n by omega),
          dif_pos (show b.2.val + 1 < n by omega)] at heq
        exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega))
      simp only [pdSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have := (hD'_spec p hp).2
        simp only [staircase, Finset.mem_filter, Finset.mem_univ, true_and, InStaircase]; omega
      · have hDc : D.card = inversions w := (Finset.mem_filter.mp hD).2.1
        rw [← hD_recon, Finset.card_union_of_disjoint hdisj, hcol0_card,
            Finset.card_image_of_injOn hinj] at hDc
        omega
      · have hDp := hshift_prod D' hD'_spec
        dsimp only at hDp
        rw [hD_recon, (Finset.mem_filter.mp hD).2.2] at hDp
        have h1 := congrArg (fun g => c * (g * cyc n 0 M) * c⁻¹) hDp.symm
        simpa only [u, c, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using h1
    · intro D' hD'
      have hD'_gap := zz14 hn2 hu_fix_last hD'
      have hdisj : Disjoint col0 (D'.image shiftCell) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨q, hq, hpair⟩
        have hq2 := hD'_gap q hq
        simp only [shiftCell, dif_pos (show q.2.val + 1 < n by omega)] at hpair
        have := congrArg Fin.val (Prod.mk.inj hpair).2; dsimp at this; omega
      have hinj : Set.InjOn shiftCell (D' : Set (Cell n)) := by
        intro a ha b hb heq
        have ha2 := hD'_gap a ha; have hb2 := hD'_gap b hb
        simp only [shiftCell, dif_pos (show a.2.val + 1 < n by omega),
          dif_pos (show b.2.val + 1 < n by omega)] at heq
        exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega))
      have hrc_img : rowCounts (D'.image shiftCell) = rowCounts D' := by
        unfold rowCounts
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      have hrc_union : rowCounts (col0 ∪ D'.image shiftCell) = rowCounts col0 + rowCounts D' := by
        rw [← hrc_img]; unfold rowCounts; exact Finset.sum_union hdisj
      rw [MvPolynomial.monomial_mul, mul_one, hrc_union]
  exact ⟨hu_leh_pref, hu_leh_tail, hu_inv, hpoly⟩

/-! ### Block-sum identity (`zz1e`) and Direction 1 -/

private lemma mvpoly_mul_last_var_zero {n : ℕ} (hn : 0 < n) {P Q : Poly n}
    (hP : ∀ m ∈ P.support, m ⟨n - 1, by omega⟩ = 0)
    (hQ : ∀ m ∈ Q.support, m ⟨n - 1, by omega⟩ = 0) :
    ∀ m ∈ (P * Q).support, m ⟨n - 1, by omega⟩ = 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  have ha : a ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hb : b ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hab, Finsupp.add_apply, hP a ha, hQ b hb]

private lemma mvpoly_mul_const_eq {n : ℕ} (P Q : Poly n) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [MvPolynomial.coeff_mul]
  have hanti : Finset.antidiagonal (0 : Fin n →₀ ℕ) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq, add_eq_zero]
  rw [hanti, Finset.sum_singleton]

private lemma zz1e {n p : ℕ} :
    ∀ (N M : ℕ) (u : Equiv.Perm (Fin n)),
      p + 1 < M → M < n →
      (∀ j : Fin n, p < j.val → u j = j) →
      inversions u + (M - 1 - p) = N →
      schubert (u * (cyc n (p + 1) (M - 1 - p))⁻¹) = schubert u * elementary n M (M - 1 - p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M u hpM hMn hu hN
    let d := M - 1 - p
    let γ := (cyc n (p + 1) d)⁻¹
    have hd_pos : 1 ≤ d := by omega
    have hpdM : p + 1 + d = M := by omega
    have hgamma_apply : ∀ x : Fin n, (γ x).val =
        if x.val < p + 1 then x.val
        else if x.val < M then x.val + 1
        else if x.val = M then p + 1
        else x.val := by
      intro x
      have h := zz0s (n := n) (r := p + 1) (t := d) (by omega) x
      simpa only [γ, hpdM] using h
    have hu_le : ∀ x : Fin n, x.val ≤ p → (u x).val ≤ p := by
      intro x hxp
      by_contra hgt
      have hfix := hu (u x) (by omega)
      have : u x = x := u.injective hfix
      rw [this] at hgt; omega
    have hug_apply : ∀ x : Fin n, ((u * γ) x).val =
        if x.val ≤ p then (u x).val
        else if x.val < M then x.val + 1
        else if x.val = M then p + 1
        else x.val := by
      intro x
      rw [Equiv.Perm.mul_apply]
      have hgx := hgamma_apply x
      by_cases h1 : x.val ≤ p
      · have hgx' : γ x = x := Fin.ext (by rw [hgx, if_pos (by omega)])
        rw [hgx', if_pos h1]
      · rw [if_neg h1]
        have hgt : p < (γ x).val := by rw [hgx]; split_ifs <;> omega
        rw [hu (γ x) hgt, hgx, if_neg (by omega)]
    apply mvpoly_eq_of_swap_diff_eq (by omega : 0 < n)
    · exact schubert_last_var_zero (by omega) (u * γ)
    · refine mvpoly_mul_last_var_zero (by omega) (schubert_last_var_zero (by omega) u) ?_
      intro m hm
      exact (zz0g hm).1 ⟨n - 1, by omega⟩ (by dsimp; omega)
    · have hne1 : u * γ ≠ 1 := by
        intro h
        have := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨M, hMn⟩).val) h
        rw [hug_apply] at this
        simp only [Equiv.Perm.coe_one, id_eq] at this
        split_ifs at this <;> omega
      rw [schubert_const, if_neg hne1, mvpoly_mul_const_eq, elementary_const hd_pos, mul_zero]
    · intro k hk
      rw [zz1c k hk (u * γ), map_mul]
      by_cases hk1 : k < p
      · have hsym_e : swapVar k hk (elementary n M d) = elementary n M d :=
          zz0m hk (Or.inl (by omega))
        rw [hsym_e, ← sub_mul, zz1c k hk u]
        have hcmp : ((u * γ) ⟨k + 1, hk⟩ < (u * γ) ⟨k, Nat.lt_of_succ_lt hk⟩) ↔
            (u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
          simp only [Fin.lt_def, hug_apply]
          rw [if_pos (by omega), if_pos (by omega)]
        by_cases hlt : u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩
        · rw [if_pos (hcmp.mpr hlt), if_pos hlt]
          have hcomm : u * γ * adjSwap k hk = (u * adjSwap k hk) * γ := by
            rw [mul_assoc, mul_assoc]
            congr 1
            ext x
            simp only [Equiv.Perm.mul_apply]
            by_cases hx : x.val ≤ p
            · have hsx : (adjSwap k hk x).val ≤ p := by
                by_cases hxa : x.val = k
                · rw [show x = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext hxa, zz02]; dsimp; omega
                · by_cases hxb : x.val = k + 1
                  · rw [show x = ⟨k + 1, hk⟩ from Fin.ext hxb, zz01]; dsimp; omega
                  · rw [zz00 k hk hxa hxb]; exact hx
              have hg1 : γ x = x := Fin.ext (by rw [hgamma_apply, if_pos (by omega)])
              have hg2 : γ (adjSwap k hk x) = adjSwap k hk x := Fin.ext (by rw [hgamma_apply, if_pos (by omega)])
              rw [hg1, hg2]
            · have hgx : p < (γ x).val := by rw [hgamma_apply]; split_ifs <;> omega
              rw [zz00 k hk (by omega) (by omega),
                  zz00 k hk (by omega) (by omega)]
          rw [hcomm]
          have hu'_fix : ∀ j : Fin n, p < j.val → (u * adjSwap k hk) j = j := by
            intro j hj
            rw [Equiv.Perm.mul_apply, zz00 k hk (by omega) (by omega), hu j hj]
          have hinv' : inversions (u * adjSwap k hk) + 1 = inversions u :=
            zz0x u k hk hlt
          have hIH := ih (inversions (u * adjSwap k hk) + d) (by omega) M (u * adjSwap k hk)
            hpM hMn hu'_fix rfl
          rw [hIH]; ring
        · rw [if_neg (fun h => hlt (hcmp.mp h)), if_neg hlt]; ring
      · by_cases hk2 : k = p
        · subst hk2
          have h1 : ¬ ((u * γ) ⟨k + 1, hk⟩ < (u * γ) ⟨k, Nat.lt_of_succ_lt hk⟩) := by
            rw [Fin.lt_def, hug_apply, hug_apply, if_neg (by dsimp; omega), if_pos (by dsimp; omega),
                if_pos (by dsimp; omega)]
            have := hu_le ⟨k, Nat.lt_of_succ_lt hk⟩ le_rfl; dsimp at this ⊢; omega
          have h2 : ¬ (u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
            rw [Fin.lt_def, hu ⟨k + 1, hk⟩ (by dsimp; omega)]
            have := hu_le ⟨k, Nat.lt_of_succ_lt hk⟩ le_rfl; dsimp at this ⊢; omega
          have hsym_u : swapVar k hk (schubert u) = schubert u := by
            have := zz1c k hk u
            rw [if_neg h2, mul_zero] at this
            exact (sub_eq_zero.mp this).symm
          have hsym_e : swapVar k hk (elementary n M d) = elementary n M d :=
            zz0m hk (Or.inl (by omega))
          rw [if_neg h1, mul_zero, hsym_u, hsym_e, sub_self]
        · by_cases hk3 : k + 1 < M
          · have h1 : ¬ ((u * γ) ⟨k + 1, hk⟩ < (u * γ) ⟨k, Nat.lt_of_succ_lt hk⟩) := by
              rw [Fin.lt_def, hug_apply, hug_apply]
              dsimp only
              split_ifs <;> omega
            have h2 : ¬ (u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
              rw [Fin.lt_def, hu ⟨k + 1, hk⟩ (by dsimp; omega), hu ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega)]
              dsimp; omega
            have hsym_u : swapVar k hk (schubert u) = schubert u := by
              have := zz1c k hk u
              rw [if_neg h2, mul_zero] at this
              exact (sub_eq_zero.mp this).symm
            have hsym_e : swapVar k hk (elementary n M d) = elementary n M d :=
              zz0m hk (Or.inl hk3)
            rw [if_neg h1, mul_zero, hsym_u, hsym_e, sub_self]
          · by_cases hk4 : k + 1 = M
            · have hkM : k = M - 1 := by omega
              have h1 : (u * γ) ⟨k + 1, hk⟩ < (u * γ) ⟨k, Nat.lt_of_succ_lt hk⟩ := by
                rw [Fin.lt_def, hug_apply, hug_apply]
                dsimp only
                split_ifs <;> omega
              have h2 : ¬ (u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
                rw [Fin.lt_def, hu ⟨k + 1, hk⟩ (by dsimp; omega), hu ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega)]
                dsimp; omega
              have hsym_u : swapVar k hk (schubert u) = schubert u := by
                have := zz1c k hk u
                rw [if_neg h2, mul_zero] at this
                exact (sub_eq_zero.mp this).symm
              rw [if_pos h1, hsym_u, ← mul_sub]
              have heb := elementary_swap_boundary (n := n) (m := M) (r := d) (by omega) hMn hd_pos
              have heb' : elementary n M d - swapVar k hk (elementary n M d) =
                  (MvPolynomial.X ⟨k, Nat.lt_of_succ_lt hk⟩ - MvPolynomial.X ⟨k + 1, hk⟩) *
                    elementary n (M - 1) (d - 1) := by
                have hfin1 : (⟨M - 1, by omega⟩ : Fin n) = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (by dsimp; omega)
                have hfin2 : (⟨M, hMn⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
                have hswap_eq : swapVar (M - 1) (by omega) (elementary n M d) =
                    swapVar k hk (elementary n M d) := by
                  subst hkM; rfl
                rw [← hswap_eq, heb, hfin1, hfin2]
              rw [heb']
              have hgamma_step : γ * adjSwap k hk = (cyc n (p + 1) (d - 1))⁻¹ := by
                have hdeq : d = (d - 1) + 1 := by omega
                have hcyc_s : cyc n (p + 1) d = adjSwap k hk * cyc n (p + 1) (d - 1) := by
                  conv_lhs => rw [hdeq]
                  simp only [cyc, zz17, zz07]
                  have hpeq : p + 1 + (d - 1) = k := by omega
                  rw [hpeq, dif_pos hk]
                simp only [γ, hcyc_s, mul_inv_rev]
                have hs : (adjSwap k hk)⁻¹ = adjSwap k hk := Equiv.symm_swap _ _
                rw [hs, mul_assoc, adjSwap_sq, mul_one]
              rw [mul_assoc, hgamma_step]
              by_cases hd1 : d = 1
              · have hcyc0 : (cyc n (p + 1) (d - 1))⁻¹ = 1 := by
                  rw [hd1]; simp [cyc, descList, swapListProd]
                rw [hcyc0, mul_one, hd1, Nat.sub_self, elementary_zero]; ring
              · have hIH := ih (inversions u + ((M - 1) - 1 - p)) (by omega) (M - 1) u
                  (by omega) (by omega) hu rfl
                have hdeq : (M - 1) - 1 - p = d - 1 := by omega
                rw [hdeq] at hIH
                rw [hIH]; ring
            · have h1 : ¬ ((u * γ) ⟨k + 1, hk⟩ < (u * γ) ⟨k, Nat.lt_of_succ_lt hk⟩) := by
                rw [Fin.lt_def, hug_apply, hug_apply]
                dsimp only
                split_ifs <;> omega
              have h2 : ¬ (u ⟨k + 1, hk⟩ < u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
                rw [Fin.lt_def, hu ⟨k + 1, hk⟩ (by dsimp; omega), hu ⟨k, Nat.lt_of_succ_lt hk⟩ (by dsimp; omega)]
                dsimp; omega
              have hsym_u : swapVar k hk (schubert u) = schubert u := by
                have := zz1c k hk u
                rw [if_neg h2, mul_zero] at this
                exact (sub_eq_zero.mp this).symm
              have hsym_e : swapVar k hk (elementary n M d) = elementary n M d :=
                zz0m hk (Or.inr (by omega))
              rw [if_neg h1, mul_zero, hsym_u, hsym_e, sub_self]

private lemma zz12 {n p M : ℕ} (hpM : p + 1 < M) (hMn : M < n)
    (w : Equiv.Perm (Fin n))
    (hpref : ∀ i : Fin n, i.val ≤ p → i.val + lehmer w i ≤ p)
    (hmid : ∀ q : Fin n, p < q.val → q.val < M → lehmer w q = 1)
    (htail : ∀ j : Fin n, M ≤ j.val → lehmer w j = 0) :
    let u := w * cyc n (p + 1) (M - 1 - p)
    (∀ i : Fin n, i.val ≤ p → (w i).val ≤ p) ∧
    (∀ j : Fin n, p < j.val → u j = j) ∧
    (∀ i : Fin n, i.val ≤ p → lehmer u i = lehmer w i) ∧
    (∀ j : Fin n, p < j.val → lehmer u j = 0) ∧
    inversions u + (M - 1 - p) = inversions w := by
  intro u
  have hw_le : ∀ i : Fin n, i.val ≤ p → (w i).val ≤ p := by
    intro i hip
    by_contra hgt
    let S := (Finset.univ : Finset (Fin n)).filter fun t => w t < w i
    let S1 := (Finset.univ : Finset (Fin n)).filter fun t => t < i
    let S2 := (Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ w t < w i
    have hsub : S ⊆ S1 ∪ S2 := by
      intro t ht
      simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rcases lt_trichotomy t i with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd ht (lt_irrefl _)
      · exact Or.inr ⟨h2, ht⟩
    have hS_card : S.card = (w i).val := by
      have hbij : S.card = (Finset.range (w i).val).card := by
        refine Finset.card_bij (fun t _ => (w t).val) ?_ ?_ ?_
        · intro t ht; simp [S] at ht ⊢; exact ht
        · intro a _ b _ h; exact w.injective (Fin.ext h)
        · intro k hk; simp at hk
          refine ⟨w⁻¹ ⟨k, by omega⟩, ?_, by simp⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, zz11]
          exact Fin.lt_def.mpr (by dsimp; omega)
      rw [hbij, Finset.card_range]
    have hS1_card : S1.card = i.val := by
      have hbij : S1.card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht; simp [S1] at ht ⊢; exact ht
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk; simp at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.lt_def.mpr (by dsimp; omega)
      rw [hbij, Finset.card_range]
    have hS2_card : S2.card = lehmer w i := rfl
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
    have hp_bd := hpref i hip
    omega
  have hw_gt : ∀ j : Fin n, p < j.val → p < (w j).val := by
    intro j hjp
    by_contra hle
    have h1 : (w j).val ≤ p := by omega
    -- Image of `{i | i ≤ p}` under `w` is `{i | i ≤ p}` by cardinality!
    let P := (Finset.univ : Finset (Fin n)).filter fun x => x.val ≤ p
    have himg_sub : P.image w ⊆ P := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hw_le x hx
    have himg_eq : P.image w = P :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective P w.injective])
    have hwjP : w j ∈ P.image w := by rw [himg_eq]; simp [P, h1]
    rcases Finset.mem_image.mp hwjP with ⟨x, hx, hwx⟩
    have hxj : x = j := w.injective hwx
    subst hxj
    have := (Finset.mem_filter.mp hx).2; omega
  have hw_mid : ∀ q : Fin n, p < q.val → q.val < M → (w q).val = q.val + 1 := by
    intro q hpq hqM
    obtain ⟨v, hv⟩ := q
    dsimp at hpq hqM ⊢
    induction v using Nat.strong_induction_on with
    | h v ih =>
      -- Every `x` with `p < x < v` has `(w x).val = x + 1 ∈ {p + 2, ..., v}`.
      -- Hence `p + 1` is NOT in `{w x : x < v}`, and all `y > v` are NOT in `{w x : x < v}`.
      have hnot_before : ∀ t : Fin n, t.val < v → (w t).val ≠ p + 1 ∧ (w t).val ≤ v := by
        intro t htv
        by_cases htp : t.val ≤ p
        · have := hw_le t htp; omega
        · have h1 := ih t.val htv (by omega) (by omega) (by omega)
          rw [Fin.eta] at h1
          omega
      have hcard_lt : ((Finset.univ : Finset (Fin n)).filter fun j => (⟨v, hv⟩ : Fin n) < j ∧ w j < w ⟨v, hv⟩).card = 1 :=
        hmid ⟨v, hv⟩ hpq hqM
      have hgt_p1 : p + 1 < (w ⟨v, hv⟩).val := by
        have hgt_p := hw_gt ⟨v, hv⟩ hpq
        by_contra hle
        have heq : (w ⟨v, hv⟩).val = p + 1 := by omega
        have hempty : ((Finset.univ : Finset (Fin n)).filter fun j => (⟨v, hv⟩ : Fin n) < j ∧ w j < w ⟨v, hv⟩) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hjv hwj
          have hjp : p < j.val := by have : v < j.val := hjv; omega
          have := hw_gt j hjp
          have : (w j).val < (w ⟨v, hv⟩).val := hwj
          omega
        rw [hempty, Finset.card_empty] at hcard_lt; omega
      have hwv_gt : v < (w ⟨v, hv⟩).val := by
        by_contra hle
        have hin : p + 2 ≤ (w ⟨v, hv⟩).val ∧ (w ⟨v, hv⟩).val ≤ v := by omega
        let x : Fin n := ⟨(w ⟨v, hv⟩).val - 1, by omega⟩
        have hwx := ih x.val (by dsimp [x]; omega) (by dsimp [x]; omega) (by dsimp [x]; omega) (by dsimp [x]; omega)
        have : w x = w ⟨v, hv⟩ := Fin.ext (by dsimp [x] at hwx ⊢; omega)
        have := congrArg Fin.val (w.injective this); dsimp [x] at this; omega
      by_contra hne
      have hwv_ge : v + 2 ≤ (w ⟨v, hv⟩).val := by omega
      let a := w⁻¹ ⟨p + 1, by omega⟩
      let b := w⁻¹ ⟨v + 1, by omega⟩
      have hwa : w a = ⟨p + 1, by omega⟩ := zz11 w _
      have hwb : w b = ⟨v + 1, by omega⟩ := zz11 w _
      have ha_gt : (⟨v, hv⟩ : Fin n) < a := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · have : w ⟨v, hv⟩ = ⟨p + 1, by omega⟩ := by rw [← heq, hwa]
          have := congrArg Fin.val this; dsimp at this; omega
        · have := (hnot_before a hlt).1
          rw [hwa] at this; exact this rfl
      have hb_gt : (⟨v, hv⟩ : Fin n) < b := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · have : w ⟨v, hv⟩ = ⟨v + 1, by omega⟩ := by rw [← heq, hwb]
          have := congrArg Fin.val this; dsimp at this; omega
        · have := (hnot_before b hlt).2
          rw [hwb] at this; dsimp at this; omega
      have hab_ne : a ≠ b := by
        intro heq
        have := congrArg (fun x => (w x).val) heq
        rw [hwa, hwb] at this; dsimp at this; omega
      have hsub2 : ({a, b} : Finset (Fin n)) ⊆
          (Finset.univ : Finset (Fin n)).filter fun j => (⟨v, hv⟩ : Fin n) < j ∧ w j < w ⟨v, hv⟩ := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases ht with rfl | rfl
        · exact ⟨ha_gt, Fin.lt_def.mpr (by rw [hwa]; dsimp; omega)⟩
        · exact ⟨hb_gt, Fin.lt_def.mpr (by rw [hwb]; dsimp; omega)⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hab_ne, hcard_lt] at h2; omega
  have hw_tail_mono : ∀ a b : Fin n, M ≤ a.val → a < b → w a < w b := by
    intro a b hMa hab
    by_contra hle
    have hgt : w b < w a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (w.injective h).symm)
    have h0 := htail a hMa
    unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
    have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ w j < w a := by
      simp [hab, hgt]
    rw [h0] at hm; exact Finset.notMem_empty _ hm
  have hw_tail_val : ∀ j : Fin n, M ≤ j.val → (w j).val = if j.val = M then p + 1 else j.val := by
    -- Image of `{j | M ≤ j}` under `w` is `{p + 1} ∪ {k | M < k}`!
    have himg : ∀ j : Fin n, M ≤ j.val → (w j).val = p + 1 ∨ M < (w j).val := by
      intro j hMj
      have hgt := hw_gt j (by omega)
      by_cases h1 : (w j).val = p + 1
      · exact Or.inl h1
      · right
        by_contra hle
        let x : Fin n := ⟨(w j).val - 1, by omega⟩
        have hwx := hw_mid x (by dsimp [x]; omega) (by dsimp [x]; omega)
        have : w x = w j := Fin.ext (by dsimp [x] at hwx ⊢; omega)
        have := congrArg Fin.val (w.injective this); dsimp [x] at this; omega
    have hM_val : (w ⟨M, hMn⟩).val = p + 1 := by
      let a := w⁻¹ ⟨p + 1, by omega⟩
      have hwa : w a = ⟨p + 1, by omega⟩ := zz11 w _
      have haM : M ≤ a.val := by
        by_contra hlt
        by_cases hap : a.val ≤ p
        · have := hw_le a hap; rw [hwa] at this; dsimp at this; omega
        · have := hw_mid a (by omega) (by omega); rw [hwa] at this; dsimp at this; omega
      rcases eq_or_lt_of_le haM with heq | hlt
      · have : (⟨M, hMn⟩ : Fin n) = a := Fin.ext heq
        rw [this, hwa]
      · have hinc := hw_tail_mono ⟨M, hMn⟩ a le_rfl (Fin.lt_def.mpr hlt)
        rw [hwa] at hinc
        have h1 := hw_gt ⟨M, hMn⟩ (by dsimp; omega)
        have h2 : (w ⟨M, hMn⟩).val < p + 1 := hinc
        omega
    have hgt_M : ∀ k : ℕ, (hk : M < k) → (hkn : k < n) → (w ⟨k, hkn⟩).val = k := by
      -- Prove `k ≤ (w ⟨k, hkn⟩).val` by induction on `k`, and `≤` from top down!
      have hge : ∀ k : ℕ, M < k → (hkn : k < n) → k ≤ (w ⟨k, hkn⟩).val := by
        intro k hk hkn
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hkM : k = M
          · subst k
            rcases himg ⟨M + 1, hkn⟩ (by dsimp; omega) with h1 | h2
            · have hinc := hw_tail_mono ⟨M, hMn⟩ ⟨M + 1, hkn⟩ le_rfl (Fin.lt_def.mpr (by dsimp; omega))
              have : (w ⟨M, hMn⟩).val < (w ⟨M + 1, hkn⟩).val := hinc
              omega
            · omega
          · have h1 := ih (by omega) (by omega)
            have hinc := hw_tail_mono ⟨k, by omega⟩ ⟨k + 1, hkn⟩ (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
            have : (w ⟨k, by omega⟩).val < (w ⟨k + 1, hkn⟩).val := hinc
            omega
      have hle : ∀ d : ℕ, ∀ k : ℕ, k = n - 1 - d → M < k → (hkn : k < n) → (w ⟨k, hkn⟩).val ≤ k := by
        intro d
        induction d with
        | zero => intro k hk _ hkn; have := (w ⟨k, hkn⟩).isLt; omega
        | succ d ih =>
          intro k hk hMk hkn
          by_cases h1 : k + 1 < n
          · have hnext := ih (k + 1) (by omega) (by omega) h1
            have hinc := hw_tail_mono ⟨k, hkn⟩ ⟨k + 1, h1⟩ (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
            have : (w ⟨k, hkn⟩).val < (w ⟨k + 1, h1⟩).val := hinc
            omega
          · have := (w ⟨k, hkn⟩).isLt; omega
      intro k hk hkn
      have h1 := hge k hk hkn
      have h2 := hle (n - 1 - k) k (by omega) hk hkn
      omega
    intro j hMj
    by_cases hjM : j.val = M
    · rw [if_pos hjM, show j = ⟨M, hMn⟩ from Fin.ext hjM, hM_val]
    · rw [if_neg hjM]; exact hgt_M j.val (by omega) j.isLt
  have hu_fix : ∀ j : Fin n, p < j.val → u j = j := by
    intro j hjp
    apply Fin.ext
    show (w (cyc n (p + 1) (M - 1 - p) j)).val = j.val
    have hcj := cyc_apply (n := n) (r := p + 1) (t := M - 1 - p) (by omega) j
    have hpd : p + 1 + (M - 1 - p) = M := by omega
    rw [hpd] at hcj
    by_cases h1 : j.val = p + 1
    · have hceq : cyc n (p + 1) (M - 1 - p) j = ⟨M, hMn⟩ := Fin.ext (by rw [hcj]; dsimp; split_ifs <;> omega)
      rw [hceq, hw_tail_val ⟨M, hMn⟩ le_rfl]; simp [h1]
    · by_cases h2 : j.val ≤ M
      · have hcm : p < (cyc n (p + 1) (M - 1 - p) j).val ∧ (cyc n (p + 1) (M - 1 - p) j).val < M := by
          rw [hcj]; split_ifs <;> omega
        rw [hw_mid _ hcm.1 hcm.2, hcj]; split_ifs <;> omega
      · have hceq : cyc n (p + 1) (M - 1 - p) j = j := Fin.ext (by rw [hcj]; split_ifs <;> omega)
        rw [hceq, hw_tail_val j (by omega), if_neg (by omega)]
  have hu_pref : ∀ i : Fin n, i.val ≤ p → u i = w i := by
    intro i hip
    show w (cyc n (p + 1) (M - 1 - p) i) = w i
    congr 1; apply Fin.ext
    rw [cyc_apply (by omega), if_pos (by omega)]
  have hu_leh_pref : ∀ i : Fin n, i.val ≤ p → lehmer u i = lehmer w i := by
    intro i hip
    unfold lehmer
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hu_pref i hip]
    by_cases hjp : j.val ≤ p
    · rw [hu_pref j hjp]
    · have hwi : (w i).val ≤ p := hw_le i hip
      have hwj : p < (w j).val := hw_gt j (by omega)
      rw [hu_fix j (by omega)]
      constructor <;> rintro ⟨_, hlt⟩ <;> exact absurd hlt (by rw [Fin.lt_def]; omega)
  have hu_leh_tail : ∀ j : Fin n, p < j.val → lehmer u j = 0 := by
    intro j hjp
    unfold lehmer; rw [Finset.card_eq_zero]
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hjt hut
    have htp : p < t.val := by have : j.val < t.val := hjt; omega
    rw [hu_fix j hjp, hu_fix t htp] at hut
    exact lt_asymm hjt hut
  have hinv_eq : inversions u + (M - 1 - p) = inversions w := by
    rw [zz08, zz08]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.val ≤ p) (lehmer u),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.val ≤ p) (lehmer w)]
    have hpref_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ p), lehmer u i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ p), lehmer w i :=
      Finset.sum_congr rfl fun i hi => hu_leh_pref i (Finset.mem_filter.mp hi).2
    have htail_u : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ p), lehmer u i = 0 :=
      Finset.sum_eq_zero fun i hi => hu_leh_tail i (by have := (Finset.mem_filter.mp hi).2; omega)
    have htail_w : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ p), lehmer w i = M - 1 - p := by
      let S := (Finset.univ : Finset (Fin n)).filter fun i => ¬ i.val ≤ p
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i.val < M) (lehmer w)]
      have h1 : ∑ i ∈ S.filter (fun i : Fin n => i.val < M), lehmer w i =
          (S.filter (fun i : Fin n => i.val < M)).card := by
        have hsum1 : ∑ i ∈ S.filter (fun i : Fin n => i.val < M), lehmer w i =
            ∑ _i ∈ S.filter (fun i : Fin n => i.val < M), 1 :=
          Finset.sum_congr rfl fun i hi => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hmid i (by omega) hi.2
        rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ i ∈ S.filter (fun i : Fin n => ¬ i.val < M), lehmer w i = 0 :=
        Finset.sum_eq_zero fun i hi => htail i (by have := (Finset.mem_filter.mp hi).2; omega)
      have hcard : (S.filter (fun i : Fin n => i.val < M)).card = M - 1 - p := by
        have hbij : (S.filter (fun i : Fin n => i.val < M)).card = (Finset.range (M - 1 - p)).card := by
          refine Finset.card_bij (fun i _ => i.val - (p + 1)) ?_ ?_ ?_
          · intro i hi; simp [S] at hi ⊢; omega
          · intro a ha b hb heq; simp [S] at ha hb; exact Fin.ext (by omega)
          · intro k hk; simp at hk
            exact ⟨⟨p + 1 + k, by omega⟩, by simp [S]; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      rw [h1, h2, hcard, add_zero]
    rw [hpref_sum, htail_u, htail_w]; omega
  exact ⟨hw_le, hu_fix, hu_leh_pref, hu_leh_tail, hinv_eq⟩

private lemma avoidsFour_implies_factorsElementary {n : ℕ} (w : Equiv.Perm (Fin n))
    (hav : AvoidsFour w) : FactorsElementary (schubert w) := by
  have haux : ∀ N : ℕ, ∀ u : Equiv.Perm (Fin n),
      inversions u = N → Cond1 u ∧ Cond2 u → FactorsElementary (schubert u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro u hN ⟨hc1, hc2⟩
      by_cases h0 : N = 0
      · have hu1 : u = 1 := (zz06 u).mp (by omega)
        subst hu1
        exact ⟨[], by simp, by simp [schubert_one]⟩
      · let Pos := (Finset.univ : Finset (Fin n)).filter fun i => 0 < lehmer u i
        have hPos_ne : Pos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsum0 : inversions u = 0 := by
            rw [zz08]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_contra hne
            have : i ∈ Pos := by simp [Pos]; omega
            rw [hemp] at this; exact Finset.notMem_empty _ this
          omega
        obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := Finset.exists_max_image Pos Fin.val hPos_ne
        let M := rmax.val + 1
        have hM0 : 0 < M := Nat.succ_pos _
        have hrmax_pos : 0 < lehmer u rmax := (Finset.mem_filter.mp hrmax_mem).2
        have hMn : M < n := by
          have := lehmer_lt_sub u rmax; omega
        have htail : ∀ j : Fin n, M ≤ j.val → lehmer u j = 0 := by
          intro j hjM
          by_contra hne
          have hjm : j ∈ Pos := by simp [Pos]; omega
          have := hrmax_max j hjm; omega
        by_cases hall : ∀ i : Fin n, i.val < M → 1 ≤ lehmer u i
        · rcases zz10 hM0 hMn u hall htail with
            ⟨hv_pref, hv_tail, hv_inv, hpoly⟩
          set v := cyc n 0 (n - 1) * (u * cyc n 0 M) * (cyc n 0 (n - 1))⁻¹
          have hvc1 : Cond1 v := by
            intro i j hij
            by_cases hjM : j.val < M
            · have hiM : i.val < M := lt_trans hij hjM
              have := hv_pref i hiM; have := hv_pref j hjM; have := hc1 i j hij; omega
            · rw [hv_tail j (by omega)]; omega
          have hvc2 : Cond2 v := by
            intro i k j hik hkj hki hkj_l
            have hjM : j.val < M := by
              by_contra hge; rw [hv_tail j (by omega)] at hkj_l; omega
            have hkM : k.val < M := lt_trans hkj hjM
            have hiM : i.val < M := lt_trans hik hkM
            have h1 := hv_pref i hiM; have h2 := hv_pref k hkM; have h3 := hv_pref j hjM
            have := hc2 i k j hik hkj (by omega) (by omega)
            omega
          rcases ih (inversions v) (by omega) v rfl ⟨hvc1, hvc2⟩ with ⟨L, hLbd, hLprod⟩
          refine ⟨(M, M) :: L, ?_, ?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | haL
            · omega
            · exact hLbd a haL
          · simp only [List.map_cons, List.prod_cons, ← hLprod, hpoly]
        · push Not at hall
          let Z := (Finset.univ : Finset (Fin n)).filter fun i => i.val < M ∧ lehmer u i = 0
          have hZ_ne : Z.Nonempty := by
            rcases hall with ⟨i, hiM, hi0⟩
            exact ⟨i, by simp [Z, hiM]; omega⟩
          obtain ⟨pfin, hpfin_mem, hpfin_max⟩ := Finset.exists_max_image Z Fin.val hZ_ne
          let p := pfin.val
          have hpM_lt : p < M := (Finset.mem_filter.mp hpfin_mem).2.1
          have hp0 : lehmer u pfin = 0 := (Finset.mem_filter.mp hpfin_mem).2.2
          have hpM : p + 1 < M := by
            by_contra hge
            have : pfin = rmax := Fin.ext (by omega)
            rw [this] at hp0; omega
          have hmid : ∀ q : Fin n, p < q.val → q.val < M → lehmer u q = 1 := by
            intro q hpq hqM
            have hq_pos : 0 < lehmer u q := by
              by_contra h0
              have hqZ : q ∈ Z := by simp [Z, hqM]; omega
              have := hpfin_max q hqZ; omega
            have hq_le : lehmer u q ≤ 1 := by
              have := hc1 pfin q (Fin.lt_def.mpr hpq); omega
            omega
          have hpref : ∀ i : Fin n, i.val ≤ p → i.val + lehmer u i ≤ p := by
            intro i hip
            by_cases hi0 : lehmer u i = 0
            · omega
            · have hi_lt : i < pfin := Fin.lt_def.mpr (by
                by_contra hge
                have : i = pfin := Fin.ext (by omega)
                rw [this] at hi0; exact hi0 hp0)
              let q1 : Fin n := ⟨p + 1, by omega⟩
              have hq1_eq : lehmer u q1 = 1 := hmid q1 (by dsimp [q1]; omega) hpM
              have h2 := hc2 i pfin q1 hi_lt (Fin.lt_def.mpr (by dsimp [q1]; omega))
                (by omega) (by omega)
              dsimp [q1] at h2; omega
          rcases zz12 hpM hMn u hpref hmid htail with
            ⟨_, hv_fix, hv_leh_pref, hv_leh_tail, hv_inv⟩
          set v := u * cyc n (p + 1) (M - 1 - p)
          have hvc1 : Cond1 v := by
            intro i j hij
            by_cases hjp : j.val ≤ p
            · have hip : i.val ≤ p := by have : i.val < j.val := hij; omega
              rw [hv_leh_pref i hip, hv_leh_pref j hjp]; exact hc1 i j hij
            · rw [hv_leh_tail j (by omega)]; omega
          have hvc2 : Cond2 v := by
            intro i k j hik hkj hki hkj_l
            have hjp : j.val ≤ p := by
              by_contra hgt; rw [hv_leh_tail j (by omega)] at hkj_l; omega
            have hkp : k.val ≤ p := by have : k.val < j.val := hkj; omega
            have hip : i.val ≤ p := by have : i.val < k.val := hik; omega
            rw [hv_leh_pref i hip, hv_leh_pref k hkp] at hki
            rw [hv_leh_pref k hkp, hv_leh_pref j hjp] at hkj_l
            rw [hv_leh_pref i hip, hv_leh_pref k hkp]
            exact hc2 i k j hik hkj hki hkj_l
          have hpoly : schubert u = schubert v * elementary n M (M - 1 - p) := by
            have h1 := zz1e (inversions v + (M - 1 - p)) M v hpM hMn hv_fix rfl
            have hvu : v * (cyc n (p + 1) (M - 1 - p))⁻¹ = u := by simp [v]
            rwa [hvu] at h1
          rcases ih (inversions v) (by omega) v rfl ⟨hvc1, hvc2⟩ with ⟨L, hLbd, hLprod⟩
          refine ⟨(M, M - 1 - p) :: L, ?_, ?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | haL
            · omega
            · exact hLbd a haL
          · simp only [List.map_cons, List.prod_cons, ← hLprod, hpoly, mul_comm]
  exact haux (inversions w) w rfl ((zz0i w).mp hav)

/-! ### Section 4: Direction 2 (`FactorsElementary (schubert w) → AvoidsFour w`) and `main_proof` -/

private def rc {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ w q < w i).card

private lemma swapListProd_apply_succ_of_mem {n : ℕ} {ks : List ℕ}
    (hdec : ks.Pairwise (· > ·)) (hlt : ∀ k ∈ ks, k + 1 < n) {k : ℕ} (hk : k ∈ ks) :
    (swapListProd (n := n) ks ⟨k + 1, hlt k hk⟩).val = k := by
  induction ks with
  | nil => cases hk
  | cons m rest ih =>
    rw [List.pairwise_cons] at hdec
    have hm : m + 1 < n := hlt m (by simp)
    have hrest_lt : ∀ a ∈ rest, a + 1 < n := fun a ha => hlt a (by simp [ha])
    rw [zz07, dif_pos hm, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hk_rest
    · have hfix : swapListProd (n := n) rest ⟨k + 1, hm⟩ = ⟨k + 1, hm⟩ :=
        zz1h (r := k) (fun a ha => hdec.1 a ha) (by dsimp; omega)
      rw [hfix, zz01]
    · have hkm : k < m := hdec.1 k hk_rest
      have hprev := ih hdec.2 hrest_lt hk_rest
      rw [zz00 m hm (by omega) (by omega), hprev]

private lemma deg0_schubert_le_rc {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n))
    {m : Fin n →₀ ℕ} (hm : m ∈ (schubert w).support) :
    m ⟨0, hn⟩ ≤ rc w := by
  rw [MvPolynomial.mem_support_iff, zz09] at hm
  obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet w).filter fun D => rowCounts D = m).card)
  simp only [Finset.mem_filter] at hD
  rcases hD with ⟨hDpd, rfl⟩
  have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hDpd).1
  have hsplit : List.finRange n = [⟨0, hn⟩] ++ (List.finRange n).drop 1 := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_drop, List.getElem_finRange]
        exact Fin.ext (by simp only [Fin.val_cast]; omega)
  rcases zz1a hDpd hsplit with ⟨hw, _, _, hadd⟩
  let u := rowProd D ⟨0, hn⟩
  let v := rowsProd D ((List.finRange n).drop 1)
  have hu_eq : rowsProd D [⟨0, hn⟩] = u := by simp [rowsProd, u]
  rw [hu_eq] at hw hadd
  have hcond := ((zz0b u v).2.mp (by rw [← hw]; exact hadd)).2
  let ks := rowSwapList D ⟨0, hn⟩
  have hspec := zz0j hDsub ⟨0, hn⟩
  have hu_swap : u = swapListProd ks := zz0c hDsub ⟨0, hn⟩
  have hks_nd : ks.Nodup := hspec.1.imp fun {a b} h => ne_of_gt h
  have hks_card : ks.toFinset.card = rowCounts D ⟨0, hn⟩ := by
    rw [List.toFinset_card_of_nodup hks_nd, hspec.2.2.1]
  rw [← hks_card]
  unfold rc
  let f : ℕ → Fin n := fun k => if hk : k + 1 < n then v⁻¹ ⟨k + 1, hk⟩ else ⟨0, hn⟩
  have himg : ks.toFinset.image f ⊆ (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ w q < w i := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    rw [List.mem_toFinset] at hk
    have hklt : k + 1 < n := (hspec.2.1 k hk).2
    simp only [f, dif_pos hklt, Finset.mem_filter, Finset.mem_univ, true_and]
    have huk : (u ⟨k + 1, hklt⟩).val = k := by
      rw [hu_swap]
      exact swapListProd_apply_succ_of_mem hspec.1 (fun a ha => (hspec.2.1 a ha).2) hk
    -- Pigeonhole: among `{0, ..., k}` (size `k + 1`), some `i` has `(u i).val ≥ k`, hence `> k`!
    have hex_i : ∃ i : Fin n, i < ⟨k + 1, hklt⟩ ∧ u ⟨k + 1, hklt⟩ < u i := by
      by_contra hall
      push Not at hall
      let A := (Finset.univ : Finset (Fin n)).filter fun i => i.val < k + 1
      let B := (Finset.univ : Finset (Fin n)).filter fun y => y.val < k
      have hsub : A.image u ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hle := hall i (Fin.lt_def.mpr hi)
        have hne : u i ≠ u ⟨k + 1, hklt⟩ := fun h => by
          have := congrArg Fin.val (u.injective h); dsimp at this; omega
        have hlt' : (u i).val < (u ⟨k + 1, hklt⟩).val :=
          lt_of_le_of_ne hle fun h => hne (Fin.ext h)
        omega
      have hA_card : A.card = k + 1 := by
        have hbij : A.card = (Finset.range (k + 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; simp [A] at hi ⊢; exact hi
          · intro a _ b _ h; exact Fin.ext h
          · intro t ht; simp at ht; exact ⟨⟨t, by omega⟩, by simp [A, ht], rfl⟩
        rw [hbij, Finset.card_range]
      have hB_card : B.card = k := by
        have hbij : B.card = (Finset.range k).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; simp [B] at hi ⊢; exact hi
          · intro a _ b _ h; exact Fin.ext h
          · intro t ht; simp at ht; exact ⟨⟨t, by omega⟩, by simp [B, ht], rfl⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective A u.injective, hA_card, hB_card] at hle
      omega
    rcases hex_i with ⟨i, hik, huik⟩
    refine ⟨v⁻¹ i, hcond i ⟨k + 1, hklt⟩ hik huik, ?_⟩
    rw [hw, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, zz11, zz11]
    exact huik
  have hinj : Set.InjOn f (ks.toFinset : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    have ha' : a + 1 < n := (hspec.2.1 a ha).2
    have hb' : b + 1 < n := (hspec.2.1 b hb).2
    simp only [f, dif_pos ha', dif_pos hb'] at heq
    have := congrArg Fin.val (v⁻¹.injective heq); dsimp at this; omega
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg

private lemma zz1i {n : ℕ} {P Q : Poly n}
    (hP : ∀ e, 0 ≤ P.coeff e) (hQ : ∀ e, 0 ≤ Q.coeff e) (e : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff e := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma zz0e {n : ℕ} {P Q : Poly n}
    (hP : ∀ e, 0 ≤ P.coeff e) (hQ : ∀ e, 0 ≤ Q.coeff e) (a b : Fin n →₀ ℕ) :
    P.coeff a * Q.coeff b ≤ (P * Q).coeff (a + b) := by
  rw [MvPolynomial.coeff_mul]
  have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (fun x _ => mul_nonneg (hP x.1) (hQ x.2)) hmem

private lemma zz0f {n m r : ℕ} (hm : m ≤ n) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (i : Fin n) (hi : i.val < m) :
    ∃ e : Fin n →₀ ℕ, (elementary n m r).coeff e = 1 ∧ e i = 1 := by
  let S := (Finset.univ : Finset (Fin n)).filter fun x => x.val < m
  let S' := S.erase i
  have hS_card : S.card = m := by
    have hbij : S.card = (Finset.range m).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; simp [S] at hx ⊢; exact hx
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hiS : i ∈ S := by simp [S, hi]
  have hS'_card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hiS, hS_card]
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (show r - 1 ≤ S'.card by omega)
  have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
  let A := insert i B
  have hA_mem : A ∈ S.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset hiS (hBsub.trans (Finset.erase_subset i S)), ?_⟩
    rw [Finset.card_insert_of_notMem hiB, hBcard]; omega
  refine ⟨setExp A, ?_, ?_⟩
  · rw [zz0t, if_pos ⟨A, hA_mem, rfl⟩]
  · rw [zz0r, if_pos (Finset.mem_insert_self i B)]

private lemma elementary_exists_without_var {n m r : ℕ} (hm : m ≤ n) (hr : r < m)
    (i : Fin n) (hi : i.val < m) :
    ∃ e : Fin n →₀ ℕ, (elementary n m r).coeff e = 1 ∧ e i = 0 := by
  let S := (Finset.univ : Finset (Fin n)).filter fun x => x.val < m
  let S' := S.erase i
  have hS_card : S.card = m := by
    have hbij : S.card = (Finset.range m).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; simp [S] at hx ⊢; exact hx
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hiS : i ∈ S := by simp [S, hi]
  have hS'_card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hiS, hS_card]
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (show r ≤ S'.card by omega)
  have hiA : i ∉ A := fun h => (Finset.mem_erase.mp (hAsub h)).1 rfl
  have hA_mem : A ∈ S.powersetCard r := by
    rw [Finset.mem_powersetCard]
    exact ⟨hAsub.trans (Finset.erase_subset i S), hAcard⟩
  refine ⟨setExp A, ?_, ?_⟩
  · rw [zz0t, if_pos ⟨A, hA_mem, rfl⟩]
  · rw [zz0r, if_neg hiA]

private lemma zz03 {n : ℕ} (hn : 0 < n) (L : List (ℕ × ℕ))
    (hL : ∀ a ∈ L, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n) :
    let P := (L.map fun a => elementary n a.1 a.2).prod
    (∀ e, 0 ≤ P.coeff e) ∧
    (∀ e ∈ P.support, e ⟨0, hn⟩ ≤ L.length) ∧
    (∃ e ∈ P.support, e ⟨0, hn⟩ = L.length) := by
  induction L with
  | nil =>
    refine ⟨fun e => ?_, fun e he => ?_, ⟨0, ?_, rfl⟩⟩
    · simp only [List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
      split_ifs <;> omega
    · simp only [List.map_nil, List.prod_nil, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
      have : e = 0 := by by_contra hne; simp [Ne.symm hne] at he
      subst this; simp
    · simp
  | cons a rest ih =>
    have ha := hL a (by simp)
    have hrest := ih (fun x hx => hL x (by simp [hx]))
    rcases hrest with ⟨hnn, hle, ⟨e₂, he₂_supp, he₂_deg⟩⟩
    set Q := (rest.map fun x => elementary n x.1 x.2).prod
    have hnn_a : ∀ e, 0 ≤ (elementary n a.1 a.2).coeff e := zz04 n a.1 a.2
    refine ⟨zz1i hnn_a hnn, ?_, ?_⟩
    · intro e he
      rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
      obtain ⟨⟨e₁, e₂'⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum
      have h1 : e₁ ∈ (elementary n a.1 a.2).support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h2 : e₂' ∈ Q.support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hd1 := (zz0g h1).2.1 ⟨0, hn⟩
      have hd2 := hle e₂' h2
      rw [← hsum, Finsupp.add_apply, List.length_cons]; omega
    · obtain ⟨e₁, he₁_c, he₁_0⟩ := zz0f ha.2.2 ha.1 ha.2.1 ⟨0, hn⟩ (by dsimp; omega)
      refine ⟨e₁ + e₂, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff]
        have hpos2 : 0 < Q.coeff e₂ :=
          lt_of_le_of_ne (hnn e₂) (Ne.symm (MvPolynomial.mem_support_iff.mp he₂_supp))
        have hge := zz0e hnn_a hnn e₁ e₂
        rw [he₁_c, one_mul] at hge
        exact ne_of_gt (lt_of_lt_of_le hpos2 hge)
      · rw [Finsupp.add_apply, he₁_0, he₂_deg, List.length_cons]; omega

private lemma zz1m {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n))
    (hav : AvoidsFour w) :
    ∃ e ∈ (schubert w).support, e ⟨0, hn⟩ = rc w := by
  have haux : ∀ N : ℕ, ∀ u : Equiv.Perm (Fin n),
      inversions u = N → Cond1 u ∧ Cond2 u → ∃ e ∈ (schubert u).support, e ⟨0, hn⟩ = rc u := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro u hN ⟨hc1, hc2⟩
      by_cases h0 : N = 0
      · have hu1 : u = 1 := (zz06 u).mp (by omega)
        subst hu1
        have hrc0 : rc (1 : Equiv.Perm (Fin n)) = 0 := by
          unfold rc; rw [Finset.card_eq_zero]; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro i hiq; exact not_lt_of_gt hiq
        exact ⟨0, by simp [schubert_one], by simp [hrc0]⟩
      · let Pos := (Finset.univ : Finset (Fin n)).filter fun i => 0 < lehmer u i
        have hPos_ne : Pos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsum0 : inversions u = 0 := by
            rw [zz08]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_contra hne
            have : i ∈ Pos := by simp [Pos]; omega
            rw [hemp] at this; exact Finset.notMem_empty _ this
          omega
        obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := Finset.exists_max_image Pos Fin.val hPos_ne
        let M := rmax.val + 1
        have hM0 : 0 < M := Nat.succ_pos _
        have hrmax_pos : 0 < lehmer u rmax := (Finset.mem_filter.mp hrmax_mem).2
        have hMn : M < n := by have := lehmer_lt_sub u rmax; omega
        have htail : ∀ j : Fin n, M ≤ j.val → lehmer u j = 0 := by
          intro j hjM; by_contra hne
          have hjm : j ∈ Pos := by simp [Pos]; omega
          have := hrmax_max j hjm; omega
        by_cases hall : ∀ i : Fin n, i.val < M → 1 ≤ lehmer u i
        · rcases zz10 hM0 hMn u hall htail with ⟨hv_pref, hv_tail, hv_inv, hpoly⟩
          set v := cyc n 0 (n - 1) * (u * cyc n 0 M) * (cyc n 0 (n - 1))⁻¹
          have hvc1 : Cond1 v := by
            intro i j hij
            by_cases hjM : j.val < M
            · have hiM : i.val < M := lt_trans hij hjM
              have := hv_pref i hiM; have := hv_pref j hjM; have := hc1 i j hij; omega
            · rw [hv_tail j (by omega)]; omega
          have hvc2 : Cond2 v := by
            intro i k j hik hkj hki hkj_l
            have hjM : j.val < M := by by_contra hge; rw [hv_tail j (by omega)] at hkj_l; omega
            have hkM : k.val < M := lt_trans hkj hjM
            have hiM : i.val < M := lt_trans hik hkM
            have h1 := hv_pref i hiM; have h2 := hv_pref k hkM; have h3 := hv_pref j hjM
            have := hc2 i k j hik hkj (by omega) (by omega); omega
          obtain ⟨e', he'_supp, he'_0⟩ := ih (inversions v) (by omega) v rfl ⟨hvc1, hvc2⟩
          obtain ⟨e₁, he₁_c, he₁_0⟩ := zz0f (by omega) hM0 le_rfl ⟨0, hn⟩ (by dsimp; omega)
          -- Show `rc u = rc v + 1`
          have hrc_eq : rc u = rc v + 1 := by
            have hn2 : 2 ≤ n := by omega
            have h0n : 0 + (n - 1) < n := by omega
            have h0M : 0 + M < n := by omega
            have huM0 : u ⟨M, hMn⟩ = ⟨0, hn⟩ := by
              let x := u⁻¹ ⟨0, hn⟩
              have hux : u x = ⟨0, hn⟩ := zz11 u _
              have hx_ge : M ≤ x.val := by
                by_contra hlt
                have h1 := hall x (by omega)
                unfold lehmer at h1
                obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [hux] at hj; exact Nat.not_lt_zero _ hj.2
              have hx_le : x.val ≤ M := by
                by_contra hgt
                have h0 := htail ⟨M, hMn⟩ le_rfl
                unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
                have huM_pos : ⟨0, hn⟩ < u ⟨M, hMn⟩ := by
                  have hne : u ⟨M, hMn⟩ ≠ ⟨0, hn⟩ := fun h => by
                    rw [← hux] at h; have := congrArg Fin.val (u.injective h); dsimp at this; omega
                  exact lt_of_le_of_ne (Nat.zero_le _) hne.symm
                have hm : x ∈ (Finset.univ : Finset (Fin n)).filter fun j => (⟨M, hMn⟩ : Fin n) < j ∧ u j < u ⟨M, hMn⟩ := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hux]
                  exact ⟨Fin.lt_def.mpr (by dsimp; omega), huM_pos⟩
                rw [h0] at hm; exact Finset.notMem_empty _ hm
              have : (⟨M, hMn⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
              rw [this, hux]
            have hu_pos_ne : ∀ x : Fin n, x.val ≠ M → 0 < (u x).val := by
              intro x hx
              have hne : u x ≠ ⟨0, hn⟩ := fun h => by
                rw [← huM0] at h; have := congrArg Fin.val (u.injective h); dsimp at this; exact hx this
              exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext (by dsimp; omega))
            have hv_apply : ∀ x : Fin n, (v x).val =
                if x.val < M then (u x).val - 1
                else if h : x.val < n - 1 then (u ⟨x.val + 1, by omega⟩).val - 1
                else n - 1 := by
              intro x
              show (cyc n 0 (n - 1) (u (cyc n 0 M ((cyc n 0 (n - 1))⁻¹ x)))).val = _
              have hcinv := zz0s h0n x
              by_cases hx1 : x.val < M
              · have h1 : (cyc n 0 (n - 1))⁻¹ x = ⟨x.val + 1, by omega⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
                have h2 : cyc n 0 M ⟨x.val + 1, by omega⟩ = x := Fin.ext (by rw [cyc_apply h0M]; dsimp; split_ifs <;> omega)
                rw [h1, h2, cyc_apply h0n, if_neg (Nat.not_lt_zero _)]
                have hux := hu_pos_ne x (by omega)
                rw [if_neg (by omega), if_pos (by omega), if_pos hx1]
              · by_cases hx2 : x.val < n - 1
                · have h1 : (cyc n 0 (n - 1))⁻¹ x = ⟨x.val + 1, by omega⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
                  have h2 : cyc n 0 M ⟨x.val + 1, by omega⟩ = ⟨x.val + 1, by omega⟩ := Fin.ext (by rw [cyc_apply h0M]; dsimp; split_ifs <;> omega)
                  rw [h1, h2, cyc_apply h0n, if_neg (Nat.not_lt_zero _)]
                  have hux := hu_pos_ne ⟨x.val + 1, by omega⟩ (by dsimp; omega)
                  rw [if_neg (by omega), if_pos (by omega), if_neg hx1, dif_pos hx2]
                · have h1 : (cyc n 0 (n - 1))⁻¹ x = ⟨0, hn⟩ := Fin.ext (by rw [hcinv]; dsimp; split_ifs <;> omega)
                  have h2 : cyc n 0 M ⟨0, hn⟩ = ⟨M, hMn⟩ := Fin.ext (by rw [cyc_apply h0M]; dsimp; omega)
                  rw [h1, h2, huM0, cyc_apply h0n]; simp [hx1, hx2]
            have hu_tail_mono : ∀ a b : Fin n, M ≤ a.val → a < b → u a < u b := by
              intro a b hMa hab; by_contra hle
              have hgt : u b < u a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (u.injective h).symm)
              have h0 := htail a hMa; unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
              have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ u j < u a := by simp [hab, hgt]
              rw [h0] at hm; exact Finset.notMem_empty _ hm
            have hv_tail_mono : ∀ a b : Fin n, M ≤ a.val → a < b → v a < v b := by
              intro a b hMa hab; by_contra hle
              have hgt : v b < v a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (v.injective h).symm)
              have h0 := hv_tail a hMa; unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
              have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ v j < v a := by simp [hab, hgt]
              rw [h0] at hm; exact Finset.notMem_empty _ hm
            let Su := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ u q < u i
            let Sv := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ v q < v i
            have hM_mem : (⟨M, hMn⟩ : Fin n) ∈ Su := by
              simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨0, hn⟩, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by rw [huM0]; dsimp; exact hu_pos_ne ⟨0, hn⟩ (by dsimp; omega))⟩
            have hcard_Su : (Su.erase ⟨M, hMn⟩).card + 1 = Su.card := Finset.card_erase_add_one hM_mem
            have hbij : Sv.card = (Su.erase ⟨M, hMn⟩).card := by
              refine Finset.card_bij (fun q hq => if h : q.val < M then q else ⟨q.val + 1, by
                  simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  rcases hq with ⟨i, hiq, hlt⟩
                  by_contra hge
                  have hvq : (v q).val = n - 1 := by rw [hv_apply]; split_ifs <;> omega
                  have : (v q).val < (v i).val := hlt
                  have := (v i).isLt; omega⟩) ?_ ?_ ?_
              · intro q hq
                simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                rcases hq with ⟨i, hiq, hlt⟩
                have hq_lt : q.val < n - 1 := by
                  by_contra hge
                  have hvq : (v q).val = n - 1 := by rw [hv_apply]; split_ifs <;> omega
                  have : (v q).val < (v i).val := hlt
                  have := (v i).isLt; omega
                have hiM : i.val < M := by
                  by_contra hge
                  exact lt_asymm (hv_tail_mono i q (by omega) hiq) hlt
                have hvi : (v i).val = (u i).val - 1 := by rw [hv_apply, if_pos hiM]
                have hui_pos := hu_pos_ne i (by omega)
                simp only [Finset.mem_erase, Su, Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs with hqM
                · have hvq : (v q).val = (u q).val - 1 := by rw [hv_apply, if_pos hqM]
                  have huq_pos := hu_pos_ne q (by omega)
                  have hltv : (v q).val < (v i).val := hlt
                  exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                    ⟨i, hiq, Fin.lt_def.mpr (by omega)⟩⟩
                · have hvq : (v q).val = (u ⟨q.val + 1, by omega⟩).val - 1 := by rw [hv_apply, if_neg hqM, dif_pos hq_lt]
                  have huq_pos := hu_pos_ne ⟨q.val + 1, by omega⟩ (by dsimp; omega)
                  have hltv : (v q).val < (v i).val := hlt
                  have hiqv : i.val < q.val := hiq
                  exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                    ⟨i, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by omega)⟩⟩
              · intro a ha b hb heq
                by_cases haM : a.val < M <;> by_cases hbM : b.val < M
                · simpa [dif_pos haM, dif_pos hbM] using heq
                · simp only [dif_pos haM, dif_neg hbM] at heq; have := congrArg Fin.val heq; dsimp at this; omega
                · simp only [dif_neg haM, dif_pos hbM] at heq; have := congrArg Fin.val heq; dsimp at this; omega
                · simp only [dif_neg haM, dif_neg hbM] at heq; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
              · intro q hq
                simp only [Finset.mem_erase, Su, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                rcases hq with ⟨hqMne, ⟨i, hiq, hlt⟩⟩
                have hqMne' : q.val ≠ M := fun h => hqMne (Fin.ext h)
                have hiM : i.val < M := by
                  by_contra hge
                  exact lt_asymm (hu_tail_mono i q (by omega) hiq) hlt
                have hui_pos := hu_pos_ne i (by omega)
                have huq_pos := hu_pos_ne q hqMne'
                have hltv : (u q).val < (u i).val := hlt
                by_cases h1 : q.val < M
                · refine ⟨q, ?_, by simp [h1]⟩
                  simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨i, hiq, Fin.lt_def.mpr ?_⟩
                  rw [hv_apply, hv_apply, if_pos h1, if_pos hiM]; omega
                · refine ⟨⟨q.val - 1, by omega⟩, ?_, ?_⟩
                  · simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨i, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_⟩
                    rw [hv_apply, hv_apply, if_neg (by dsimp; omega), dif_pos (by dsimp; omega), if_pos hiM]
                    have hqeq : (⟨q.val - 1 + 1, by omega⟩ : Fin n) = q := Fin.ext (by dsimp; omega)
                    rw [hqeq]; omega
                  · rw [dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
            change Su.card = Sv.card + 1; omega
          refine ⟨e₁ + e', ?_, ?_⟩
          · rw [hpoly, MvPolynomial.mem_support_iff]
            have hpos' : 0 < (schubert v).coeff e' :=
              lt_of_le_of_ne (zz0y v e') (Ne.symm (MvPolynomial.mem_support_iff.mp he'_supp))
            have hge := zz0e (zz04 n M M) (zz0y v) e₁ e'
            rw [he₁_c, one_mul] at hge; omega
          · rw [Finsupp.add_apply, he₁_0, he'_0, hrc_eq]; omega
        · push Not at hall
          let Z := (Finset.univ : Finset (Fin n)).filter fun i => i.val < M ∧ lehmer u i = 0
          have hZ_ne : Z.Nonempty := by rcases hall with ⟨i, hiM, hi0⟩; exact ⟨i, by simp [Z, hiM]; omega⟩
          obtain ⟨pfin, hpfin_mem, hpfin_max⟩ := Finset.exists_max_image Z Fin.val hZ_ne
          let p := pfin.val
          have hpM_lt : p < M := (Finset.mem_filter.mp hpfin_mem).2.1
          have hp0 : lehmer u pfin = 0 := (Finset.mem_filter.mp hpfin_mem).2.2
          have hpM : p + 1 < M := by
            by_contra hge; have : pfin = rmax := Fin.ext (by omega); rw [this] at hp0; omega
          have hmid : ∀ q : Fin n, p < q.val → q.val < M → lehmer u q = 1 := by
            intro q hpq hqM
            have hq_pos : 0 < lehmer u q := by
              by_contra h0; have hqZ : q ∈ Z := by simp [Z, hqM]; omega
              have := hpfin_max q hqZ; omega
            have := hc1 pfin q (Fin.lt_def.mpr hpq); omega
          have hpref : ∀ i : Fin n, i.val ≤ p → i.val + lehmer u i ≤ p := by
            intro i hip
            by_cases hi0 : lehmer u i = 0
            · omega
            · have hi_lt : i < pfin := Fin.lt_def.mpr (by
                by_contra hge; have : i = pfin := Fin.ext (by omega); rw [this] at hi0; exact hi0 hp0)
              let q1 : Fin n := ⟨p + 1, by omega⟩
              have hq1_eq : lehmer u q1 = 1 := hmid q1 (by dsimp [q1]; omega) hpM
              have h2 := hc2 i pfin q1 hi_lt (Fin.lt_def.mpr (by dsimp [q1]; omega)) (by omega) (by omega)
              dsimp [q1] at h2; omega
          rcases zz12 hpM hMn u hpref hmid htail with
            ⟨hu_le, hv_fix, hv_leh_pref, hv_leh_tail, hv_inv⟩
          set v := u * cyc n (p + 1) (M - 1 - p)
          have hvc1 : Cond1 v := by
            intro i j hij
            by_cases hjp : j.val ≤ p
            · have hip : i.val ≤ p := by have : i.val < j.val := hij; omega
              rw [hv_leh_pref i hip, hv_leh_pref j hjp]; exact hc1 i j hij
            · rw [hv_leh_tail j (by omega)]; omega
          have hvc2 : Cond2 v := by
            intro i k j hik hkj hki hkj_l
            have hjp : j.val ≤ p := by by_contra hgt; rw [hv_leh_tail j (by omega)] at hkj_l; omega
            have hkp : k.val ≤ p := by have : k.val < j.val := hkj; omega
            have hip : i.val ≤ p := by have : i.val < k.val := hik; omega
            rw [hv_leh_pref i hip, hv_leh_pref k hkp] at hki
            rw [hv_leh_pref k hkp, hv_leh_pref j hjp] at hkj_l
            rw [hv_leh_pref i hip, hv_leh_pref k hkp]
            exact hc2 i k j hik hkj hki hkj_l
          have hpoly : schubert u = schubert v * elementary n M (M - 1 - p) := by
            have h1 := zz1e (inversions v + (M - 1 - p)) M v hpM hMn hv_fix rfl
            have hvu : v * (cyc n (p + 1) (M - 1 - p))⁻¹ = u := by simp [v]
            rwa [hvu] at h1
          obtain ⟨e', he'_supp, he'_0⟩ := ih (inversions v) (by omega) v rfl ⟨hvc1, hvc2⟩
          obtain ⟨e₁, he₁_c, he₁_0⟩ := zz0f (n := n) (m := M) (r := M - 1 - p) (by omega) (by omega) (by omega) ⟨0, hn⟩ (by dsimp; omega)
          -- Show `rc u = rc v + 1`!
          have hrc_eq : rc u = rc v + 1 := by
            have hu_eq : ∀ x : Fin n, (u x).val =
                if x.val ≤ p then (v x).val
                else if x.val < M then x.val + 1
                else if x.val = M then p + 1
                else x.val := by
              intro x
              have hvu : u = v * (cyc n (p + 1) (M - 1 - p))⁻¹ := by simp [v]
              rw [hvu, Equiv.Perm.mul_apply]
              have hc := zz0s (n := n) (r := p + 1) (t := M - 1 - p) (by omega) x
              have hpd : p + 1 + (M - 1 - p) = M := by omega
              rw [hpd] at hc
              by_cases h1 : x.val ≤ p
              · have hx : (cyc n (p + 1) (M - 1 - p))⁻¹ x = x := Fin.ext (by rw [hc, if_pos (by omega)])
                rw [hx, if_pos h1]
              · rw [if_neg h1]
                have hgt : p < ((cyc n (p + 1) (M - 1 - p))⁻¹ x).val := by rw [hc]; split_ifs <;> omega
                rw [hv_fix _ hgt, hc, if_neg (by omega)]
            have hv_le : ∀ x : Fin n, x.val ≤ p → (v x).val ≤ p := by
              intro x hxp; have := hu_le x hxp; rwa [hu_eq, if_pos hxp] at this
            let Su := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ u q < u i
            let Sv := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ v q < v i
            have hSu_eq : Su = insert ⟨M, hMn⟩ Sv := by
              ext q
              simp only [Su, Sv, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hqM : q = ⟨M, hMn⟩
              · subst hqM
                simp only [true_or, iff_true]
                refine ⟨⟨p + 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_⟩
                rw [hu_eq, hu_eq]; dsimp; split_ifs <;> omega
              · simp only [hqM, false_or]
                have hqM' : q.val ≠ M := fun h => hqM (Fin.ext h)
                by_cases hqp : q.val ≤ p
                · constructor
                  · rintro ⟨i, hiq, hlt⟩
                    have hip : i.val ≤ p := by have : i.val < q.val := hiq; omega
                    refine ⟨i, hiq, Fin.lt_def.mpr ?_⟩
                    have hltv : (u q).val < (u i).val := hlt
                    rw [hu_eq, hu_eq, if_pos hqp, if_pos hip] at hltv; exact hltv
                  · rintro ⟨i, hiq, hlt⟩
                    have hip : i.val ≤ p := by have : i.val < q.val := hiq; omega
                    refine ⟨i, hiq, Fin.lt_def.mpr ?_⟩
                    rw [hu_eq, hu_eq, if_pos hqp, if_pos hip]; exact hlt
                · constructor
                  · rintro ⟨i, hiq, hlt⟩
                    have hltv : (u q).val < (u i).val := hlt
                    have hiqv : i.val < q.val := hiq
                    rw [hu_eq, hu_eq] at hltv
                    split_ifs at hltv with hq1 hq2 hq3 hi1 hi2 hi3
                    all_goals try (have := hv_le i (by omega); omega)
                  · rintro ⟨i, hiq, hlt⟩
                    have hltv : (v q).val < (v i).val := hlt
                    rw [hv_fix q (by omega)] at hltv
                    by_cases hip : i.val ≤ p
                    · have := hv_le i hip; omega
                    · rw [hv_fix i (by omega)] at hltv
                      have : i.val < q.val := hiq; omega
            have hM_not : (⟨M, hMn⟩ : Fin n) ∉ Sv := by
              simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
              intro i hiM hlt
              have hltv : (v ⟨M, hMn⟩).val < (v i).val := hlt
              rw [hv_fix ⟨M, hMn⟩ (by dsimp; omega)] at hltv
              by_cases hip : i.val ≤ p
              · have := hv_le i hip; dsimp at hltv; omega
              · rw [hv_fix i (by omega)] at hltv; have : i.val < M := hiM; dsimp at hltv; omega
            change Su.card = Sv.card + 1
            rw [hSu_eq, Finset.card_insert_of_notMem hM_not]
          refine ⟨e' + e₁, ?_, ?_⟩
          · rw [hpoly, MvPolynomial.mem_support_iff]
            have hpos' : 0 < (schubert v).coeff e' :=
              lt_of_le_of_ne (zz0y v e') (Ne.symm (MvPolynomial.mem_support_iff.mp he'_supp))
            have hge := zz0e (zz0y v) (zz04 n M (M - 1 - p)) e' e₁
            rw [he₁_c, mul_one] at hge; omega
          · rw [Finsupp.add_apply, he'_0, he₁_0, hrc_eq]
  exact haux (inversions w) w rfl ((zz0i w).mp hav)

private lemma rc_eq_length_of_avoidsFour {n : ℕ} (hn : 0 < n) {w : Equiv.Perm (Fin n)}
    (hav : AvoidsFour w) {L : List (ℕ × ℕ)}
    (hL : ∀ a ∈ L, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n)
    (heq : schubert w = (L.map fun a => elementary n a.1 a.2).prod) :
    L.length = rc w := by
  rcases zz03 hn L hL with ⟨_, hle, ⟨e₁, he₁_supp, he₁_0⟩⟩
  rw [← heq] at hle he₁_supp
  have h1 : L.length ≤ rc w := by rw [← he₁_0]; exact deg0_schubert_le_rc hn w he₁_supp
  obtain ⟨e₂, he₂_supp, he₂_0⟩ := zz1m hn w hav
  have h2 : rc w ≤ L.length := by rw [← he₂_0]; exact hle e₂ he₂_supp
  omega

/-! ### List-product splitting and top-variable coefficient extraction -/

private lemma zz1j {α R : Type*} [CommMonoid R] (p : α → Bool) (f : α → R)
    (L : List α) :
    (L.map f).prod = ((L.filter p).map f).prod * ((L.filter fun x => !p x).map f).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.prod_cons, ih]
      ac_rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.prod_cons, ih]
      ac_rfl

private lemma zz1b {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private lemma support_prod_coord_zero {n : ℕ} {i : Fin n} (L : List (ℕ × ℕ))
    (hL : ∀ a ∈ L, a.1 ≤ i.val) :
    ∀ e ∈ ((L.map fun a => elementary n a.1 a.2).prod).support, e i = 0 := by
  induction L with
  | nil =>
    intro e he
    simp only [List.map_nil, List.prod_nil, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
    have : e = 0 := by by_contra hne; simp [Ne.symm hne] at he
    subst this; simp
  | cons a rest ih =>
    intro e he
    rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
    obtain ⟨⟨e₁, e₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum
    have h1 := (zz0g (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))).1 i (hL a (by simp))
    have h2 := ih (fun x hx => hL x (by simp [hx])) e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    rw [← hsum, Finsupp.add_apply, h1, h2]

private lemma support_prod_coord_le {n : ℕ} {i : Fin n} (P : Poly n) (hP : ∀ e ∈ P.support, e i = 0)
    (L : List (ℕ × ℕ)) :
    ∀ e ∈ (P * (L.map fun a => elementary n a.1 a.2).prod).support, e i ≤ L.length := by
  induction L with
  | nil =>
    intro e he
    simp only [List.map_nil, List.prod_nil, mul_one] at he
    rw [hP e he]; exact Nat.zero_le _
  | cons a rest ih =>
    intro e he
    rw [List.map_cons, List.prod_cons, ← mul_assoc, mul_comm P, mul_assoc] at he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
    obtain ⟨⟨e₁, e₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum hne
    have h1 := (zz0g (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))).2.1 i
    have h2 := ih e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    rw [← hsum, Finsupp.add_apply, List.length_cons]; omega

private lemma lead_coeff_mul_elementary {n : ℕ} (r : Fin n) (L : List (ℕ × ℕ))
    (hL : ∀ a ∈ L, a.1 = r.val + 1 ∧ 1 ≤ a.2 ∧ a.2 ≤ r.val + 1) :
    ∀ (P : Poly n), (∀ e ∈ P.support, e r = 0) →
    ∀ e : Fin n →₀ ℕ, e r = 0 →
      (P * (L.map fun a => elementary n a.1 a.2).prod).coeff (e + Finsupp.single r L.length) =
      (P * (L.map fun a => elementary n r.val (a.2 - 1)).prod).coeff e := by
  induction L with
  | nil => intro P _ e _; simp
  | cons a rest ih =>
    intro P hP e her
    have ha := hL a (by simp)
    have hrest : ∀ x ∈ rest, x.1 = r.val + 1 ∧ 1 ≤ x.2 ∧ x.2 ≤ r.val + 1 :=
      fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hpas : elementary n a.1 a.2 =
        elementary n r.val a.2 + MvPolynomial.X r * elementary n r.val (a.2 - 1) := by
      rw [ha.1]; exact elementary_pascal r.isLt ha.2.1
    rw [List.map_cons, List.prod_cons, hpas, List.map_cons, List.prod_cons, List.length_cons]
    have hdistrib : P * ((elementary n r.val a.2 + MvPolynomial.X r * elementary n r.val (a.2 - 1)) *
        (rest.map fun x => elementary n x.1 x.2).prod) =
      (P * elementary n r.val a.2) * (rest.map fun x => elementary n x.1 x.2).prod +
      MvPolynomial.X r * ((P * elementary n r.val (a.2 - 1)) * (rest.map fun x => elementary n x.1 x.2).prod) := by
      ring
    rw [hdistrib, MvPolynomial.coeff_add]
    have hP1 : ∀ m ∈ (P * elementary n r.val a.2).support, m r = 0 := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
      obtain ⟨⟨m₁, m₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finset.mem_antidiagonal] at hsum
      have h1 := hP m₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have h2 := (zz0g (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))).1 r le_rfl
      rw [← hsum, Finsupp.add_apply, h1, h2]
    have hP2 : ∀ m ∈ (P * elementary n r.val (a.2 - 1)).support, m r = 0 := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
      obtain ⟨⟨m₁, m₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finset.mem_antidiagonal] at hsum
      have h1 := hP m₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have h2 := (zz0g (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))).1 r le_rfl
      rw [← hsum, Finsupp.add_apply, h1, h2]
    have hzero1 : ((P * elementary n r.val a.2) * (rest.map fun x => elementary n x.1 x.2).prod).coeff
        (e + Finsupp.single r (rest.length + 1)) = 0 := by
      by_contra hne
      have hle := support_prod_coord_le (P * elementary n r.val a.2) hP1 rest _
        (MvPolynomial.mem_support_iff.mpr hne)
      rw [Finsupp.add_apply, Finsupp.single_eq_same, her, zero_add] at hle
      omega
    have hshift : (MvPolynomial.X r * ((P * elementary n r.val (a.2 - 1)) *
        (rest.map fun x : ℕ × ℕ => elementary n x.1 x.2).prod)).coeff (e + Finsupp.single r (rest.length + 1)) =
        ((P * elementary n r.val (a.2 - 1)) * (rest.map fun x : ℕ × ℕ => elementary n x.1 x.2).prod).coeff
          (e + Finsupp.single r rest.length) := by
      have hadd : e + Finsupp.single r (rest.length + 1) = Finsupp.single r 1 + (e + Finsupp.single r rest.length) := by
        ext i; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      have hX : (MvPolynomial.X r : Poly n) = MvPolynomial.monomial (Finsupp.single r 1) (1 : ℤ) := rfl
      rw [hadd, hX, MvPolynomial.coeff_monomial_mul', one_mul]
      simp
    rw [hzero1, zero_add, hshift, ih hrest (P * elementary n r.val (a.2 - 1)) hP2 e her, mul_assoc]

/-! ### Integer evaluation lemma (`r₁ = d`) and `(e₁)^k` coefficient lower bound -/

private lemma eval_elementary_const {n m r : ℕ} (hm : m ≤ n) (a : ℤ) (val : Fin n → ℤ)
    (hval : ∀ i : Fin n, i.val < m → val i = a) :
    MvPolynomial.eval val (elementary n m r) = (Nat.choose m r : ℤ) * a ^ r := by
  unfold elementary
  rw [map_sum]
  let S := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m
  have hS_card : S.card = m := by
    have hbij : S.card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp [S] at hi ⊢; exact hi
      · intro x _ y _ h; exact Fin.ext h
      · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hterm : ∀ A ∈ S.powersetCard r, MvPolynomial.eval val (∏ i ∈ A, (MvPolynomial.X i : Poly n)) = a ^ r := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [map_prod]
    have : ∏ i ∈ A, MvPolynomial.eval val (MvPolynomial.X i : Poly n) = ∏ _i ∈ A, a :=
      Finset.prod_congr rfl fun i hi => by
        rw [MvPolynomial.eval_X]
        exact hval i (Finset.mem_filter.mp (hA.1 hi)).2
    rw [this, Finset.prod_const, hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hS_card, nsmul_eq_mul]

private lemma eval_elementary_special {n m r₁ s : ℕ} (hm : m < n) (hm2 : 2 ≤ m)
    (_hr1_lo : 2 ≤ r₁) (hr1_hi : r₁ ≤ m) (hs_lo : 1 ≤ s) (hs_hi : s < m) :
    let val : Fin n → ℤ := fun i =>
      if i.val < m - 1 then (r₁ - 1 : ℤ)
      else if i.val = m - 1 then -((m + 1 - r₁ : ℕ) : ℤ)
      else 0
    (s : ℤ) * MvPolynomial.eval val (elementary n m s) =
      ((Nat.choose (m - 1) (s - 1) : ℤ) * (m : ℤ) * ((r₁ - 1 : ℤ) ^ (s - 1))) *
        ((r₁ - 1 : ℤ) - (s : ℤ)) := by
  intro val
  have hpas := elementary_pascal (n := n) (m := m - 1) (r := s) (by omega) hs_lo
  have hmeq : m - 1 + 1 = m := by omega
  rw [hmeq] at hpas
  rw [hpas, map_add, map_mul, MvPolynomial.eval_X]
  have hval_lt : ∀ i : Fin n, i.val < m - 1 → val i = (r₁ - 1 : ℤ) := fun i hi => if_pos hi
  have hval_eq : val ⟨m - 1, by omega⟩ = -((m + 1 - r₁ : ℕ) : ℤ) := by
    simp only [val, lt_irrefl, ↓reduceIte]
  rw [eval_elementary_const (by omega) (r₁ - 1 : ℤ) val hval_lt,
      eval_elementary_const (by omega) (r₁ - 1 : ℤ) val hval_lt, hval_eq]
  have hchoose : s * Nat.choose (m - 1) s = (m - s) * Nat.choose (m - 1) (s - 1) := by
    have hs1 : (s - 1) + 1 = s := by omega
    have hms : (m - 1) - (s - 1) = m - s := by omega
    have h2 := Nat.choose_succ_right_eq (m - 1) (s - 1)
    rw [hs1, hms] at h2
    linarith
  have hchoose_z : (s : ℤ) * (Nat.choose (m - 1) s : ℤ) =
      ((m : ℤ) - (s : ℤ)) * (Nat.choose (m - 1) (s - 1) : ℤ) := by
    have hz : ((s * Nat.choose (m - 1) s : ℕ) : ℤ) = (((m - s) * Nat.choose (m - 1) (s - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast hchoose
    push_cast at hz
    rw [Nat.cast_sub (by omega)] at hz
    exact hz
  have hsub_z : ((m + 1 - r₁ : ℕ) : ℤ) = (m : ℤ) + 1 - (r₁ : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpow : ((r₁ - 1 : ℤ) ^ s) = ((r₁ - 1 : ℤ) ^ (s - 1)) * (r₁ - 1 : ℤ) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  rw [hsub_z, hpow]
  calc
    (s : ℤ) * ((Nat.choose (m - 1) s : ℤ) * ((r₁ - 1 : ℤ) ^ (s - 1) * (r₁ - 1 : ℤ)) +
        -((m : ℤ) + 1 - (r₁ : ℤ)) * ((Nat.choose (m - 1) (s - 1) : ℤ) * (r₁ - 1 : ℤ) ^ (s - 1)))
        = ((s : ℤ) * (Nat.choose (m - 1) s : ℤ)) * ((r₁ - 1 : ℤ) ^ (s - 1) * (r₁ - 1 : ℤ)) -
          (s : ℤ) * ((m : ℤ) + 1 - (r₁ : ℤ)) * ((Nat.choose (m - 1) (s - 1) : ℤ) * (r₁ - 1 : ℤ) ^ (s - 1)) := by ring
    _ = (((m : ℤ) - (s : ℤ)) * (Nat.choose (m - 1) (s - 1) : ℤ)) * ((r₁ - 1 : ℤ) ^ (s - 1) * (r₁ - 1 : ℤ)) -
          (s : ℤ) * ((m : ℤ) + 1 - (r₁ : ℤ)) * ((Nat.choose (m - 1) (s - 1) : ℤ) * (r₁ - 1 : ℤ) ^ (s - 1)) := by rw [hchoose_z]
    _ = ((Nat.choose (m - 1) (s - 1) : ℤ) * (m : ℤ) * ((r₁ - 1 : ℤ) ^ (s - 1))) *
          ((r₁ - 1 : ℤ) - (s : ℤ)) := by ring

private lemma zz18 (n M t : ℕ) (e : Fin n →₀ ℕ) :
    0 ≤ ((elementary n M 1) ^ t).coeff e := by
  induction t generalizing e with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]; split_ifs <;> omega
  | succ t ih =>
    rw [pow_succ]
    exact zz1i ih (zz04 n M 1) e

private lemma pow_e1_coeff_single {n M : ℕ} {a : Fin n} (ha : a.val < M) (t : ℕ) :
    1 ≤ ((elementary n M 1) ^ t).coeff (Finsupp.single a t) := by
  have he1 : (elementary n M 1).coeff (Finsupp.single a 1) = 1 := by
    rw [zz0t, if_pos]
    refine ⟨{a}, ?_, by simp [setExp]⟩
    rw [Finset.mem_powersetCard]; exact ⟨by intro x hx; simp at hx; subst hx; simp [ha], Finset.card_singleton a⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    have hadd : Finsupp.single a (t + 1) = Finsupp.single a t + Finsupp.single a 1 := by
      ext i; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    rw [hadd]
    have hge := zz0e (zz18 n M t) (zz04 n M 1)
      (Finsupp.single a t) (Finsupp.single a 1)
    rw [he1, mul_one] at hge
    omega

private lemma pow_e1_coeff_step_ge {n M : ℕ} {a b : Fin n} (hab : a ≠ b)
    (ha : a.val < M) (hb : b.val < M) (t : ℕ) (ht : 1 ≤ t) :
    (t : ℤ) ≤ ((elementary n M 1) ^ t).coeff (Finsupp.single a 1 + Finsupp.single b (t - 1)) := by
  have hea : (elementary n M 1).coeff (Finsupp.single a 1) = 1 := by
    rw [zz0t, if_pos]
    refine ⟨{a}, ?_, by simp [setExp]⟩
    rw [Finset.mem_powersetCard]; exact ⟨by intro x hx; simp at hx; subst hx; simp [ha], Finset.card_singleton a⟩
  have heb : (elementary n M 1).coeff (Finsupp.single b 1) = 1 := by
    rw [zz0t, if_pos]
    refine ⟨{b}, ?_, by simp [setExp]⟩
    rw [Finset.mem_powersetCard]; exact ⟨by intro x hx; simp at hx; subst hx; simp [hb], Finset.card_singleton b⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simp [hea]
    · rw [pow_succ, MvPolynomial.coeff_mul]
      let p₁ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
        (Finsupp.single a 1 + Finsupp.single b (t - 1), Finsupp.single b 1)
      let p₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
        (Finsupp.single b t, Finsupp.single a 1)
      have hp12 : p₁ ≠ p₂ := by
        intro h
        have h2 := congrFun (congrArg DFunLike.coe (Prod.mk.inj h).2) a
        simp [hab.symm] at h2
      have hsub : ({p₁, p₂} : Finset _) ⊆ Finset.antidiagonal (Finsupp.single a 1 + Finsupp.single b t) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_antidiagonal] at hx ⊢
        rcases hx with rfl | rfl
        · ext i; simp only [p₁, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        · ext i; simp only [p₂, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        mul_nonneg (zz18 n M t x.1) (zz04 n M 1 x.2)
      rw [Finset.sum_pair hp12] at hle
      have h1 : (t : ℤ) ≤ ((elementary n M 1) ^ t).coeff p₁.1 * (elementary n M 1).coeff p₁.2 := by
        dsimp only [p₁]; rw [heb, mul_one]; exact ih (by omega)
      have h2 : (1 : ℤ) ≤ ((elementary n M 1) ^ t).coeff p₂.1 * (elementary n M 1).coeff p₂.2 := by
        dsimp only [p₂]; rw [hea, mul_one]; exact pow_e1_coeff_single hb t
      have hsub1 : (t + 1) - 1 = t := by omega
      rw [hsub1]; push_cast; omega

/-! ### Pipe-dream upper bounds (`pd_step_card_le_one` and `pd_step_card_le`) -/

private lemma zz0h {n r : ℕ} (hr : r < n) {w : Equiv.Perm (Fin n)}
    {m : Fin n →₀ ℕ} (hmr : m ⟨r, hr⟩ = 1) (hm_gt : ∀ j : Fin n, r < j.val → m j = 0)
    {D : Finset (Cell n)} (hD : D ∈ (pdSet w).filter fun E => rowCounts E = m) :
    ∃ (a : ℕ) (ha : a + 1 < n),
      r ≤ a ∧
      w ⟨a + 1, ha⟩ < w ⟨a, Nat.lt_of_succ_lt ha⟩ ∧
      D.filter (fun c => c.1 = ⟨r, hr⟩) = {(⟨r, hr⟩, ⟨a - r, by omega⟩)} ∧
      (D.filter fun c => c.1 ≠ ⟨r, hr⟩) ∈
        (pdSet (w * adjSwap a ha)).filter fun E => rowCounts E = m - Finsupp.single ⟨r, hr⟩ 1 := by
  classical
  simp only [Finset.mem_filter] at hD
  rcases hD with ⟨hDpd, hDrc⟩
  have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hDpd).1
  have hD_gt : ∀ c ∈ D, c.1.val ≤ r := by
    intro c hcD
    by_contra hgt
    have hpos : 0 < rowCounts D c.1 := by rw [zz0k]; exact Finset.card_pos.mpr ⟨c, by simp [hcD]⟩
    rw [hDrc, hm_gt c.1 (by omega)] at hpos; omega
  have hrow_card : (D.filter fun c => c.1 = ⟨r, hr⟩).card = 1 := by
    rw [← zz0k, hDrc, hmr]
  obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hrow_card
  have hc₀_mem : c₀ ∈ D.filter fun c => c.1 = ⟨r, hr⟩ := by rw [hc₀_eq]; simp
  rw [Finset.mem_filter] at hc₀_mem
  have hc₀_st : c₀.1.val + c₀.2.val + 1 < n := (Finset.mem_filter.mp (hDsub hc₀_mem.1)).2
  let a := r + c₀.2.val
  have ha : a + 1 < n := by have := congrArg Fin.val hc₀_mem.2; dsimp at this; omega
  have hc₀_pair : c₀ = (⟨r, hr⟩, ⟨a - r, by omega⟩) :=
    Prod.ext hc₀_mem.2 (Fin.ext (by dsimp [a]; omega))
  have hspec := zz0j hDsub ⟨r, hr⟩
  have hlist_len : (rowSwapList D ⟨r, hr⟩).length = 1 := by rw [hspec.2.2.1, hDrc, hmr]
  have ha_mem : a ∈ rowSwapList D ⟨r, hr⟩ := by
    rw [hspec.2.2.2]
    exact ⟨c₀.2, hc₀_mem.2 ▸ hc₀_mem.1, rfl⟩
  have hlist_eq : rowSwapList D ⟨r, hr⟩ = [a] := by
    cases hl : rowSwapList D ⟨r, hr⟩ with
    | nil => rw [hl] at hlist_len; simp at hlist_len
    | cons x rest =>
      rw [hl] at hlist_len ha_mem
      have hrest : rest = [] := by simpa using hlist_len
      subst hrest
      simp only [List.mem_singleton] at ha_mem
      subst ha_mem; rfl
  have hrow_prod : rowProd D ⟨r, hr⟩ = adjSwap a ha := by
    rw [zz0c hDsub ⟨r, hr⟩, hlist_eq, zz07, swapListProd_nil,
        dif_pos ha, mul_one]
  have hsplit : List.finRange n = (List.finRange n).take r ++ (List.finRange n).drop r :=
    (List.take_append_drop r (List.finRange n)).symm
  rcases zz1a hDpd hsplit with ⟨hw, _, _, hadd⟩
  have hdrop : (List.finRange n).drop r = ⟨r, hr⟩ :: (List.finRange n).drop (r + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx _ _
      cases idx with
      | zero => simp
      | succ idx =>
        simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
        exact Fin.ext (by simp only [Fin.val_cast]; omega)
  have hrest_one : rowsProd D ((List.finRange n).drop (r + 1)) = 1 := by
    have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r + 1 ≤ x.val) → rowsProd D rs = 1 := by
      intro rs hrs
      induction rs with
      | nil => rfl
      | cons x rest ih =>
        rw [zz0d, ih (fun y hy => hrs y (by simp [hy])), mul_one]
        have hx := hrs x (by simp)
        have hf : (rowCells n x).filter (· ∈ D) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc; simp only [rowCells, List.mem_map] at hc
          rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
          intro hcD; have := hD_gt (x, j) hcD; dsimp at this; omega
        simp [rowProd, hf]
    apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
  have hdrop_eq : rowsProd D ((List.finRange n).drop r) = adjSwap a ha := by
    rw [hdrop, zz0d, hrest_one, mul_one, hrow_prod]
  rw [hdrop_eq] at hw hadd
  have hcond := ((zz0b (rowsProd D ((List.finRange n).take r))
    (adjSwap a ha)).2.mp (by rw [← hw]; exact hadd)).1
  have hdesc : w ⟨a + 1, ha⟩ < w ⟨a, Nat.lt_of_succ_lt ha⟩ := by
    rw [hw]
    apply hcond ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩ (Fin.lt_def.mpr (Nat.lt_succ_self a))
    rw [zz01, zz02]
    exact Fin.lt_def.mpr (Nat.lt_succ_self a)
  let D' := D.filter fun c => c.1 ≠ ⟨r, hr⟩
  have hD_disj : Disjoint D' (D.filter fun c => c.1 = ⟨r, hr⟩) := by
    rw [Finset.disjoint_left]; intro c hc1 hc2
    exact (Finset.mem_filter.mp hc1).2 (Finset.mem_filter.mp hc2).2
  have hD_union : D = D' ∪ (D.filter fun c => c.1 = ⟨r, hr⟩) := by
    ext c; simp only [D', Finset.mem_union, Finset.mem_filter]; by_cases h : c.1 = ⟨r, hr⟩ <;> simp [h]
  have hD'_card : D'.card = inversions (w * adjSwap a ha) := by
    have hc : D.card = D'.card + 1 := by
      rw [hD_union, Finset.card_union_of_disjoint hD_disj, hrow_card]
    have hDc : D.card = inversions w := (Finset.mem_filter.mp hDpd).2.1
    have hinv_s := zz0x w a ha hdesc
    omega
  have hD'_rc : rowCounts D' = m - Finsupp.single ⟨r, hr⟩ 1 := by
    have hrc_u : rowCounts D = rowCounts D' + rowCounts (D.filter fun c => c.1 = ⟨r, hr⟩) := by
      conv_lhs => rw [hD_union]
      unfold rowCounts; exact Finset.sum_union hD_disj
    have hrc_c0 : rowCounts (D.filter fun c => c.1 = ⟨r, hr⟩) = Finsupp.single ⟨r, hr⟩ 1 := by
      rw [hc₀_eq]; simp [rowCounts, hc₀_mem.2]
    rw [hDrc, hrc_c0] at hrc_u
    ext i
    have hi := congrFun (congrArg DFunLike.coe hrc_u) i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hi ⊢
    omega
  have hD'_prod : (((readingOrder n).filter (· ∈ D')).map cellSwap).prod = w * adjSwap a ha := by
    rw [zz05, hsplit, zz0p]
    have htake_eq : rowsProd D' ((List.finRange n).take r) = rowsProd D ((List.finRange n).take r) := by
      unfold rowsProd; congr 1
      refine List.map_congr_left fun i hi => ?_
      rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
      have hidx_lt : idx < r := by have : idx < ((List.finRange n).take r).length := hidx; simp at this; omega
      unfold rowProd; congr 2
      refine List.filter_congr fun c hc => ?_
      simp only [rowCells, List.mem_map] at hc; rcases hc with ⟨j, _, rfl⟩
      have hne : (⟨idx, by omega⟩ : Fin n) ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [D', Finset.mem_filter, List.getElem_take, List.getElem_finRange]
      exact decide_eq_decide.mpr ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
    have hdrop_one : rowsProd D' ((List.finRange n).drop r) = 1 := by
      have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, r ≤ x.val) → rowsProd D' rs = 1 := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons x rest ih =>
          rw [zz0d, ih (fun y hy => hrs y (by simp [hy])), mul_one]
          have hx := hrs x (by simp)
          have hf : (rowCells n x).filter (· ∈ D') = [] := by
            rw [List.filter_eq_nil_iff]
            intro c hc; simp only [rowCells, List.mem_map] at hc
            rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq, D', Finset.mem_filter]
            rintro ⟨hcD, hne⟩; have := hD_gt (x, j) hcD
            exact hne (Fin.ext (by dsimp at this ⊢; omega))
          simp [rowProd, hf]
      apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
    rw [htake_eq, hdrop_one, mul_one, hw, mul_assoc, adjSwap_sq, mul_one]
  refine ⟨a, ha, by omega, hdesc, by rw [hc₀_eq, hc₀_pair], ?_⟩
  change D' ∈ (pdSet (w * adjSwap a ha)).filter fun E => rowCounts E = m - Finsupp.single ⟨r, hr⟩ 1
  simp only [Finset.mem_filter, pdSet, Finset.mem_powerset]
  exact ⟨⟨(Finset.filter_subset _ D).trans hDsub, hD'_card, hD'_prod⟩, hD'_rc⟩

private lemma pd_step_card_le_one {n p t : ℕ} (hp : p < n) (hpt : p + 2 ≤ t) (ht : t + 1 < n)
    (v : Equiv.Perm (Fin n)) (hv_tail : ∀ j : Fin n, p ≤ j.val → lehmer v j = 0) :
    (schubert (v * adjSwap t ht)).coeff (lehmerFinsupp v + Finsupp.single ⟨p, hp⟩ 1) ≤ 1 := by
  classical
  have hv_mono : ∀ a b : Fin n, p ≤ a.val → a < b → v a < v b := by
    intro a b hpa hab; by_contra hle
    have hgt : v b < v a := lt_of_le_of_ne (not_lt.mp hle) (fun h => hab.ne (v.injective h).symm)
    have h0 := hv_tail a hpa; unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
    have hm : b ∈ (Finset.univ : Finset (Fin n)).filter fun j => a < j ∧ v j < v a := by simp [hab, hgt]
    rw [h0] at hm; exact Finset.notMem_empty _ hm
  let w' := v * adjSwap t ht
  let m := lehmerFinsupp v + Finsupp.single ⟨p, hp⟩ 1
  have hmp : m ⟨p, hp⟩ = 1 := by
    simp [m, zz0a, hv_tail ⟨p, hp⟩ le_rfl]
  have hm_gt : ∀ j : Fin n, p < j.val → m j = 0 := by
    intro j hjp
    have hne : (⟨p, hp⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [m, Finsupp.add_apply, zz0a, hv_tail j (by omega), zero_add,
      Finsupp.single_apply, if_neg hne]
  have hdesc_uniq : ∀ (a : ℕ) (ha : a + 1 < n), p ≤ a →
      w' ⟨a + 1, ha⟩ < w' ⟨a, Nat.lt_of_succ_lt ha⟩ → a = t := by
    intro a ha hpa hlt
    by_contra hne
    have hs : ∀ x : Fin n, (adjSwap t ht x).val =
        if x.val = t then t + 1 else if x.val = t + 1 then t else x.val := by
      intro x
      by_cases h1 : x.val = t
      · rw [if_pos h1, show x = ⟨t, Nat.lt_of_succ_lt ht⟩ from Fin.ext h1, zz02]
      · by_cases h2 : x.val = t + 1
        · rw [if_neg h1, if_pos h2, show x = ⟨t + 1, ht⟩ from Fin.ext h2, zz01]
        · rw [if_neg h1, if_neg h2, zz00 t ht h1 h2]
    have hlt_idx : adjSwap t ht ⟨a, Nat.lt_of_succ_lt ha⟩ < adjSwap t ht ⟨a + 1, ha⟩ := by
      rw [Fin.lt_def, hs, hs]; dsimp; split_ifs <;> omega
    have hge_p : p ≤ (adjSwap t ht ⟨a, Nat.lt_of_succ_lt ha⟩).val := by
      rw [hs]; dsimp; split_ifs <;> omega
    exact lt_asymm hlt (hv_mono _ _ hge_p hlt_idx)
  have hm_sub : m - Finsupp.single ⟨p, hp⟩ 1 = lehmerFinsupp v := by
    ext i; simp [m]
  rw [zz09]
  have hle_card : ((pdSet w').filter fun D => rowCounts D = m).card ≤
      ((pdSet v).filter fun E => rowCounts E = lehmerFinsupp v).card := by
    refine Finset.card_le_card_of_injOn (fun D => D.filter fun c => c.1 ≠ ⟨p, hp⟩) ?_ ?_
    · intro D hD
      rcases zz0h hp hmp hm_gt hD with ⟨a, ha, hpa, hdesc, _, hD'⟩
      have hat : a = t := hdesc_uniq a ha hpa hdesc
      subst hat
      rw [show w' * adjSwap a ha = v by simp [w', mul_assoc, adjSwap_sq], hm_sub] at hD'
      exact hD'
    · intro D₁ hD₁ D₂ hD₂ heq
      rcases zz0h hp hmp hm_gt hD₁ with ⟨a₁, ha₁, hpa₁, hd₁, hrow₁, _⟩
      rcases zz0h hp hmp hm_gt hD₂ with ⟨a₂, ha₂, hpa₂, hd₂, hrow₂, _⟩
      have ha₁t : a₁ = t := hdesc_uniq a₁ ha₁ hpa₁ hd₁
      have ha₂t : a₂ = t := hdesc_uniq a₂ ha₂ hpa₂ hd₂
      subst ha₁t; subst ha₂t
      ext c
      by_cases hc : c.1 = ⟨p, hp⟩
      · have h1 : c ∈ D₁ ↔ c ∈ D₁.filter (fun x => x.1 = ⟨p, hp⟩) := by simp [hc]
        have h2 : c ∈ D₂ ↔ c ∈ D₂.filter (fun x => x.1 = ⟨p, hp⟩) := by simp [hc]
        rw [h1, h2, hrow₁, hrow₂]
      · have h := Finset.ext_iff.mp heq c
        simpa [Finset.mem_filter, hc] using h
  have hcoeff_v : (((pdSet v).filter fun E => rowCounts E = lehmerFinsupp v).card : ℤ) = 1 := by
    rw [← zz09, zz0n]
  change (((pdSet w').filter fun D => rowCounts D = m).card : ℤ) ≤ 1
  omega

private lemma pd_step_S1_coeff {n p d r : ℕ} (u₀ : Equiv.Perm (Fin n))
    (hu₀ : ∀ j : Fin n, p < j.val → u₀ j = j)
    (hu₀_leh_tail : ∀ j : Fin n, p ≤ j.val → lehmer u₀ j = 0)
    (hr : r = p + (d + 1)) (hd0 : d ≠ 0) (hrn : r < n) :
    let v := u₀ * (cyc n (p + 1) d)⁻¹
    let A' := (Finset.univ : Finset (Fin n)).filter fun j => p ≤ j.val ∧ j.val < r - 1
    (schubert v).coeff (lehmerFinsupp u₀ + setExp A') = 1 := by
  intro v A'
  have hv_poly : schubert v = schubert u₀ * elementary n r d := by
    have h1 := zz1e (inversions u₀ + (r - 1 - p)) r u₀ (by omega) hrn hu₀ rfl
    have hd_eq : r - 1 - p = d := by omega
    rw [hd_eq] at h1; exact h1
  rw [hv_poly, MvPolynomial.coeff_mul]
  have hA'_card : A'.card = d := by
    have hbij : A'.card = (Finset.range d).card := by
      refine Finset.card_bij (fun x _ => x.val - p) ?_ ?_ ?_
      · intro x hx; simp [A'] at hx ⊢; omega
      · intro a ha b hb heq; simp [A'] at ha hb; exact Fin.ext (by omega)
      · intro k hk; simp at hk; exact ⟨⟨p + k, by omega⟩, by simp [A']; omega, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hA'_mem : A' ∈ ((Finset.univ : Finset (Fin n)).filter fun i => i.val < r).powersetCard d := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => by simp [A'] at hx ⊢; omega, hA'_card⟩
  rw [Finset.sum_eq_single (lehmerFinsupp u₀, setExp A')]
  · rw [zz0n, zz0t, if_pos ⟨A', hA'_mem, rfl⟩, one_mul]
  · intro ⟨e₁, e₂⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem; dsimp only at hmem
    by_contra hmul0
    have he1_supp : e₁ ∈ (schubert u₀).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul0)
    have he2_supp : e₂ ∈ (elementary n r d).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul0)
    have he1_tail : ∀ j : Fin n, p ≤ j.val → e₁ j = 0 := by
      intro j hjp
      rw [MvPolynomial.mem_support_iff, zz09] at he1_supp
      obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet u₀).filter fun D => rowCounts D = e₁).card)
      simp only [Finset.mem_filter] at hD₀
      rw [← hD₀.2, zz0k, Finset.card_eq_zero]
      ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hcD hcj; have := zz0z hD₀.1 hu₀_leh_tail c hcD; rw [hcj] at this; omega
    have he2_spec := zz0g he2_supp
    have he2_on_A' : ∀ j ∈ A', e₂ j = 1 := by
      intro j hjA'
      have hj := (Finset.mem_filter.mp hjA').2
      have hsumj := congrFun (congrArg DFunLike.coe hmem) j
      simp only [Finsupp.add_apply, zz0a, zz0r, hu₀_leh_tail j hj.1,
        zero_add, he1_tail j hj.1, if_pos hjA'] at hsumj
      exact hsumj
    have he2_off_A' : ∀ j : Fin n, j ∉ A' → e₂ j = 0 := by
      intro j hjnot
      by_contra hpos
      have hsum_ge : A'.card + 1 ≤ ∑ i : Fin n, e₂ i := by
        have hsub : insert j A' ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin n => e₂ i) hsub
        rw [Finset.sum_insert hjnot] at hle
        have hsumA' : ∑ i ∈ A', e₂ i = A'.card := by
          have : ∑ i ∈ A', e₂ i = ∑ _i ∈ A', 1 := Finset.sum_congr rfl fun x hx => he2_on_A' x hx
          rw [this, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      omega
    have he2_eq : e₂ = setExp A' := by
      ext j; rw [zz0r]
      by_cases hj : j ∈ A'
      · rw [if_pos hj, he2_on_A' j hj]
      · rw [if_neg hj, he2_off_A' j hj]
    subst he2_eq
    have he1_eq : e₁ = lehmerFinsupp u₀ := add_right_cancel hmem
    exact hne (Prod.ext he1_eq rfl)
  · intro hnot
    rw [Finset.mem_antidiagonal] at hnot
    exact absurd rfl hnot

private lemma pd_step_perm_comm {n p d r t : ℕ} (u₀ : Equiv.Perm (Fin n))
    (ht : t + 1 < n) (hr : r = p + (d + 1)) (hd0 : d ≠ 0) (hrt : r + 1 ≤ t) :
    (u₀ * (cyc n (p + 1) d)⁻¹ * adjSwap t ht) * adjSwap (r - 1) (by omega) =
      (u₀ * (cyc n (p + 1) (d - 1))⁻¹) * adjSwap t ht := by
  have hcomm : adjSwap t ht * adjSwap (r - 1) (by omega) = adjSwap (r - 1) (by omega) * adjSwap t ht := by
    ext x; simp only [Equiv.Perm.mul_apply]
    by_cases h1 : x.val = r - 1
    · rw [show x = ⟨r - 1, by omega⟩ from Fin.ext h1, zz02,
          zz00 t ht (by dsimp; omega) (by dsimp; omega),
          zz00 t ht (by dsimp; omega) (by dsimp; omega), zz02]
    · by_cases h2 : x.val = r
      · have hx : x = ⟨(r - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx, zz01,
            zz00 t ht (by dsimp; omega) (by dsimp; omega),
            zz00 t ht (by dsimp; omega) (by dsimp; omega), zz01]
      · rw [zz00 (r - 1) (by omega) h1 (by omega)]
        have hst1 : (adjSwap t ht x).val ≠ r - 1 := by
          by_cases h3 : x.val = t
          · rw [show x = ⟨t, Nat.lt_of_succ_lt ht⟩ from Fin.ext h3, zz02]; dsimp; omega
          · by_cases h4 : x.val = t + 1
            · rw [show x = ⟨t + 1, ht⟩ from Fin.ext h4, zz01]; dsimp; omega
            · rw [zz00 t ht h3 h4]; exact h1
        have hst2 : (adjSwap t ht x).val ≠ (r - 1) + 1 := by
          by_cases h3 : x.val = t
          · rw [show x = ⟨t, Nat.lt_of_succ_lt ht⟩ from Fin.ext h3, zz02]; dsimp; omega
          · by_cases h4 : x.val = t + 1
            · rw [show x = ⟨t + 1, ht⟩ from Fin.ext h4, zz01]; dsimp; omega
            · rw [zz00 t ht h3 h4]; omega
        rw [zz00 (r - 1) (by omega) hst1 hst2]
  have hcyc_s : (cyc n (p + 1) d)⁻¹ * adjSwap (r - 1) (by omega) = (cyc n (p + 1) (d - 1))⁻¹ := by
    have hdeq : d = (d - 1) + 1 := by omega
    have h1 : cyc n (p + 1) d = adjSwap (r - 1) (by omega) * cyc n (p + 1) (d - 1) := by
      conv_lhs => rw [hdeq]
      simp only [cyc, zz17, zz07]
      have hpeq : p + 1 + (d - 1) = r - 1 := by omega
      rw [hpeq, dif_pos (show (r - 1) + 1 < n by omega)]
    rw [h1, mul_inv_rev]
    have hs : (adjSwap (n := n) (r - 1) (by omega))⁻¹ = adjSwap (r - 1) (by omega) := Equiv.symm_swap _ _
    rw [hs, mul_assoc, adjSwap_sq, mul_one]
  calc
    (u₀ * (cyc n (p + 1) d)⁻¹ * adjSwap t ht) * adjSwap (r - 1) (by omega)
        = u₀ * (cyc n (p + 1) d)⁻¹ * (adjSwap t ht * adjSwap (r - 1) (by omega)) := by simp only [mul_assoc]
    _ = u₀ * ((cyc n (p + 1) d)⁻¹ * adjSwap (r - 1) (by omega)) * adjSwap t ht := by rw [hcomm]; simp only [mul_assoc]
    _ = (u₀ * (cyc n (p + 1) (d - 1))⁻¹) * adjSwap t ht := by rw [hcyc_s]

private lemma pd_filter_fixed_col_card_le {n r a : ℕ} (hr : r < n) (ha : a + 1 < n) (hra : r ≤ a)
    (w : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) (hmr : m ⟨r, hr⟩ = 1)
    (hm_gt : ∀ j : Fin n, r < j.val → m j = 0) :
    (((pdSet w).filter fun D => rowCounts D = m).filter fun D =>
        ((⟨r, hr⟩ : Fin n), (⟨a - r, by omega⟩ : Fin n)) ∈ D).card ≤
      ((pdSet (w * adjSwap a ha)).filter fun E => rowCounts E = m - Finsupp.single ⟨r, hr⟩ 1).card := by
  refine Finset.card_le_card_of_injOn (fun D => D.filter fun c => c.1 ≠ ⟨r, hr⟩) ?_ ?_
  · intro D hD
    have hDf := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
    rcases zz0h hr hmr hm_gt hDf.1 with ⟨a', ha', _, _, hrow, hD'⟩
    have haeq : a' = a := by
      have h1 : ((⟨r, hr⟩ : Fin n), (⟨a - r, by omega⟩ : Fin n)) ∈ D.filter fun c => c.1 = ⟨r, hr⟩ :=
        Finset.mem_filter.mpr ⟨hDf.2, rfl⟩
      rw [hrow, Finset.mem_singleton] at h1
      have := congrArg Fin.val (Prod.mk.inj h1).2; dsimp at this; omega
    subst haeq
    exact hD'
  · intro D₁ hD₁ D₂ hD₂ heq
    have hD₁f := Finset.mem_filter.mp (Finset.mem_coe.mp hD₁)
    have hD₂f := Finset.mem_filter.mp (Finset.mem_coe.mp hD₂)
    rcases zz0h hr hmr hm_gt hD₁f.1 with ⟨a₁, _, _, _, hrow₁, _⟩
    rcases zz0h hr hmr hm_gt hD₂f.1 with ⟨a₂, _, _, _, hrow₂, _⟩
    have ha₁ : a₁ = a := by
      have h1 : ((⟨r, hr⟩ : Fin n), (⟨a - r, by omega⟩ : Fin n)) ∈ D₁.filter fun c => c.1 = ⟨r, hr⟩ :=
        Finset.mem_filter.mpr ⟨hD₁f.2, rfl⟩
      rw [hrow₁, Finset.mem_singleton] at h1
      have := congrArg Fin.val (Prod.mk.inj h1).2; dsimp at this; omega
    have ha₂ : a₂ = a := by
      have h2 : ((⟨r, hr⟩ : Fin n), (⟨a - r, by omega⟩ : Fin n)) ∈ D₂.filter fun c => c.1 = ⟨r, hr⟩ :=
        Finset.mem_filter.mpr ⟨hD₂f.2, rfl⟩
      rw [hrow₂, Finset.mem_singleton] at h2
      have := congrArg Fin.val (Prod.mk.inj h2).2; dsimp at this; omega
    subst ha₁; subst ha₂
    ext c
    by_cases hc : c.1 = ⟨r, hr⟩
    · have hm1 : c ∈ D₁ ↔ c ∈ D₁.filter fun x => x.1 = ⟨r, hr⟩ := by simp [hc]
      have hm2 : c ∈ D₂ ↔ c ∈ D₂.filter fun x => x.1 = ⟨r, hr⟩ := by simp [hc]
      rw [hm1, hm2, hrow₁, hrow₂]
    · have h := Finset.ext_iff.mp heq c
      simpa [Finset.mem_filter, hc] using h

private lemma pd_step_card_le {n p : ℕ} (u₀ : Equiv.Perm (Fin n))
    (hu₀ : ∀ j : Fin n, p < j.val → u₀ j = j) :
    ∀ (d r t : ℕ) (ht : t + 1 < n),
      r = p + d → 1 ≤ d → r + 1 ≤ t →
      let v := u₀ * (cyc n (p + 1) (d - 1))⁻¹
      let A := (Finset.univ : Finset (Fin n)).filter fun j => p ≤ j.val ∧ j.val < r
      (schubert (v * adjSwap t ht)).coeff (lehmerFinsupp u₀ + setExp A) ≤ (d : ℤ) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ h1; omega
  | succ d ih =>
    intro r t ht hr _ hrt v A
    have hpn : p < n := by omega
    have hrn : r < n := by omega
    have hu₀_le : ∀ x : Fin n, x.val ≤ p → (u₀ x).val ≤ p := by
      intro x hxp; by_contra hgt
      have hfix := hu₀ (u₀ x) (by omega)
      have : u₀ x = x := u₀.injective hfix; rw [this] at hgt; omega
    have hu₀_leh_tail : ∀ j : Fin n, p ≤ j.val → lehmer u₀ j = 0 := by
      intro j hjp; unfold lehmer; rw [Finset.card_eq_zero]; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hjx hux
      have hxp : p < x.val := by have : j.val < x.val := hjx; omega
      rw [hu₀ x hxp] at hux
      by_cases hjp' : j.val = p
      · have := hu₀_le j (by omega); have : (u₀ j).val > x.val := hux; omega
      · rw [hu₀ j (by omega)] at hux; exact lt_asymm hjx hux
    by_cases hd0 : d = 0
    · subst hd0
      have hv_eq : v = u₀ := by simp [v, cyc, descList, swapListProd]
      have hA_eq : setExp A = Finsupp.single ⟨p, hpn⟩ 1 := by
        have hAs : A = {⟨p, hpn⟩} := by
          ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hAs]; simp [setExp]
      rw [hv_eq, hA_eq]
      exact pd_step_card_le_one hpn (by omega) ht u₀ hu₀_leh_tail
    · have hrm1 : r - 1 < n := by omega
      let r1 : Fin n := ⟨r - 1, hrm1⟩
      let w' := v * adjSwap t ht
      let m := lehmerFinsupp u₀ + setExp A
      have hm_r1 : m r1 = 1 := by
        simp only [m, Finsupp.add_apply, zz0a, zz0r,
          hu₀_leh_tail r1 (by dsimp [r1]; omega), zero_add, A, Finset.mem_filter, Finset.mem_univ,
          true_and, r1]
        rw [if_pos (by omega)]
      have hm_gt : ∀ j : Fin n, r - 1 < j.val → m j = 0 := by
        intro j hj
        simp only [m, Finsupp.add_apply, zz0a, zz0r,
          hu₀_leh_tail j (by omega), zero_add, A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [if_neg (by omega)]
      have hv_apply : ∀ x : Fin n, (v x).val =
          if x.val ≤ p then (u₀ x).val
          else if x.val < r then x.val + 1
          else if x.val = r then p + 1
          else x.val := by
        intro x
        show (u₀ ((cyc n (p + 1) d)⁻¹ x)).val = _
        have hc := zz0s (n := n) (r := p + 1) (t := d) (by omega) x
        have hpd : p + 1 + d = r := by omega
        rw [hpd] at hc
        by_cases h1 : x.val ≤ p
        · have hx : (cyc n (p + 1) d)⁻¹ x = x := Fin.ext (by rw [hc, if_pos (by omega)])
          rw [hx, if_pos h1]
        · rw [if_neg h1]
          have hgt : p < ((cyc n (p + 1) d)⁻¹ x).val := by rw [hc]; split_ifs <;> omega
          rw [hu₀ _ hgt, hc, if_neg (by omega)]
      have hdesc_two : ∀ (a : ℕ) (ha : a + 1 < n), r - 1 ≤ a →
          w' ⟨a + 1, ha⟩ < w' ⟨a, Nat.lt_of_succ_lt ha⟩ → a = t ∨ a = r - 1 := by
        intro a ha hra hlt
        by_contra hnot
        push Not at hnot
        have hs : ∀ x : Fin n, (adjSwap t ht x).val =
            if x.val = t then t + 1 else if x.val = t + 1 then t else x.val := by
          intro x
          by_cases h1 : x.val = t
          · rw [if_pos h1, show x = ⟨t, Nat.lt_of_succ_lt ht⟩ from Fin.ext h1, zz02]
          · by_cases h2 : x.val = t + 1
            · rw [if_neg h1, if_pos h2, show x = ⟨t + 1, ht⟩ from Fin.ext h2, zz01]
            · rw [if_neg h1, if_neg h2, zz00 t ht h1 h2]
        have hltv : (w' ⟨a + 1, ha⟩).val < (w' ⟨a, Nat.lt_of_succ_lt ha⟩).val := hlt
        change (v (adjSwap t ht ⟨a + 1, ha⟩)).val < (v (adjSwap t ht ⟨a, Nat.lt_of_succ_lt ha⟩)).val at hltv
        let x := adjSwap t ht ⟨a, Nat.lt_of_succ_lt ha⟩
        let y := adjSwap t ht ⟨a + 1, ha⟩
        have hxy : r ≤ x.val ∧ x.val < y.val := by
          have hx : x.val = if a = t then t + 1 else if a = t + 1 then t else a := hs ⟨a, Nat.lt_of_succ_lt ha⟩
          have hy : y.val = if a + 1 = t then t + 1 else if a + 1 = t + 1 then t else a + 1 := hs ⟨a + 1, ha⟩
          split_ifs at hx hy <;> omega
        have hvx : (v x).val ≤ x.val := by
          rw [hv_apply, if_neg (by omega), if_neg (by omega)]; split_ifs <;> omega
        have hvy : (v y).val = y.val := by
          rw [hv_apply, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        change (v y).val < (v x).val at hltv
        omega
      let S := (pdSet w').filter fun D => rowCounts D = m
      let S1 := S.filter fun D => (r1, ⟨t - (r - 1), by omega⟩) ∈ D
      let S2 := S.filter fun D => (r1, ⟨0, by omega⟩) ∈ D
      have hS_sub : S ⊆ S1 ∪ S2 := by
        intro D hD
        rcases zz0h hrm1 hm_r1 hm_gt hD with ⟨a, ha, hra, hdesc, hrow, _⟩
        have hc_mem : (r1, ⟨a - (r - 1), by omega⟩) ∈ D := by
          have : (r1, ⟨a - (r - 1), by omega⟩) ∈ D.filter fun c => c.1 = r1 := by dsimp only [r1]; rw [hrow]; simp
          exact (Finset.mem_filter.mp this).1
        rcases hdesc_two a ha hra hdesc with rfl | rfl
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hD, hc_mem⟩))
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hD, ?_⟩))
          simpa only [Nat.sub_self] using hc_mem
      let A' := (Finset.univ : Finset (Fin n)).filter fun j => p ≤ j.val ∧ j.val < r - 1
      have hm_sub : m - Finsupp.single r1 1 = lehmerFinsupp u₀ + setExp A' := by
        ext i
        simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, zz0r,
          A, A', Finset.mem_filter, Finset.mem_univ, true_and, r1]
        by_cases hi : (⟨r - 1, hrm1⟩ : Fin n) = i
        · subst hi
          dsimp only
          split_ifs <;> omega
        · have hne : i.val ≠ r - 1 := fun h => hi (Fin.ext h.symm)
          rw [if_neg hi]; split_ifs <;> omega
      have hS1_le : (S1.card : ℤ) ≤ 1 := by
        have hcard1 := pd_filter_fixed_col_card_le hrm1 ht (by omega) w' m hm_r1 hm_gt
        change S1.card ≤ _ at hcard1
        rw [show w' * adjSwap t ht = v by simp [w', mul_assoc, adjSwap_sq], hm_sub] at hcard1
        have hcoeff_v : (schubert v).coeff (lehmerFinsupp u₀ + setExp A') = 1 :=
          pd_step_S1_coeff u₀ hu₀ hu₀_leh_tail hr hd0 hrn
        rw [zz09] at hcoeff_v
        omega
      have hS2_le : (S2.card : ℤ) ≤ d := by
        have hstep_perm : w' * adjSwap (r - 1) (by omega) =
            (u₀ * (cyc n (p + 1) (d - 1))⁻¹) * adjSwap t ht :=
          pd_step_perm_comm u₀ ht hr hd0 hrt
        have hcard2 := pd_filter_fixed_col_card_le hrm1 (by omega : (r - 1) + 1 < n) le_rfl w' m hm_r1 hm_gt
        have hS2_eq : S2 = S.filter fun D => (r1, ⟨(r - 1) - (r - 1), by omega⟩) ∈ D := by
          simp only [S2, Nat.sub_self]
        rw [← hS2_eq, hstep_perm, hm_sub] at hcard2
        have hIH := ih (r - 1) t ht (by omega) (by omega) (by omega)
        dsimp only at hIH
        rw [zz09] at hIH
        exact le_trans (Int.ofNat_le.mpr hcard2) hIH
      rw [zz09]
      have hcard_S : S.card ≤ S1.card + S2.card :=
        (Finset.card_le_card hS_sub).trans (Finset.card_union_le S1 S2)
      change (S.card : ℤ) ≤ ((d + 1 : ℕ) : ℤ)
      push_cast; omega

/-! ### Modular Direction-2 helpers (`pd_strip_last_row_km1`, Subcases B1/B2a/B2b) -/

private lemma pd_strip_last_row_km1 {n : ℕ} (u : Equiv.Perm (Fin n)) (rmax : Fin n)
    (htail_r : ∀ j : Fin n, rmax.val < j.val → lehmer u j = 0)
    (hk2 : 2 ≤ lehmer u rmax)
    (hrk_lt : rmax.val + lehmer u rmax < n)
    (m₀ : Fin n →₀ ℕ) (hm₀r : m₀ rmax = 0) :
    let k := lehmer u rmax
    let v := u * (cyc n rmax.val k)⁻¹
    (schubert u).coeff (m₀ + Finsupp.single rmax (k - 1)) ≤
      (schubert (v * adjSwap (rmax.val + k - 1) (by omega))).coeff m₀ := by
  intro k v
  classical
  let M := rmax.val + 1
  have hrm_eq : (⟨rmax.val, rmax.isLt⟩ : Fin n) = rmax := Fin.eta rmax rmax.isLt
  have htail : ∀ j : Fin n, M ≤ j.val → lehmer u j = 0 := fun j hj => htail_r j (by omega)
  have hv_spec := zz1k rmax.isLt u htail_r
  have hv_leh_tail : ∀ j : Fin n, rmax.val ≤ j.val → lehmer v j = 0 := by
    simpa [v, k, hrm_eq] using hv_spec.2.2.1
  have hv_inv : inversions u = inversions v + k := by
    simpa [v, k, hrm_eq] using hv_spec.2.2.2
  have ht_lt : (rmax.val + k - 1) + 1 < n := by omega
  have hu_step : u * (cyc n rmax.val (k - 1))⁻¹ = v * adjSwap (rmax.val + k - 1) ht_lt := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hcyc_s : cyc n rmax.val k = adjSwap (rmax.val + k - 1) ht_lt * cyc n rmax.val (k - 1) := by
      conv_lhs => rw [hk_eq]
      simp only [cyc, zz17, zz07]
      have heq : rmax.val + (k - 1) = rmax.val + k - 1 := by omega
      rw [heq, dif_pos ht_lt]
    calc
      u * (cyc n rmax.val (k - 1))⁻¹
          = (v * cyc n rmax.val k) * (cyc n rmax.val (k - 1))⁻¹ := by simp [v]
      _ = v * (adjSwap (rmax.val + k - 1) ht_lt * (cyc n rmax.val (k - 1) * (cyc n rmax.val (k - 1))⁻¹)) := by
          rw [hcyc_s]; simp only [mul_assoc]
      _ = v * adjSwap (rmax.val + k - 1) ht_lt := by rw [mul_inv_cancel, mul_one]
  rw [zz09, zz09]
  have hle_card : ((pdSet u).filter fun D => rowCounts D = m₀ + Finsupp.single rmax (k - 1)).card ≤
      ((pdSet (v * adjSwap (rmax.val + k - 1) ht_lt)).filter fun E => rowCounts E = m₀).card := by
    refine Finset.card_le_card_of_injOn (fun D => D.filter fun c => c.1 ≠ rmax) ?_ ?_
    · intro D hD
      simp only [Finset.mem_coe, Finset.mem_filter] at hD
      rcases hD with ⟨hDpd, hDrc⟩
      have hDsub : D ⊆ staircase n := Finset.mem_powerset.mp (Finset.mem_filter.mp hDpd).1
      have hDr : rowCounts D rmax = k - 1 := by
        have := congrFun (congrArg DFunLike.coe hDrc) rmax
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hm₀r, zero_add] at this; exact this
      rcases zz0v rmax.isLt hDpd htail_r with ⟨_, hprodR, _, _⟩
      rw [hrm_eq, hDr] at hprodR
      have hD_tail : ∀ c ∈ D, c.1.val < M := zz0z hDpd htail
      let D' := D.filter fun c => c.1 ≠ rmax
      let rowR := D.filter fun c => c.1 = rmax
      have hdisj : Disjoint D' rowR := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        exact (Finset.mem_filter.mp hc1).2 (Finset.mem_filter.mp hc2).2
      have hunion : D = D' ∪ rowR := by
        ext c; simp only [D', rowR, Finset.mem_union, Finset.mem_filter]
        by_cases h : c.1 = rmax <;> simp [h]
      have hrowR_card : rowR.card = k - 1 := by rw [← zz0k, hDr]
      have hrowR_rc : rowCounts rowR = Finsupp.single rmax (k - 1) := by
        ext i; rw [zz0k, Finsupp.single_apply]
        by_cases hi : rmax = i
        · subst hi; rw [if_pos rfl]
          have : rowR.filter (fun c => c.1 = rmax) = rowR := by
            rw [Finset.filter_eq_self]; intro c hc; exact (Finset.mem_filter.mp hc).2
          rw [this, hrowR_card]
        · rw [if_neg hi, Finset.card_eq_zero]; ext c
          simp only [rowR, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc1 hc2; exact hi (hc1.2.symm.trans hc2)
      have hD'_rc : rowCounts D' = m₀ := by
        have hrc_u : rowCounts D = rowCounts D' + rowCounts rowR := by
          conv_lhs => rw [hunion]
          unfold rowCounts; exact Finset.sum_union hdisj
        rw [hDrc, hrowR_rc] at hrc_u; exact add_right_cancel hrc_u.symm
      have hv_lt_swap : v ⟨rmax.val + k - 1, Nat.lt_of_succ_lt ht_lt⟩ <
          v ⟨(rmax.val + k - 1) + 1, ht_lt⟩ := by
        by_contra hle
        have hgt : v ⟨(rmax.val + k - 1) + 1, ht_lt⟩ < v ⟨rmax.val + k - 1, Nat.lt_of_succ_lt ht_lt⟩ :=
          lt_of_le_of_ne (not_lt.mp hle) (fun h => by have := congrArg Fin.val (v.injective h); dsimp at this; omega)
        have h0 := hv_leh_tail ⟨rmax.val + k - 1, Nat.lt_of_succ_lt ht_lt⟩ (by dsimp; omega)
        unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
        have hm : (⟨(rmax.val + k - 1) + 1, ht_lt⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter
            fun j => (⟨rmax.val + k - 1, Nat.lt_of_succ_lt ht_lt⟩ : Fin n) < j ∧
              v j < v ⟨rmax.val + k - 1, Nat.lt_of_succ_lt ht_lt⟩ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.lt_def.mpr (by dsimp; omega), hgt⟩
        rw [h0] at hm; exact Finset.notMem_empty _ hm
      have hinv_target : inversions (v * adjSwap (rmax.val + k - 1) ht_lt) = inversions v + 1 :=
        zz0o v (rmax.val + k - 1) ht_lt hv_lt_swap
      have hD'_card : D'.card = inversions (v * adjSwap (rmax.val + k - 1) ht_lt) := by
        have hc : D.card = D'.card + rowR.card := by conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hdisj
        have hDc : D.card = inversions u := (Finset.mem_filter.mp hDpd).2.1
        omega
      have hD'_prod : (((readingOrder n).filter (· ∈ D')).map cellSwap).prod =
          v * adjSwap (rmax.val + k - 1) ht_lt := by
        rw [← hu_step, zz05]
        have hsplit : List.finRange n = (List.finRange n).take rmax.val ++ (List.finRange n).drop rmax.val :=
          (List.take_append_drop rmax.val (List.finRange n)).symm
        rw [hsplit, zz0p]
        have htake_eq : rowsProd D' ((List.finRange n).take rmax.val) =
            rowsProd D ((List.finRange n).take rmax.val) := by
          unfold rowsProd; congr 1
          refine List.map_congr_left fun i hi => ?_
          rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
          have hidx_lt : idx < rmax.val := by have : idx < ((List.finRange n).take rmax.val).length := hidx; simp at this; omega
          unfold rowProd; congr 2
          refine List.filter_congr fun c hc => ?_
          simp only [rowCells, List.mem_map] at hc; rcases hc with ⟨j, _, rfl⟩
          have hne : (⟨idx, by omega⟩ : Fin n) ≠ rmax := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [D', Finset.mem_filter, List.getElem_take, List.getElem_finRange]
          exact decide_eq_decide.mpr ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
        have hdrop_one : rowsProd D' ((List.finRange n).drop rmax.val) = 1 := by
          have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, rmax.val ≤ x.val) → rowsProd D' rs = 1 := by
            intro rs hrs
            induction rs with
            | nil => rfl
            | cons x rest ih =>
              rw [zz0d, ih (fun y hy => hrs y (by simp [hy])), mul_one]
              have hx := hrs x (by simp)
              have hf : (rowCells n x).filter (· ∈ D') = [] := by
                rw [List.filter_eq_nil_iff]
                intro c hc; simp only [rowCells, List.mem_map] at hc
                rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq, D', Finset.mem_filter]
                rintro ⟨hcD, hne⟩; have := hD_tail (x, j) hcD
                exact hne (Fin.ext (by dsimp at this; omega))
              simp [rowProd, hf]
          apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
        rw [htake_eq, hdrop_one, mul_one]
        have hu_split : u = rowsProd D ((List.finRange n).take rmax.val) * cyc n rmax.val (k - 1) := by
          have hu0 : u = rowsProd D ((List.finRange n).take rmax.val) * rowsProd D ((List.finRange n).drop rmax.val) := by
            rw [← zz0p, ← hsplit, ← zz05]
            exact (Finset.mem_filter.mp hDpd).2.2.symm
          have hdrop : (List.finRange n).drop rmax.val = rmax :: (List.finRange n).drop M := by
            apply List.ext_getElem
            · simp [M]; omega
            · intro idx _ _
              cases idx with
              | zero => simp [hrm_eq]
              | succ idx =>
                simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
                exact Fin.ext (by simp only [Fin.val_cast, M]; omega)
          have hrest_one : rowsProd D ((List.finRange n).drop M) = 1 := by
            have haux : ∀ rs : List (Fin n), (∀ x ∈ rs, M ≤ x.val) → rowsProd D rs = 1 := by
              intro rs hrs
              induction rs with
              | nil => rfl
              | cons x rest ih =>
                rw [zz0d, ih (fun y hy => hrs y (by simp [hy])), mul_one]
                have hx := hrs x (by simp)
                have hf : (rowCells n x).filter (· ∈ D) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro c hc; simp only [rowCells, List.mem_map] at hc
                  rcases hc with ⟨j, _, rfl⟩; simp only [decide_eq_true_eq]
                  intro hcD; have := hD_tail (x, j) hcD; dsimp at this; omega
                simp [rowProd, hf]
            apply haux; intro x hx; rcases List.getElem_of_mem hx with ⟨idx, _, rfl⟩; simp
          rw [hu0, hdrop, zz0d, hrest_one, mul_one, hprodR]
        rw [hu_split, mul_inv_cancel_right]
      change D' ∈ (pdSet (v * adjSwap (rmax.val + k - 1) ht_lt)).filter fun E => rowCounts E = m₀
      simp only [Finset.mem_filter, pdSet, Finset.mem_powerset]
      exact ⟨⟨(Finset.filter_subset _ D).trans hDsub, hD'_card, hD'_prod⟩, hD'_rc⟩
    · intro D₁ hD₁ D₂ hD₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hD₁ hD₂
      have h1r : rowCounts D₁ rmax = k - 1 := by
        have := congrFun (congrArg DFunLike.coe hD₁.2) rmax
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hm₀r, zero_add] at this; exact this
      have h2r : rowCounts D₂ rmax = k - 1 := by
        have := congrFun (congrArg DFunLike.coe hD₂.2) rmax
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hm₀r, zero_add] at this; exact this
      have hm1 := (zz0v rmax.isLt hD₁.1 htail_r).2.2.2
      have hm2 := (zz0v rmax.isLt hD₂.1 htail_r).2.2.2
      rw [hrm_eq, h1r] at hm1; rw [hrm_eq, h2r] at hm2
      ext ⟨i, j⟩
      by_cases hi : i = rmax
      · subst hi; rw [hm1 j, hm2 j]
      · have h := Finset.ext_iff.mp heq (i, j)
        simpa [Finset.mem_filter, hi] using h
  exact Int.ofNat_le.mpr hle_card

private lemma subcase_B1_cond2_d1 {n : ℕ} (hn0 : 0 < n)
    (u v : Equiv.Perm (Fin n)) (rmax pfin i : Fin n)
    (hMn : rmax.val + 1 < n) (hk1 : lehmer u rmax = 1)
    (hv_def : v = u * (cyc n rmax.val (lehmer u rmax))⁻¹)
    (hv_leh_pref : ∀ x : Fin n, x.val < rmax.val → lehmer v x = lehmer u x)
    (hv_leh_tail : ∀ x : Fin n, rmax.val ≤ x.val → lehmer v x = 0)
    (hp_eq : pfin.val + 1 = rmax.val) (hp0_v : lehmer v pfin = 0)
    (hav_v : AvoidsFour v)
    (L : List (ℕ × ℕ)) (hLbd : ∀ a ∈ L, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n)
    (hLprod : schubert u = (L.map fun a => elementary n a.1 a.2).prod)
    (L_M L_lt L_gt L_v : List (ℕ × ℕ))
    (hLM_def : L_M = L.filter fun a => decide (a.1 = rmax.val + 1))
    (hLlt_def : L_lt = L.filter fun a => !decide (a.1 = rmax.val + 1))
    (hLgt_def : L_gt = L_M.filter fun a => decide (2 ≤ a.2))
    (hLv_def : L_v = L_lt ++ L_gt.map fun a => (rmax.val, a.2 - 1))
    (hLM_len : L_M.length = 1) (hLM_lt : ∀ a ∈ L_M, a.2 < rmax.val + 1)
    (hLv_bd : ∀ a ∈ L_v, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n)
    (hLv_prod : schubert v = (L_v.map fun a => elementary n a.1 a.2).prod)
    (hi_lt : i.val < rmax.val) :
    i.val + lehmer u i < rmax.val := by
  let M := rmax.val + 1
  have hv_tail_p : ∀ x : Fin n, pfin.val ≤ x.val → lehmer v x = 0 := by
    intro x hxp
    by_cases hxr : x.val < rmax.val
    · rw [show x = pfin from Fin.ext (by omega), hp0_v]
    · exact hv_leh_tail x (by omega)
  have hLgt_empty : L_gt = [] := by
    by_contra hne
    obtain ⟨b, rest, hgt_eq⟩ := List.exists_cons_of_ne_nil hne
    have hb_in : b ∈ L_gt := by rw [hgt_eq]; simp
    have hbM : b ∈ L_M := by rw [hLgt_def] at hb_in; exact (List.mem_filter.mp hb_in).1
    have hb2 : 2 ≤ b.2 := by rw [hLgt_def] at hb_in; exact decide_eq_true_eq.mp (List.mem_filter.mp hb_in).2
    have hblt := hLM_lt b hbM
    have hmem_Lv : (rmax.val, b.2 - 1) ∈ L_v := by
      rw [hLv_def]; simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨b, hb_in, rfl⟩
    rcases List.append_of_mem hmem_Lv with ⟨pr, sf, hLv_sp⟩
    have hnn_pr := (zz03 hn0 pr (fun x hx => hLv_bd x (by rw [hLv_sp]; simp [hx]))).1
    have hnn_sf := (zz03 hn0 sf (fun x hx => hLv_bd x (by rw [hLv_sp]; simp [hx]))).1
    obtain ⟨epr, hepr, _⟩ := (zz03 hn0 pr (fun x hx => hLv_bd x (by rw [hLv_sp]; simp [hx]))).2.2
    obtain ⟨esf, hesf, _⟩ := (zz03 hn0 sf (fun x hx => hLv_bd x (by rw [hLv_sp]; simp [hx]))).2.2
    obtain ⟨eb, heb_c, heb_p⟩ := zz0f (n := n) (m := rmax.val) (r := b.2 - 1)
      (by omega) (by omega) (by omega) pfin (by omega)
    have hpos_pr : 0 < ((pr.map fun x => elementary n x.1 x.2).prod).coeff epr :=
      lt_of_le_of_ne (hnn_pr epr) (Ne.symm (MvPolynomial.mem_support_iff.mp hepr))
    have hpos_sf : 0 < ((sf.map fun x => elementary n x.1 x.2).prod).coeff esf :=
      lt_of_le_of_ne (hnn_sf esf) (Ne.symm (MvPolynomial.mem_support_iff.mp hesf))
    have hpos_bs : 0 < (elementary n rmax.val (b.2 - 1) * (sf.map fun x => elementary n x.1 x.2).prod).coeff (eb + esf) := by
      have h1 := zz0e (zz04 n rmax.val (b.2 - 1)) hnn_sf eb esf
      rw [heb_c, one_mul] at h1; omega
    have hpos_all : 0 < (schubert v).coeff (epr + (eb + esf)) := by
      rw [hLv_prod, hLv_sp, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      exact lt_of_lt_of_le (mul_pos hpos_pr hpos_bs)
        (zz0e hnn_pr (zz1i (zz04 n rmax.val (b.2 - 1)) hnn_sf) epr (eb + esf))
    rw [zz09] at hpos_all
    obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet v).filter fun D => rowCounts D = epr + (eb + esf)).card)
    simp only [Finset.mem_filter] at hD
    have hD_p0 : rowCounts D pfin = 0 := by
      rw [zz0k, Finset.card_eq_zero]; ext c
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hcD hcr; have := zz0z hD.1 hv_tail_p c hcD; rw [hcr] at this; omega
    have hvalp := congrFun (congrArg DFunLike.coe hD.2) pfin
    simp only [Finsupp.add_apply, heb_p] at hvalp; omega
  have hLv_eq : L_v = L_lt := by rw [hLv_def, hLgt_empty]; simp
  have hLlt_len : L_lt.length = rc v := by
    rw [← hLv_eq]; exact rc_eq_length_of_avoidsFour hn0 hav_v hLv_bd hLv_prod
  have hL_len_eq : L.length = L_lt.length + L_M.length := by
    have := zz1b (fun a => decide (a.1 = rmax.val + 1)) L
    rw [← hLM_def, ← hLlt_def] at this; omega
  have hrc_ge : rc v + 1 ≤ rc u := by
    obtain ⟨e₀, he₀_supp, he₀_0⟩ := (zz03 hn0 L hLbd).2.2
    rw [← hLprod] at he₀_supp
    have := deg0_schubert_le_rc hn0 u he₀_supp
    omega
  have hu_swap : u = v * adjSwap rmax.val hMn := by
    have hc1 : cyc n rmax.val 1 = adjSwap rmax.val hMn := by
      simp [cyc, descList, swapListProd, dif_pos hMn]
    rw [hv_def, hk1, hc1, inv_mul_cancel_right]
  have hv_mono_tail : ∀ x y : Fin n, rmax.val ≤ x.val → x < y → v x < v y := by
    intro x y hrx hxy; by_contra hle
    have hgt : v y < v x := lt_of_le_of_ne (not_lt.mp hle) (fun h => hxy.ne (v.injective h).symm)
    have h0 := hv_leh_tail x hrx; unfold lehmer at h0; rw [Finset.card_eq_zero] at h0
    have hm : y ∈ (Finset.univ : Finset (Fin n)).filter fun t => x < t ∧ v t < v x := by simp [hxy, hgt]
    rw [h0] at hm; exact Finset.notMem_empty _ hm
  have hv_lt_rmax : ∀ x : Fin n, x.val < rmax.val → v x < v rmax := by
    intro x hxr
    by_contra hle
    have hgt : v rmax < v x := lt_of_le_of_ne (not_lt.mp hle) (fun h => by have := congrArg Fin.val (v.injective h); omega)
    let Su := (Finset.univ : Finset (Fin n)).filter fun q => ∃ t : Fin n, t < q ∧ u q < u t
    let Sv := (Finset.univ : Finset (Fin n)).filter fun q => ∃ t : Fin n, t < q ∧ v q < v t
    have hs_rmax : adjSwap rmax.val hMn rmax = ⟨M, hMn⟩ :=
      Fin.ext (congrArg Fin.val (zz02 (n := n) rmax.val hMn))
    have hs_M : adjSwap rmax.val hMn ⟨M, hMn⟩ = rmax :=
      Fin.ext (congrArg Fin.val (zz01 (n := n) rmax.val hMn))
    have hs_ne : ∀ q : Fin n, q.val ≠ rmax.val → q.val ≠ M → adjSwap rmax.val hMn q = q :=
      fun q h1 h2 => zz00 rmax.val hMn h1 h2
    have hsame_other : ∀ q : Fin n, q ≠ rmax → q ≠ ⟨M, hMn⟩ → (q ∈ Su ↔ q ∈ Sv) := by
      intro q hq1 hq2
      have hq1' : q.val ≠ rmax.val := fun h => hq1 (Fin.ext h)
      have hq2' : q.val ≠ M := fun h => hq2 (Fin.ext h)
      simp only [Su, Sv, Finset.mem_filter, Finset.mem_univ, true_and, hu_swap, Equiv.Perm.mul_apply, hs_ne q hq1' hq2']
      by_cases hqlt : q.val < rmax.val
      · constructor <;> rintro ⟨t, htq, hlt⟩ <;>
          have htv : t.val < rmax.val := by have : t.val < q.val := htq; omega
        · exact ⟨t, htq, by rwa [hs_ne t (by omega) (by omega)] at hlt⟩
        · exact ⟨t, htq, by rwa [hs_ne t (by omega) (by omega)]⟩
      · have hqgt : M < q.val := by omega
        constructor
        · rintro ⟨t, htq, hlt⟩
          refine ⟨adjSwap rmax.val hMn t, Fin.lt_def.mpr ?_, hlt⟩
          by_cases h1 : t.val = rmax.val
          · rw [show t = rmax from Fin.ext h1, hs_rmax]; dsimp; omega
          · by_cases h2 : t.val = M
            · rw [show t = ⟨M, hMn⟩ from Fin.ext h2, hs_M]; omega
            · rw [hs_ne t h1 h2]; exact htq
        · rintro ⟨t, htq, hlt⟩
          refine ⟨adjSwap rmax.val hMn t, Fin.lt_def.mpr ?_, by rw [zz0q]; exact hlt⟩
          by_cases h1 : t.val = rmax.val
          · rw [show t = rmax from Fin.ext h1, hs_rmax]; dsimp; omega
          · by_cases h2 : t.val = M
            · rw [show t = ⟨M, hMn⟩ from Fin.ext h2, hs_M]; omega
            · rw [hs_ne t h1 h2]; exact htq
    have hrc_le : Su.card ≤ Sv.card := by
      by_cases hM_in : (⟨M, hMn⟩ : Fin n) ∈ Sv
      · refine Finset.card_le_card fun q hq => ?_
        by_cases hqM : q = ⟨M, hMn⟩
        · subst hqM; exact hM_in
        · by_cases hqr : q = rmax
          · subst hqr
            simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨x, Fin.lt_def.mpr hxr, hgt⟩
          · exact (hsame_other q hqr hqM).mp hq
      · have hrmax_in_Sv : rmax ∈ Sv := by
          simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, Fin.lt_def.mpr hxr, hgt⟩
        have hrmax_not_Su : rmax ∉ Su := by
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and, hu_swap,
            Equiv.Perm.mul_apply, hs_rmax, not_exists, not_and]
          intro t htr hlt
          have ht1 : t.val < rmax.val := htr
          rw [hs_ne t (by omega) (by omega)] at hlt
          apply hM_in
          simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t, Fin.lt_def.mpr (by dsimp; omega), hlt⟩
        have hsub : Su ⊆ insert ⟨M, hMn⟩ (Sv.erase rmax) := by
          intro q hq
          by_cases hqM : q = ⟨M, hMn⟩
          · subst hqM; exact Finset.mem_insert_self _ _
          · have hqr : q ≠ rmax := fun h => hrmax_not_Su (h ▸ hq)
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqr, (hsame_other q hqr hqM).mp hq⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h2 := Finset.card_erase_add_one hrmax_in_Sv
        omega
    change Sv.card + 1 ≤ Su.card at hrc_ge
    omega
  have hsub_leh : ((Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ v t < v i) ⊆
      (Finset.univ : Finset (Fin n)).filter fun t => i.val < t.val ∧ t.val < rmax.val := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    refine ⟨ht.1, ?_⟩
    by_contra hge
    have hvr_le : v rmax ≤ v t := by
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · rw [show t = rmax from Fin.ext heq.symm]
      · exact le_of_lt (hv_mono_tail rmax t le_rfl (Fin.lt_def.mpr hlt))
    exact not_lt_of_ge (le_trans (le_of_lt (hv_lt_rmax i hi_lt)) hvr_le) ht.2
  have hcard_int : ((Finset.univ : Finset (Fin n)).filter fun t => i.val < t.val ∧ t.val < rmax.val).card =
      rmax.val - 1 - i.val := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun t => i.val < t.val ∧ t.val < rmax.val).card =
        (Finset.range (rmax.val - 1 - i.val)).card := by
      refine Finset.card_bij (fun t _ => t.val - (i.val + 1)) ?_ ?_ ?_
      · intro t ht; simp at ht ⊢; omega
      · intro x hx y hy heq; simp at hx hy; exact Fin.ext (by omega)
      · intro m hm; simp at hm
        exact ⟨⟨i.val + 1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hle_i := Finset.card_le_card hsub_leh
  rw [hcard_int] at hle_i
  have hlu : lehmer u i = ((Finset.univ : Finset (Fin n)).filter fun t => i < t ∧ v t < v i).card :=
    (hv_leh_pref i hi_lt).symm
  omega

private lemma subcase_B2a_contradiction {n : ℕ} (hn0 : 0 < n)
    (u v : Equiv.Perm (Fin n)) (rmax pfin : Fin n)
    (htail_r : ∀ j : Fin n, rmax.val < j.val → lehmer u j = 0)
    (hk2 : 2 ≤ lehmer u rmax) (hrk_lt : rmax.val + lehmer u rmax < n)
    (hv_def : v = u * (cyc n rmax.val (lehmer u rmax))⁻¹)
    (hv_leh_tail : ∀ j : Fin n, rmax.val ≤ j.val → lehmer v j = 0)
    (hp_lt : pfin.val < rmax.val) (hp0_v : lehmer v pfin = 0)
    (hmid_v : ∀ q : Fin n, pfin.val < q.val → q.val < rmax.val → lehmer v q = 1)
    (hav_v : AvoidsFour v) (hvc2 : Cond2 v)
    (L L_M L_lt L_gt L_v : List (ℕ × ℕ))
    (hLbd : ∀ a ∈ L, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n)
    (hLprod : schubert u = (L.map fun a => elementary n a.1 a.2).prod)
    (hLM_def : L_M = L.filter fun a => decide (a.1 = rmax.val + 1))
    (hLlt_def : L_lt = L.filter fun a => !decide (a.1 = rmax.val + 1))
    (hLgt_def : L_gt = L_M.filter fun a => decide (2 ≤ a.2))
    (hLv_def : L_v = L_lt ++ L_gt.map fun a => (rmax.val, a.2 - 1))
    (hLM_spec : ∀ a ∈ L_M, a.1 = rmax.val + 1 ∧ 1 ≤ a.2 ∧ a.2 ≤ rmax.val + 1)
    (hLM_len : L_M.length = lehmer u rmax)
    (hprod_split : schubert u = (L_lt.map fun a => elementary n a.1 a.2).prod *
      (L_M.map fun a => elementary n a.1 a.2).prod)
    (hsch_v_eq : schubert v = (L_lt.map fun a => elementary n a.1 a.2).prod *
      (L_gt.map fun a => elementary n rmax.val (a.2 - 1)).prod)
    (hLv_bd : ∀ a ∈ L_v, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n)
    (hLv_prod : schubert v = (L_v.map fun a => elementary n a.1 a.2).prod)
    (hLgt_nil : L_gt = []) : False := by
  let M := rmax.val + 1
  let k := lehmer u rmax
  have hk2' : 2 ≤ k := hk2
  have hrk_lt' : rmax.val + k < n := hrk_lt
  let p := pfin.val
  let d := rmax.val - p
  have hLM_e1 : (L_M.map fun a => elementary n a.1 a.2).prod = (elementary n M 1) ^ k := by
    have hmap : L_M.map (fun a => elementary n a.1 a.2) = List.replicate L_M.length (elementary n M 1) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        have hidx : idx < L_M.length := by simpa using h1
        simp only [List.getElem_map, List.getElem_replicate]
        have haM : L_M[idx]'hidx ∈ L_M := List.getElem_mem hidx
        have h1m := (hLM_spec _ haM).1
        have h2m : (L_M[idx]'hidx).2 = 1 := by
          have hnot : L_M[idx]'hidx ∉ L_gt := by rw [hLgt_nil]; simp
          rw [hLgt_def] at hnot
          simp only [List.mem_filter, decide_eq_true_eq] at hnot
          have hlt2 : ¬(2 ≤ (L_M[idx]'hidx).2) := fun h2 => hnot ⟨haM, h2⟩
          have := (hLM_spec _ haM).2.1; omega
        rw [h1m, h2m]
    rw [hmap, List.prod_replicate, hLM_len]
  have hsch_u_pow : schubert u = schubert v * (elementary n M 1) ^ k := by
    rw [hprod_split, hLM_e1, hsch_v_eq, hLgt_nil, List.map_nil, List.prod_nil, mul_one]
  by_cases hd1 : d = 1
  · have hv_tail_p : ∀ j : Fin n, p ≤ j.val → lehmer v j = 0 := by
      intro j hjp
      by_cases hjr : j.val < rmax.val
      · rw [show j = pfin from Fin.ext (by omega), hp0_v]
      · exact hv_leh_tail j (by omega)
    let m₀ : Fin n →₀ ℕ := lehmerFinsupp v + Finsupp.single pfin 1
    have hupper : (schubert u).coeff (m₀ + Finsupp.single rmax (k - 1)) ≤ 1 := by
      have h0r : m₀ rmax = 0 := by
        have hne : pfin ≠ rmax := fun h => by have := congrArg Fin.val h; omega
        simp only [m₀, Finsupp.add_apply, zz0a, hv_leh_tail rmax le_rfl, zero_add,
          Finsupp.single_apply, if_neg hne]
      have h1 := pd_strip_last_row_km1 u rmax htail_r hk2 hrk_lt m₀ h0r
      dsimp only at h1; rw [← hv_def] at h1
      have h2 := pd_step_card_le_one pfin.isLt (by omega) (by omega : (rmax.val + k - 1) + 1 < n) v hv_tail_p
      have hp_eta : (⟨p, pfin.isLt⟩ : Fin n) = pfin := Fin.eta pfin pfin.isLt
      rw [hp_eta] at h2
      exact le_trans h1 h2
    have hlower : (k : ℤ) ≤ (schubert u).coeff (m₀ + Finsupp.single rmax (k - 1)) := by
      rw [hsch_u_pow]
      have hadd : m₀ + Finsupp.single rmax (k - 1) =
          lehmerFinsupp v + (Finsupp.single pfin 1 + Finsupp.single rmax (k - 1)) := by
        simp [m₀, add_assoc]
      rw [hadd]
      have hge := zz0e (zz0y v) (zz18 n M k)
        (lehmerFinsupp v) (Finsupp.single pfin 1 + Finsupp.single rmax (k - 1))
      rw [zz0n, one_mul] at hge
      have hpow := pow_e1_coeff_step_ge (n := n) (M := M) (a := pfin) (b := rmax)
        (fun h => by have := congrArg Fin.val h; omega) (by omega) (by omega) k (by omega)
      omega
    omega
  · have hpref_v : ∀ i : Fin n, i.val ≤ p → i.val + lehmer v i ≤ p := by
      intro i hip
      by_cases hi0 : lehmer v i = 0
      · omega
      · have hi_lt : i < pfin := Fin.lt_def.mpr (by
          by_contra hge; rw [show i = pfin from Fin.ext (by omega)] at hi0; exact hi0 hp0_v)
        let q1 : Fin n := ⟨p + 1, by omega⟩
        have hq1_v : lehmer v q1 = 1 := hmid_v q1 (by dsimp [q1]; omega) (by dsimp [q1]; omega)
        have h2 := hvc2 i pfin q1 hi_lt (Fin.lt_def.mpr (by dsimp [q1]; omega)) (by omega) (by omega)
        dsimp [q1] at h2; omega
    rcases zz12 (p := p) (M := rmax.val) (by omega) rmax.isLt v hpref_v hmid_v hv_leh_tail with
      ⟨hv_le, hu0_fix, _, _, _⟩
    set u₀ := v * cyc n (p + 1) (rmax.val - 1 - p)
    have hv_apply : ∀ x : Fin n, (v x).val =
        if x.val ≤ p then (u₀ x).val
        else if x.val < rmax.val then x.val + 1
        else if x.val = rmax.val then p + 1
        else x.val := by
      intro x
      have hv_eq : v = u₀ * (cyc n (p + 1) (rmax.val - 1 - p))⁻¹ := by simp [u₀]
      rw [hv_eq, Equiv.Perm.mul_apply]
      have hc := zz0s (n := n) (r := p + 1) (t := rmax.val - 1 - p) (by omega) x
      have hpd : p + 1 + (rmax.val - 1 - p) = rmax.val := by omega
      rw [hpd] at hc
      by_cases h1 : x.val ≤ p
      · have hx : (cyc n (p + 1) (rmax.val - 1 - p))⁻¹ x = x := Fin.ext (by rw [hc, if_pos (by omega)])
        rw [hx, if_pos h1]
      · rw [if_neg h1]
        have hgt : p < ((cyc n (p + 1) (rmax.val - 1 - p))⁻¹ x).val := by rw [hc]; split_ifs <;> omega
        rw [hu0_fix _ hgt, hc, if_neg (by omega)]
    have hu0_le : ∀ x : Fin n, x.val ≤ p → (u₀ x).val ≤ p := by
      intro x hxp; have := hv_le x hxp; rwa [hv_apply, if_pos hxp] at this
    have hu_apply : ∀ x : Fin n, (u x).val =
        if x.val ≤ p then (u₀ x).val
        else if x.val < rmax.val then x.val + 1
        else if x.val = rmax.val then rmax.val + k
        else if x.val = rmax.val + 1 then p + 1
        else if x.val ≤ rmax.val + k then x.val - 1
        else x.val := by
      intro x
      have huv : u = v * cyc n rmax.val k := by rw [hv_def]; dsimp only [k]; simp
      rw [huv, Equiv.Perm.mul_apply, hv_apply]
      have hc := cyc_apply (n := n) (r := rmax.val) (t := k) hrk_lt' x
      by_cases h1 : x.val ≤ p
      · have hx : cyc n rmax.val k x = x := Fin.ext (by rw [hc, if_pos (by omega)])
        rw [hx, if_pos h1, if_pos h1]
      · by_cases h2 : x.val < rmax.val
        · have hx : cyc n rmax.val k x = x := Fin.ext (by rw [hc, if_pos h2])
          rw [hx, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : x.val = rmax.val
          · have hx : (cyc n rmax.val k x).val = rmax.val + k := by
              rw [hc, if_neg (by omega), if_pos h3]
            rw [if_pos h3, hx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · rw [if_neg h3]
            by_cases h4 : x.val = rmax.val + 1
            · have hx : (cyc n rmax.val k x).val = rmax.val := by
                rw [hc, if_neg (by omega), if_neg h3, if_pos (by omega)]; omega
              rw [if_pos h4, hx, if_neg (by omega), if_neg (by omega), if_pos rfl]
            · rw [if_neg h4]
              by_cases h5 : x.val ≤ rmax.val + k
              · have hx : (cyc n rmax.val k x).val = x.val - 1 := by
                  rw [hc, if_neg (by omega), if_neg h3, if_pos h5]
                rw [if_pos h5, hx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              · have hx : (cyc n rmax.val k x).val = x.val := by
                  rw [hc, if_neg (by omega), if_neg h3, if_neg h5]
                rw [if_neg h5, hx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    let Su := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ u q < u i
    let Sv := (Finset.univ : Finset (Fin n)).filter fun q => ∃ i : Fin n, i < q ∧ v q < v i
    let T := (Finset.univ : Finset (Fin n)).filter fun q => rmax.val < q.val ∧ q.val ≤ rmax.val + k
    have hT_card : T.card = k := by
      have hbij : T.card = (Finset.range k).card := by
        refine Finset.card_bij (fun q _ => q.val - (rmax.val + 1)) ?_ ?_ ?_
        · intro q hq; simp [T] at hq ⊢; omega
        · intro a ha b hb heq; simp [T] at ha hb; exact Fin.ext (by omega)
        · intro j hj; simp at hj
          exact ⟨⟨rmax.val + 1 + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij, Finset.card_range]
    have hrmax_Sv : rmax ∈ Sv := by
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨p + 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_⟩
      rw [hv_apply, hv_apply]; dsimp; split_ifs <;> omega
    have hu_le_of_lt : ∀ i : Fin n, i.val < rmax.val → (u i).val ≤ rmax.val := by
      intro i hir
      rw [hu_apply]
      by_cases h1 : i.val ≤ p
      · rw [if_pos h1]; have := hu0_le i h1; omega
      · rw [if_neg h1, if_pos hir]; omega
    have hu_le_of_le_rk : ∀ i : Fin n, i.val ≤ rmax.val + k → (u i).val ≤ rmax.val + k := by
      intro i hir
      rw [hu_apply]
      split_ifs with h1
      · have := hu0_le i h1; omega
      all_goals omega
    have hSu_sub : Su ⊆ (Sv.erase rmax) ∪ T := by
      intro q hq
      simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨i, hiq, hlt⟩
      have hltv : (u q).val < (u i).val := hlt
      have hiqv : i.val < q.val := hiq
      by_cases hq1 : q.val < rmax.val
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩))
        simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, hiq, Fin.lt_def.mpr ?_⟩
        have hi_lt : i.val < rmax.val := by omega
        have huq : (u q).val = (v q).val := by rw [hu_apply, hv_apply]; by_cases h : q.val ≤ p <;> simp [h, hq1]
        have hui : (u i).val = (v i).val := by rw [hu_apply, hv_apply]; by_cases h : i.val ≤ p <;> simp [h, hi_lt]
        omega
      · by_cases hq2 : q.val = rmax.val
        · exfalso
          have huq : (u q).val = rmax.val + k := by
            rw [hu_apply, if_neg (by omega), if_neg hq1, if_pos hq2]
          have hui := hu_le_of_lt i (by omega)
          omega
        · by_cases hq3 : q.val ≤ rmax.val + k
          · exact Finset.mem_union.mpr (Or.inr (by simp [T]; omega))
          · exfalso
            have huq : (u q).val = q.val := by
              rw [hu_apply, if_neg (by omega), if_neg hq1, if_neg hq2, if_neg (by omega), if_neg hq3]
            by_cases hi_le : i.val ≤ rmax.val + k
            · have hui := hu_le_of_le_rk i hi_le; omega
            · have hui : (u i).val = i.val := by
                rw [hu_apply, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi_le]
              omega
    have hrc_u_le : rc u ≤ rc v + k - 1 := by
      have h1 := (Finset.card_le_card hSu_sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_erase_add_one hrmax_Sv
      change Su.card ≤ Sv.card + k - 1
      rw [hT_card] at h1; omega
    have hLv_eq : L_v = L_lt := by rw [hLv_def, hLgt_nil]; simp
    have hLlt_len : L_lt.length = rc v := by
      rw [← hLv_eq]; exact rc_eq_length_of_avoidsFour hn0 hav_v hLv_bd hLv_prod
    have hL_len_eq : L.length = L_lt.length + L_M.length := by
      have := zz1b (fun a => decide (a.1 = rmax.val + 1)) L
      rw [← hLM_def, ← hLlt_def] at this; omega
    obtain ⟨e₀, he₀_supp, he₀_0⟩ := (zz03 hn0 L hLbd).2.2
    rw [← hLprod] at he₀_supp
    have hrc_ge := deg0_schubert_le_rc hn0 u he₀_supp
    omega

private lemma subcase_B2b_contradiction {n : ℕ} (hn0 : 0 < n)
    (u v : Equiv.Perm (Fin n)) (rmax pfin : Fin n)
    (hMn : rmax.val + 1 < n)
    (htail_r : ∀ j : Fin n, rmax.val < j.val → lehmer u j = 0)
    (hk2 : 2 ≤ lehmer u rmax) (hrk_lt : rmax.val + lehmer u rmax < n)
    (hv_def : v = u * (cyc n rmax.val (lehmer u rmax))⁻¹)
    (hv_leh_tail : ∀ j : Fin n, rmax.val ≤ j.val → lehmer v j = 0)
    (hp_lt : pfin.val < rmax.val) (hp0_v : lehmer v pfin = 0)
    (hmid_v : ∀ q : Fin n, pfin.val < q.val → q.val < rmax.val → lehmer v q = 1)
    (hvc2 : Cond2 v)
    (L_M L_lt L_gt L_eq1 : List (ℕ × ℕ))
    (hLgt_def : L_gt = L_M.filter fun a => decide (2 ≤ a.2))
    (hLeq1_def : L_eq1 = L_M.filter fun a => !decide (2 ≤ a.2))
    (hLM_spec : ∀ a ∈ L_M, a.1 = rmax.val + 1 ∧ 1 ≤ a.2 ∧ a.2 ≤ rmax.val + 1)
    (hLM_lt : ∀ a ∈ L_M, a.2 < rmax.val + 1)
    (hLM_len : L_M.length = lehmer u rmax)
    (hprod_split : schubert u = (L_lt.map fun a => elementary n a.1 a.2).prod *
      (L_M.map fun a => elementary n a.1 a.2).prod)
    (hsch_v_eq : schubert v = (L_lt.map fun a => elementary n a.1 a.2).prod *
      (L_gt.map fun a => elementary n rmax.val (a.2 - 1)).prod)
    (hLgt_le_leh : L_gt.length ≤ lehmer v ⟨rmax.val - 1, by omega⟩)
    (hLgt_ne0 : L_gt.length ≠ 0) : False := by
  let M := rmax.val + 1
  let k := lehmer u rmax
  let p := pfin.val
  let d := rmax.val - p
  let Q := (L_lt.map fun a => elementary n a.1 a.2).prod
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hrm1_p : (⟨rmax.val - 1, by omega⟩ : Fin n) = pfin := Fin.ext (by dsimp; omega)
    rw [hrm1_p, hp0_v] at hLgt_le_leh; omega
  have hLgt_len1 : L_gt.length = 1 := by
    have h1 : lehmer v ⟨rmax.val - 1, by omega⟩ = 1 :=
      hmid_v ⟨rmax.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    omega
  obtain ⟨b, hb_eq⟩ := List.length_eq_one_iff.mp hLgt_len1
  have hb_in : b ∈ L_gt := by rw [hb_eq]; simp
  have hbM : b ∈ L_M := by rw [hLgt_def] at hb_in; exact (List.mem_filter.mp hb_in).1
  have hb_1 : b.1 = M := (hLM_spec b hbM).1
  have hb_lo : 2 ≤ b.2 := by rw [hLgt_def] at hb_in; exact decide_eq_true_eq.mp (List.mem_filter.mp hb_in).2
  have hb_hi : b.2 < M := hLM_lt b hbM
  let r₁ := b.2
  have hL_eq1_len : L_eq1.length = k - 1 := by
    have := zz1b (fun a => decide (2 ≤ a.2)) L_M
    rw [← hLgt_def, ← hLeq1_def] at this; omega
  have hLM_prod_eq : (L_M.map fun a => elementary n a.1 a.2).prod =
      elementary n M r₁ * (elementary n M 1) ^ (k - 1) := by
    rw [zz1j (fun a => decide (2 ≤ a.2)) (fun a => elementary n a.1 a.2) L_M,
        ← hLgt_def, ← hLeq1_def]
    have h1 : (L_gt.map fun a => elementary n a.1 a.2).prod = elementary n M r₁ := by
      rw [hb_eq]; simp [hb_1, r₁]
    have h2 : (L_eq1.map fun a => elementary n a.1 a.2).prod = (elementary n M 1) ^ (k - 1) := by
      have hmap : L_eq1.map (fun a => elementary n a.1 a.2) =
          List.replicate L_eq1.length (elementary n M 1) := by
        apply List.ext_getElem
        · simp
        · intro idx h1' h2'
          have hidx : idx < L_eq1.length := by simpa using h1'
          simp only [List.getElem_map, List.getElem_replicate]
          have haE : L_eq1[idx]'hidx ∈ L_M.filter (fun a => !decide (2 ≤ a.2)) :=
            hLeq1_def ▸ List.getElem_mem hidx
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at haE
          have hspec := hLM_spec _ haE.1
          have ha2 : (L_eq1[idx]'hidx).2 = 1 := by omega
          rw [hspec.1, ha2]
      rw [hmap, List.prod_replicate, hL_eq1_len]
    rw [h1, h2]
  have hsch_v_r1 : schubert v = Q * elementary n rmax.val (r₁ - 1) := by
    rw [hsch_v_eq, hb_eq]; simp [Q, r₁]
  have hpref_v : ∀ i : Fin n, i.val ≤ p → i.val + lehmer v i ≤ p := by
    intro i hip
    by_cases hi0 : lehmer v i = 0
    · omega
    · have hi_lt : i < pfin := Fin.lt_def.mpr (by
        by_contra hge; rw [show i = pfin from Fin.ext (by omega)] at hi0; exact hi0 hp0_v)
      let q1 : Fin n := ⟨p + 1, by omega⟩
      have hq1_v : lehmer v q1 = 1 := hmid_v q1 (by dsimp [q1]; omega) (by dsimp [q1]; omega)
      have h2 := hvc2 i pfin q1 hi_lt (Fin.lt_def.mpr (by dsimp [q1]; omega)) (by omega) (by omega)
      dsimp [q1] at h2; omega
  rcases zz12 (p := p) (M := rmax.val) (by omega) rmax.isLt v hpref_v hmid_v hv_leh_tail with
    ⟨_, hu0_fix, hu0_leh_pref, hu0_leh_tail, _⟩
  set u₀ := v * cyc n (p + 1) (rmax.val - 1 - p)
  have hsch_v_d : schubert v = schubert u₀ * elementary n rmax.val (d - 1) := by
    have h1 := zz1e (inversions u₀ + (rmax.val - 1 - p)) rmax.val u₀
      (by omega) rmax.isLt hu0_fix rfl
    have hvu : u₀ * (cyc n (p + 1) (rmax.val - 1 - p))⁻¹ = v := by simp [u₀]
    have hd_eq : rmax.val - 1 - p = d - 1 := by omega
    rw [hvu, hd_eq] at h1; exact h1
  have hr1_eq_d : r₁ = d := by
    let val : Fin n → ℤ := fun i =>
      if i.val < rmax.val - 1 then (r₁ - 1 : ℤ)
      else if i.val = rmax.val - 1 then -((rmax.val + 1 - r₁ : ℕ) : ℤ)
      else 0
    have heq_eval : MvPolynomial.eval val (Q * elementary n rmax.val (r₁ - 1)) =
        MvPolynomial.eval val (schubert u₀ * elementary n rmax.val (d - 1)) := by
      rw [← hsch_v_r1, hsch_v_d]
    rw [map_mul, map_mul] at heq_eval
    have heval_r1 : MvPolynomial.eval val (elementary n rmax.val (r₁ - 1)) = 0 := by
      have hsp := eval_elementary_special (n := n) (m := rmax.val) (r₁ := r₁) (s := r₁ - 1)
        rmax.isLt (by omega) hb_lo (by omega) (by omega) (by omega)
      change ((r₁ - 1 : ℕ) : ℤ) * MvPolynomial.eval val (elementary n rmax.val (r₁ - 1)) = _ at hsp
      have hsub0 : (r₁ - 1 : ℤ) - ((r₁ - 1 : ℕ) : ℤ) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub0, mul_zero] at hsp
      have hne0 : ((r₁ - 1 : ℕ) : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp hsp).resolve_left hne0
    rw [heval_r1, mul_zero] at heq_eval
    have heval_u0_pos : 0 < MvPolynomial.eval val (schubert u₀) := by
      rw [zz13, map_sum]
      have hterm_pos : ∀ D ∈ pdSet u₀, 0 < MvPolynomial.eval val (MvPolynomial.monomial (rowCounts D) (1 : ℤ)) := by
        intro D hD
        rw [← zz15, map_prod]
        refine Finset.prod_pos fun c hc => ?_
        rw [MvPolynomial.eval_X]
        have hlt_rm1 : c.1.val < rmax.val - 1 := by
          have hu0_p0 : ∀ j : Fin n, p ≤ j.val → lehmer u₀ j = 0 := by
            intro j hjp
            by_cases hjp' : j.val = p
            · rw [show j = pfin from Fin.ext hjp', hu0_leh_pref pfin le_rfl, hp0_v]
            · exact hu0_leh_tail j (by omega)
          have := zz0z hD hu0_p0 c hc; omega
        simp only [val, if_pos hlt_rm1]; omega
      have hne : (pdSet u₀).Nonempty := by
        have h1 := zz0n u₀
        rw [zz09] at h1
        obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet u₀).filter fun D => rowCounts D = lehmerFinsupp u₀).card)
        exact ⟨D, (Finset.mem_filter.mp hD).1⟩
      exact Finset.sum_pos hterm_pos hne
    have heval_d0 : MvPolynomial.eval val (elementary n rmax.val (d - 1)) = 0 :=
      (mul_eq_zero.mp heq_eval.symm).resolve_left (ne_of_gt heval_u0_pos)
    have hsp := eval_elementary_special (n := n) (m := rmax.val) (r₁ := r₁) (s := d - 1)
      rmax.isLt (by omega) hb_lo (by omega) (by omega) (by omega)
    change ((d - 1 : ℕ) : ℤ) * MvPolynomial.eval val (elementary n rmax.val (d - 1)) = _ at hsp
    rw [heval_d0, mul_zero] at hsp
    have hch_pos : 0 < Nat.choose (rmax.val - 1) (d - 1 - 1) := Nat.choose_pos (by omega)
    have hpow_pos : (0 : ℤ) < (r₁ - 1 : ℤ) ^ (d - 1 - 1) := pow_pos (by omega) _
    have hfac_ne0 : ((Nat.choose (rmax.val - 1) (d - 1 - 1) : ℤ) * (rmax.val : ℤ) *
        ((r₁ - 1 : ℤ) ^ (d - 1 - 1))) ≠ 0 := by
      have h1 : (0 : ℤ) < (Nat.choose (rmax.val - 1) (d - 1 - 1) : ℤ) := Nat.cast_pos.mpr hch_pos
      have h2 : (0 : ℤ) < (rmax.val : ℤ) := Nat.cast_pos.mpr (by omega)
      exact ne_of_gt (mul_pos (mul_pos h1 h2) hpow_pos)
    have hdiff0 : (r₁ - 1 : ℤ) - ((d - 1 : ℕ) : ℤ) = 0 :=
      (mul_eq_zero.mp hsp.symm).resolve_left hfac_ne0
    rw [Nat.cast_sub (by omega)] at hdiff0; omega
  have hed_ne0 : elementary n rmax.val (d - 1) ≠ 0 := by
    intro h0
    obtain ⟨e, he_c, _⟩ := zz0f (n := n) (m := rmax.val) (r := d - 1)
      (by omega) (by omega) (by omega) ⟨0, hn0⟩ (by dsimp; omega)
    have h1 := congrArg (fun p : Poly n => p.coeff e) h0
    rw [he_c, MvPolynomial.coeff_zero] at h1; omega
  have hQ_eq : Q = schubert u₀ := by
    apply mul_right_cancel₀ hed_ne0
    rw [← hsch_v_d, hsch_v_r1, hr1_eq_d]
  have hsch_u_final : schubert u = schubert u₀ * (elementary n M d * (elementary n M 1) ^ (k - 1)) := by
    change schubert u = Q * (L_M.map fun a => elementary n a.1 a.2).prod at hprod_split
    rw [hprod_split, hLM_prod_eq, hr1_eq_d, hQ_eq]
  let A := (Finset.univ : Finset (Fin n)).filter fun j => p ≤ j.val ∧ j.val < rmax.val
  have hA_card : A.card = d := by
    have hbij : A.card = (Finset.range d).card := by
      refine Finset.card_bij (fun j _ => j.val - p) ?_ ?_ ?_
      · intro j hj; simp [A] at hj ⊢; omega
      · intro x hx y hy heq; simp [A] at hx hy; exact Fin.ext (by omega)
      · intro t ht; simp at ht
        exact ⟨⟨p + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  let m₀ := lehmerFinsupp u₀ + setExp A
  have hm₀_r : m₀ rmax = 0 := by
    simp only [m₀, Finsupp.add_apply, zz0a, hu0_leh_tail rmax (by omega),
      zero_add, zz0r, A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [if_neg (by omega)]
  have hupper : (schubert u).coeff (m₀ + Finsupp.single rmax (k - 1)) ≤ (d : ℤ) := by
    have h1 := pd_strip_last_row_km1 u rmax htail_r hk2 hrk_lt m₀ hm₀_r
    dsimp only at h1; rw [← hv_def] at h1
    have h2 := pd_step_card_le u₀ hu0_fix d rmax.val (rmax.val + k - 1) (by omega) (by omega) (by omega) (by omega)
    have hvu : u₀ * (cyc n (p + 1) (d - 1))⁻¹ = v := by
      have hdeq : d - 1 = rmax.val - 1 - p := by omega
      simp [u₀, hdeq]
    rw [hvu] at h2
    exact le_trans h1 h2
  have hlower_fac : ((d : ℤ) + 1) ≤
      (elementary n M d * (elementary n M 1) ^ (k - 1)).coeff (setExp A + Finsupp.single rmax (k - 1)) := by
    rw [MvPolynomial.coeff_mul]
    let T0 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) := (setExp A, Finsupp.single rmax (k - 1))
    let fq : Fin n → (Fin n →₀ ℕ) × (Fin n →₀ ℕ) := fun q =>
      (setExp (insert rmax (A.erase q)), Finsupp.single q 1 + Finsupp.single rmax (k - 2))
    let S_terms := insert T0 (A.image fq)
    have hrmax_notA : rmax ∉ A := by simp [A]
    have hT0_not : T0 ∉ A.image fq := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨q, hqA, heq⟩
      have h1 := congrFun (congrArg DFunLike.coe (Prod.mk.inj heq).1) rmax
      simp only [zz0r, if_pos (Finset.mem_insert_self rmax _), if_neg hrmax_notA] at h1
      omega
    have hfq_inj : Set.InjOn fq (A : Set (Fin n)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Prod.mk.inj heq).1
      have hAeq : insert rmax (A.erase q₁) = insert rmax (A.erase q₂) := setExp_injective h1
      by_contra hne
      have hq1_mem : q₁ ∈ insert rmax (A.erase q₂) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hq₁⟩)
      rw [← hAeq] at hq1_mem
      rcases Finset.mem_insert.mp hq1_mem with rfl | h2
      · exact hrmax_notA hq₁
      · exact (Finset.mem_erase.mp h2).1 rfl
    have hsub : S_terms ⊆ Finset.antidiagonal (setExp A + Finsupp.single rmax (k - 1)) := by
      intro x hx
      simp only [S_terms, Finset.mem_insert, Finset.mem_image, Finset.mem_antidiagonal] at hx ⊢
      rcases hx with rfl | ⟨q, hqA, rfl⟩
      · rfl
      · have hqr : q ≠ rmax := fun h => hrmax_notA (h ▸ hqA)
        ext i
        simp only [fq, Finsupp.add_apply, zz0r, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hir : i = rmax
        · rw [hir]; simp [hrmax_notA, hqr]; omega
        · by_cases hiq : i = q
          · rw [hiq]; simp [hqA, hqr, hqr.symm]
          · have hne1 : q ≠ i := Ne.symm hiq
            have hne2 : rmax ≠ i := Ne.symm hir
            simp [hir, hiq, hne1, hne2]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      mul_nonneg (zz04 n M d x.1) (zz18 n M (k - 1) x.2)
    rw [Finset.sum_insert hT0_not, Finset.sum_image (fun a ha b hb h => hfq_inj ha hb h)] at hle
    have hT0_ge : 1 ≤ (elementary n M d).coeff T0.1 * ((elementary n M 1) ^ (k - 1)).coeff T0.2 := by
      have hAmem : A ∈ ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).powersetCard d := by
        rw [Finset.mem_powersetCard]; exact ⟨fun x hx => by simp [A] at hx ⊢; omega, hA_card⟩
      dsimp only [T0]
      rw [zz0t, if_pos ⟨A, hAmem, rfl⟩, one_mul]
      exact pow_e1_coeff_single (by omega) (k - 1)
    have hfq_ge : ∀ q ∈ A, (1 : ℤ) ≤ (elementary n M d).coeff (fq q).1 * ((elementary n M 1) ^ (k - 1)).coeff (fq q).2 := by
      intro q hqA
      have hqr : q ≠ rmax := fun h => hrmax_notA (h ▸ hqA)
      have hrmax_not : rmax ∉ A.erase q := fun h => hrmax_notA (Finset.mem_of_mem_erase h)
      have hAq_mem : insert rmax (A.erase q) ∈
          ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M).powersetCard d := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp [M]
          · have := Finset.mem_of_mem_erase hx'; simp [A] at this ⊢; omega
        · rw [Finset.card_insert_of_notMem hrmax_not, Finset.card_erase_of_mem hqA, hA_card]; omega
      dsimp only [fq]
      rw [zz0t, if_pos ⟨insert rmax (A.erase q), hAq_mem, rfl⟩, one_mul]
      have hqM : q.val < M := by simp [A] at hqA; omega
      have hpow := pow_e1_coeff_step_ge (n := n) (M := M) (a := q) (b := rmax)
        hqr hqM (by omega) (k - 1) (by omega)
      have hksub : (k - 1) - 1 = k - 2 := by omega
      rw [hksub] at hpow; omega
    have hsum_fq : (d : ℤ) ≤ ∑ q ∈ A, (elementary n M d).coeff (fq q).1 *
        ((elementary n M 1) ^ (k - 1)).coeff (fq q).2 := by
      have h1 := Finset.sum_le_sum hfq_ge
      rw [Finset.sum_const, hA_card, nsmul_eq_mul, mul_one] at h1
      exact h1
    omega
  have hlower : (d : ℤ) + 1 ≤ (schubert u).coeff (m₀ + Finsupp.single rmax (k - 1)) := by
    rw [hsch_u_final]
    have hadd : m₀ + Finsupp.single rmax (k - 1) = lehmerFinsupp u₀ + (setExp A + Finsupp.single rmax (k - 1)) := by
      simp [m₀, add_assoc]
    rw [hadd]
    have hge := zz0e (zz0y u₀)
      (zz1i (zz04 n M d) (zz18 n M (k - 1)))
      (lehmerFinsupp u₀) (setExp A + Finsupp.single rmax (k - 1))
    rw [zz0n, one_mul] at hge
    omega
  omega

/-! ### Direction 2 (`zz16`) and Main Theorem -/

private lemma zz16 {n : ℕ} (w : Equiv.Perm (Fin n))
    (hf : FactorsElementary (schubert w)) : AvoidsFour w := by
  have haux : ∀ N : ℕ, ∀ u : Equiv.Perm (Fin n),
      inversions u = N → FactorsElementary (schubert u) → AvoidsFour u := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro u hN ⟨L, hLbd, hLprod⟩
      by_cases h0 : N = 0
      · have hu1 : u = 1 := (zz06 u).mp (by omega)
        subst hu1
        rw [zz0i]
        have hl0 : ∀ i : Fin n, lehmer (1 : Equiv.Perm (Fin n)) i = 0 := by
          intro i; unfold lehmer; rw [Finset.card_eq_zero]; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro h1 h2; exact lt_asymm h1 h2
        exact ⟨fun i j _ => by simp [hl0], fun i k j _ _ hki _ => by simp [hl0] at hki⟩
      · let Pos := (Finset.univ : Finset (Fin n)).filter fun i => 0 < lehmer u i
        have hPos_ne : Pos.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsum0 : inversions u = 0 := by
            rw [zz08]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_contra hne; have : i ∈ Pos := by simp [Pos]; omega
            rw [hemp] at this; exact Finset.notMem_empty _ this
          omega
        obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := Finset.exists_max_image Pos Fin.val hPos_ne
        let M := rmax.val + 1
        have hM0 : 0 < M := Nat.succ_pos _
        have hrmax_pos : 0 < lehmer u rmax := (Finset.mem_filter.mp hrmax_mem).2
        have hMn : M < n := by have := lehmer_lt_sub u rmax; omega
        have hn0 : 0 < n := by omega
        have htail : ∀ j : Fin n, M ≤ j.val → lehmer u j = 0 := by
          intro j hjM; by_contra hne
          have hjm : j ∈ Pos := by simp [Pos]; omega
          have := hrmax_max j hjm; omega
        have htail_r : ∀ j : Fin n, rmax.val < j.val → lehmer u j = 0 := fun j hj => htail j (by omega)
        have hL_le_M : ∀ a ∈ L, a.1 ≤ M := by
          intro a haL
          by_contra hgt
          have hMa : M < a.1 := by omega
          have habd := hLbd a haL
          rcases List.append_of_mem haL with ⟨pref, suff, rfl⟩
          have hnn_pref := (zz03 hn0 pref (fun x hx => hLbd x (by simp [hx]))).1
          have hnn_suff := (zz03 hn0 suff (fun x hx => hLbd x (by simp [hx]))).1
          obtain ⟨ep, hep_supp, _⟩ := (zz03 hn0 pref (fun x hx => hLbd x (by simp [hx]))).2.2
          obtain ⟨es, hes_supp, _⟩ := (zz03 hn0 suff (fun x hx => hLbd x (by simp [hx]))).2.2
          obtain ⟨ea, hea_c, hea_M⟩ := zz0f habd.2.2 habd.1 habd.2.1 ⟨M, hMn⟩ (by dsimp; omega)
          have hpos_p : 0 < ((pref.map fun x => elementary n x.1 x.2).prod).coeff ep :=
            lt_of_le_of_ne (hnn_pref ep) (Ne.symm (MvPolynomial.mem_support_iff.mp hep_supp))
          have hpos_s : 0 < ((suff.map fun x => elementary n x.1 x.2).prod).coeff es :=
            lt_of_le_of_ne (hnn_suff es) (Ne.symm (MvPolynomial.mem_support_iff.mp hes_supp))
          have hpos_as : 0 < (elementary n a.1 a.2 * (suff.map fun x => elementary n x.1 x.2).prod).coeff (ea + es) := by
            have h1 := zz0e (zz04 n a.1 a.2) hnn_suff ea es
            rw [hea_c, one_mul] at h1; omega
          have hpos_all : 0 < (schubert u).coeff (ep + (ea + es)) := by
            rw [hLprod, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
            have h1 := zz0e hnn_pref
              (zz1i (zz04 n a.1 a.2) hnn_suff) ep (ea + es)
            exact lt_of_lt_of_le (mul_pos hpos_p hpos_as) h1
          rw [zz09] at hpos_all
          obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet u).filter fun D => rowCounts D = ep + (ea + es)).card)
          simp only [Finset.mem_filter] at hD
          have hD_M0 : rowCounts D ⟨M, hMn⟩ = 0 := by
            rw [zz0k, Finset.card_eq_zero]; ext c
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hcD hcr; have := zz0z hD.1 htail c hcD; rw [hcr] at this; dsimp at this; omega
          have hvalM := congrFun (congrArg DFunLike.coe hD.2) ⟨M, hMn⟩
          simp only [Finsupp.add_apply, hea_M] at hvalM; omega
        let L_M := L.filter fun a => decide (a.1 = M)
        let L_lt := L.filter fun a => !decide (a.1 = M)
        let Q := (L_lt.map fun a => elementary n a.1 a.2).prod
        have hLM_spec : ∀ a ∈ L_M, a.1 = M ∧ 1 ≤ a.2 ∧ a.2 ≤ M := by
          intro a ha; simp only [L_M, List.mem_filter, decide_eq_true_eq] at ha
          have := hLbd a ha.1; omega
        have hLlt_spec : ∀ a ∈ L_lt, a.1 ≤ rmax.val ∧ 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n := by
          intro a ha; simp only [L_lt, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
          have h1 := hL_le_M a ha.1; have h2 := hLbd a ha.1; omega
        have hprod_split : schubert u = Q * (L_M.map fun a => elementary n a.1 a.2).prod := by
          rw [hLprod, zz1j (fun a => decide (a.1 = M)) (fun a => elementary n a.1 a.2) L, mul_comm]
        have hQ_r0 : ∀ e ∈ Q.support, e rmax = 0 :=
          support_prod_coord_zero L_lt (fun a ha => (hLlt_spec a ha).1)
        let k := lehmer u rmax
        have hLM_len : L_M.length = k := by
          have hle1 : k ≤ L_M.length := by
            have hsupp : lehmerFinsupp u ∈ (schubert u).support := by
              rw [MvPolynomial.mem_support_iff, zz0n]; omega
            rw [hprod_split] at hsupp
            have := support_prod_coord_le Q hQ_r0 L_M (lehmerFinsupp u) hsupp
            rwa [zz0a] at this
          have hle2 : L_M.length ≤ k := by
            have haux_deg : ∀ (ls : List (ℕ × ℕ)), (∀ a ∈ ls, a.1 = M ∧ 1 ≤ a.2 ∧ a.2 ≤ M) →
                ∃ e ∈ ((ls.map fun a => elementary n a.1 a.2).prod).support, e rmax = ls.length := by
              intro ls
              induction ls with
              | nil => intro _; exact ⟨0, by simp, rfl⟩
              | cons a rest ih =>
                intro hls
                have ha := hls a (by simp)
                obtain ⟨e₂, he₂_supp, he₂_r⟩ := ih (fun x hx => hls x (by simp [hx]))
                obtain ⟨e₁, he₁_c, he₁_r⟩ := zz0f (n := n) (m := a.1) (r := a.2)
                  (by omega) ha.2.1 (by omega) rmax (by omega)
                have hnn2 := (zz03 hn0 rest (fun x hx => by have := hls x (by simp [hx]); omega)).1
                refine ⟨e₁ + e₂, ?_, ?_⟩
                · rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff]
                  have hpos2 : 0 < ((rest.map fun x => elementary n x.1 x.2).prod).coeff e₂ :=
                    lt_of_le_of_ne (hnn2 e₂) (Ne.symm (MvPolynomial.mem_support_iff.mp he₂_supp))
                  have hge := zz0e (zz04 n a.1 a.2) hnn2 e₁ e₂
                  rw [he₁_c, one_mul] at hge
                  exact ne_of_gt (lt_of_lt_of_le hpos2 hge)
                · rw [Finsupp.add_apply, he₁_r, he₂_r, List.length_cons]; omega
            obtain ⟨eQ, heQ_supp, _⟩ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).2.2
            obtain ⟨eM, heM_supp, heM_r⟩ := haux_deg L_M hLM_spec
            have hnnQ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).1
            have hnnM := (zz03 hn0 L_M (fun a ha => by have := hLM_spec a ha; omega)).1
            have hposQ : 0 < Q.coeff eQ := lt_of_le_of_ne (hnnQ eQ) (Ne.symm (MvPolynomial.mem_support_iff.mp heQ_supp))
            have hposM : 0 < ((L_M.map fun a => elementary n a.1 a.2).prod).coeff eM :=
              lt_of_le_of_ne (hnnM eM) (Ne.symm (MvPolynomial.mem_support_iff.mp heM_supp))
            have hpos_sum : 0 < (schubert u).coeff (eQ + eM) := by
              rw [hprod_split]
              exact lt_of_lt_of_le (mul_pos hposQ hposM) (zz0e hnnQ hnnM eQ eM)
            rw [zz09] at hpos_sum
            obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet u).filter fun D => rowCounts D = eQ + eM).card)
            simp only [Finset.mem_filter] at hD
            have hrc_le := (zz0v rmax.isLt hD.1 htail_r).2.2.1
            have hval := congrFun (congrArg DFunLike.coe hD.2) rmax
            rw [Finsupp.add_apply, hQ_r0 eQ heQ_supp, zero_add, heM_r] at hval
            have hrmeq : (⟨rmax.val, rmax.isLt⟩ : Fin n) = rmax := Fin.eta rmax rmax.isLt
            rw [hrmeq] at hrc_le; omega
          omega
        by_cases hcaseA : ∃ a ∈ L_M, a.2 = M
        · rcases hcaseA with ⟨a₀, ha₀_mem, ha₀_eq⟩
          have ha₀_M : a₀ = (M, M) := Prod.ext (hLM_spec a₀ ha₀_mem).1 ha₀_eq
          have hMM_in_L : (M, M) ∈ L := by
            have := (List.mem_filter.mp ha₀_mem).1; rwa [ha₀_M] at this
          rcases List.append_of_mem hMM_in_L with ⟨pref, suff, hL_split⟩
          let L' := pref ++ suff
          have hL'_bd : ∀ a ∈ L', 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n := fun a ha => by
            apply hLbd a; rw [hL_split]; simp only [L', List.mem_append] at ha ⊢
            rcases ha with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)
          have hdiv : schubert u = elementary n M M * (L'.map fun a => elementary n a.1 a.2).prod := by
            rw [hLprod, hL_split, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
                List.map_append, List.prod_append]
            ring
          have hall_pos : ∀ i : Fin n, i.val < M → 1 ≤ lehmer u i := by
            have hsupp : lehmerFinsupp u ∈ (elementary n M M * (L'.map fun a => elementary n a.1 a.2).prod).support := by
              rw [← hdiv, MvPolynomial.mem_support_iff, zz0n]; omega
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hsupp
            obtain ⟨⟨e₁, e₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsupp
            rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum
            have he1_supp : e₁ ∈ (elementary n M M).support :=
              MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
            have he1_eq : e₁ = setExp ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M) := by
              rw [elementary_self (by omega), zz19, MvPolynomial.mem_support_iff,
                  MvPolynomial.coeff_monomial] at he1_supp
              by_contra hne'; rw [if_neg (Ne.symm hne')] at he1_supp; exact he1_supp rfl
            intro i hiM
            have hval := congrFun (congrArg DFunLike.coe hsum) i
            rw [Finsupp.add_apply, zz0a, he1_eq, zz0r, if_pos (by simp [hiM])] at hval
            omega
          rcases zz10 hM0 hMn u hall_pos htail with ⟨hv_pref, hv_tail, hv_inv, hpoly⟩
          set v := cyc n 0 (n - 1) * (u * cyc n 0 M) * (cyc n 0 (n - 1))⁻¹
          have heMM_ne0 : elementary n M M ≠ 0 := by
            intro h0
            have h1 := congrArg (fun p : Poly n => p.coeff (setExp ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M))) h0
            rw [elementary_self (by omega), zz19, MvPolynomial.coeff_monomial,
                if_pos rfl, MvPolynomial.coeff_zero] at h1
            omega
          have hv_eq : schubert v = (L'.map fun a => elementary n a.1 a.2).prod :=
            mul_left_cancel₀ heMM_ne0 (by rw [← hpoly, hdiv])
          have hav_v : AvoidsFour v := ih (inversions v) (by omega) v rfl ⟨L', hL'_bd, hv_eq⟩
          rcases (zz0i v).mp hav_v with ⟨hvc1, hvc2⟩
          rw [zz0i]
          refine ⟨?_, ?_⟩
          · intro i j hij
            by_cases hjM : j.val < M
            · have hiM : i.val < M := lt_trans hij hjM
              have := hv_pref i hiM; have := hv_pref j hjM; have := hvc1 i j hij; omega
            · rw [htail j (by omega)]; omega
          · intro i a j hia haj hai haj_l
            have hjM : j.val < M := by by_contra hge; rw [htail j (by omega)] at haj_l; omega
            have haM : a.val < M := lt_trans haj hjM
            have hiM : i.val < M := lt_trans hia haM
            have h1 := hv_pref i hiM; have h2 := hv_pref a haM; have h3 := hv_pref j hjM
            have := hvc2 i a j hia haj (by omega) (by omega); omega
        · push Not at hcaseA
          have hLM_lt : ∀ a ∈ L_M, a.2 < M := fun a ha =>
            lt_of_le_of_ne (hLM_spec a ha).2.2 (hcaseA a ha)
          let v := u * (cyc n rmax.val k)⁻¹
          have hv_spec := zz1k rmax.isLt u htail_r
          have hrm_eq : (⟨rmax.val, rmax.isLt⟩ : Fin n) = rmax := Fin.eta rmax rmax.isLt
          have hrk_lt : rmax.val + k < n := by simpa [k, hrm_eq] using hv_spec.1
          have hv_leh_pref : ∀ i : Fin n, i.val < rmax.val → lehmer v i = lehmer u i := by
            simpa [v, k, hrm_eq] using hv_spec.2.1
          have hv_leh_tail : ∀ j : Fin n, rmax.val ≤ j.val → lehmer v j = 0 := by
            simpa [v, k, hrm_eq] using hv_spec.2.2.1
          have hv_inv : inversions u = inversions v + k := by
            simpa [v, k, hrm_eq] using hv_spec.2.2.2
          have hsch_v_eq : schubert v = Q * (L_M.map fun a => elementary n rmax.val (a.2 - 1)).prod := by
            ext e
            by_cases her : e rmax = 0
            · have h1 := schubert_lead_coeff rmax.isLt u htail_r e (by rwa [hrm_eq])
              rw [hrm_eq] at h1
              have h2 := lead_coeff_mul_elementary rmax L_M hLM_spec Q hQ_r0 e her
              rw [hLM_len, ← hprod_split] at h2
              rw [← h1, h2]
            · have hlhs : (schubert v).coeff e = 0 := by
                by_contra hne
                rw [zz09] at hne
                obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet v).filter fun D => rowCounts D = e).card)
                simp only [Finset.mem_filter] at hD
                have h0 : rowCounts D rmax = 0 := by
                  rw [zz0k, Finset.card_eq_zero]; ext c
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hcD hcr; have := zz0z hD.1 hv_leh_tail c hcD; rw [hcr] at this; omega
                rw [hD.2] at h0; exact her h0
              have hrhs : (Q * (L_M.map fun a => elementary n rmax.val (a.2 - 1)).prod).coeff e = 0 := by
                by_contra hne
                rw [MvPolynomial.coeff_mul] at hne
                obtain ⟨⟨e₁, e₂⟩, hsum, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum
                have h1 := hQ_r0 e₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne'))
                have h2 : e₂ rmax = 0 := by
                  have hmap : (L_M.map fun a => elementary n rmax.val (a.2 - 1)) =
                      ((L_M.map fun a => (rmax.val, a.2 - 1)).map fun b => elementary n b.1 b.2) := by
                    rw [List.map_map]; rfl
                  have he2_supp : e₂ ∈ (((L_M.map fun a => (rmax.val, a.2 - 1)).map fun b => elementary n b.1 b.2).prod).support := by
                    rw [← hmap]; exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne')
                  exact support_prod_coord_zero _ (fun b hb => by
                    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩; exact le_rfl) e₂ he2_supp
                have := congrFun (congrArg DFunLike.coe hsum) rmax
                rw [Finsupp.add_apply, h1, h2] at this; exact her this.symm
              rw [hlhs, hrhs]
          let L_gt := L_M.filter fun a => decide (2 ≤ a.2)
          let L_eq1 := L_M.filter fun a => !decide (2 ≤ a.2)
          have hLM_gt_prod : (L_M.map fun a => elementary n rmax.val (a.2 - 1)).prod =
              (L_gt.map fun a => elementary n rmax.val (a.2 - 1)).prod := by
            rw [zz1j (fun a => decide (2 ≤ a.2)) (fun a => elementary n rmax.val (a.2 - 1)) L_M]
            have hones : ((L_eq1.map fun a => elementary n rmax.val (a.2 - 1)).prod) = 1 := by
              refine List.prod_eq_one fun p hp => ?_
              rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
              simp only [L_eq1, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
              have := (hLM_spec a ha.1).2.1
              have : a.2 - 1 = 0 := by omega
              rw [this, elementary_zero]
            rw [hones, mul_one]
          have hsch_v_gt : schubert v = Q * (L_gt.map fun a => elementary n rmax.val (a.2 - 1)).prod := by
            rw [hsch_v_eq, hLM_gt_prod]
          let L_v := L_lt ++ L_gt.map fun a => (rmax.val, a.2 - 1)
          have hLv_bd : ∀ a ∈ L_v, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n := by
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact (hLlt_spec a h1).2
            · rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
              simp only [L_gt, List.mem_filter, decide_eq_true_eq] at hb
              have hblt := hLM_lt b hb.1; dsimp; omega
          have hLv_prod : schubert v = (L_v.map fun a => elementary n a.1 a.2).prod := by
            rw [hsch_v_gt, List.map_append, List.prod_append, List.map_map]; rfl
          have hav_v : AvoidsFour v := ih (inversions v) (by omega) v rfl ⟨L_v, hLv_bd, hLv_prod⟩
          rcases (zz0i v).mp hav_v with ⟨hvc1, hvc2⟩
          have hex_zero : ∃ i : Fin n, i.val < rmax.val ∧ lehmer u i = 0 := by
            by_contra hall_pos
            push Not at hall_pos
            have hposM : ∀ i : Fin n, i.val < M → 1 ≤ lehmer u i := by
              intro i hiM
              by_cases hir : i.val < rmax.val
              · have := hall_pos i hir; omega
              · have : i = rmax := Fin.ext (by omega)
                rw [this]; exact hrmax_pos
            rcases zz10 hM0 hMn u hposM htail with ⟨_, _, _, hpolyM⟩
            have hall_r_ge1 : ∀ e ∈ (schubert u).support, 1 ≤ e rmax := by
              intro e he
              rw [hpolyM, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
              obtain ⟨⟨e₁, e₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
              rw [Finset.mem_antidiagonal] at hsum; dsimp only at hsum
              have he1_supp : e₁ ∈ (elementary n M M).support :=
                MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
              rw [elementary_self (by omega), zz19, MvPolynomial.mem_support_iff,
                  MvPolynomial.coeff_monomial] at he1_supp
              have he1_eq : e₁ = setExp ((Finset.univ : Finset (Fin n)).filter fun i => i.val < M) := by
                by_contra hne'; rw [if_neg (Ne.symm hne')] at he1_supp; exact he1_supp rfl
              have hval := congrFun (congrArg DFunLike.coe hsum) rmax
              rw [Finsupp.add_apply, he1_eq, zz0r, if_pos (by simp [M])] at hval; omega
            have hex_r0 : ∀ (ls : List (ℕ × ℕ)), (∀ a ∈ ls, a.1 = M ∧ 1 ≤ a.2 ∧ a.2 < M) →
                ∃ e ∈ ((ls.map fun a => elementary n a.1 a.2).prod).support, e rmax = 0 := by
              intro ls
              induction ls with
              | nil => intro _; exact ⟨0, by simp, rfl⟩
              | cons a rest ih =>
                intro hls
                have ha := hls a (by simp)
                obtain ⟨e₂, he₂_supp, he₂_r⟩ := ih (fun x hx => hls x (by simp [hx]))
                obtain ⟨e₁, he₁_c, he₁_r⟩ := elementary_exists_without_var (n := n) (m := a.1) (r := a.2)
                  (by omega) (by omega) rmax (by omega)
                have hnn2 := (zz03 hn0 rest (fun x hx => by have := hls x (by simp [hx]); omega)).1
                refine ⟨e₁ + e₂, ?_, ?_⟩
                · rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff]
                  have hpos2 : 0 < ((rest.map fun x => elementary n x.1 x.2).prod).coeff e₂ :=
                    lt_of_le_of_ne (hnn2 e₂) (Ne.symm (MvPolynomial.mem_support_iff.mp he₂_supp))
                  have hge := zz0e (zz04 n a.1 a.2) hnn2 e₁ e₂
                  rw [he₁_c, one_mul] at hge
                  exact ne_of_gt (lt_of_lt_of_le hpos2 hge)
                · rw [Finsupp.add_apply, he₁_r, he₂_r]
            obtain ⟨eQ, heQ_supp, _⟩ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).2.2
            obtain ⟨eM, heM_supp, heM_r⟩ := hex_r0 L_M (fun a ha => ⟨(hLM_spec a ha).1, (hLM_spec a ha).2.1, hLM_lt a ha⟩)
            have hnnQ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).1
            have hnnM := (zz03 hn0 L_M (fun a ha => by have := hLM_spec a ha; omega)).1
            have hposQ : 0 < Q.coeff eQ := lt_of_le_of_ne (hnnQ eQ) (Ne.symm (MvPolynomial.mem_support_iff.mp heQ_supp))
            have hposM : 0 < ((L_M.map fun a => elementary n a.1 a.2).prod).coeff eM :=
              lt_of_le_of_ne (hnnM eM) (Ne.symm (MvPolynomial.mem_support_iff.mp heM_supp))
            have hsupp_sum : eQ + eM ∈ (schubert u).support := by
              rw [hprod_split, MvPolynomial.mem_support_iff]
              have hge := zz0e hnnQ hnnM eQ eM
              exact ne_of_gt (lt_of_lt_of_le (mul_pos hposQ hposM) hge)
            have := hall_r_ge1 (eQ + eM) hsupp_sum
            rw [Finsupp.add_apply, hQ_r0 eQ heQ_supp, heM_r] at this; omega
          let Z := (Finset.univ : Finset (Fin n)).filter fun i => i.val < rmax.val ∧ lehmer u i = 0
          have hZ_ne : Z.Nonempty := by
            rcases hex_zero with ⟨i, hi1, hi2⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩⟩
          obtain ⟨pfin, hpfin_mem, hpfin_max⟩ := Finset.exists_max_image Z Fin.val hZ_ne
          let p := pfin.val
          have hp_lt : p < rmax.val := (Finset.mem_filter.mp hpfin_mem).2.1
          have hp0_u : lehmer u pfin = 0 := (Finset.mem_filter.mp hpfin_mem).2.2
          have hp0_v : lehmer v pfin = 0 := by rw [hv_leh_pref pfin hp_lt, hp0_u]
          let d := rmax.val - p
          have hmid_u : ∀ q : Fin n, p < q.val → q.val < rmax.val → lehmer u q = 1 := by
            intro q hpq hqr
            have hq_pos : 0 < lehmer u q := by
              by_contra h0
              have hqZ : q ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, by omega⟩
              have := hpfin_max q hqZ; omega
            have hq_le : lehmer v q ≤ 1 := by have := hvc1 pfin q (Fin.lt_def.mpr hpq); omega
            rw [hv_leh_pref q hqr] at hq_le; omega
          have hmid_v : ∀ q : Fin n, p < q.val → q.val < rmax.val → lehmer v q = 1 := fun q hpq hqr => by
            rw [hv_leh_pref q hqr]; exact hmid_u q hpq hqr
          by_cases hk1 : k = 1
          · rw [zz0i]
            have hc1_u : Cond1 u := by
              intro i j hij
              by_cases hj1 : j.val < rmax.val
              · have hi1 : i.val < rmax.val := lt_trans hij hj1
                rw [← hv_leh_pref i hi1, ← hv_leh_pref j hj1]; exact hvc1 i j hij
              · by_cases hj2 : j.val = rmax.val
                · rw [show j = rmax from Fin.ext hj2]; omega
                · rw [htail j (by omega)]; omega
            refine ⟨hc1_u, ?_⟩
            intro i a j hia haj hai haj_l
            by_cases hj1 : j.val < rmax.val
            · have ha1 : a.val < rmax.val := lt_trans haj hj1
              have hi1 : i.val < rmax.val := lt_trans hia ha1
              rw [← hv_leh_pref i hi1, ← hv_leh_pref a ha1] at hai ⊢
              rw [← hv_leh_pref a ha1, ← hv_leh_pref j hj1] at haj_l
              exact hvc2 i a j hia haj hai haj_l
            · by_cases hj2 : j.val = rmax.val
              · have hjr : j = rmax := Fin.ext hj2
                rw [hjr] at haj haj_l ⊢
                have ha_lt : a.val < rmax.val := haj
                have hi_lt : i.val < rmax.val := lt_trans hia haj
                have ha0 : lehmer u a = 0 := by omega
                by_cases hd2 : 2 ≤ d
                · have ha_le_p : a.val ≤ p :=
                    hpfin_max a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt, ha0⟩)
                  have hi_lt_p : i < pfin := Fin.lt_def.mpr (by have : i.val < a.val := hia; omega)
                  let q1 : Fin n := ⟨p + 1, by omega⟩
                  have hq1_v : lehmer v q1 = 1 := hmid_v q1 (by dsimp [q1]; omega) (by dsimp [q1]; omega)
                  have h2 := hvc2 i pfin q1 hi_lt_p (Fin.lt_def.mpr (by dsimp [q1]; omega))
                    (by rw [hp0_v, hv_leh_pref i hi_lt]; omega) (by rw [hp0_v, hq1_v]; omega)
                  rw [hv_leh_pref i hi_lt] at h2; dsimp [q1] at h2; omega
                · have hlt := subcase_B1_cond2_d1 hn0 u v rmax pfin i hMn hk1 rfl
                    hv_leh_pref hv_leh_tail (by omega) hp0_v hav_v L hLbd hLprod
                    L_M L_lt L_gt L_v rfl rfl rfl rfl (by omega) hLM_lt hLv_bd hLv_prod hi_lt
                  omega
              · rw [htail j (by omega)] at haj_l; omega
          · exfalso
            have hk2 : 2 ≤ k := by omega
            by_cases hLgt0 : L_gt.length = 0
            · exact subcase_B2a_contradiction hn0 u v rmax pfin htail_r hk2 hrk_lt rfl hv_leh_tail
                hp_lt hp0_v hmid_v hav_v hvc2 L L_M L_lt L_gt L_v hLbd hLprod rfl rfl rfl rfl
                hLM_spec hLM_len hprod_split hsch_v_gt hLv_bd hLv_prod (List.eq_nil_of_length_eq_zero hLgt0)
            · have hLgt_deg : ∀ (ls : List (ℕ × ℕ)), (∀ a ∈ ls, a.1 = M ∧ 2 ≤ a.2 ∧ a.2 < M) →
                  ∃ e ∈ ((ls.map fun a => elementary n rmax.val (a.2 - 1)).prod).support,
                    e ⟨rmax.val - 1, by omega⟩ = ls.length := by
                intro ls
                induction ls with
                | nil => intro _; exact ⟨0, by simp, rfl⟩
                | cons a rest ih =>
                  intro hls
                  have ha := hls a (by simp)
                  obtain ⟨e₂, he₂_supp, he₂_r⟩ := ih (fun x hx => hls x (by simp [hx]))
                  obtain ⟨e₁, he₁_c, he₁_r⟩ := zz0f (n := n) (m := rmax.val) (r := a.2 - 1)
                    (by omega) (by omega) (by omega) ⟨rmax.val - 1, by omega⟩ (by dsimp; omega)
                  have hnn2 : ∀ e, 0 ≤ ((rest.map fun x => elementary n rmax.val (x.2 - 1)).prod).coeff e := by
                    have hmap : (rest.map fun x => elementary n rmax.val (x.2 - 1)) =
                        ((rest.map fun x => (rmax.val, x.2 - 1)).map fun b => elementary n b.1 b.2) := by
                      rw [List.map_map]; rfl
                    rw [hmap]
                    exact (zz03 hn0 _ (fun b hb => by
                      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩; have := hls x (by simp [hx]); dsimp; omega)).1
                  refine ⟨e₁ + e₂, ?_, ?_⟩
                  · rw [List.map_cons, List.prod_cons, MvPolynomial.mem_support_iff]
                    have hpos2 : 0 < ((rest.map fun x => elementary n rmax.val (x.2 - 1)).prod).coeff e₂ :=
                      lt_of_le_of_ne (hnn2 e₂) (Ne.symm (MvPolynomial.mem_support_iff.mp he₂_supp))
                    have hge := zz0e (zz04 n rmax.val (a.2 - 1)) hnn2 e₁ e₂
                    rw [he₁_c, one_mul] at hge
                    exact ne_of_gt (lt_of_lt_of_le hpos2 hge)
                  · rw [Finsupp.add_apply, he₁_r, he₂_r, List.length_cons]; omega
              have hLgt_le_leh : L_gt.length ≤ lehmer v ⟨rmax.val - 1, by omega⟩ := by
                obtain ⟨eQ, heQ_supp, _⟩ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).2.2
                obtain ⟨eG, heG_supp, heG_r⟩ := hLgt_deg L_gt fun a ha => by
                  simp only [L_gt, List.mem_filter, decide_eq_true_eq] at ha
                  exact ⟨(hLM_spec a ha.1).1, ha.2, hLM_lt a ha.1⟩
                have hnnQ := (zz03 hn0 L_lt (fun a ha => (hLlt_spec a ha).2)).1
                have hnnG : ∀ e, 0 ≤ ((L_gt.map fun x => elementary n rmax.val (x.2 - 1)).prod).coeff e := by
                  have hmap : (L_gt.map fun x => elementary n rmax.val (x.2 - 1)) =
                      ((L_gt.map fun x => (rmax.val, x.2 - 1)).map fun b => elementary n b.1 b.2) := by
                    rw [List.map_map]; rfl
                  rw [hmap]
                  exact (zz03 hn0 _ (fun b hb => by
                    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
                    simp only [L_gt, List.mem_filter, decide_eq_true_eq] at hx
                    have := hLM_lt x hx.1; dsimp; omega)).1
                have hposQ : 0 < Q.coeff eQ := lt_of_le_of_ne (hnnQ eQ) (Ne.symm (MvPolynomial.mem_support_iff.mp heQ_supp))
                have hposG : 0 < ((L_gt.map fun x => elementary n rmax.val (x.2 - 1)).prod).coeff eG :=
                  lt_of_le_of_ne (hnnG eG) (Ne.symm (MvPolynomial.mem_support_iff.mp heG_supp))
                have hpos_v : 0 < (schubert v).coeff (eQ + eG) := by
                  rw [hsch_v_gt]
                  exact lt_of_lt_of_le (mul_pos hposQ hposG) (zz0e hnnQ hnnG eQ eG)
                rw [zz09] at hpos_v
                obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < ((pdSet v).filter fun D => rowCounts D = eQ + eG).card)
                simp only [Finset.mem_filter] at hD
                have hv_tail_rm1 : ∀ j : Fin n, rmax.val - 1 < j.val → lehmer v j = 0 :=
                  fun j hj => hv_leh_tail j (by omega)
                have hle := (zz0v (by omega : rmax.val - 1 < n) hD.1 hv_tail_rm1).2.2.1
                have hval := congrFun (congrArg DFunLike.coe hD.2) ⟨rmax.val - 1, by omega⟩
                rw [Finsupp.add_apply, heG_r] at hval; omega
              exact subcase_B2b_contradiction hn0 u v rmax pfin hMn htail_r hk2 hrk_lt rfl hv_leh_tail
                hp_lt hp0_v hmid_v hvc2 L_M L_lt L_gt L_eq1 rfl rfl hLM_spec hLM_lt hLM_len
                hprod_split hsch_v_gt hLgt_le_leh hLgt0
  exact haux (inversions w) w rfl hf

theorem main_proof :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), FactorsElementary (schubert w) ↔ AvoidsFour w :=
  fun _ w => ⟨zz16 w, avoidsFour_implies_factorsElementary w⟩

end

end OMA.P_arxiv_2511_15920

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15920.main :=
  OMA.P_arxiv_2511_15920.main_proof
