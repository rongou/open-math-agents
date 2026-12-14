import OMAStatements.S_arxiv_2406_20048
import Mathlib

open scoped BigOperators

namespace ZigzagFlowProof

abbrev Edge (n : ℕ) := Fin (n - 1) ⊕ Fin n

def tail {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 1
  | .inr i => max 1 i.val

def head {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 2
  | .inr i => min n (i.val + 2)

abbrev Flow (n : ℕ) (supply : ℕ → ℤ) :=
  {f : Edge n → ℕ // ∀ v : Fin n,
    (∑ e : Edge n, if head e = v.val + 1 then (f e : ℤ) else 0) + supply (v.val + 1) =
      ∑ e : Edge n, if tail e = v.val + 1 then (f e : ℤ) else 0}

def shiftedSupply (n v : ℕ) : ℤ :=
  if v = n then -(↑(n - 2) : ℤ) else if v = 1 then 0 else 1

def unitSupply (n t v : ℕ) : ℤ :=
  if v = 1 then t else if v = n then -(t : ℤ) else 0

abbrev ShiftedFlow (n : ℕ) := Flow n (shiftedSupply n)

def xAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : 0 < j ∧ j < n then f.val (.inl ⟨j - 1, by omega⟩) else 0

def yAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : j < n then f.val (.inr ⟨j, h⟩) else 0

def noZeroOffsets {n : ℕ} (f : ShiftedFlow n) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | fuel + 1, j, z =>
    if n ≤ j then true
    else if z = 0 then false
    else if z < 0 then noZeroOffsets f fuel (j + 1) (z + yAt f (j + 1))
    else noZeroOffsets f fuel (j + 2) (z - xAt f (j + 2))

def moveChange {n : ℕ} (i : ℕ) : Edge n → ℤ
  | .inl j => if j.val + 1 = i then -1 else if j.val + 1 = i + 2 then 1 else 0
  | .inr j => if j.val = i then 1 else if j.val = i + 1 then -1 else 0

def PointsTo {n : ℕ} (f g : ShiftedFlow n) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true ∧
    ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e

noncomputable def stepCount {n : ℕ} (f : ShiftedFlow n) (outward : Bool) : ℕ :=
  Nat.card {g : ShiftedFlow n // if outward then PointsTo f g else PointsTo g f}

noncomputable def ehrhart (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => Nat.card (Flow n (unitSupply n t))

noncomputable def enumerator (n : ℕ) (outward : Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun k => Nat.card {f : ShiftedFlow n // stepCount f outward = k}

/-! Section 1: Vertex balance sums on Edge n -/

lemma sigma_subtype_ext {α V : Type} {P : α → V → Prop}
    {x y : Σ a : α, { v : V // P a v }} (ha : x.1 = y.1) (hv : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a₁, v₁, _⟩
  rcases y with ⟨a₂, v₂, _⟩
  dsimp at ha hv
  subst ha hv
  rfl

lemma nat_card_sigma_fintype {α : Type} [Fintype α] (β : α → Type) [instB : ∀ a, Finite (β a)] :
    Nat.card (Σ a : α, β a) = ∑ a : α, Nat.card (β a) := by
  let _ : ∀ a : α, Fintype (β a) := fun a => @Fintype.ofFinite (β a) (instB a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm

lemma sum_head_eq {n : ℕ} (g : Edge n → ℤ) (k : ℕ) :
    (∑ e : Edge n, if head e = k then g e else 0) =
      (∑ i : Fin (n - 1), if i.val + 2 = k then g (.inl i) else 0) +
      (∑ i : Fin n, if min n (i.val + 2) = k then g (.inr i) else 0) := by
  rw [Fintype.sum_sum_type]; rfl

lemma sum_tail_eq {n : ℕ} (g : Edge n → ℤ) (k : ℕ) :
    (∑ e : Edge n, if tail e = k then g e else 0) =
      (∑ i : Fin (n - 1), if i.val + 1 = k then g (.inl i) else 0) +
      (∑ i : Fin n, if max 1 i.val = k then g (.inr i) else 0) := by
  rw [Fintype.sum_sum_type]; rfl

lemma fin_sum_ite_eq {m : ℕ} (g : Fin m → ℤ) (idx : ℕ) (h : idx < m) :
    (∑ i : Fin m, if i.val = idx then g i else 0) = g ⟨idx, h⟩ := by
  have h1 : (∑ i : Fin m, if i.val = idx then g i else 0) =
      ∑ i : Fin m, if i = ⟨idx, h⟩ then g i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val = idx
    · rw [if_pos hi, if_pos (Fin.ext hi)]
    · rw [if_neg hi, if_neg (fun heq => hi (congrArg Fin.val heq))]
  rw [h1, Finset.sum_ite_eq']; simp

lemma sum_head_one {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) :
    (∑ e : Edge n, if head e = 1 then g e else 0) = 0 := by
  rw [sum_head_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 2 = 1 then g (.inl i) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  have h2 : (∑ i : Fin n, if min n (i.val + 2) = 1 then g (.inr i) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  omega

lemma sum_tail_n {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) :
    (∑ e : Edge n, if tail e = n then g e else 0) = 0 := by
  rw [sum_tail_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 1 = n then g (.inl i) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  have h2 : (∑ i : Fin n, if max 1 i.val = n then g (.inr i) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  omega

lemma sum_tail_one {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) :
    (∑ e : Edge n, if tail e = 1 then g e else 0) =
      g (.inr ⟨0, by omega⟩) + g (.inl ⟨0, by omega⟩) + g (.inr ⟨1, by omega⟩) := by
  rw [sum_tail_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 1 = 1 then g (.inl i) else 0) =
      g (.inl ⟨0, by omega⟩) := by
    have : (∑ i : Fin (n - 1), if i.val + 1 = 1 then g (.inl i) else 0) =
        ∑ i : Fin (n - 1), if i.val = 0 then g (.inl i) else 0 :=
      Finset.sum_congr rfl fun _ _ => by simp
    rw [this, fin_sum_ite_eq _ 0 (by omega)]
  have h2 : (∑ i : Fin n, if max 1 i.val = 1 then g (.inr i) else 0) =
      g (.inr ⟨0, by omega⟩) + g (.inr ⟨1, by omega⟩) := by
    have hsplit : (∑ i : Fin n, if max 1 i.val = 1 then g (.inr i) else 0) =
        (∑ i : Fin n, if i.val = 0 then g (.inr i) else 0) +
        (∑ i : Fin n, if i.val = 1 then g (.inr i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : i.val = 0
      · rw [if_pos (by omega), if_pos h0, if_neg (by omega), add_zero]
      · by_cases h1' : i.val = 1
        · rw [if_pos (by omega), if_neg h0, if_pos h1', zero_add]
        · rw [if_neg (by omega), if_neg h0, if_neg h1', zero_add]
    rw [hsplit, fin_sum_ite_eq _ 0 (by omega), fin_sum_ite_eq _ 1 (by omega)]
  omega

lemma sum_head_inner {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < n) :
    (∑ e : Edge n, if head e = k then g e else 0) =
      g (.inr ⟨k - 2, by omega⟩) + g (.inl ⟨k - 2, by omega⟩) := by
  rw [sum_head_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 2 = k then g (.inl i) else 0) =
      g (.inl ⟨k - 2, by omega⟩) := by
    have : (∑ i : Fin (n - 1), if i.val + 2 = k then g (.inl i) else 0) =
        ∑ i : Fin (n - 1), if i.val = k - 2 then g (.inl i) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : i.val + 2 = k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this, fin_sum_ite_eq _ (k - 2) (by omega)]
  have h2 : (∑ i : Fin n, if min n (i.val + 2) = k then g (.inr i) else 0) =
      g (.inr ⟨k - 2, by omega⟩) := by
    have : (∑ i : Fin n, if min n (i.val + 2) = k then g (.inr i) else 0) =
        ∑ i : Fin n, if i.val = k - 2 then g (.inr i) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : min n (i.val + 2) = k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this, fin_sum_ite_eq _ (k - 2) (by omega)]
  omega

lemma sum_tail_inner {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < n) :
    (∑ e : Edge n, if tail e = k then g e else 0) =
      g (.inl ⟨k - 1, by omega⟩) + g (.inr ⟨k, by omega⟩) := by
  rw [sum_tail_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 1 = k then g (.inl i) else 0) =
      g (.inl ⟨k - 1, by omega⟩) := by
    have : (∑ i : Fin (n - 1), if i.val + 1 = k then g (.inl i) else 0) =
        ∑ i : Fin (n - 1), if i.val = k - 1 then g (.inl i) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : i.val + 1 = k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this, fin_sum_ite_eq _ (k - 1) (by omega)]
  have h2 : (∑ i : Fin n, if max 1 i.val = k then g (.inr i) else 0) =
      g (.inr ⟨k, by omega⟩) := by
    have : (∑ i : Fin n, if max 1 i.val = k then g (.inr i) else 0) =
        ∑ i : Fin n, if i.val = k then g (.inr i) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : max 1 i.val = k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this, fin_sum_ite_eq _ k (by omega)]
  omega

lemma sum_head_n {n : ℕ} (hn : 2 ≤ n) (g : Edge n → ℤ) :
    (∑ e : Edge n, if head e = n then g e else 0) =
      g (.inr ⟨n - 2, by omega⟩) + g (.inl ⟨n - 2, by omega⟩) + g (.inr ⟨n - 1, by omega⟩) := by
  rw [sum_head_eq]
  have h1 : (∑ i : Fin (n - 1), if i.val + 2 = n then g (.inl i) else 0) =
      g (.inl ⟨n - 2, by omega⟩) := by
    have : (∑ i : Fin (n - 1), if i.val + 2 = n then g (.inl i) else 0) =
        ∑ i : Fin (n - 1), if i.val = n - 2 then g (.inl i) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : i.val + 2 = n
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this, fin_sum_ite_eq _ (n - 2) (by omega)]
  have h2 : (∑ i : Fin n, if min n (i.val + 2) = n then g (.inr i) else 0) =
      g (.inr ⟨n - 2, by omega⟩) + g (.inr ⟨n - 1, by omega⟩) := by
    have hsplit : (∑ i : Fin n, if min n (i.val + 2) = n then g (.inr i) else 0) =
        (∑ i : Fin n, if i.val = n - 2 then g (.inr i) else 0) +
        (∑ i : Fin n, if i.val = n - 1 then g (.inr i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      by_cases ha : i.val = n - 2
      · rw [if_pos (by omega), if_pos ha, if_neg (by omega), add_zero]
      · by_cases hb : i.val = n - 1
        · rw [if_pos (by omega), if_neg ha, if_pos hb, zero_add]
        · rw [if_neg (by omega), if_neg ha, if_neg hb, zero_add]
    rw [hsplit, fin_sum_ite_eq _ (n - 2) (by omega), fin_sum_ite_eq _ (n - 1) (by omega)]
  omega

lemma moveChange_balance {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n) (v : Fin n) :
    (∑ e : Edge n, if head e = v.val + 1 then moveChange (n := n) i e else 0) =
      ∑ e : Edge n, if tail e = v.val + 1 then moveChange (n := n) i e else 0 := by
  by_cases hv0 : v.val = 0
  · have hk : v.val + 1 = 1 := by omega
    rw [hk, sum_head_one hn, sum_tail_one hn]
    dsimp [moveChange]; split_ifs <;> omega
  · by_cases hvn : v.val + 1 = n
    · rw [hvn, sum_head_n hn, sum_tail_n hn]
      dsimp [moveChange]; split_ifs <;> omega
    · have hk1 : 2 ≤ v.val + 1 := by omega
      have hk2 : v.val + 1 < n := by omega
      rw [sum_head_inner hn _ hk1 hk2, sum_tail_inner hn _ hk1 hk2]
      dsimp [moveChange]; split_ifs <;> omega

lemma moveChange_inj {n : ℕ} {i₁ i₂ : ℕ} (h1 : i₁ < n)
    (heq : ∀ e : Edge n, moveChange (n := n) i₁ e = moveChange (n := n) i₂ e) : i₁ = i₂ := by
  have h := heq (.inr ⟨i₁, h1⟩)
  dsimp [moveChange] at h
  split_ifs at h <;> omega

def edgeX {n : ℕ} (w : Edge n → ℕ) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k < n then w (.inl ⟨k - 1, by omega⟩) else 0

def edgeY {n : ℕ} (w : Edge n → ℕ) (k : ℕ) : ℕ :=
  if h : k < n then w (.inr ⟨k, h⟩) else 0

def fx {n : ℕ} (f : ShiftedFlow n) (k : ℕ) : ℕ := edgeX f.val k
def fy {n : ℕ} (f : ShiftedFlow n) (k : ℕ) : ℕ := edgeY f.val k

lemma fx_coe {n : ℕ} (f : ShiftedFlow n) (k : ℕ) : (fx f k : ℤ) = xAt f k := by
  unfold fx edgeX xAt; split_ifs <;> rfl

lemma fy_coe {n : ℕ} (f : ShiftedFlow n) (k : ℕ) : (fy f k : ℤ) = yAt f k := by
  unfold fy edgeY yAt; split_ifs <;> rfl

lemma shifted_at_one {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    fy f 0 = 0 ∧ fx f 1 = 0 ∧ fy f 1 = 0 := by
  have hv := f.2 ⟨0, by omega⟩
  dsimp only at hv
  rw [sum_head_one hn (fun e => (f.1 e : ℤ)), sum_tail_one hn (fun e => (f.1 e : ℤ))] at hv
  have hs : shiftedSupply n 1 = 0 := by unfold shiftedSupply; omega
  rw [hs] at hv
  have h0 : fy f 0 = f.1 (.inr ⟨0, by omega⟩) := dif_pos (by omega)
  have h1 : fx f 1 = f.1 (.inl ⟨0, by omega⟩) := dif_pos (by omega)
  have h2 : fy f 1 = f.1 (.inr ⟨1, by omega⟩) := dif_pos (by omega)
  omega

lemma shifted_at_inner {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < n) :
    fx f k + fy f k = fy f (k - 2) + fx f (k - 1) + 1 := by
  have hv := f.2 ⟨k - 1, by omega⟩
  have hkv : (⟨k - 1, by omega⟩ : Fin n).val + 1 = k := by dsimp; omega
  rw [hkv, sum_head_inner hn (fun e => (f.1 e : ℤ)) hk1 hk2,
      sum_tail_inner hn (fun e => (f.1 e : ℤ)) hk1 hk2] at hv
  have hs : shiftedSupply n k = 1 := by unfold shiftedSupply; split_ifs <;> omega
  rw [hs] at hv
  have e1 : fx f k = f.1 (.inl ⟨k - 1, by omega⟩) := dif_pos (by omega)
  have e2 : fy f k = f.1 (.inr ⟨k, by omega⟩) := dif_pos (by omega)
  have e3 : fy f (k - 2) = f.1 (.inr ⟨k - 2, by omega⟩) := dif_pos (by omega)
  have e4 : fx f (k - 1) = f.1 (.inl ⟨k - 2, by omega⟩) := dif_pos (by omega)
  omega

lemma shifted_at_n {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    fy f (n - 2) + fx f (n - 1) + fy f (n - 1) = n - 2 := by
  have hv := f.2 ⟨n - 1, by omega⟩
  have hkv : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
  rw [hkv, sum_head_n hn (fun e => (f.1 e : ℤ)), sum_tail_n hn (fun e => (f.1 e : ℤ))] at hv
  have hs : shiftedSupply n n = -(↑(n - 2) : ℤ) := by unfold shiftedSupply; simp
  rw [hs] at hv
  have e1 : fy f (n - 2) = f.1 (.inr ⟨n - 2, by omega⟩) := dif_pos (by omega)
  have e2 : fx f (n - 1) = f.1 (.inl ⟨n - 2, by omega⟩) := dif_pos (by omega)
  have e3 : fy f (n - 1) = f.1 (.inr ⟨n - 1, by omega⟩) := dif_pos (by omega)
  omega

lemma unit_at_one {n t : ℕ} (hn : 2 ≤ n) (w : Flow n (unitSupply n t)) :
    edgeY w.1 0 + edgeX w.1 1 + edgeY w.1 1 = t := by
  have hv := w.2 ⟨0, by omega⟩
  dsimp only at hv
  rw [sum_head_one hn (fun e => (w.1 e : ℤ)), sum_tail_one hn (fun e => (w.1 e : ℤ))] at hv
  have hs : unitSupply n t 1 = (t : ℤ) := by unfold unitSupply; rfl
  rw [hs] at hv
  have h0 : edgeY w.1 0 = w.1 (.inr ⟨0, by omega⟩) := dif_pos (by omega)
  have h1 : edgeX w.1 1 = w.1 (.inl ⟨0, by omega⟩) := dif_pos (by omega)
  have h2 : edgeY w.1 1 = w.1 (.inr ⟨1, by omega⟩) := dif_pos (by omega)
  omega

lemma unit_at_inner {n t : ℕ} (hn : 2 ≤ n) (w : Flow n (unitSupply n t)) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < n) :
    edgeX w.1 k + edgeY w.1 k = edgeY w.1 (k - 2) + edgeX w.1 (k - 1) := by
  have hv := w.2 ⟨k - 1, by omega⟩
  have hkv : (⟨k - 1, by omega⟩ : Fin n).val + 1 = k := by dsimp; omega
  rw [hkv, sum_head_inner hn (fun e => (w.1 e : ℤ)) hk1 hk2,
      sum_tail_inner hn (fun e => (w.1 e : ℤ)) hk1 hk2] at hv
  have hs : unitSupply n t k = 0 := by unfold unitSupply; split_ifs <;> omega
  rw [hs] at hv
  have e1 : edgeX w.1 k = w.1 (.inl ⟨k - 1, by omega⟩) := dif_pos (by omega)
  have e2 : edgeY w.1 k = w.1 (.inr ⟨k, by omega⟩) := dif_pos (by omega)
  have e3 : edgeY w.1 (k - 2) = w.1 (.inr ⟨k - 2, by omega⟩) := dif_pos (by omega)
  have e4 : edgeX w.1 (k - 1) = w.1 (.inl ⟨k - 2, by omega⟩) := dif_pos (by omega)
  omega

/-! Section 2: Masked vectors, generating series, and list splitting -/

def ValidVec : List Bool → List ℕ → Prop
  | [], [] => True
  | b :: bs, v :: vs => (b = true → 1 ≤ v) ∧ ValidVec bs vs
  | _, _ => False

abbrev MVecSum (M : List Bool) (t : ℕ) : Type :=
  { V : List ℕ // ValidVec M V ∧ V.sum = t }

lemma validVec_length : ∀ {M : List Bool} {V : List ℕ}, ValidVec M V → V.length = M.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) (validVec_length h)

lemma validVec_append : ∀ {M₁ M₂ : List Bool} {V₁ V₂ : List ℕ},
    ValidVec M₁ V₁ → ValidVec M₂ V₂ → ValidVec (M₁ ++ M₂) (V₁ ++ V₂)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, ⟨hv, h1⟩, h2 => ⟨hv, validVec_append h1 h2⟩

lemma validVec_take_drop : ∀ {M₁ M₂ : List Bool} {V : List ℕ},
    ValidVec (M₁ ++ M₂) V → ValidVec M₁ (V.take M₁.length) ∧ ValidVec M₂ (V.drop M₁.length)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _ :: _, ⟨hv, h⟩ =>
    let ⟨h1, h2⟩ := validVec_take_drop h
    ⟨⟨hv, h1⟩, h2⟩

lemma validVec_reverse : ∀ {M : List Bool} {V : List ℕ},
    ValidVec M V → ValidVec M.reverse V.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hv, h⟩ => by
    simp only [List.reverse_cons]
    exact validVec_append (validVec_reverse h) ⟨hv, trivial⟩

lemma validVec_true_mem_pos : ∀ {M : List Bool} {V : List ℕ},
    ValidVec M V → true ∈ M → 1 ≤ V.sum
  | [], _, _, hm => by simp at hm
  | _ :: _, [], hV, _ => False.elim hV
  | _ :: _, _ :: _, hV, hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · have := hV.1 rfl; simp; omega
    · have := validVec_true_mem_pos hV.2 hm; simp; omega

noncomputable def maskSeries (M : List Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun t => (Nat.card (MVecSum M t) : ℤ)

def mvecNilZeroEquiv : MVecSum [] 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], trivial, rfl⟩
  left_inv x := by
    rcases x with ⟨V, hV, _⟩
    cases V with
    | nil => rfl
    | cons _ _ => exact False.elim hV
  right_inv _ := rfl

lemma card_mvec_nil (t : ℕ) :
    Nat.card (MVecSum [] t) = if t = 0 then 1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [if_pos rfl, Nat.card_congr mvecNilZeroEquiv, Nat.card_unique]
  · rw [if_neg ht]
    have hE : IsEmpty (MVecSum [] t) := ⟨fun x => by
      rcases x with ⟨V, hV, hs⟩
      cases V with
      | nil => exact ht hs.symm
      | cons _ _ => exact hV⟩
    exact @Nat.card_of_isEmpty _ hE

lemma mvec_nonempty_head_lt {b : Bool} {bs : List Bool} {t : ℕ} (x : MVecSum (b :: bs) t) :
    x.1.head! < t + 1 ∧ x.1.tail.sum = t - x.1.head! ∧ ValidVec bs x.1.tail ∧
      (b = true → 1 ≤ x.1.head!) ∧ x.1.head! :: x.1.tail = x.1 := by
  rcases x with ⟨V, hV, hs⟩
  cases V with
  | nil => exact False.elim hV
  | cons v vs =>
    simp only [List.head!_cons, List.tail_cons]
    simp only [List.sum_cons] at hs
    exact ⟨by omega, by omega, hV.2, hV.1, trivial⟩

def mvecFalseConsEquiv (bs : List Bool) (t : ℕ) :
    MVecSum (false :: bs) t ≃ Σ v : Fin (t + 1), MVecSum bs (t - v.val) where
  toFun x :=
    have h := mvec_nonempty_head_lt x
    ⟨⟨x.1.head!, h.1⟩, ⟨x.1.tail, h.2.2.1, h.2.1⟩⟩
  invFun y :=
    ⟨y.1.val :: y.2.1, ⟨fun h => Bool.noConfusion h, y.2.2.1⟩, by
      have h1 := y.2.2.2; have h2 := y.1.isLt
      simp [List.sum_cons]; omega⟩
  left_inv x := Subtype.ext (mvec_nonempty_head_lt x).2.2.2.2
  right_inv y := by
    apply sigma_subtype_ext
    · apply Fin.ext; rfl
    · rfl

def mvecTrueConsSuccEquiv (bs : List Bool) (t : ℕ) :
    MVecSum (true :: bs) (t + 1) ≃ MVecSum (false :: bs) t where
  toFun x :=
    have h := mvec_nonempty_head_lt x
    have hv1 : 1 ≤ x.1.head! := h.2.2.2.1 rfl
    ⟨(x.1.head! - 1) :: x.1.tail, ⟨fun hc => Bool.noConfusion hc, h.2.2.1⟩, by
      simp [List.sum_cons]; omega⟩
  invFun y :=
    have h := mvec_nonempty_head_lt y
    ⟨(y.1.head! + 1) :: y.1.tail, ⟨fun _ => by omega, h.2.2.1⟩, by
      simp [List.sum_cons]; omega⟩
  left_inv x := by
    have h := mvec_nonempty_head_lt x
    have hv1 : 1 ≤ x.1.head! := h.2.2.2.1 rfl
    apply Subtype.ext
    dsimp only
    show (x.1.head! - 1 + 1) :: x.1.tail = x.1
    rw [Nat.sub_add_cancel hv1, h.2.2.2.2]
  right_inv y := by
    have h := mvec_nonempty_head_lt y
    apply Subtype.ext
    dsimp only
    show (y.1.head! + 1 - 1) :: y.1.tail = y.1
    simpa using h.2.2.2.2

lemma mvec_finite : ∀ (M : List Bool) (t : ℕ), Finite (MVecSum M t)
  | [], t => by
    by_cases ht : t = 0
    · subst ht; exact Finite.of_equiv Unit mvecNilZeroEquiv.symm
    · have : IsEmpty (MVecSum [] t) := ⟨fun x => by
        rcases x with ⟨V, hV, hs⟩
        cases V with
        | nil => exact ht hs.symm
        | cons _ _ => exact hV⟩
      infer_instance
  | false :: bs, t => by
    have : ∀ v : Fin (t + 1), Finite (MVecSum bs (t - v.val)) := fun _ => mvec_finite bs _
    exact Finite.of_equiv _ (mvecFalseConsEquiv bs t).symm
  | true :: bs, 0 => by
    have : IsEmpty (MVecSum (true :: bs) 0) := ⟨fun x => by
      have h := mvec_nonempty_head_lt x
      have := h.2.2.2.1 rfl; omega⟩
    infer_instance
  | true :: bs, t + 1 => by
    have : ∀ v : Fin (t + 1), Finite (MVecSum bs (t - v.val)) := fun _ => mvec_finite bs _
    exact Finite.of_equiv _ ((mvecTrueConsSuccEquiv bs t).trans (mvecFalseConsEquiv bs t)).symm

instance instFiniteMVecSum (M : List Bool) (t : ℕ) : Finite (MVecSum M t) := mvec_finite M t

lemma card_mvec_false_cons (bs : List Bool) (t : ℕ) :
    Nat.card (MVecSum (false :: bs) t) = ∑ v : Fin (t + 1), Nat.card (MVecSum bs (t - v.val)) := by
  rw [Nat.card_congr (mvecFalseConsEquiv bs t), nat_card_sigma_fintype]

lemma card_mvec_false_succ (bs : List Bool) (t : ℕ) :
    Nat.card (MVecSum (false :: bs) (t + 1)) =
      Nat.card (MVecSum bs (t + 1)) + Nat.card (MVecSum (false :: bs) t) := by
  rw [card_mvec_false_cons bs (t + 1), card_mvec_false_cons bs t, Fin.sum_univ_succ]
  simp

lemma one_sub_X_mul_maskSeries_false (bs : List Bool) :
    (1 - PowerSeries.X : PowerSeries ℤ) * maskSeries (false :: bs) = maskSeries bs := by
  ext t
  rw [sub_mul, one_mul, map_sub]
  cases t with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero]
    simp only [maskSeries, PowerSeries.coeff_mk, card_mvec_false_cons bs 0]
    rw [Fin.sum_univ_one]; simp
  | succ t =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [maskSeries, PowerSeries.coeff_mk, card_mvec_false_succ bs t]
    push_cast; ring

lemma maskSeries_true_cons (bs : List Bool) :
    maskSeries (true :: bs) = (PowerSeries.X : PowerSeries ℤ) * maskSeries (false :: bs) := by
  ext t
  cases t with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp only [maskSeries, PowerSeries.coeff_mk]
    have hE : IsEmpty (MVecSum (true :: bs) 0) := ⟨fun x => by
      have h := mvec_nonempty_head_lt x
      have := h.2.2.2.1 rfl; omega⟩
    rw [@Nat.card_of_isEmpty _ hE]; rfl
  | succ t =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [maskSeries, PowerSeries.coeff_mk, Nat.card_congr (mvecTrueConsSuccEquiv bs t)]

lemma mul_maskSeries_eq (M : List Bool) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ M.length * maskSeries M =
      (PowerSeries.X : PowerSeries ℤ) ^ (M.count true) := by
  induction M with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, List.count_nil]
    ext t
    simp only [maskSeries, PowerSeries.coeff_mk, card_mvec_nil, PowerSeries.coeff_one]
    split_ifs <;> simp
  | cons b bs ih =>
    cases b with
    | false =>
      have hc : (false :: bs).count true = bs.count true := by simp
      simp only [List.length_cons, hc]
      calc
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (bs.length + 1) * maskSeries (false :: bs)
            = (1 - PowerSeries.X : PowerSeries ℤ) ^ bs.length *
                ((1 - PowerSeries.X : PowerSeries ℤ) * maskSeries (false :: bs)) := by ring
        _ = (1 - PowerSeries.X : PowerSeries ℤ) ^ bs.length * maskSeries bs := by
              rw [one_sub_X_mul_maskSeries_false]
        _ = (PowerSeries.X : PowerSeries ℤ) ^ bs.count true := ih
    | true =>
      have hc : (true :: bs).count true = bs.count true + 1 := by simp
      simp only [List.length_cons, hc, maskSeries_true_cons]
      calc
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (bs.length + 1) *
            ((PowerSeries.X : PowerSeries ℤ) * maskSeries (false :: bs))
            = (PowerSeries.X : PowerSeries ℤ) *
                ((1 - PowerSeries.X : PowerSeries ℤ) ^ bs.length *
                  ((1 - PowerSeries.X : PowerSeries ℤ) * maskSeries (false :: bs))) := by ring
        _ = (PowerSeries.X : PowerSeries ℤ) *
              ((1 - PowerSeries.X : PowerSeries ℤ) ^ bs.length * maskSeries bs) := by
              rw [one_sub_X_mul_maskSeries_false]
        _ = (PowerSeries.X : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ bs.count true := by
              rw [ih]
        _ = (PowerSeries.X : PowerSeries ℤ) ^ (bs.count true + 1) := by ring

def leftPos (L : List Bool) (s : ℕ) : List Bool := L.take s ++ [true]
def rightPos (L : List Bool) (s : ℕ) : List Bool := false :: L.drop (s + 1)
def leftOut (M : List Bool) (s : ℕ) : List Bool := M.take s ++ [decide (1 ≤ s)]
def rightOut (M : List Bool) (s : ℕ) : List Bool := false :: M.drop (s + 1)
def leftIn (M : List Bool) (s : ℕ) : List Bool := M.take s ++ [false]
def rightIn (M : List Bool) (s : ℕ) : List Bool := decide (s + 1 < M.length) :: M.drop (s + 1)

def stepLeft (outward : Bool) (M : List Bool) (s : ℕ) : List Bool :=
  if outward then leftOut M s else leftIn M s

def stepRight (outward : Bool) (M : List Bool) (s : ℕ) : List Bool :=
  if outward then rightOut M s else rightIn M s

abbrev StepDom (outward : Bool) (M : List Bool) (wx wy : ℕ) : Type :=
  { t : ℕ × List ℕ × List ℕ //
    t.1 < M.length ∧ ValidVec (stepLeft outward M t.1) t.2.1 ∧
      ValidVec (stepRight outward M t.1) t.2.2 ∧ t.2.1.sum = wx ∧ t.2.2.sum = wy }

abbrev SplitCod (M : List Bool) (wx wy : ℕ) : Type :=
  { V : List ℕ // ValidVec M V ∧ V.sum = wx + wy }

def MaskInv (outward : Bool) (MA MB : List Bool) : Prop :=
  if outward then ∃ t, MA = false :: t else ∃ init, MB = init ++ [false]

def mergeSplit : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a :: _, b :: vs => (a + b) :: vs
  | s + 1, v0 :: bs, cs => v0 :: mergeSplit s bs cs
  | _, _, _ => []

def unmergePos : List ℕ → ℕ → ℕ × List ℕ × List ℕ
  | [], _ => (0, [], [])
  | v0 :: vs, wx =>
    if wx ≤ v0 then
      (0, [wx], (v0 - wx) :: vs)
    else
      let r := unmergePos vs (wx - v0)
      (r.1 + 1, v0 :: r.2.1, r.2.2)

lemma leftPos_mem_true (L : List Bool) (s : ℕ) : true ∈ leftPos L s := by
  unfold leftPos; simp

lemma mergeSplit_valid_pos : ∀ (L : List Bool) (s : ℕ) (B C : List ℕ) (wx wy : ℕ),
    s < L.length → ValidVec (leftPos L s) B → ValidVec (rightPos L s) C →
    B.sum = wx → C.sum = wy →
    ValidVec L (mergeSplit s B C) ∧ 1 ≤ wx ∧ (mergeSplit s B C).sum = wx + wy ∧
      unmergePos (mergeSplit s B C) wx = (s, B, C)
  | [], s, _, _, _, _, hs, _, _, _, _ => by simp at hs
  | _ :: _, 0, B, C, wx, wy, _, hB, hC, hBx, hCy => by
    cases B with
    | nil => exact False.elim hB
    | cons a Btl =>
      cases Btl with
      | cons _ _ => exact False.elim hB.2
      | nil =>
        cases C with
        | nil => exact False.elim hC
        | cons bval Ctl =>
          have ha1 : 1 ≤ a := hB.1 rfl
          simp only [List.sum_cons, List.sum_nil, add_zero] at hBx hCy
          have hle : wx ≤ a + bval := by omega
          refine ⟨⟨fun _ => by omega, hC.2⟩, by omega, ?_, ?_⟩
          · simp [mergeSplit]; omega
          · simp only [mergeSplit, unmergePos, if_pos hle]
            subst hBx; simp
  | _ :: L, s + 1, B, C, wx, wy, hs, hB, hC, hBx, hCy => by
    cases B with
    | nil => exact False.elim hB
    | cons v0 Btl =>
      have hs' : s < L.length := by simp at hs; omega
      have hBpos : 1 ≤ Btl.sum := validVec_true_mem_pos hB.2 (leftPos_mem_true L s)
      simp only [List.sum_cons] at hBx
      have hwx_sub : Btl.sum = wx - v0 := by omega
      have hnot : ¬ wx ≤ v0 := by omega
      obtain ⟨hV, _, hsum, hunm⟩ :=
        mergeSplit_valid_pos L s Btl C (wx - v0) wy hs' hB.2 hC hwx_sub hCy
      refine ⟨⟨hB.1, hV⟩, by omega, ?_, ?_⟩
      · simp [mergeSplit, hsum]; omega
      · simp [mergeSplit, unmergePos, if_neg hnot, hunm]

lemma unmergePos_valid : ∀ (L : List Bool) (V : List ℕ) (wx wy : ℕ),
    ValidVec L V → 1 ≤ wx → V.sum = wx + wy →
    let r := unmergePos V wx
    r.1 < L.length ∧ ValidVec (leftPos L r.1) r.2.1 ∧ ValidVec (rightPos L r.1) r.2.2 ∧
      r.2.1.sum = wx ∧ r.2.2.sum = wy ∧ mergeSplit r.1 r.2.1 r.2.2 = V
  | [], [], wx, wy, _, h1, hsum => by simp at hsum; omega
  | _ :: L, v0 :: vs, wx, wy, ⟨hv0, hvs⟩, h1, hsum => by
    simp only [List.sum_cons] at hsum
    by_cases hle : wx ≤ v0
    · simp only [unmergePos, if_pos hle]
      refine ⟨by simp, ⟨fun _ => h1, trivial⟩, ⟨fun h => Bool.noConfusion h, hvs⟩,
        by simp, by simp; omega, ?_⟩
      simp [mergeSplit, Nat.add_sub_of_le hle]
    · simp only [unmergePos, if_neg hle]
      obtain ⟨hs, hB, hC, hBx, hCy, hm⟩ :=
        unmergePos_valid L vs (wx - v0) wy hvs (by omega) (by omega)
      refine ⟨by simp; omega, ⟨hv0, hB⟩, hC, ?_, hCy, ?_⟩
      · simp [hBx]; omega
      · simp [mergeSplit, hm]

def unmergeOut : List ℕ → ℕ → ℕ × List ℕ × List ℕ
  | [], _ => (0, [], [])
  | v0 :: vs, wx =>
    if wx ≤ v0 then
      (0, [wx], (v0 - wx) :: vs)
    else
      let r := unmergePos vs (wx - v0)
      (r.1 + 1, v0 :: r.2.1, r.2.2)

lemma outSplit_fwd (L : List Bool) (s : ℕ) (B C : List ℕ) (wx wy : ℕ)
    (hs : s < (false :: L).length) (hB : ValidVec (leftOut (false :: L) s) B)
    (hC : ValidVec (rightOut (false :: L) s) C) (hBx : B.sum = wx) (hCy : C.sum = wy) :
    ValidVec (false :: L) (mergeSplit s B C) ∧ (mergeSplit s B C).sum = wx + wy ∧
      unmergeOut (mergeSplit s B C) wx = (s, B, C) := by
  cases s with
  | zero =>
    cases B with
    | nil => exact False.elim hB
    | cons a Btl =>
      cases Btl with
      | cons _ _ => exact False.elim hB.2
      | nil =>
        cases C with
        | nil => exact False.elim hC
        | cons bval Ctl =>
          simp only [List.sum_cons, List.sum_nil, add_zero] at hBx hCy
          have hle : wx ≤ a + bval := by omega
          refine ⟨⟨fun h => Bool.noConfusion h, hC.2⟩, ?_, ?_⟩
          · simp [mergeSplit]; omega
          · simp only [mergeSplit, unmergeOut, if_pos hle]
            subst hBx; simp
  | succ s =>
    cases B with
    | nil => exact False.elim hB
    | cons v0 Btl =>
      have hs' : s < L.length := by simp at hs; omega
      have hB' : ValidVec (leftPos L s) Btl := hB.2
      have hBpos : 1 ≤ Btl.sum := validVec_true_mem_pos hB' (leftPos_mem_true L s)
      simp only [List.sum_cons] at hBx
      have hnot : ¬ wx ≤ v0 := by omega
      obtain ⟨hV, _, hsum, hunm⟩ :=
        mergeSplit_valid_pos L s Btl C (wx - v0) wy hs' hB' hC (by omega) hCy
      refine ⟨⟨fun h => Bool.noConfusion h, hV⟩, ?_, ?_⟩
      · simp [mergeSplit, hsum]; omega
      · simp [mergeSplit, unmergeOut, if_neg hnot, hunm]

lemma outSplit_bwd (L : List Bool) (V : List ℕ) (wx wy : ℕ)
    (hV : ValidVec (false :: L) V) (hsum : V.sum = wx + wy) :
    let r := unmergeOut V wx
    r.1 < (false :: L).length ∧ ValidVec (leftOut (false :: L) r.1) r.2.1 ∧
      ValidVec (rightOut (false :: L) r.1) r.2.2 ∧
      r.2.1.sum = wx ∧ r.2.2.sum = wy ∧ mergeSplit r.1 r.2.1 r.2.2 = V := by
  cases V with
  | nil => exact False.elim hV
  | cons v0 vs =>
    simp only [List.sum_cons] at hsum
    by_cases hle : wx ≤ v0
    · simp only [unmergeOut, if_pos hle]
      refine ⟨by simp, ⟨fun h => Bool.noConfusion h, trivial⟩,
        ⟨fun h => Bool.noConfusion h, hV.2⟩, by simp, by simp; omega, ?_⟩
      simp [mergeSplit, Nat.add_sub_of_le hle]
    · simp only [unmergeOut, if_neg hle]
      obtain ⟨hs, hB, hC, hBx, hCy, hm⟩ :=
        unmergePos_valid L vs (wx - v0) wy hV.2 (by omega) (by omega)
      refine ⟨by simp; omega, ⟨fun h => Bool.noConfusion h, hB⟩, hC, ?_, hCy, ?_⟩
      · simp [hBx]; omega
      · simp [mergeSplit, hm]

def outStepEquiv (L : List Bool) (wx wy : ℕ) :
    StepDom true (false :: L) wx wy ≃ SplitCod (false :: L) wx wy where
  toFun x :=
    have h := outSplit_fwd L x.1.1 x.1.2.1 x.1.2.2 wx wy
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    ⟨mergeSplit x.1.1 x.1.2.1 x.1.2.2, h.1, h.2.1⟩
  invFun y :=
    have h := outSplit_bwd L y.1 wx wy y.2.1 y.2.2
    ⟨unmergeOut y.1 wx, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  left_inv x := Subtype.ext
    (outSplit_fwd L x.1.1 x.1.2.1 x.1.2.2 wx wy
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).2.2
  right_inv y := Subtype.ext
    (outSplit_bwd L y.1 wx wy y.2.1 y.2.2).2.2.2.2.2

lemma reverse_drop_eq_take_reverse {α : Type} :
    ∀ (M : List α) (k : ℕ), (M.drop k).reverse = M.reverse.take (M.length - k)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, k + 1 => by
    simp only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right, List.reverse_cons]
    rw [reverse_drop_eq_take_reverse xs k]
    have hle : xs.length - k ≤ xs.reverse.length := by simp
    rw [List.take_append_of_le_length hle]

lemma reverse_take_eq_drop_reverse {α : Type} (M : List α) (k : ℕ) (hk : k ≤ M.length) :
    (M.take k).reverse = M.reverse.drop (M.length - k) := by
  have h := reverse_drop_eq_take_reverse M.reverse (M.length - k)
  rw [List.reverse_reverse, List.length_reverse, Nat.sub_sub_self hk] at h
  have h2 := congrArg List.reverse h
  simpa [List.reverse_reverse] using h2.symm

lemma rightIn_rev (L : List Bool) (s : ℕ) :
    (rightIn (L ++ [false]) s).reverse = leftOut (false :: L.reverse) (L.length - s) := by
  have hlen : (L ++ [false]).length = L.length + 1 := by simp
  have hrev : (L ++ [false]).reverse = false :: L.reverse := by simp
  simp only [rightIn, leftOut, List.reverse_cons]
  rw [reverse_drop_eq_take_reverse (L ++ [false]) (s + 1), hrev, hlen]
  have h1 : L.length + 1 - (s + 1) = L.length - s := by omega
  have h2 : decide (s + 1 < L.length + 1) = decide (1 ≤ L.length - s) := by
    by_cases h : s + 1 < L.length + 1
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  rw [h1, h2]

lemma leftIn_rev (L : List Bool) (s : ℕ) (hs : s < (L ++ [false]).length) :
    (leftIn (L ++ [false]) s).reverse = rightOut (false :: L.reverse) (L.length - s) := by
  have hlen : (L ++ [false]).length = L.length + 1 := by simp
  have hrev : (L ++ [false]).reverse = false :: L.reverse := by simp
  simp only [leftIn, rightOut, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [reverse_take_eq_drop_reverse (L ++ [false]) s (by simp at hs; omega), hrev, hlen]
  have h1 : L.length + 1 - s = L.length - s + 1 := by simp at hs; omega
  rw [h1]

def inToOutEquiv (L : List Bool) (wx wy : ℕ) :
    StepDom false (L ++ [false]) wx wy ≃ StepDom true (false :: L.reverse) wy wx where
  toFun x :=
    have hs : x.1.1 < (L ++ [false]).length := x.2.1
    have hs' : L.length - x.1.1 < (false :: L.reverse).length := by simp
    have hC0 : ValidVec (rightIn (L ++ [false]) x.1.1) x.1.2.2 := x.2.2.2.1
    have hB0 : ValidVec (leftIn (L ++ [false]) x.1.1) x.1.2.1 := x.2.2.1
    have hC : ValidVec (leftOut (false :: L.reverse) (L.length - x.1.1)) x.1.2.2.reverse := by
      rw [← rightIn_rev L x.1.1]; exact validVec_reverse hC0
    have hB : ValidVec (rightOut (false :: L.reverse) (L.length - x.1.1)) x.1.2.1.reverse := by
      rw [← leftIn_rev L x.1.1 hs]; exact validVec_reverse hB0
    ⟨(L.length - x.1.1, x.1.2.2.reverse, x.1.2.1.reverse), hs', hC, hB,
      (List.sum_reverse x.1.2.2).trans x.2.2.2.2.2,
      (List.sum_reverse x.1.2.1).trans x.2.2.2.2.1⟩
  invFun y :=
    have hs' : y.1.1 < (false :: L.reverse).length := y.2.1
    have hs : L.length - y.1.1 < (L ++ [false]).length := by simp
    have hss : L.length - (L.length - y.1.1) = y.1.1 := by simp at hs'; omega
    have hR0 : ValidVec (rightOut (false :: L.reverse) y.1.1) y.1.2.2 := y.2.2.2.1
    have hL0 : ValidVec (leftOut (false :: L.reverse) y.1.1) y.1.2.1 := y.2.2.1
    have hB : ValidVec (leftIn (L ++ [false]) (L.length - y.1.1)) y.1.2.2.reverse := by
      have hr := validVec_reverse hR0
      rw [← hss, ← leftIn_rev L (L.length - y.1.1) hs, List.reverse_reverse] at hr
      exact hr
    have hC : ValidVec (rightIn (L ++ [false]) (L.length - y.1.1)) y.1.2.1.reverse := by
      have hr := validVec_reverse hL0
      rw [← hss, ← rightIn_rev L (L.length - y.1.1), List.reverse_reverse] at hr
      exact hr
    ⟨(L.length - y.1.1, y.1.2.2.reverse, y.1.2.1.reverse), hs, hB, hC,
      (List.sum_reverse y.1.2.2).trans y.2.2.2.2.2,
      (List.sum_reverse y.1.2.1).trans y.2.2.2.2.1⟩
  left_inv x := by
    rcases x with ⟨⟨s, B, C⟩, hs, _⟩
    apply Subtype.ext
    have hlen : s ≤ L.length := by simp at hs; omega
    simp [Nat.sub_sub_self hlen]
  right_inv y := by
    rcases y with ⟨⟨s', B', C'⟩, hs', _⟩
    apply Subtype.ext
    have hlen : s' ≤ L.length := by simp at hs'; omega
    simp [Nat.sub_sub_self hlen]

def inStepEquiv (L : List Bool) (wx wy : ℕ) :
    StepDom false (L ++ [false]) wx wy ≃ SplitCod (L ++ [false]) wx wy :=
  (inToOutEquiv L wx wy).trans <|
    (outStepEquiv L.reverse wy wx).trans
      { toFun := fun z =>
          ⟨z.1.reverse, by have hr := validVec_reverse z.2.1; simpa using hr,
            by simp [z.2.2, add_comm]⟩
        invFun := fun z =>
          ⟨z.1.reverse, by have hr := validVec_reverse z.2.1; simpa using hr,
            by simp [z.2.2, add_comm]⟩
        left_inv := fun z => Subtype.ext (List.reverse_reverse z.1)
        right_inv := fun z => Subtype.ext (List.reverse_reverse z.1) }

noncomputable def stepSplitEquiv (outward : Bool) (MA MB : List Bool)
    (hinv : MaskInv outward MA MB) (wx wy : ℕ) :
    StepDom outward (MA ++ MB) wx wy ≃ SplitCod (MA ++ MB) wx wy := by
  cases outward with
  | true =>
    have hex : ∃ L, MA ++ MB = false :: L := by
      rcases hinv with ⟨t, rfl⟩; exact ⟨t ++ MB, rfl⟩
    let L := Classical.choose hex
    have hL : MA ++ MB = false :: L := Classical.choose_spec hex
    exact (hL ▸ outStepEquiv L wx wy)
  | false =>
    have hex : ∃ L, MA ++ MB = L ++ [false] := by
      rcases hinv with ⟨init, rfl⟩; exact ⟨MA ++ init, (List.append_assoc MA init [false]).symm⟩
    let L := Classical.choose hex
    have hL : MA ++ MB = L ++ [false] := Classical.choose_spec hex
    exact (hL ▸ inStepEquiv L wx wy)

/-! Section 3: Inductive cut cardinality identity and Flow equivalences -/

inductive UTree : Type
  | base (wA wB wC : ℕ) : UTree
  | step (prev : UTree) (wx wy : ℕ) : UTree

def uTreeCut : UTree → ℕ × ℕ × ℕ
  | .base wA wB wC => (wA, wB, wC)
  | .step prev wx wy => ((uTreeCut prev).2.2, wx, wy)

def UValid : ℕ → UTree → Prop
  | 0, .base _ _ _ => True
  | m + 1, .step prev wx wy => UValid m prev ∧ wx + wy = (uTreeCut prev).1 + (uTreeCut prev).2.1
  | _, _ => False

abbrev UCut (m wA wB wC : ℕ) : Type :=
  { t : UTree // UValid m t ∧ uTreeCut t = (wA, wB, wC) }

inductive STree : Type
  | base : STree
  | step (prev : STree) (fx fy : ℕ) : STree

def sTreeCut : STree → ℕ × ℕ × ℕ
  | .base => (0, 0, 0)
  | .step prev fx fy => ((sTreeCut prev).2.2, fx, fy)

def SValid : ℕ → STree → Prop
  | 0, .base => True
  | m + 1, .step prev fx fy => SValid m prev ∧ fx + fy = (sTreeCut prev).1 + (sTreeCut prev).2.1 + 1
  | _, _ => False

abbrev SPref (m : ℕ) : Type := { t : STree // SValid m t }

def sTreeMask (outward : Bool) : STree → List Bool × List Bool × List Bool
  | .base => ([false], [false], [false])
  | .step prev fx _ =>
    let r := sTreeMask outward prev
    let M := r.1 ++ r.2.1
    (r.2.2, stepLeft outward M fx, stepRight outward M fx)

lemma sTreeMask_len (outward : Bool) :
    ∀ (m : ℕ) (t : STree), SValid m t →
      (sTreeMask outward t).1.length = (sTreeCut t).1 + 1 ∧
      (sTreeMask outward t).2.1.length = (sTreeCut t).2.1 + 1 ∧
      (sTreeMask outward t).2.2.length = (sTreeCut t).2.2 + 1
  | 0, .base, _ => by simp [sTreeMask, sTreeCut]
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base, h => False.elim h
  | m + 1, .step prev fx fy, ⟨hprev, hbal⟩ => by
    obtain ⟨hA, hB, hC⟩ := sTreeMask_len outward m prev hprev
    have hM : ((sTreeMask outward prev).1 ++ (sTreeMask outward prev).2.1).length = fx + fy + 1 := by
      rw [List.length_append, hA, hB]; omega
    refine ⟨hC, ?_, ?_⟩
    · cases outward
      · simp only [sTreeMask, sTreeCut, stepLeft, leftIn, Bool.false_eq_true, ite_false,
          List.length_append, List.length_take, List.length_singleton, hM]; omega
      · simp only [sTreeMask, sTreeCut, stepLeft, leftOut, ite_true,
          List.length_append, List.length_take, List.length_singleton, hM]; omega
    · cases outward
      · simp only [sTreeMask, sTreeCut, stepRight, rightIn, Bool.false_eq_true, ite_false,
          List.length_cons, List.length_drop, hM]; omega
      · simp only [sTreeMask, sTreeCut, stepRight, rightOut, ite_true,
          List.length_cons, List.length_drop, hM]; omega

lemma sTreeMask_inv (outward : Bool) :
    ∀ (t : STree),
      (if outward then ∃ tl, (sTreeMask outward t).2.2 = false :: tl else True) ∧
      MaskInv outward (sTreeMask outward t).1 (sTreeMask outward t).2.1
  | .base => by cases outward <;> simp [sTreeMask, MaskInv]
  | .step prev _ _ => by
    obtain ⟨hC, _⟩ := sTreeMask_inv outward prev
    cases outward
    · simp only [Bool.false_eq_true, ite_false, MaskInv, sTreeMask, stepLeft, leftIn]
      exact ⟨trivial, ⟨_, rfl⟩⟩
    · simp only [ite_true, MaskInv, sTreeMask, stepRight, rightOut] at hC ⊢
      exact ⟨⟨_, rfl⟩, hC⟩

def sPrefExtend {m : ℕ} (f : SPref m) (s : Fin ((sTreeCut f.1).1 + (sTreeCut f.1).2.1 + 2)) :
    SPref (m + 1) :=
  ⟨.step f.1 s.val ((sTreeCut f.1).1 + (sTreeCut f.1).2.1 + 1 - s.val),
   ⟨f.2, by have := s.isLt; omega⟩⟩

def sPrev : STree → STree | .base => .base | .step prev _ _ => prev
def sFX : STree → ℕ | .base => 0 | .step _ fx _ => fx

def sPrefStepEquiv (m : ℕ) :
    SPref (m + 1) ≃ Σ f : SPref m, Fin ((sTreeCut f.1).1 + (sTreeCut f.1).2.1 + 2) where
  toFun x :=
    have hprev : SValid m (sPrev x.1) := by rcases x with ⟨_ | _, h⟩; exact False.elim h; exact h.1
    have hlt : sFX x.1 < (sTreeCut (sPrev x.1)).1 + (sTreeCut (sPrev x.1)).2.1 + 2 := by
      rcases x with ⟨_ | _, h⟩; exact False.elim h; dsimp [sFX, sPrev]; have := h.2; omega
    ⟨⟨sPrev x.1, hprev⟩, ⟨sFX x.1, hlt⟩⟩
  invFun q := sPrefExtend q.1 q.2
  left_inv x := by
    rcases x with ⟨_ | ⟨prev, fx, fy⟩, h⟩
    · exact False.elim h
    · apply Subtype.ext
      dsimp [sPrefExtend, sPrev, sFX]
      have := h.2
      congr 1; omega
  right_inv q := by
    rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl

def sPrefZeroEquiv : SPref 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.base, trivial⟩
  left_inv x := by rcases x with ⟨_ | _, h⟩; rfl; exact False.elim h
  right_inv _ := rfl

lemma sPref_finite : ∀ m : ℕ, Finite (SPref m)
  | 0 => Finite.of_equiv Unit sPrefZeroEquiv.symm
  | m + 1 => by
    have : Finite (SPref m) := sPref_finite m
    exact Finite.of_equiv _ (sPrefStepEquiv m).symm

instance instFiniteSPref (m : ℕ) : Finite (SPref m) := sPref_finite m

def uPrev : UTree → UTree | .base a b c => .base a b c | .step prev _ _ => prev

def uCutZeroEquiv (wA wB wC : ℕ) : UCut 0 wA wB wC ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.base wA wB wC, trivial, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨a, b, c⟩ | _, hval, hcut⟩
    · apply Subtype.ext
      dsimp [uTreeCut] at hcut
      injection hcut with e1 h2; injection h2 with e2 e3
      subst e1 e2 e3; rfl
    · exact False.elim hval
  right_inv _ := rfl

def uCutStepEquiv (m wC wx wy : ℕ) :
    UCut (m + 1) wC wx wy ≃ Σ a : Fin (wx + wy + 1), UCut m a.val (wx + wy - a.val) wC where
  toFun x :=
    have hprev : UValid m (uPrev x.1) := by
      rcases x with ⟨_ | _, hv, _⟩; exact False.elim hv; exact hv.1
    have hbal : wx + wy = (uTreeCut (uPrev x.1)).1 + (uTreeCut (uPrev x.1)).2.1 ∧
                (uTreeCut (uPrev x.1)).2.2 = wC := by
      rcases x with ⟨_ | ⟨prev, wx', wy'⟩, hv, hc⟩
      · exact False.elim hv
      · dsimp [uTreeCut] at hc
        injection hc with eC h2; injection h2 with eX eY
        dsimp [uPrev]; have := hv.2; omega
    ⟨⟨(uTreeCut (uPrev x.1)).1, by omega⟩,
     ⟨uPrev x.1, hprev, Prod.ext rfl (Prod.ext (by dsimp only; omega) hbal.2)⟩⟩
  invFun q :=
    ⟨.step q.2.1 wx wy,
     ⟨q.2.2.1, by have hq := q.2.2.2; rw [hq]; dsimp; have := q.1.isLt; omega⟩,
     by dsimp [uTreeCut]; rw [q.2.2.2]⟩
  left_inv x := by
    rcases x with ⟨_ | ⟨prev, wx', wy'⟩, hv, hc⟩
    · exact False.elim hv
    · apply Subtype.ext
      dsimp [uTreeCut] at hc
      injection hc with _ h2; injection h2 with eX eY
      subst eX eY; rfl
  right_inv q := by
    apply sigma_subtype_ext
    · apply Fin.ext; dsimp [uPrev]; rw [q.2.2.2]
    · rfl

lemma uCut_finite : ∀ (m wA wB wC : ℕ), Finite (UCut m wA wB wC)
  | 0, wA, wB, wC => Finite.of_equiv Unit (uCutZeroEquiv wA wB wC).symm
  | m + 1, wC, wx, wy => by
    have : ∀ a : Fin (wx + wy + 1), Finite (UCut m a.val (wx + wy - a.val) wC) :=
      fun a => uCut_finite m a.val (wx + wy - a.val) wC
    exact Finite.of_equiv _ (uCutStepEquiv m wC wx wy).symm

instance instFiniteUCut (m wA wB wC : ℕ) : Finite (UCut m wA wB wC) := uCut_finite m wA wB wC

abbrev TripleSum (R : List Bool × List Bool × List Bool) (wA wB wC : ℕ) : Type :=
  { T : List ℕ × List ℕ × List ℕ //
    ValidVec R.1 T.1 ∧ ValidVec R.2.1 T.2.1 ∧ ValidVec R.2.2 T.2.2 ∧
      T.1.sum = wA ∧ T.2.1.sum = wB ∧ T.2.2.sum = wC }

def tripleEquivProd (R : List Bool × List Bool × List Bool) (wA wB wC : ℕ) :
    TripleSum R wA wB wC ≃ MVecSum R.1 wA × MVecSum R.2.1 wB × MVecSum R.2.2 wC where
  toFun x :=
    have h := x.2
    (⟨x.1.1, h.1, h.2.2.2.1⟩,
     ⟨x.1.2.1, h.2.1, h.2.2.2.2.1⟩,
     ⟨x.1.2.2, h.2.2.1, h.2.2.2.2.2⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1.1, y.2.2.1),
     y.1.2.1, y.2.1.2.1, y.2.2.2.1, y.1.2.2, y.2.1.2.2, y.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma tripleSum_finite (R : List Bool × List Bool × List Bool) (wA wB wC : ℕ) :
    Finite (TripleSum R wA wB wC) :=
  Finite.of_equiv _ (tripleEquivProd R wA wB wC).symm

instance instFiniteTripleSum (R : List Bool × List Bool × List Bool) (wA wB wC : ℕ) :
    Finite (TripleSum R wA wB wC) := tripleSum_finite R wA wB wC

def splitCodProdToSigma (R : List Bool × List Bool × List Bool) (wC wx wy : ℕ) :
    SplitCod (R.1 ++ R.2.1) wx wy × MVecSum R.2.2 wC ≃
    Σ a : Fin (wx + wy + 1), TripleSum R a.val (wx + wy - a.val) wC where
  toFun p :=
    let A := p.1.1.take R.1.length
    let B := p.1.1.drop R.1.length
    have htd := validVec_take_drop p.1.2.1
    have hsum : A.sum + B.sum = wx + wy := by
      rw [← List.sum_append, List.take_append_drop, p.1.2.2]
    ⟨⟨A.sum, by omega⟩, ⟨(A, B, p.2.1), htd.1, htd.2, p.2.2.1, rfl, by dsimp only; omega, p.2.2.2⟩⟩
  invFun q :=
    have hT := q.2.2
    (⟨q.2.1.1 ++ q.2.1.2.1, validVec_append hT.1 hT.2.1, by
        rw [List.sum_append, hT.2.2.2.1, hT.2.2.2.2.1]; have := q.1.isLt; omega⟩,
     ⟨q.2.1.2.2, hT.2.2.1, hT.2.2.2.2.2⟩)
  left_inv p := by
    ext1 <;> apply Subtype.ext
    · exact List.take_append_drop R.1.length p.1.1
    · rfl
  right_inv q := by
    rcases q with ⟨afin, ⟨⟨A, B, C⟩, hA, hB, hC, hsA, hsB, hsC⟩⟩
    have hl : A.length = R.1.length := validVec_length hA
    apply sigma_subtype_ext
    · apply Fin.ext; dsimp at hsA ⊢; simp [hl, hsA]
    · dsimp; simp [hl]

abbrev SCutBundle (outward : Bool) (m wA wB wC : ℕ) : Type :=
  Σ f : SPref m, TripleSum (sTreeMask outward f.1) wA wB wC

def sCutZeroEquiv (outward : Bool) (wA wB wC : ℕ) : SCutBundle outward 0 wA wB wC ≃ Unit where
  toFun _ := ()
  invFun _ :=
    ⟨⟨.base, trivial⟩,
     ⟨([wA], [wB], [wC]),
       ⟨fun h => Bool.noConfusion h, trivial⟩,
       ⟨fun h => Bool.noConfusion h, trivial⟩,
       ⟨fun h => Bool.noConfusion h, trivial⟩,
       by simp, by simp, by simp⟩⟩
  left_inv x := by
    rcases x with ⟨⟨_ | _, hval⟩, ⟨⟨A, B, C⟩, hA, hB, hC, hsA, hsB, hsC⟩⟩
    · have h1 : ∀ {L : List ℕ} {w : ℕ}, ValidVec [false] L → L.sum = w → L = [w] := by
        intro L w hL hs
        cases L with
        | nil => exact False.elim hL
        | cons v tl =>
          cases tl with
          | cons _ _ => exact False.elim hL.2
          | nil => simp at hs; simp [hs]
      have eA := h1 hA hsA; have eB := h1 hB hsB; have eC := h1 hC hsC
      subst eA eB eC; rfl
    · exact False.elim hval
  right_inv _ := rfl

lemma card_uCut_eq_sCut (outward : Bool) :
    ∀ (m wA wB wC : ℕ),
      Nat.card (UCut m wA wB wC) = Nat.card (SCutBundle outward m wA wB wC)
  | 0, wA, wB, wC => by
    rw [Nat.card_congr (uCutZeroEquiv wA wB wC), Nat.card_congr (sCutZeroEquiv outward wA wB wC)]
  | m + 1, wC, wx, wy => by
    rw [Nat.card_congr (uCutStepEquiv m wC wx wy), nat_card_sigma_fintype]
    have hih : (∑ a : Fin (wx + wy + 1), Nat.card (UCut m a.val (wx + wy - a.val) wC)) =
        ∑ a : Fin (wx + wy + 1), Nat.card (SCutBundle outward m a.val (wx + wy - a.val) wC) :=
      Finset.sum_congr rfl fun a _ => card_uCut_eq_sCut outward m a.val (wx + wy - a.val) wC
    rw [hih, ← nat_card_sigma_fintype]
    let eSwap : (Σ a : Fin (wx + wy + 1), SCutBundle outward m a.val (wx + wy - a.val) wC) ≃
        (Σ f : SPref m, Σ a : Fin (wx + wy + 1), TripleSum (sTreeMask outward f.1) a.val (wx + wy - a.val) wC) :=
      { toFun := fun ⟨a, f, T⟩ => ⟨f, a, T⟩
        invFun := fun ⟨f, a, T⟩ => ⟨a, f, T⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let eMid : (Σ f : SPref m, Σ a : Fin (wx + wy + 1), TripleSum (sTreeMask outward f.1) a.val (wx + wy - a.val) wC) ≃
        (Σ f : SPref m, StepDom outward ((sTreeMask outward f.1).1 ++ (sTreeMask outward f.1).2.1) wx wy ×
          MVecSum (sTreeMask outward f.1).2.2 wC) :=
      Equiv.sigmaCongrRight fun f =>
        (splitCodProdToSigma (sTreeMask outward f.1) wC wx wy).symm.trans
          (Equiv.prodCongr
            (stepSplitEquiv outward (sTreeMask outward f.1).1 (sTreeMask outward f.1).2.1
              (sTreeMask_inv outward f.1).2 wx wy).symm
            (Equiv.refl _))
    let eEnd : (Σ f : SPref m, StepDom outward ((sTreeMask outward f.1).1 ++ (sTreeMask outward f.1).2.1) wx wy ×
          MVecSum (sTreeMask outward f.1).2.2 wC) ≃
        (Σ p : Σ f : SPref m, Fin ((sTreeCut f.1).1 + (sTreeCut f.1).2.1 + 2),
          TripleSum (sTreeMask outward (sPrefExtend p.1 p.2).1) wC wx wy) :=
      { toFun := fun x =>
          have hs := x.2.1.2.1
          have hSD := x.2.1.2.2
          have hMV := x.2.2.2
          have hMlen : ((sTreeMask outward x.1.1).1 ++ (sTreeMask outward x.1.1).2.1).length =
              (sTreeCut x.1.1).1 + (sTreeCut x.1.1).2.1 + 2 := by
            obtain ⟨lA, lB, _⟩ := sTreeMask_len outward m x.1.1 x.1.2
            rw [List.length_append, lA, lB]; omega
          ⟨⟨x.1, ⟨x.2.1.1.1, by omega⟩⟩,
           ⟨(x.2.2.1, x.2.1.1.2.1, x.2.1.1.2.2),
            hMV.1, hSD.1, hSD.2.1, hMV.2, hSD.2.2.1, hSD.2.2.2⟩⟩
        invFun := fun y =>
          have hslt := y.1.2.isLt
          have hT := y.2.2
          have hMlen : ((sTreeMask outward y.1.1.1).1 ++ (sTreeMask outward y.1.1.1).2.1).length =
              (sTreeCut y.1.1.1).1 + (sTreeCut y.1.1.1).2.1 + 2 := by
            obtain ⟨lA, lB, _⟩ := sTreeMask_len outward m y.1.1.1 y.1.1.2
            rw [List.length_append, lA, lB]; omega
          ⟨y.1.1,
           (⟨(y.1.2.val, y.2.1.2.1, y.2.1.2.2), by omega,
             hT.2.1, hT.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩,
            ⟨y.2.1.1, hT.1, hT.2.2.2.1⟩)⟩
        left_inv := fun ⟨_, ⟨(_, _, _), _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨(_, _, _), _⟩⟩ => rfl }
    let eFinal : (Σ p : Σ f : SPref m, Fin ((sTreeCut f.1).1 + (sTreeCut f.1).2.1 + 2),
          TripleSum (sTreeMask outward (sPrefExtend p.1 p.2).1) wC wx wy) ≃
        SCutBundle outward (m + 1) wC wx wy :=
      Equiv.sigmaCongr (sPrefStepEquiv m).symm fun _ => Equiv.refl _
    exact Nat.card_congr (eSwap.trans (eMid.trans (eEnd.trans eFinal)))

-- Bridges between UTree / STree and Flow n!
def uReadX : ℕ → UTree → ℕ → ℕ
  | 0, .base _ wB _, k => if k = 1 then wB else 0
  | m + 1, .step prev wx _, k => if k = m + 2 then wx else uReadX m prev k
  | _, _, _ => 0

def uReadY : ℕ → UTree → ℕ → ℕ
  | 0, .base wA _ wC, k => if k = 0 then wA else if k = 1 then wC else 0
  | m + 1, .step prev _ wy, k => if k = m + 2 then wy else uReadY m prev k
  | _, _, _ => 0

def uBuild (x y : ℕ → ℕ) : ℕ → UTree
  | 0 => .base (y 0) (x 1) (y 1)
  | m + 1 => .step (uBuild x y m) (x (m + 2)) (y (m + 2))

lemma uBuild_congr (x₁ y₁ x₂ y₂ : ℕ → ℕ) :
    ∀ m, (∀ k, 1 ≤ k → k ≤ m + 1 → x₁ k = x₂ k) → (∀ k, k ≤ m + 1 → y₁ k = y₂ k) →
      uBuild x₁ y₁ m = uBuild x₂ y₂ m
  | 0, hx, hy => by
    simp [uBuild, hy 0 (by omega), hx 1 (by omega) (by omega), hy 1 (by omega)]
  | m + 1, hx, hy => by
    have ih := uBuild_congr x₁ y₁ x₂ y₂ m
      (fun k hk1 hk2 => hx k hk1 (by omega))
      (fun k hk2 => hy k (by omega))
    simp [uBuild, ih, hx (m + 2) (by omega) (by omega), hy (m + 2) (by omega)]

lemma uTreeCut_uRead : ∀ (m : ℕ) (t : UTree), UValid m t →
    uTreeCut t = (uReadY m t m, uReadX m t (m + 1), uReadY m t (m + 1))
  | 0, .base _ _ _, _ => rfl
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base _ _ _, h => False.elim h
  | m + 1, .step prev wx wy, ⟨hp, _⟩ => by
    have ih := uTreeCut_uRead m prev hp
    simp [uTreeCut, uReadX, uReadY, ih]

lemma uRead_valid : ∀ (m : ℕ) (t : UTree), UValid m t →
    (∀ k, 2 ≤ k → k ≤ m + 1 → uReadX m t k + uReadY m t k = uReadY m t (k - 2) + uReadX m t (k - 1)) ∧
    (uTreeCut t).1 + (uTreeCut t).2.1 + (uTreeCut t).2.2 = uReadY m t 0 + uReadX m t 1 + uReadY m t 1
  | 0, .base _ _ _, _ => ⟨fun _ hk1 hk2 => by omega, by simp [uTreeCut, uReadX, uReadY]⟩
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base _ _ _, h => False.elim h
  | m + 1, .step prev wx wy, ⟨hp, hbal⟩ => by
    obtain ⟨h1, h2⟩ := uRead_valid m prev hp
    have hcut := uTreeCut_uRead m prev hp
    refine ⟨fun k hk1 hk2 => ?_, ?_⟩
    · by_cases he : k = m + 2
      · subst he
        have hm1 : m + 2 - 2 = m := by omega
        have hm2 : m + 2 - 1 = m + 1 := by omega
        simp [uReadX, uReadY, hm1, hm2]
        rw [hcut] at hbal; dsimp at hbal; omega
      · have hne1 : k - 2 ≠ m + 2 := by omega
        have hne2 : k - 1 ≠ m + 2 := by omega
        simp [uReadX, uReadY, he, hne1, hne2]
        exact h1 k hk1 (by omega)
    · simp [uTreeCut, uReadX, uReadY]; omega

lemma uTreeCut_uBuild (x y : ℕ → ℕ) : ∀ m, uTreeCut (uBuild x y m) = (y m, x (m + 1), y (m + 1))
  | 0 => rfl
  | m + 1 => by simp [uBuild, uTreeCut, uTreeCut_uBuild x y m]

lemma uValid_uBuild (x y : ℕ → ℕ) : ∀ m,
    (∀ k, 2 ≤ k → k ≤ m + 1 → x k + y k = y (k - 2) + x (k - 1)) → UValid m (uBuild x y m)
  | 0, _ => trivial
  | m + 1, h => by
    refine ⟨uValid_uBuild x y m (fun k hk1 hk2 => h k hk1 (by omega)), ?_⟩
    rw [uTreeCut_uBuild]
    have hstep := h (m + 2) (by omega) (by omega)
    have hm1 : m + 2 - 2 = m := by omega
    have hm2 : m + 2 - 1 = m + 1 := by omega
    rw [hm1, hm2] at hstep; exact hstep

lemma uRead_uBuild (x y : ℕ → ℕ) : ∀ m,
    (∀ k, 1 ≤ k → k ≤ m + 1 → uReadX m (uBuild x y m) k = x k) ∧
    (∀ k, k ≤ m + 1 → uReadY m (uBuild x y m) k = y k)
  | 0 => ⟨fun k hk1 hk2 => by have hk : k = 1 := (by omega); subst hk; rfl,
          fun k hk2 => by
            by_cases h0 : k = 0
            · subst h0; rfl
            · have hk : k = 1 := (by omega); subst hk; rfl⟩
  | m + 1 => by
    obtain ⟨hx, hy⟩ := uRead_uBuild x y m
    refine ⟨fun k hk1 hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases he : k = m + 2
      · rw [he]; simp [uBuild, uReadX]
      · simp [uBuild, uReadX, he, hx k hk1 (by omega)]
    · by_cases he : k = m + 2
      · rw [he]; simp [uBuild, uReadY]
      · simp [uBuild, uReadY, he, hy k (by omega)]

lemma uBuild_uRead : ∀ (m : ℕ) (t : UTree), UValid m t → uBuild (uReadX m t) (uReadY m t) m = t
  | 0, .base _ _ _, _ => rfl
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base _ _ _, h => False.elim h
  | m + 1, .step prev wx wy, ⟨hp, _⟩ => by
    have ih := uBuild_uRead m prev hp
    have hcong := uBuild_congr
      (uReadX (m + 1) (.step prev wx wy)) (uReadY (m + 1) (.step prev wx wy))
      (uReadX m prev) (uReadY m prev) m
      (fun k _ hk2 => by have hne : k ≠ m + 2 := (by omega); simp [uReadX, hne])
      (fun k hk2 => by have hne : k ≠ m + 2 := (by omega); simp [uReadY, hne])
    dsimp only [uBuild]
    rw [hcong, ih]
    simp [uReadX, uReadY]

abbrev CutIdx (t : ℕ) : Type :=
  { p : Fin (t + 1) × Fin (t + 1) // p.1.val + p.2.val ≤ t }

def unitFlowEquivUCutFlat {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    Flow n (unitSupply n t) ≃
    Σ p : CutIdx t, UCut (n - 2) p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val) where
  toFun w :=
    let tr := uBuild (edgeX w.1) (edgeY w.1) (n - 2)
    have hv : UValid (n - 2) tr := uValid_uBuild _ _ (n - 2) fun k hk1 hk2 =>
      unit_at_inner hn w hk1 (by omega)
    have hsum : (uTreeCut tr).1 + (uTreeCut tr).2.1 + (uTreeCut tr).2.2 = t := by
      rw [(uRead_valid (n - 2) tr hv).2]
      obtain ⟨rX, rY⟩ := uRead_uBuild (edgeX w.1) (edgeY w.1) (n - 2)
      rw [rY 0 (by omega), rX 1 (by omega) (by omega), rY 1 (by omega)]
      exact unit_at_one hn w
    ⟨⟨(⟨(uTreeCut tr).1, by omega⟩, ⟨(uTreeCut tr).2.1, by omega⟩), by dsimp only; omega⟩,
     ⟨tr, hv, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩⟩
  invFun q :=
    let tr := q.2.1
    have hv : UValid (n - 2) tr := q.2.2.1
    have hcut := q.2.2.2
    have hp := q.1.2
    let wfn : Edge n → ℕ
      | .inl i => uReadX (n - 2) tr (i.val + 1)
      | .inr i => uReadY (n - 2) tr i.val
    have hsum1 : uReadY (n - 2) tr 0 + uReadX (n - 2) tr 1 + uReadY (n - 2) tr 1 = t := by
      have hs := (uRead_valid (n - 2) tr hv).2
      rw [hcut] at hs; dsimp at hs; omega
    have hsumN : uReadY (n - 2) tr (n - 2) + uReadX (n - 2) tr (n - 1) + uReadY (n - 2) tr (n - 1) = t := by
      have hcr := uTreeCut_uRead (n - 2) tr hv
      have hn1 : n - 2 + 1 = n - 1 := by omega
      rw [hn1] at hcr
      rw [hcut] at hcr
      injection hcr with e1 h2; injection h2 with e2 e3
      omega
    ⟨wfn, fun v => by
      by_cases hv0 : v.val = 0
      · have hk : v.val + 1 = 1 := by omega
        rw [hk, sum_head_one hn, sum_tail_one hn]
        have hs : unitSupply n t 1 = (t : ℤ) := by unfold unitSupply; rfl
        rw [hs]; dsimp [wfn]; omega
      · by_cases hvn : v.val + 1 = n
        · rw [hvn, sum_head_n hn, sum_tail_n hn]
          have hs : unitSupply n t n = -(t : ℤ) := by unfold unitSupply; split_ifs <;> omega
          rw [hs]; dsimp [wfn]
          have hn1 : n - 2 + 1 = n - 1 := by omega
          rw [hn1]; omega
        · have hk1 : 2 ≤ v.val + 1 := by omega
          have hk2 : v.val + 1 < n := by omega
          rw [sum_head_inner hn _ hk1 hk2, sum_tail_inner hn _ hk1 hk2]
          have hs : unitSupply n t (v.val + 1) = 0 := by unfold unitSupply; split_ifs <;> omega
          rw [hs]; dsimp [wfn]
          have hbal := (uRead_valid (n - 2) tr hv).1 (v.val + 1) hk1 (by omega)
          have e2 : v.val + 1 - 2 + 1 = v.val + 1 - 1 := by omega
          rw [e2]; omega⟩
  left_inv w := by
    apply Subtype.ext; funext e
    obtain ⟨rX, rY⟩ := uRead_uBuild (edgeX w.1) (edgeY w.1) (n - 2)
    cases e with
    | inl i =>
      dsimp
      rw [rX (i.val + 1) (by omega) (by omega)]
      unfold edgeX; rw [dif_pos ⟨by omega, by omega⟩]; congr 1
    | inr i =>
      dsimp
      rw [rY i.val (by omega)]
      unfold edgeY; rw [dif_pos i.isLt]
  right_inv q := by
    rcases q with ⟨p, ⟨tr, hv, hcut⟩⟩
    let wfn : Edge n → ℕ := fun | .inl i => uReadX (n - 2) tr (i.val + 1) | .inr i => uReadY (n - 2) tr i.val
    have htr : uBuild (edgeX wfn) (edgeY wfn) (n - 2) = tr := by
      have hcong := uBuild_congr (edgeX wfn) (edgeY wfn) (uReadX (n - 2) tr) (uReadY (n - 2) tr) (n - 2)
        (fun k hk1 hk2 => by unfold edgeX; rw [dif_pos ⟨by omega, by omega⟩]; dsimp [wfn]; congr 1; omega)
        (fun k hk2 => by unfold edgeY; rw [dif_pos (by omega)])
      exact hcong.trans (uBuild_uRead (n - 2) tr hv)
    apply sigma_subtype_ext
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · dsimp; rw [htr, hcut]
      · dsimp; rw [htr, hcut]
    · exact htr

def sReadX : ℕ → STree → ℕ → ℕ
  | 0, .base, _ => 0
  | m + 1, .step prev v _, k => if k = m + 2 then v else sReadX m prev k
  | _, _, _ => 0

def sReadY : ℕ → STree → ℕ → ℕ
  | 0, .base, _ => 0
  | m + 1, .step prev _ v, k => if k = m + 2 then v else sReadY m prev k
  | _, _, _ => 0

def sBuild (x y : ℕ → ℕ) : ℕ → STree
  | 0 => .base
  | m + 1 => .step (sBuild x y m) (x (m + 2)) (y (m + 2))

lemma sBuild_congr (x₁ y₁ x₂ y₂ : ℕ → ℕ) :
    ∀ m, (∀ k, 2 ≤ k → k ≤ m + 1 → x₁ k = x₂ k ∧ y₁ k = y₂ k) →
      sBuild x₁ y₁ m = sBuild x₂ y₂ m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := sBuild_congr x₁ y₁ x₂ y₂ m fun k hk1 hk2 => h k hk1 (by omega)
    obtain ⟨hx, hy⟩ := h (m + 2) (by omega) (by omega)
    simp [sBuild, ih, hx, hy]

lemma sTreeCut_sRead : ∀ (m : ℕ) (t : STree), SValid m t →
    sTreeCut t = (sReadY m t m, sReadX m t (m + 1), sReadY m t (m + 1))
  | 0, .base, _ => rfl
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base, h => False.elim h
  | m + 1, .step prev vx vy, ⟨hp, _⟩ => by
    have ih := sTreeCut_sRead m prev hp
    simp [sTreeCut, sReadX, sReadY, ih]

lemma sRead_valid : ∀ (m : ℕ) (t : STree), SValid m t →
    sReadY m t 0 = 0 ∧ sReadX m t 1 = 0 ∧ sReadY m t 1 = 0 ∧
    (∀ k, 2 ≤ k → k ≤ m + 1 → sReadX m t k + sReadY m t k = sReadY m t (k - 2) + sReadX m t (k - 1) + 1) ∧
    (sTreeCut t).1 + (sTreeCut t).2.1 + (sTreeCut t).2.2 = m
  | 0, .base, _ => ⟨rfl, rfl, rfl, fun _ hk1 hk2 => by omega, rfl⟩
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base, h => False.elim h
  | m + 1, .step prev vx vy, ⟨hp, hbal⟩ => by
    obtain ⟨hy0, hx1, hy1, hstep, hsum⟩ := sRead_valid m prev hp
    have hcut := sTreeCut_sRead m prev hp
    refine ⟨by simp [sReadY, hy0], by simp [sReadX, hx1], by simp [sReadY, hy1],
      fun k hk1 hk2 => ?_, by dsimp [sTreeCut]; omega⟩
    by_cases he : k = m + 2
    · subst he
      have hm1 : m + 2 - 2 = m := by omega
      have hm2 : m + 2 - 1 = m + 1 := by omega
      simp [sReadX, sReadY, hm1, hm2]
      rw [hcut] at hbal; dsimp at hbal; omega
    · have h1 : k - 2 ≠ m + 2 := by omega
      have h2 : k - 1 ≠ m + 2 := by omega
      simp [sReadX, sReadY, he, h1, h2]
      exact hstep k hk1 (by omega)

lemma sTreeCut_sBuild (x y : ℕ → ℕ) (hy0 : y 0 = 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0) :
    ∀ m, sTreeCut (sBuild x y m) = (y m, x (m + 1), y (m + 1))
  | 0 => by simp [sBuild, sTreeCut, hy0, hx1, hy1]
  | m + 1 => by simp [sBuild, sTreeCut, sTreeCut_sBuild x y hy0 hx1 hy1 m]

lemma sValid_sBuild (x y : ℕ → ℕ) (hy0 : y 0 = 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0) :
    ∀ m, (∀ k, 2 ≤ k → k ≤ m + 1 → x k + y k = y (k - 2) + x (k - 1) + 1) →
      SValid m (sBuild x y m)
  | 0, _ => trivial
  | m + 1, h => by
    refine ⟨sValid_sBuild x y hy0 hx1 hy1 m (fun k hk1 hk2 => h k hk1 (by omega)), ?_⟩
    rw [sTreeCut_sBuild x y hy0 hx1 hy1 m]
    have hs := h (m + 2) (by omega) (by omega)
    have hm1 : m + 2 - 2 = m := by omega
    have hm2 : m + 2 - 1 = m + 1 := by omega
    rw [hm1, hm2] at hs; exact hs

lemma sRead_sBuild (x y : ℕ → ℕ) (hy0 : y 0 = 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0) :
    ∀ m, (∀ k, 1 ≤ k → k ≤ m + 1 → sReadX m (sBuild x y m) k = x k) ∧
         (∀ k, k ≤ m + 1 → sReadY m (sBuild x y m) k = y k)
  | 0 => ⟨fun k hk1 hk2 => by have hk : k = 1 := (by omega); rw [hk]; dsimp [sBuild, sReadX]; exact hx1.symm,
          fun k hk2 => by
            by_cases h0 : k = 0
            · rw [h0]; dsimp [sBuild, sReadY]; exact hy0.symm
            · have hk : k = 1 := (by omega); rw [hk]; dsimp [sBuild, sReadY]; exact hy1.symm⟩
  | m + 1 => by
    obtain ⟨rX, rY⟩ := sRead_sBuild x y hy0 hx1 hy1 m
    refine ⟨fun k hk1 hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases he : k = m + 2
      · rw [he]; simp [sBuild, sReadX]
      · simp [sBuild, sReadX, he, rX k hk1 (by omega)]
    · by_cases he : k = m + 2
      · rw [he]; simp [sBuild, sReadY]
      · simp [sBuild, sReadY, he, rY k (by omega)]

lemma sBuild_sRead : ∀ (m : ℕ) (t : STree), SValid m t → sBuild (sReadX m t) (sReadY m t) m = t
  | 0, .base, _ => rfl
  | 0, .step _ _ _, h => False.elim h
  | _ + 1, .base, h => False.elim h
  | m + 1, .step prev vx vy, ⟨hp, _⟩ => by
    have ih := sBuild_sRead m prev hp
    have hcong := sBuild_congr
      (sReadX (m + 1) (.step prev vx vy)) (sReadY (m + 1) (.step prev vx vy))
      (sReadX m prev) (sReadY m prev) m
      (fun k _ hk2 => by have hne : k ≠ m + 2 := (by omega); simp [sReadX, sReadY, hne])
    dsimp only [sBuild]
    rw [hcong, ih]
    simp [sReadX, sReadY]

def shiftedFlowEquivSPref {n : ℕ} (hn : 2 ≤ n) : ShiftedFlow n ≃ SPref (n - 2) where
  toFun f :=
    have h1 := shifted_at_one hn f
    ⟨sBuild (fx f) (fy f) (n - 2),
     sValid_sBuild (fx f) (fy f) h1.1 h1.2.1 h1.2.2 (n - 2) fun k hk1 hk2 =>
       shifted_at_inner hn f hk1 (by omega)⟩
  invFun q :=
    let tr := q.1
    have hv := q.2
    have hrv := sRead_valid (n - 2) tr hv
    have hcut := sTreeCut_sRead (n - 2) tr hv
    let ffn : Edge n → ℕ
      | .inl i => sReadX (n - 2) tr (i.val + 1)
      | .inr i => sReadY (n - 2) tr i.val
    ⟨ffn, fun v => by
      obtain ⟨hy0, hx1, hy1, hstep, hsum⟩ := hrv
      by_cases hv0 : v.val = 0
      · have hk : v.val + 1 = 1 := by omega
        rw [hk, sum_head_one hn, sum_tail_one hn]
        have hs : shiftedSupply n 1 = 0 := by unfold shiftedSupply; omega
        rw [hs]; dsimp [ffn]; omega
      · by_cases hvn : v.val + 1 = n
        · rw [hvn, sum_head_n hn, sum_tail_n hn]
          have hs : shiftedSupply n n = -(↑(n - 2) : ℤ) := by unfold shiftedSupply; simp
          rw [hs]; dsimp [ffn]
          have hn1 : n - 2 + 1 = n - 1 := by omega
          rw [hn1] at hcut ⊢
          rw [hcut] at hsum; dsimp at hsum; omega
        · have hk1 : 2 ≤ v.val + 1 := by omega
          have hk2 : v.val + 1 < n := by omega
          rw [sum_head_inner hn _ hk1 hk2, sum_tail_inner hn _ hk1 hk2]
          have hs : shiftedSupply n (v.val + 1) = 1 := by unfold shiftedSupply; split_ifs <;> omega
          rw [hs]; dsimp [ffn]
          have hb := hstep (v.val + 1) hk1 (by omega)
          have e2 : v.val + 1 - 2 + 1 = v.val + 1 - 1 := by omega
          rw [e2]; omega⟩
  left_inv f := by
    have h1 := shifted_at_one hn f
    obtain ⟨rX, rY⟩ := sRead_sBuild (fx f) (fy f) h1.1 h1.2.1 h1.2.2 (n - 2)
    apply Subtype.ext; funext e
    cases e with
    | inl i =>
      dsimp
      rw [rX (i.val + 1) (by omega) (by omega)]
      unfold fx edgeX; rw [dif_pos ⟨by omega, by omega⟩]; congr 1
    | inr i =>
      dsimp
      rw [rY i.val (by omega)]
      unfold fy edgeY; rw [dif_pos i.isLt]
  right_inv q := by
    rcases q with ⟨tr, hv⟩
    apply Subtype.ext
    dsimp only
    let gfn : Edge n → ℕ := fun | .inl i => sReadX (n - 2) tr (i.val + 1) | .inr i => sReadY (n - 2) tr i.val
    have hcong := sBuild_congr (edgeX gfn) (edgeY gfn) (sReadX (n - 2) tr) (sReadY (n - 2) tr) (n - 2)
      (fun k hk1 hk2 => by
        refine ⟨?_, ?_⟩
        · unfold edgeX; rw [dif_pos ⟨by omega, by omega⟩]; dsimp [gfn]; congr 1; omega
        · unfold edgeY; rw [dif_pos (by omega)])
    exact hcong.trans (sBuild_sRead (n - 2) tr hv)

lemma shiftedFlow_finite {n : ℕ} (hn : 2 ≤ n) : Finite (ShiftedFlow n) :=
  Finite.of_equiv _ (shiftedFlowEquivSPref hn).symm

def cutIdxTripleEquivMVec (R : List Bool × List Bool × List Bool) (t : ℕ) :
    (Σ p : CutIdx t, TripleSum R p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val)) ≃
    MVecSum (R.1 ++ R.2.1 ++ R.2.2) t where
  toFun q :=
    have hT := q.2.2
    have hle := q.1.2
    ⟨q.2.1.1 ++ q.2.1.2.1 ++ q.2.1.2.2,
     validVec_append (validVec_append hT.1 hT.2.1) hT.2.2.1,
     by have := hT.2.2.2.1; have := hT.2.2.2.2.1; have := hT.2.2.2.2.2; simp only [List.sum_append]; omega⟩
  invFun z :=
    let V12 := z.1.take (R.1 ++ R.2.1).length
    let C := z.1.drop (R.1 ++ R.2.1).length
    have h12_3 := validVec_take_drop z.2.1
    let A := V12.take R.1.length
    let B := V12.drop R.1.length
    have h1_2 := validVec_take_drop h12_3.1
    have hsum12 : A.sum + B.sum = V12.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hsumAll : V12.sum + C.sum = t := by
      rw [← List.sum_append, List.take_append_drop, z.2.2]
    ⟨⟨(⟨A.sum, by omega⟩, ⟨B.sum, by omega⟩), by dsimp only; omega⟩,
     ⟨(A, B, C), h1_2.1, h1_2.2, h12_3.2, rfl, rfl, by dsimp only; omega⟩⟩
  left_inv q := by
    rcases q with ⟨p, ⟨⟨A, B, C⟩, h1, h2, h3, hs1, hs2, hs3⟩⟩
    have hl1 : A.length = R.1.length := validVec_length h1
    have hl2 : B.length = R.2.1.length := validVec_length h2
    have hl12 : (A ++ B).length = (R.1 ++ R.2.1).length := by simp [hl1, hl2]
    have htake12 : List.take (R.1 ++ R.2.1).length (A ++ B ++ C) = A ++ B := by
      rw [← hl12]; exact List.take_left
    have hdrop12 : List.drop (R.1 ++ R.2.1).length (A ++ B ++ C) = C := by
      rw [← hl12]; exact List.drop_left
    apply sigma_subtype_ext
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · dsimp at hs1 ⊢; rw [htake12, ← hl1, List.take_left, hs1]
      · dsimp at hs2 ⊢; rw [htake12, ← hl1, List.drop_left, hs2]
    · dsimp
      rw [htake12, hdrop12, ← hl1, List.take_left, List.drop_left]
  right_inv z := by
    apply Subtype.ext
    dsimp only
    rw [List.take_append_drop, List.take_append_drop]

/-! Section 4: Token tracking, stepCount identity, and main theorem -/

lemma noZeroOffsets_ge_n {n : ℕ} (f : ShiftedFlow n) :
    ∀ (fuel j : ℕ) (z : ℤ), n ≤ j → noZeroOffsets f fuel j z = true
  | 0, _, _, _ => rfl
  | _ + 1, j, _, hj => by simp [noZeroOffsets, hj]

lemma noZeroOffsets_step {n : ℕ} (f : ShiftedFlow n) :
    ∀ {fuel j : ℕ} {z : ℤ}, 1 ≤ fuel → j < n →
      noZeroOffsets f fuel j z =
        if z = 0 then false
        else if z < 0 then noZeroOffsets f (fuel - 1) (j + 1) (z + yAt f (j + 1))
        else noZeroOffsets f (fuel - 1) (j + 2) (z - xAt f (j + 2))
  | 0, _, _, hf, _ => by omega
  | _ + 1, j, z, _, hj => by
    have hnj : ¬ n ≤ j := by omega
    simp [noZeroOffsets, hnj]

lemma noZeroOffsets_congr_from {n : ℕ} (f g : ShiftedFlow n) :
    ∀ (fuel j : ℕ) (z : ℤ),
      (∀ k, j < k → xAt f k = xAt g k ∧ yAt f k = yAt g k) →
      noZeroOffsets f fuel j z = noZeroOffsets g fuel j z
  | 0, _, _, _ => rfl
  | fuel + 1, j, z, hfg => by
    simp only [noZeroOffsets]
    by_cases hnj : n ≤ j
    · simp [hnj]
    · simp only [if_neg hnj]
      by_cases hz0 : z = 0
      · simp [hz0]
      · simp only [if_neg hz0]
        by_cases hzl : z < 0
        · simp only [if_pos hzl]
          rw [(hfg (j + 1) (by omega)).2]
          exact noZeroOffsets_congr_from f g fuel (j + 1) _ fun k hk => hfg k (by omega)
        · simp only [if_neg hzl]
          rw [(hfg (j + 2) (by omega)).1]
          exact noZeroOffsets_congr_from f g fuel (j + 2) _ fun k hk => hfg k (by omega)

def tokB (outward : Bool) (s k : ℕ) : Option ℕ :=
  if outward then (if 1 ≤ s then some k else none) else none

def tokC (outward : Bool) (y k : ℕ) : Option ℕ :=
  if outward then none else (if 1 ≤ y then some k else none)

def labels {n : ℕ} (outward : Bool) (f : ShiftedFlow n) :
    ℕ → List (Option ℕ) × List (Option ℕ) × List (Option ℕ)
  | 0 => ([none], [none], [none])
  | m + 1 =>
    let r := labels outward f m
    let Lα := r.1 ++ r.2.1
    let s := fx f (m + 2)
    let y := fy f (m + 2)
    (r.2.2, Lα.take s ++ [tokB outward s (m + 2)], tokC outward y (m + 2) :: Lα.drop (s + 1))

def finalLabels {n : ℕ} (outward : Bool) (f : ShiftedFlow n) : List (Option ℕ) :=
  let r := labels outward f (n - 2)
  r.1 ++ r.2.1 ++ r.2.2

def finalMask {n : ℕ} (outward : Bool) (f : ShiftedFlow n) : List Bool :=
  (finalLabels outward f).map Option.isSome

lemma labels_len {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) :
    ∀ m, m ≤ n - 2 →
      (labels outward f m).1.length = fy f m + 1 ∧
      (labels outward f m).2.1.length = fx f (m + 1) + 1 ∧
      (labels outward f m).2.2.length = fy f (m + 1) + 1
  | 0, _ => by
    obtain ⟨h0, h1, h2⟩ := shifted_at_one hn f
    simp [labels, h0, h1, h2]
  | m + 1, hm => by
    obtain ⟨hA, hB, hC⟩ := labels_len hn outward f m (by omega)
    have hinner := shifted_at_inner hn f (k := m + 2) (by omega) (by omega)
    have hα : ((labels outward f m).1 ++ (labels outward f m).2.1).length =
        fx f (m + 2) + fy f (m + 2) + 1 := by
      rw [List.length_append, hA, hB]
      have hk1 : m + 2 - 2 = m := by omega
      have hk2 : m + 2 - 1 = m + 1 := by omega
      rw [hk1, hk2] at hinner; omega
    have hm11 : m + 1 + 1 = m + 2 := rfl
    refine ⟨hC, ?_, ?_⟩
    · rw [hm11]
      simp only [labels, List.length_append, List.length_take, List.length_singleton, hα]; omega
    · rw [hm11]
      simp only [labels, List.length_cons, List.length_drop, hα]; omega

lemma sTreeMask_eq_labels {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) :
    ∀ m, m ≤ n - 2 →
      sTreeMask outward (sBuild (fx f) (fy f) m) =
        ((labels outward f m).1.map Option.isSome,
         (labels outward f m).2.1.map Option.isSome,
         (labels outward f m).2.2.map Option.isSome)
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := sTreeMask_eq_labels hn outward f m (by omega)
    obtain ⟨lA, lB, _⟩ := labels_len hn outward f m (by omega)
    have hinner := shifted_at_inner hn f (k := m + 2) (by omega) (by omega)
    have hk1 : m + 2 - 2 = m := by omega
    have hk2 : m + 2 - 1 = m + 1 := by omega
    rw [hk1, hk2] at hinner
    have hαlen : ((labels outward f m).1 ++ (labels outward f m).2.1).length =
        fx f (m + 2) + fy f (m + 2) + 1 := by
      rw [List.length_append, lA, lB]; omega
    simp only [sBuild, sTreeMask, ih, labels, ← List.map_append]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · cases outward
      · simp [stepLeft, leftIn, tokB, List.map_take]
      · simp only [stepLeft, leftOut, tokB, ite_true, List.map_append, List.map_take, List.map_singleton]
        congr 2; by_cases hs : 1 ≤ fx f (m + 2) <;> simp [hs]
    · cases outward
      · simp only [stepRight, rightIn, tokC, Bool.false_eq_true, ite_false, List.map_cons,
          List.map_drop, List.length_map, hαlen]
        congr 1
        by_cases hy : 1 ≤ fy f (m + 2)
        · rw [if_pos hy, Option.isSome_some, decide_eq_true (by omega)]
        · rw [if_neg hy, Option.isSome_none, decide_eq_false (by omega)]
      · simp [stepRight, rightOut, tokC, List.map_drop]

lemma sTreeMask_shiftedFlowEquiv {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) :
    let R := sTreeMask outward (shiftedFlowEquivSPref hn f).1
    R.1 ++ R.2.1 ++ R.2.2 = finalMask outward f := by
  have h := sTreeMask_eq_labels hn outward f (n - 2) (le_refl _)
  change (sTreeMask outward (sBuild (fx f) (fy f) (n - 2))).1 ++
    (sTreeMask outward (sBuild (fx f) (fy f) (n - 2))).2.1 ++
    (sTreeMask outward (sBuild (fx f) (fy f) (n - 2))).2.2 = finalMask outward f
  rw [h]
  simp [finalMask, finalLabels, List.map_append]

lemma finalMask_length {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) :
    (finalMask outward f).length = n + 1 := by
  obtain ⟨lA, lB, lC⟩ := labels_len hn outward f (n - 2) (le_refl _)
  have hN := shifted_at_n hn f
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1] at lB lC
  simp only [finalMask, finalLabels, List.length_map, List.length_append, lA, lB, lC]
  omega

lemma labels_mem_range {n : ℕ} (outward : Bool) (f : ShiftedFlow n) :
    ∀ (m k : ℕ),
      (some k ∈ (labels outward f m).1 ∨
       some k ∈ (labels outward f m).2.1 ∨
       some k ∈ (labels outward f m).2.2) →
      2 ≤ k ∧ k < m + 2
  | 0, k, h => by simp [labels] at h
  | m + 1, k, h => by
    simp only [labels, List.mem_append, List.mem_cons] at h
    rcases h with h1 | (h2 | h2) | (h3 | h3)
    · have ⟨ha, hb⟩ := labels_mem_range outward f m k (Or.inr (Or.inr h1))
      exact ⟨ha, by omega⟩
    · have hmem := List.mem_of_mem_take h2
      rw [List.mem_append] at hmem
      rcases hmem with hm1 | hm2
      · have ⟨ha, hb⟩ := labels_mem_range outward f m k (Or.inl hm1)
        exact ⟨ha, by omega⟩
      · have ⟨ha, hb⟩ := labels_mem_range outward f m k (Or.inr (Or.inl hm2))
        exact ⟨ha, by omega⟩
    · unfold tokB at h2
      cases outward <;> simp at h2
      omega
    · unfold tokC at h3
      cases outward <;> simp at h3
      omega
    · have hmem := List.mem_of_mem_drop h3
      rw [List.mem_append] at hmem
      rcases hmem with hm1 | hm2
      · have ⟨ha, hb⟩ := labels_mem_range outward f m k (Or.inl hm1)
        exact ⟨ha, by omega⟩
      · have ⟨ha, hb⟩ := labels_mem_range outward f m k (Or.inr (Or.inl hm2))
        exact ⟨ha, by omega⟩

lemma count_isSome_eq_sum_fin {n : ℕ} (L : List (Option ℕ))
    (hrange : ∀ k, some k ∈ L → k < n) :
    (L.map Option.isSome).count true = ∑ i : Fin n, L.count (some i.val) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ k, some k ∈ xs → k < n := fun k hk => hrange k (List.mem_cons_of_mem x hk)
    cases x with
    | none =>
      simp only [List.map_cons, Option.isSome_none, List.count_cons, beq_iff_eq,
        Bool.false_eq_true, ite_false, add_zero, reduceCtorEq]
      exact ih hxs
    | some k =>
      have hk : k < n := hrange k List.mem_cons_self
      simp only [List.map_cons, Option.isSome_some, List.count_cons, beq_self_eq_true, ite_true]
      rw [ih hxs]
      have hsum : (∑ i : Fin n, (xs.count (some i.val) + if some k == some i.val then 1 else 0)) =
          (∑ i : Fin n, xs.count (some i.val)) +
          (∑ i : Fin n, if i = ⟨k, hk⟩ then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i.val = k
        · have he : i = ⟨k, hk⟩ := Fin.ext hik
          simp [he]
        · have he : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
          have hne : (some k == some i.val) = false := by
            rw [beq_eq_false_iff_ne]; intro h; exact hik (Option.some.inj h).symm
          rw [hne, if_neg Bool.false_ne_true, if_neg he]
      rw [hsum, Finset.sum_ite_eq']
      simp

def Absent {n : ℕ} (outward : Bool) (f : ShiftedFlow n) (i m : ℕ) : Prop :=
  let r := labels outward f m
  r.1.count (some i) = 0 ∧ r.2.1.count (some i) = 0 ∧ r.2.2.count (some i) = 0

def AtAlpha {n : ℕ} (outward : Bool) (f : ShiftedFlow n) (i m pos : ℕ) : Prop :=
  let r := labels outward f m
  (∃ P S, r.1 ++ r.2.1 = P ++ (some i :: S) ∧ P.length = pos ∧
    P.count (some i) = 0 ∧ S.count (some i) = 0) ∧ r.2.2.count (some i) = 0

def AtC {n : ℕ} (outward : Bool) (f : ShiftedFlow n) (i m pos : ℕ) : Prop :=
  let r := labels outward f m
  r.1.count (some i) = 0 ∧ r.2.1.count (some i) = 0 ∧
    (∃ P S, r.2.2 = P ++ (some i :: S) ∧ P.length = pos ∧
      P.count (some i) = 0 ∧ S.count (some i) = 0)

lemma count_take_eq_zero {α : Type} [BEq α] [LawfulBEq α] {L : List α} {x : α}
    (h : L.count x = 0) (k : ℕ) : (L.take k).count x = 0 := by
  have h1 := congrArg (List.count x) (List.take_append_drop k L)
  rw [List.count_append, h] at h1; omega

lemma count_drop_eq_zero {α : Type} [BEq α] [LawfulBEq α] {L : List α} {x : α}
    (h : L.count x = 0) (k : ℕ) : (L.drop k).count x = 0 := by
  have h1 := congrArg (List.count x) (List.take_append_drop k L)
  rw [List.count_append, h] at h1; omega

lemma count_tokB_ne (outward : Bool) (s k i : ℕ) (hik : i ≠ k) :
    ([tokB outward s k]).count (some i) = 0 := by
  unfold tokB
  cases outward <;> (try split_ifs) <;> simp [hik.symm]

lemma count_tokC_ne (outward : Bool) (y k i : ℕ) (hik : i ≠ k) :
    ([tokC outward y k]).count (some i) = 0 := by
  unfold tokC
  cases outward <;> (try split_ifs) <;> simp [hik.symm]

lemma absent_before_birth {n : ℕ} (outward : Bool) (f : ShiftedFlow n) (i : ℕ) :
    ∀ m, m + 2 ≤ i → Absent outward f i m
  | 0, _ => by simp [Absent, labels]
  | m + 1, hm => by
    obtain ⟨hA, hB, hC⟩ := absent_before_birth outward f i m (by omega)
    have hα : ((labels outward f m).1 ++ (labels outward f m).2.1).count (some i) = 0 := by
      rw [List.count_append, hA, hB]
    have hne : i ≠ m + 2 := by omega
    refine ⟨hC, ?_, ?_⟩
    · simp only [labels, List.count_append, count_take_eq_zero hα, count_tokB_ne _ _ _ _ hne]
    · change (([tokC outward (fy f (m + 2)) (m + 2)] ++
          ((labels outward f m).1 ++ (labels outward f m).2.1).drop (fx f (m + 2) + 1))).count (some i) = 0
      rw [List.count_append, count_tokC_ne _ _ _ _ hne, count_drop_eq_zero hα]

lemma absent_step {n : ℕ} (outward : Bool) (f : ShiftedFlow n) {i m : ℕ}
    (him : i < m + 2) (h : Absent outward f i m) : Absent outward f i (m + 1) := by
  obtain ⟨hA, hB, hC⟩ := h
  have hα : ((labels outward f m).1 ++ (labels outward f m).2.1).count (some i) = 0 := by
    rw [List.count_append, hA, hB]
  have hne : i ≠ m + 2 := by omega
  refine ⟨hC, ?_, ?_⟩
  · simp only [labels, List.count_append, count_take_eq_zero hα, count_tokB_ne _ _ _ _ hne]
  · change (([tokC outward (fy f (m + 2)) (m + 2)] ++
        ((labels outward f m).1 ++ (labels outward f m).2.1).drop (fx f (m + 2) + 1))).count (some i) = 0
    rw [List.count_append, count_tokC_ne _ _ _ _ hne, count_drop_eq_zero hα]

lemma absent_to_end {n : ℕ} (outward : Bool) (f : ShiftedFlow n) {i : ℕ} (m : ℕ)
    (him : i < m + 2) (hmn : m ≤ n - 2) (hAbs : Absent outward f i m) :
    (finalLabels outward f).count (some i) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, n - 2 = m + d := ⟨n - 2 - m, by omega⟩
  have hEnd : ∀ d', Absent outward f i (m + d') := by
    intro d'
    induction d' with
    | zero => simpa using hAbs
    | succ d' ih =>
      have hlt : i < m + d' + 2 := by omega
      simpa [Nat.add_assoc] using absent_step outward f hlt ih
  have hF := hEnd d
  rw [← hd] at hF
  obtain ⟨hA, hB, hC⟩ := hF
  simp [finalLabels, List.count_append, hA, hB, hC]

lemma atC_step {n : ℕ} (outward : Bool) (f : ShiftedFlow n) {i m pos : ℕ}
    (him : i < m + 2) (h : AtC outward f i m pos) : AtAlpha outward f i (m + 1) pos := by
  obtain ⟨hA, hB, ⟨P, S, hC, hPlen, hPc, hSc⟩⟩ := h
  have hα : ((labels outward f m).1 ++ (labels outward f m).2.1).count (some i) = 0 := by
    rw [List.count_append, hA, hB]
  have hne : i ≠ m + 2 := by omega
  have hLB' : (labels outward f (m + 1)).2.1.count (some i) = 0 := by
    simp only [labels, List.count_append, count_take_eq_zero hα, count_tokB_ne _ _ _ _ hne]
  have hLC' : (labels outward f (m + 1)).2.2.count (some i) = 0 := by
    change (([tokC outward (fy f (m + 2)) (m + 2)] ++
        ((labels outward f m).1 ++ (labels outward f m).2.1).drop (fx f (m + 2) + 1))).count (some i) = 0
    rw [List.count_append, count_tokC_ne _ _ _ _ hne, count_drop_eq_zero hα]
  refine ⟨⟨P, S ++ (labels outward f (m + 1)).2.1, ?_, hPlen, hPc, ?_⟩, hLC'⟩
  · change (labels outward f m).2.2 ++ (labels outward f (m + 1)).2.1 = _
    rw [hC, List.append_assoc, List.cons_append]
  · rw [List.count_append, hSc, hLB']

lemma atAlpha_step {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) {i m pos : ℕ}
    (him : i < m + 2) (hmn : m < n - 2) (h : AtAlpha outward f i m pos) :
    let s := fx f (m + 2)
    if pos = s then Absent outward f i (m + 1)
    else if pos < s then AtAlpha outward f i (m + 1) (fy f (m + 1) + 1 + pos)
    else AtC outward f i (m + 1) (pos - s) := by
  obtain ⟨⟨P, S, hα, hPlen, hPc, hSc⟩, hLC⟩ := h
  obtain ⟨_, _, hClen⟩ := labels_len hn outward f m (by omega)
  let s := fx f (m + 2)
  have hne : i ≠ m + 2 := by omega
  have htokB : ([tokB outward s (m + 2)]).count (some i) = 0 := count_tokB_ne _ _ _ _ hne
  have htokC : ([tokC outward (fy f (m + 2)) (m + 2)]).count (some i) = 0 := count_tokC_ne _ _ _ _ hne
  dsimp only
  by_cases heq : pos = s
  · rw [if_pos heq]
    have hsP : s = P.length := by omega
    have htake : (P ++ (some i :: S)).take s = P := by rw [hsP]; simp
    have hdrop : (P ++ (some i :: S)).drop (s + 1) = S := by
      have : P ++ (some i :: S) = (P ++ [some i]) ++ S := by simp
      rw [this, show s + 1 = (P ++ [some i]).length by simp [hsP]]; simp
    refine ⟨hLC, ?_, ?_⟩
    · change (((labels outward f m).1 ++ (labels outward f m).2.1).take s ++
          [tokB outward s (m + 2)]).count (some i) = 0
      rw [hα, htake, List.count_append, hPc, htokB]
    · change ([tokC outward (fy f (m + 2)) (m + 2)] ++
          ((labels outward f m).1 ++ (labels outward f m).2.1).drop (s + 1)).count (some i) = 0
      rw [hα, hdrop, List.count_append, htokC, hSc]
  · rw [if_neg heq]
    by_cases hlt : pos < s
    · rw [if_pos hlt]
      have htake : (P ++ (some i :: S)).take s = P ++ (some i :: S.take (s - pos - 1)) := by
        rw [List.take_append, hPlen, List.take_of_length_le (by omega : P.length ≤ s)]
        have hsd : s - pos = (s - pos - 1) + 1 := by omega
        rw [hsd, List.take_succ_cons]
        rfl
      have hdrop_c : ((P ++ (some i :: S)).drop (s + 1)).count (some i) = 0 := by
        have : P ++ (some i :: S) = (P ++ [some i]) ++ S := by simp
        rw [this, List.drop_append]
        have hlen1 : (P ++ [some i]).length ≤ s + 1 := by simp [hPlen]; omega
        rw [List.drop_eq_nil_of_le hlen1, List.nil_append]
        exact count_drop_eq_zero hSc _
      refine ⟨⟨(labels outward f m).2.2 ++ P, S.take (s - pos - 1) ++ [tokB outward s (m + 2)],
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · change (labels outward f m).2.2 ++
            (((labels outward f m).1 ++ (labels outward f m).2.1).take s ++ [tokB outward s (m + 2)]) = _
        rw [hα, htake]; simp [List.append_assoc]
      · rw [List.length_append, hClen, hPlen]
      · rw [List.count_append, hLC, hPc]
      · rw [List.count_append, count_take_eq_zero hSc, htokB]
      · change ([tokC outward (fy f (m + 2)) (m + 2)] ++
            ((labels outward f m).1 ++ (labels outward f m).2.1).drop (s + 1)).count (some i) = 0
        rw [hα, List.count_append, htokC, hdrop_c]
    · rw [if_neg hlt]
      have hgt : s < pos := by omega
      have hPsplit : ∃ p0 P2, P.drop s = p0 :: P2 := by
        cases hd : P.drop s with
        | nil =>
          have := List.length_drop (l := P) (i := s)
          rw [hd] at this; simp [hPlen] at this; omega
        | cons p0 P2 => exact ⟨p0, P2, rfl⟩
      obtain ⟨p0, P2, hPdrop⟩ := hPsplit
      have hPeq : P = P.take s ++ (p0 :: P2) := by rw [← hPdrop, List.take_append_drop]
      have hP2len : P2.length = pos - s - 1 := by
        have := congrArg List.length hPdrop; simp [hPlen] at this; omega
      have hP1c : (P.take s).count (some i) = 0 := count_take_eq_zero hPc s
      have hP2c : P2.count (some i) = 0 := by
        have hc := hPc; rw [hPeq, List.count_append, List.count_cons] at hc; omega
      have htake : (P ++ (some i :: S)).take s = P.take s :=
        List.take_append_of_le_length (by omega)
      have hdrop : (P ++ (some i :: S)).drop (s + 1) = P2 ++ (some i :: S) := by
        have h1 : P ++ (some i :: S) = (P.take s ++ [p0]) ++ (P2 ++ (some i :: S)) := by
          conv_lhs => rw [hPeq]
          simp [List.append_assoc]
        have h2 : s + 1 = (P.take s ++ [p0]).length := by
          rw [List.length_append, List.length_take, List.length_singleton, hPlen]; omega
        rw [h1, h2, List.drop_left]
      refine ⟨hLC, ?_, ⟨tokC outward (fy f (m + 2)) (m + 2) :: P2, S, ?_, ?_, ?_, hSc⟩⟩
      · change (((labels outward f m).1 ++ (labels outward f m).2.1).take s ++
            [tokB outward s (m + 2)]).count (some i) = 0
        rw [hα, htake, List.count_append, hP1c, htokB]
      · change tokC outward (fy f (m + 2)) (m + 2) ::
            ((labels outward f m).1 ++ (labels outward f m).2.1).drop (s + 1) = _
        rw [hα, hdrop]; rfl
      · simp [hP2len]; omega
      · change ([tokC outward (fy f (m + 2)) (m + 2)] ++ P2).count (some i) = 0
        rw [List.count_append, htokC, hP2c]

lemma track_atAlpha {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) {i : ℕ} :
    ∀ (d m pos fuel : ℕ), n - 2 - m ≤ d → i < m + 2 → m ≤ n - 2 → n - (m + 2) ≤ fuel →
      AtAlpha outward f i m pos →
      (finalLabels outward f).count (some i) =
        if noZeroOffsets f fuel (m + 2) ((pos : ℤ) - xAt f (m + 2)) = true then 1 else 0
  | d, m, pos, fuel, hd, him, hmn, hfuel, hA => by
    by_cases hmend : m = n - 2
    · subst hmend
      have hnz : noZeroOffsets f fuel (n - 2 + 2) ((pos : ℤ) - xAt f (n - 2 + 2)) = true :=
        noZeroOffsets_ge_n f fuel _ _ (by omega)
      rw [hnz, if_pos rfl]
      obtain ⟨⟨P, S, hα, _, hPc, hSc⟩, hLC⟩ := hA
      simp only [finalLabels]
      rw [hα, List.count_append, hLC, add_zero, List.count_append, hPc, zero_add,
        List.count_cons, beq_self_eq_true, hSc]
      rfl
    · have hm_lt : m < n - 2 := by omega
      cases d with
      | zero => omega
      | succ d =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          have hstep := atAlpha_step hn outward f him hm_lt hA
          dsimp only at hstep
          have hnj : ¬ n ≤ m + 2 := by omega
          rw [← fx_coe f (m + 2)]
          by_cases heq : pos = fx f (m + 2)
          · rw [if_pos heq] at hstep
            have hz0 : ((pos : ℤ) - (fx f (m + 2) : ℤ)) = 0 := by omega
            simp only [noZeroOffsets, if_neg hnj, hz0, ite_true, Bool.false_eq_true]
            exact absent_to_end outward f (m + 1) (by omega) (by omega) hstep
          · rw [if_neg heq] at hstep
            have hnz0 : ((pos : ℤ) - (fx f (m + 2) : ℤ)) ≠ 0 := by omega
            by_cases hlt : pos < fx f (m + 2)
            · rw [if_pos hlt] at hstep
              have hzl : ((pos : ℤ) - (fx f (m + 2) : ℤ)) < 0 := by omega
              simp only [noZeroOffsets, if_neg hnj, if_neg hnz0, if_pos hzl]
              have ih := track_atAlpha hn outward f d (m + 1) (fy f (m + 1) + 1 + pos) fuel
                (by omega) (by omega) (by omega) (by omega) hstep
              rw [ih]
              by_cases hm1 : m + 1 = n - 2
              · have h1 := noZeroOffsets_ge_n f fuel (m + 1 + 2)
                  (((fy f (m + 1) + 1 + pos : ℕ) : ℤ) - xAt f (m + 1 + 2)) (by omega)
                have h2 := noZeroOffsets_ge_n f fuel (m + 2 + 1)
                  ((pos : ℤ) - (fx f (m + 2) : ℤ) + yAt f (m + 2 + 1)) (by omega)
                rw [h1, h2]
              · have hinner := shifted_at_inner hn f (k := m + 3) (by omega) (by omega)
                have hk1 : m + 3 - 2 = m + 1 := by omega
                have hk2 : m + 3 - 1 = m + 2 := by omega
                rw [hk1, hk2] at hinner
                have heq_m : m + 1 + 2 = m + 3 := by omega
                have heq_m2 : m + 2 + 1 = m + 3 := by omega
                rw [heq_m, heq_m2, ← fx_coe, ← fy_coe]
                have heq_z : (((fy f (m + 1) + 1 + pos : ℕ) : ℤ) - (fx f (m + 3) : ℤ)) =
                    (pos : ℤ) - (fx f (m + 2) : ℤ) + (fy f (m + 3) : ℤ) := by
                  push_cast; omega
                rw [heq_z]
            · rw [if_neg hlt] at hstep
              have hnl : ¬ ((pos : ℤ) - (fx f (m + 2) : ℤ)) < 0 := by omega
              simp only [noZeroOffsets, if_neg hnj, if_neg hnz0, if_neg hnl]
              by_cases hm1 : m + 1 = n - 2
              · have hnz_end := noZeroOffsets_ge_n f fuel (m + 2 + 2)
                  ((pos : ℤ) - (fx f (m + 2) : ℤ) - xAt f (m + 2 + 2)) (by omega)
                rw [hnz_end, if_pos rfl]
                rw [hm1] at hstep
                obtain ⟨hA0, hB0, ⟨P, S, hC0, _, hPc, hSc⟩⟩ := hstep
                simp only [finalLabels]
                rw [List.count_append, List.count_append, hA0, hB0, hC0,
                  List.count_append, hPc, List.count_cons, beq_self_eq_true, hSc]
                rfl
              · cases d with
                | zero => omega
                | succ d2 =>
                  have hstep2 := atC_step outward f (by omega) hstep
                  have ih := track_atAlpha hn outward f d2 (m + 2) (pos - fx f (m + 2)) fuel
                    (by omega) (by omega) (by omega) (by omega) hstep2
                  rw [ih]
                  have heq_z : (((pos - fx f (m + 2) : ℕ) : ℤ) - xAt f (m + 2 + 2)) =
                      (pos : ℤ) - (fx f (m + 2) : ℤ) - xAt f (m + 2 + 2) := by omega
                  rw [heq_z]

lemma birth_out {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n) :
    (finalLabels true f).count (some i) =
      if 1 ≤ fx f i ∧ noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true then 1 else 0 := by
  let m0 := i - 2
  have hm0 : m0 + 2 = i := by omega
  obtain ⟨hA, hB, hC⟩ := absent_before_birth true f i m0 (by omega)
  have hα : ((labels true f m0).1 ++ (labels true f m0).2.1).count (some i) = 0 := by
    rw [List.count_append, hA, hB]
  by_cases hfx : 1 ≤ fx f i
  · have hAt : AtAlpha true f i (m0 + 1) (fy f (i - 1) + 1 + fx f i) := by
      obtain ⟨lA1, lB1, _⟩ := labels_len hn true f (m0 + 1) (by omega)
      let P := (labels true f m0).2.2 ++ ((labels true f m0).1 ++ (labels true f m0).2.1).take (fx f i)
      refine ⟨⟨P, [], ?_, ?_, ?_, rfl⟩, ?_⟩
      · change (labels true f m0).2.2 ++
            (((labels true f m0).1 ++ (labels true f m0).2.1).take (fx f (m0 + 2)) ++
              [tokB true (fx f (m0 + 2)) (m0 + 2)]) = P ++ [some i]
        rw [hm0]; unfold tokB; rw [if_pos rfl, if_pos hfx, List.append_assoc]
      · have hlenP : P.length + 1 = (labels true f (m0 + 1)).1.length + (labels true f (m0 + 1)).2.1.length := by
          change ((labels true f m0).2.2 ++
              ((labels true f m0).1 ++ (labels true f m0).2.1).take (fx f i)).length + 1 =
            (labels true f m0).2.2.length +
            (((labels true f m0).1 ++ (labels true f m0).2.1).take (fx f (m0 + 2)) ++
              [tokB true (fx f (m0 + 2)) (m0 + 2)]).length
          rw [hm0, List.length_append, List.length_append, List.length_singleton]; omega
        rw [lA1, lB1] at hlenP
        have e1 : m0 + 1 = i - 1 := by omega
        have e2 : m0 + 1 + 1 = i := by omega
        rw [e2, e1] at hlenP; omega
      · dsimp [P]; rw [List.count_append, hC, count_take_eq_zero hα]
      · change ([tokC true (fy f (m0 + 2)) (m0 + 2)] ++
            ((labels true f m0).1 ++ (labels true f m0).2.1).drop (fx f (m0 + 2) + 1)).count (some i) = 0
        rw [List.count_append]; unfold tokC; simp [count_drop_eq_zero hα]
    have htr := track_atAlpha hn true f (n - 2 - (m0 + 1)) (m0 + 1) (fy f (i - 1) + 1 + fx f i) n
      (le_refl _) (by omega) (by omega) (by omega) hAt
    have hm1 : m0 + 1 + 2 = i + 1 := by omega
    rw [hm1] at htr; rw [htr]
    by_cases hi1n : i + 1 = n
    · rw [hi1n, noZeroOffsets_ge_n f n n _ (le_refl _), noZeroOffsets_ge_n f n n _ (le_refl _)]
      simp [hfx]
    · have hinner := shifted_at_inner hn f (k := i + 1) (by omega) (by omega)
      have hk1 : i + 1 - 2 = i - 1 := by omega
      have hk2 : i + 1 - 1 = i := by omega
      rw [hk1, hk2] at hinner
      have hz : (((fy f (i - 1) + 1 + fx f i : ℕ) : ℤ) - xAt f (i + 1)) = yAt f (i + 1) := by
        rw [← fx_coe, ← fy_coe]; push_cast; omega
      rw [hz]; by_cases hnz : noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true <;> simp [hfx, hnz]
  · have hAbs : Absent true f i (m0 + 1) := by
      refine ⟨hC, ?_, ?_⟩
      · change (((labels true f m0).1 ++ (labels true f m0).2.1).take (fx f (m0 + 2)) ++
            [tokB true (fx f (m0 + 2)) (m0 + 2)]).count (some i) = 0
        rw [hm0, List.count_append, count_take_eq_zero hα]
        unfold tokB; rw [if_pos rfl, if_neg hfx]; rfl
      · change ([tokC true (fy f (m0 + 2)) (m0 + 2)] ++
            ((labels true f m0).1 ++ (labels true f m0).2.1).drop (fx f (m0 + 2) + 1)).count (some i) = 0
        rw [List.count_append]; unfold tokC; simp [count_drop_eq_zero hα]
    rw [absent_to_end true f (m0 + 1) (by omega) (by omega) hAbs]
    simp [hfx]

lemma birth_in {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n) :
    (finalLabels false f).count (some i) =
      if 1 ≤ fy f i ∧ (i + 2 < n → 1 ≤ fx f (i + 2)) ∧
         (i + 3 < n → noZeroOffsets f (n - 1) (i + 3) ((fy f (i + 1) + 1 : ℤ) - xAt f (i + 3)) = true)
      then 1 else 0 := by
  let m0 := i - 2
  have hm0 : m0 + 2 = i := by omega
  obtain ⟨hA, hB, hC⟩ := absent_before_birth false f i m0 (by omega)
  have hα : ((labels false f m0).1 ++ (labels false f m0).2.1).count (some i) = 0 := by
    rw [List.count_append, hA, hB]
  by_cases hfy : 1 ≤ fy f i
  · have hAtC : AtC false f i (m0 + 1) 0 := by
      refine ⟨hC, ?_, ⟨[], ((labels false f m0).1 ++ (labels false f m0).2.1).drop (fx f (m0 + 2) + 1),
        ?_, rfl, rfl, count_drop_eq_zero hα _⟩⟩
      · change (((labels false f m0).1 ++ (labels false f m0).2.1).take (fx f (m0 + 2)) ++
            [tokB false (fx f (m0 + 2)) (m0 + 2)]).count (some i) = 0
        rw [List.count_append, count_take_eq_zero hα]; rfl
      · change tokC false (fy f (m0 + 2)) (m0 + 2) :: _ = some i :: _
        rw [hm0]; unfold tokC; rw [if_neg Bool.false_ne_true, if_pos hfy]
    by_cases hi1n : i = n - 1
    · have hm1 : m0 + 1 = n - 2 := by omega
      rw [hm1] at hAtC
      obtain ⟨cA, cB, ⟨P, S, hC_eq, _, cP, cS⟩⟩ := hAtC
      have hcnt : (finalLabels false f).count (some i) = 1 := by
        simp only [finalLabels]
        rw [List.count_append, List.count_append, cA, cB, hC_eq, List.count_append,
          cP, List.count_cons, beq_self_eq_true, cS]; rfl
      rw [hcnt, if_pos ⟨hfy, fun h => by omega, fun h => by omega⟩]
    · have hAtA2 : AtAlpha false f i (m0 + 2) 0 := atC_step false f (by omega) hAtC
      by_cases hi2n : i = n - 2
      · have hm2 : m0 + 2 = n - 2 := by omega
        rw [hm2] at hAtA2
        obtain ⟨⟨P, S, hα_eq, _, cP, cS⟩, cC⟩ := hAtA2
        have hcnt : (finalLabels false f).count (some i) = 1 := by
          simp only [finalLabels]
          rw [hα_eq, List.count_append, cC, add_zero, List.count_append, cP, zero_add,
            List.count_cons, beq_self_eq_true, cS]; rfl
        rw [hcnt, if_pos ⟨hfy, fun h => by omega, fun h => by omega⟩]
      · have hi2lt : i + 2 < n := by omega
        have hm2lt : m0 + 2 < n - 2 := by omega
        have hstep2 := atAlpha_step hn false f (by omega) hm2lt hAtA2
        have hm02 : m0 + 2 + 2 = i + 2 := by omega
        dsimp only at hstep2; rw [hm02] at hstep2
        by_cases hfx2 : 1 ≤ fx f (i + 2)
        · have hne0 : 0 ≠ fx f (i + 2) := by omega
          have hlt0 : 0 < fx f (i + 2) := by omega
          rw [if_neg hne0, if_pos hlt0] at hstep2
          have he1 : m0 + 2 + 1 = i + 1 := by omega
          rw [he1, Nat.add_zero] at hstep2
          have htr := track_atAlpha (i := i) hn false f (n - 2 - (i + 1)) (i + 1) (fy f (i + 1) + 1) (n - 1)
            (le_refl _) (by omega) (by omega) (by omega) hstep2
          rw [htr]
          by_cases hi3n : i + 3 < n
          · have hz : (((fy f (i + 1) + 1 : ℕ) : ℤ) - xAt f (i + 3)) = (fy f (i + 1) + 1 : ℤ) - xAt f (i + 3) := by
              push_cast; rfl
            rw [hz]
            by_cases hnz : noZeroOffsets f (n - 1) (i + 3) ((fy f (i + 1) + 1 : ℤ) - xAt f (i + 3)) = true <;>
              simp [hfy, hfx2, hi3n, hnz]
          · rw [noZeroOffsets_ge_n f (n - 1) (i + 3) _ (by omega)]
            simp [hfy, hfx2, hi3n]
        · have heq0 : 0 = fx f (i + 2) := by omega
          rw [if_pos heq0] at hstep2
          rw [absent_to_end false f (m0 + 3) (by omega) (by omega) hstep2]
          simp [hi2lt, hfx2]
  · have hAbs : Absent false f i (m0 + 1) := by
      refine ⟨hC, ?_, ?_⟩
      · change (((labels false f m0).1 ++ (labels false f m0).2.1).take (fx f (m0 + 2)) ++
            [tokB false (fx f (m0 + 2)) (m0 + 2)]).count (some i) = 0
        rw [List.count_append, count_take_eq_zero hα]; rfl
      · change ([tokC false (fy f (m0 + 2)) (m0 + 2)] ++
            ((labels false f m0).1 ++ (labels false f m0).2.1).drop (fx f (m0 + 2) + 1)).count (some i) = 0
        rw [hm0, List.count_append, count_drop_eq_zero hα]
        unfold tokC; rw [if_neg Bool.false_ne_true, if_neg hfy]; rfl
    rw [absent_to_end false f (m0 + 1) (by omega) (by omega) hAbs]
    simp [hfy]

lemma mk_plus_flow {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n)
    (hfx : 1 ≤ fx f i) (hnz : noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true) :
    ∃ g : ShiftedFlow n, ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e := by
  have hnonneg : ∀ e : Edge n, 0 ≤ (f.val e : ℤ) + moveChange i e := by
    intro e
    cases e with
    | inl j =>
      dsimp [moveChange]
      by_cases h1 : j.val + 1 = i
      · rw [if_pos h1]
        have hj : j = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfx_eq : fx f i = f.val (.inl j) := by rw [hj]; exact dif_pos ⟨by omega, hi2⟩
        omega
      · rw [if_neg h1]; split_ifs <;> omega
    | inr j =>
      dsimp [moveChange]
      by_cases h1 : j.val = i
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases h2 : j.val = i + 1
        · rw [if_pos h2]
          have hi1n : i + 1 < n := by omega
          have hj : j = ⟨i + 1, hi1n⟩ := Fin.ext h2
          have hfy_pos : 1 ≤ fy f (i + 1) := by
            by_contra h0
            have hz0 : yAt f (i + 1) = 0 := by rw [← fy_coe]; omega
            have hstep := noZeroOffsets_step f (fuel := n) (j := i + 1) (z := yAt f (i + 1)) (by omega) hi1n
            rw [hstep, hz0, if_pos rfl] at hnz
            exact Bool.false_ne_true hnz
          have hfy_eq : fy f (i + 1) = f.val (.inr j) := by rw [hj]; exact dif_pos hi1n
          omega
        · rw [if_neg h2]; omega
  let gfn : Edge n → ℕ := fun e => ((f.val e : ℤ) + moveChange i e).toNat
  have hg_coe : ∀ e, (gfn e : ℤ) = (f.val e : ℤ) + moveChange i e := fun e =>
    Int.toNat_of_nonneg (hnonneg e)
  refine ⟨⟨gfn, fun v => ?_⟩, hg_coe⟩
  have hfv := f.2 v
  have hmv := moveChange_balance hn hi1 hi2 v
  have hL : (∑ e : Edge n, if head e = v.val + 1 then (gfn e : ℤ) else 0) =
      (∑ e : Edge n, if head e = v.val + 1 then (f.val e : ℤ) else 0) +
      (∑ e : Edge n, if head e = v.val + 1 then moveChange i e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> [exact hg_coe e; simp]
  have hR : (∑ e : Edge n, if tail e = v.val + 1 then (gfn e : ℤ) else 0) =
      (∑ e : Edge n, if tail e = v.val + 1 then (f.val e : ℤ) else 0) +
      (∑ e : Edge n, if tail e = v.val + 1 then moveChange i e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> [exact hg_coe e; simp]
  omega

lemma mk_minus_flow {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n)
    (hfy : 1 ≤ fy f i) (hfx2 : i + 2 < n → 1 ≤ fx f (i + 2)) :
    ∃ g : ShiftedFlow n, ∀ e, (f.val e : ℤ) = (g.val e : ℤ) + moveChange i e := by
  have hnonneg : ∀ e : Edge n, 0 ≤ (f.val e : ℤ) - moveChange i e := by
    intro e
    cases e with
    | inl j =>
      dsimp [moveChange]
      by_cases h1 : j.val + 1 = i
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases h2 : j.val + 1 = i + 2
        · rw [if_pos h2]
          have hi2n : i + 2 < n := by omega
          have hj : j = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hfx_eq : fx f (i + 2) = f.val (.inl j) := by rw [hj]; exact dif_pos ⟨by omega, hi2n⟩
          have := hfx2 hi2n
          omega
        · rw [if_neg h2]; omega
    | inr j =>
      dsimp [moveChange]
      by_cases h1 : j.val = i
      · rw [if_pos h1]
        have hj : j = ⟨i, hi2⟩ := Fin.ext h1
        have hfy_eq : fy f i = f.val (.inr j) := by rw [hj]; exact dif_pos hi2
        omega
      · rw [if_neg h1]; split_ifs <;> omega
  let gfn : Edge n → ℕ := fun e => ((f.val e : ℤ) - moveChange i e).toNat
  have hg_coe : ∀ e, (gfn e : ℤ) = (f.val e : ℤ) - moveChange i e := fun e =>
    Int.toNat_of_nonneg (hnonneg e)
  refine ⟨⟨gfn, fun v => ?_⟩, fun e => by dsimp only; have := hg_coe e; omega⟩
  have hfv := f.2 v
  have hmv := moveChange_balance hn hi1 hi2 v
  have hL : (∑ e : Edge n, if head e = v.val + 1 then (gfn e : ℤ) else 0) =
      (∑ e : Edge n, if head e = v.val + 1 then (f.val e : ℤ) else 0) -
      (∑ e : Edge n, if head e = v.val + 1 then moveChange i e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> [exact hg_coe e; simp]
  have hR : (∑ e : Edge n, if tail e = v.val + 1 then (gfn e : ℤ) else 0) =
      (∑ e : Edge n, if tail e = v.val + 1 then (f.val e : ℤ) else 0) -
      (∑ e : Edge n, if tail e = v.val + 1 then moveChange i e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> [exact hg_coe e; simp]
  omega

lemma count_some_iff_move {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) (i : Fin n) :
    ((finalLabels outward f).count (some i.val) = 1 ↔
      2 ≤ i.val ∧ ∃ g : ShiftedFlow n,
        if outward then
          noZeroOffsets f n (i.val + 1) (yAt f (i.val + 1)) = true ∧
          ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i.val e
        else
          noZeroOffsets g n (i.val + 1) (yAt g (i.val + 1)) = true ∧
          ∀ e, (f.val e : ℤ) = (g.val e : ℤ) + moveChange i.val e) ∧
    (finalLabels outward f).count (some i.val) ≤ 1 := by
  by_cases hi1 : 2 ≤ i.val
  · cases outward
    · rw [birth_in hn f hi1 i.isLt]
      refine ⟨?_, by split_ifs <;> omega⟩
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro hcnt
        split_ifs at hcnt with hc
        refine ⟨hi1, ?_⟩
        obtain ⟨hfy, hfx2, hnz3⟩ := hc
        obtain ⟨g, hg⟩ := mk_minus_flow hn f hi1 i.isLt hfy hfx2
        refine ⟨g, ?_, hg⟩
        by_cases hi1n : n ≤ i.val + 1
        · exact noZeroOffsets_ge_n g n _ _ hi1n
        · have hi1lt : i.val + 1 < n := by omega
          have hy_g : yAt g (i.val + 1) = (fy f (i.val + 1) : ℤ) + 1 := by
            have hge := hg (.inr ⟨i.val + 1, hi1lt⟩)
            dsimp [moveChange] at hge
            rw [if_neg (by omega), if_pos rfl] at hge
            unfold yAt fy edgeY; rw [dif_pos hi1lt, dif_pos hi1lt]; omega
          rw [noZeroOffsets_step g (by omega) hi1lt, if_neg (by omega), if_neg (by omega)]
          by_cases hi3n : i.val + 3 < n
          · have hx3 : xAt g (i.val + 1 + 2) = xAt f (i.val + 3) := by
              have hge := hg (.inl ⟨i.val + 2, by omega⟩)
              dsimp [moveChange] at hge
              rw [if_neg (by omega), if_neg (by omega)] at hge
              unfold xAt
              rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, hi3n⟩]
              show (g.val (.inl ⟨i.val + 2, by omega⟩) : ℤ) = (f.val (.inl ⟨i.val + 2, by omega⟩) : ℤ)
              omega
            have hcong := noZeroOffsets_congr_from g f (n - 1) (i.val + 3)
              ((fy f (i.val + 1) + 1 : ℤ) - xAt f (i.val + 3))
              (fun k hk => by
                constructor
                · by_cases hkn : k < n
                  · have hge := hg (.inl ⟨k - 1, by omega⟩)
                    dsimp [moveChange] at hge
                    rw [if_neg (by omega), if_neg (by omega)] at hge
                    unfold xAt; rw [dif_pos ⟨by omega, hkn⟩, dif_pos ⟨by omega, hkn⟩]; omega
                  · unfold xAt; rw [dif_neg (by omega), dif_neg (by omega)]
                · by_cases hkn : k < n
                  · have hge := hg (.inr ⟨k, hkn⟩)
                    dsimp [moveChange] at hge
                    rw [if_neg (by omega), if_neg (by omega)] at hge
                    unfold yAt; rw [dif_pos hkn, dif_pos hkn]; omega
                  · unfold yAt; rw [dif_neg hkn, dif_neg hkn])
            have he13 : i.val + 1 + 2 = i.val + 3 := rfl
            rw [hy_g, hx3, he13, hcong]
            exact hnz3 hi3n
          · exact noZeroOffsets_ge_n g (n - 1) _ _ (by omega)
      · rintro ⟨_, g, hnz, hg⟩
        have hfy : 1 ≤ fy f i.val := by
          have hge := hg (.inr i)
          dsimp [moveChange] at hge; rw [if_pos rfl] at hge
          unfold fy edgeY; rw [dif_pos i.isLt]
          show 1 ≤ f.1 (.inr i); omega
        have hfx2 : i.val + 2 < n → 1 ≤ fx f (i.val + 2) := fun hi2n => by
          have hge := hg (.inl ⟨i.val + 1, by omega⟩)
          dsimp [moveChange] at hge
          rw [if_neg (by omega), if_pos (by omega)] at hge
          unfold fx edgeX; rw [dif_pos ⟨by omega, hi2n⟩]
          show 1 ≤ f.val (.inl ⟨i.val + 1, by omega⟩)
          omega
        have hnz3 : i.val + 3 < n →
            noZeroOffsets f (n - 1) (i.val + 3) ((fy f (i.val + 1) + 1 : ℤ) - xAt f (i.val + 3)) = true := fun hi3n => by
          have hi1lt : i.val + 1 < n := by omega
          have hy_g : yAt g (i.val + 1) = (fy f (i.val + 1) : ℤ) + 1 := by
            have hge := hg (.inr ⟨i.val + 1, hi1lt⟩)
            dsimp [moveChange] at hge
            rw [if_neg (by omega), if_pos rfl] at hge
            unfold yAt fy edgeY; rw [dif_pos hi1lt, dif_pos hi1lt]; omega
          have hnz' := hnz
          rw [noZeroOffsets_step g (by omega) hi1lt, if_neg (by omega), if_neg (by omega)] at hnz'
          have hx3 : xAt g (i.val + 1 + 2) = xAt f (i.val + 3) := by
            have hge := hg (.inl ⟨i.val + 2, by omega⟩)
            dsimp [moveChange] at hge
            rw [if_neg (by omega), if_neg (by omega)] at hge
            unfold xAt; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, hi3n⟩]
            show (g.val (.inl ⟨i.val + 2, by omega⟩) : ℤ) = (f.val (.inl ⟨i.val + 2, by omega⟩) : ℤ)
            omega
          have hcong := noZeroOffsets_congr_from g f (n - 1) (i.val + 3)
            ((fy f (i.val + 1) + 1 : ℤ) - xAt f (i.val + 3))
            (fun k hk => by
              constructor
              · by_cases hkn : k < n
                · have hge := hg (.inl ⟨k - 1, by omega⟩)
                  dsimp [moveChange] at hge
                  rw [if_neg (by omega), if_neg (by omega)] at hge
                  unfold xAt; rw [dif_pos ⟨by omega, hkn⟩, dif_pos ⟨by omega, hkn⟩]; omega
                · unfold xAt; rw [dif_neg (by omega), dif_neg (by omega)]
              · by_cases hkn : k < n
                · have hge := hg (.inr ⟨k, hkn⟩)
                  dsimp [moveChange] at hge
                  rw [if_neg (by omega), if_neg (by omega)] at hge
                  unfold yAt; rw [dif_pos hkn, dif_pos hkn]; omega
                · unfold yAt; rw [dif_neg hkn, dif_neg hkn])
          have he13 : i.val + 1 + 2 = i.val + 3 := rfl
          rw [hy_g, hx3, he13, hcong] at hnz'
          exact hnz'
        rw [if_pos ⟨hfy, hfx2, hnz3⟩]
    · rw [birth_out hn f hi1 i.isLt]
      refine ⟨?_, by split_ifs <;> omega⟩
      simp only [ite_true]
      constructor
      · intro hcnt
        split_ifs at hcnt with hc
        obtain ⟨g, hg⟩ := mk_plus_flow hn f hi1 i.isLt hc.1 hc.2
        exact ⟨hi1, g, hc.2, hg⟩
      · rintro ⟨_, g, hnz, hg⟩
        have hfx : 1 ≤ fx f i.val := by
          have hge := hg (.inl ⟨i.val - 1, by omega⟩)
          dsimp [moveChange] at hge
          rw [if_pos (by omega)] at hge
          unfold fx edgeX; rw [dif_pos ⟨by omega, i.isLt⟩]; omega
        rw [if_pos ⟨hfx, hnz⟩]
  · have hzero : (finalLabels outward f).count (some i.val) = 0 := by
      by_contra hne
      have hmem : some i.val ∈ finalLabels outward f := List.count_pos_iff.mp (by omega)
      simp only [finalLabels, List.mem_append] at hmem
      have hr : 2 ≤ i.val ∧ i.val < n - 2 + 2 := by
        rcases hmem with (h1 | h2) | h3
        · exact labels_mem_range outward f (n - 2) i.val (Or.inl h1)
        · exact labels_mem_range outward f (n - 2) i.val (Or.inr (Or.inl h2))
        · exact labels_mem_range outward f (n - 2) i.val (Or.inr (Or.inr h3))
      exact hi1 hr.1
    rw [hzero]
    exact ⟨⟨fun h => by omega, fun ⟨h, _⟩ => False.elim (hi1 h)⟩, by omega⟩

lemma count_finalMask_eq_stepCount {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (f : ShiftedFlow n) :
    (finalMask outward f).count true = stepCount f outward := by
  have hrange : ∀ k, some k ∈ finalLabels outward f → k < n := fun k hk => by
    simp only [finalLabels, List.mem_append] at hk
    have hr : 2 ≤ k ∧ k < n - 2 + 2 := by
      rcases hk with (h1 | h2) | h3
      · exact labels_mem_range outward f (n - 2) k (Or.inl h1)
      · exact labels_mem_range outward f (n - 2) k (Or.inr (Or.inl h2))
      · exact labels_mem_range outward f (n - 2) k (Or.inr (Or.inr h3))
    omega
  rw [finalMask, count_isSome_eq_sum_fin _ hrange]
  have eStep : { g : ShiftedFlow n // if outward then PointsTo f g else PointsTo g f } ≃
      { i : Fin n // (finalLabels outward f).count (some i.val) = 1 } :=
    { toFun := fun ⟨g, hg⟩ => by
        have hex : ∃ i : Fin n, (finalLabels outward f).count (some i.val) = 1 ∧
            ∀ e, (if outward then (g.1 e : ℤ) - (f.1 e : ℤ) else (f.1 e : ℤ) - (g.1 e : ℤ)) = moveChange i.val e := by
          cases outward
          · simp only [Bool.false_eq_true, ite_false] at hg ⊢
            obtain ⟨i, hi1, hi2, hnz, heq⟩ := hg
            refine ⟨⟨i, hi2⟩, ?_, fun e => by dsimp only; have := heq e; omega⟩
            exact (count_some_iff_move hn false f ⟨i, hi2⟩).1.mpr ⟨hi1, g, hnz, heq⟩
          · simp only [ite_true] at hg ⊢
            obtain ⟨i, hi1, hi2, hnz, heq⟩ := hg
            refine ⟨⟨i, hi2⟩, ?_, fun e => by dsimp only; have := heq e; omega⟩
            exact (count_some_iff_move hn true f ⟨i, hi2⟩).1.mpr ⟨hi1, g, hnz, heq⟩
        exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
      invFun := fun ⟨i, hi⟩ => by
        have hm := (count_some_iff_move hn outward f i).1.mp hi
        exact ⟨Classical.choose hm.2, by
          have hs := Classical.choose_spec hm.2
          cases outward <;> exact ⟨i.val, hm.1, i.isLt, hs.1, hs.2⟩⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; apply Subtype.ext; funext e
        dsimp only
        generalize_proofs h1 h2
        have hs1 := Classical.choose_spec h1
        have hs2 := Classical.choose_spec h2
        cases outward
        · have he1 := hs1.2 e; have he2 := hs2.2 e
          simp only [Bool.false_eq_true, ite_false] at he1 he2; omega
        · have he1 := hs1.2 e; have he2 := hs2.2 e
          simp only [ite_true] at he1 he2; omega
      right_inv := fun ⟨i, hi⟩ => by
        apply Subtype.ext; apply Fin.ext
        dsimp only
        generalize_proofs h1 h2
        have hs1 := Classical.choose_spec h1
        have hs2 := Classical.choose_spec h2
        refine moveChange_inj (Classical.choose h2).isLt fun e => ?_
        cases outward
        · have he1 := hs1.2 e; have he2 := hs2.2 e
          simp only [Bool.false_eq_true, ite_false] at he1 he2; omega
        · have he1 := hs1.2 e; have he2 := hs2.2 e
          simp only [ite_true] at he1 he2; omega }
  unfold stepCount
  rw [Nat.card_congr eStep, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle := (count_some_iff_move hn outward f i).2
  by_cases h1 : (finalLabels outward f).count (some i.val) = 1
  · rw [if_pos h1, h1]
  · rw [if_neg h1]; omega

lemma card_unitFlow_eq_sigma {n : ℕ} (hn : 2 ≤ n) (outward : Bool) (t : ℕ) :
    Nat.card (Flow n (unitSupply n t)) =
      Nat.card (Σ f : ShiftedFlow n, MVecSum (finalMask outward f) t) := by
  rw [Nat.card_congr (unitFlowEquivUCutFlat hn t), nat_card_sigma_fintype]
  have h1 : (∑ p : CutIdx t, Nat.card (UCut (n - 2) p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val))) =
      ∑ p : CutIdx t, Nat.card (SCutBundle outward (n - 2) p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val)) :=
    Finset.sum_congr rfl fun _ _ => card_uCut_eq_sCut outward (n - 2) _ _ _
  rw [h1, ← nat_card_sigma_fintype]
  let e1 : (Σ p : CutIdx t, SCutBundle outward (n - 2) p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val)) ≃
      (Σ q : SPref (n - 2), MVecSum ((sTreeMask outward q.1).1 ++ (sTreeMask outward q.1).2.1 ++ (sTreeMask outward q.1).2.2) t) :=
    ({ toFun := fun ⟨p, q, T⟩ => ⟨q, p, T⟩
       invFun := fun ⟨q, p, T⟩ => ⟨p, q, T⟩
       left_inv := fun ⟨_, _, _⟩ => rfl
       right_inv := fun ⟨_, _, _⟩ => rfl } :
      _ ≃ Σ q : SPref (n - 2), Σ p : CutIdx t,
            TripleSum (sTreeMask outward q.1) p.1.1.val p.1.2.val (t - p.1.1.val - p.1.2.val)).trans
    (Equiv.sigmaCongrRight fun q => cutIdxTripleEquivMVec (sTreeMask outward q.1) t)
  let e2 : (Σ q : SPref (n - 2), MVecSum ((sTreeMask outward q.1).1 ++ (sTreeMask outward q.1).2.1 ++ (sTreeMask outward q.1).2.2) t) ≃
      (Σ f : ShiftedFlow n, MVecSum (finalMask outward f) t) :=
    (Equiv.sigmaCongr (shiftedFlowEquivSPref hn) fun f =>
      (sTreeMask_shiftedFlowEquiv hn outward f) ▸ Equiv.refl _).symm
  exact Nat.card_congr (e1.trans e2)

lemma enumerator_eq_dir {n : ℕ} (hn : 2 ≤ n) (outward : Bool) :
    enumerator n outward = (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n := by
  have : Finite (ShiftedFlow n) := shiftedFlow_finite hn
  let _ : Fintype (ShiftedFlow n) := Fintype.ofFinite _
  have hehr : ehrhart n = ∑ f : ShiftedFlow n, maskSeries (finalMask outward f) := by
    ext t
    rw [map_sum]
    simp only [ehrhart, maskSeries, PowerSeries.coeff_mk]
    rw [card_unitFlow_eq_sigma hn outward t, nat_card_sigma_fintype, Nat.cast_sum]
  have henum : enumerator n outward =
      ∑ f : ShiftedFlow n, (PowerSeries.X : PowerSeries ℤ) ^ (stepCount f outward) := by
    ext k
    rw [map_sum]
    simp only [enumerator, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    let _ : DecidablePred (fun f : ShiftedFlow n => stepCount f outward = k) := Classical.decPred _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : stepCount f outward = k
    · rw [if_pos h, if_pos h.symm]; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]; rfl
  rw [hehr, henum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← finalMask_length hn outward f, mul_maskSeries_eq, count_finalMask_eq_stepCount hn outward f]

theorem main_thm :
    ∀ n : ℕ, 2 ≤ n →
      let numerator := (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n
      enumerator n true = numerator ∧ enumerator n false = numerator :=
  fun _ hn => ⟨enumerator_eq_dir hn true, enumerator_eq_dir hn false⟩

end ZigzagFlowProof

section Bridge
open private noZeroOffsets PointsTo stepCount enumerator from OMAStatements.S_arxiv_2406_20048

private lemma noZeroOffsets_eq {n : ℕ} (f : ZigzagFlowProof.ShiftedFlow n) :
    ∀ (fuel j : ℕ) (z : ℤ),
      noZeroOffsets f fuel j z = ZigzagFlowProof.noZeroOffsets f fuel j z
  | 0, _, _ => rfl
  | fuel + 1, j, z => by
    have h1 := noZeroOffsets_eq f fuel (j + 1) (z + ZigzagFlowProof.yAt f (j + 1))
    have h2 := noZeroOffsets_eq f fuel (j + 2) (z - ZigzagFlowProof.xAt f (j + 2))
    change (if n ≤ j then true else if z = 0 then false
      else if z < 0 then noZeroOffsets f fuel (j + 1) (z + ZigzagFlowProof.yAt f (j + 1))
      else noZeroOffsets f fuel (j + 2) (z - ZigzagFlowProof.xAt f (j + 2))) =
      (if n ≤ j then true else if z = 0 then false
      else if z < 0 then ZigzagFlowProof.noZeroOffsets f fuel (j + 1) (z + ZigzagFlowProof.yAt f (j + 1))
      else ZigzagFlowProof.noZeroOffsets f fuel (j + 2) (z - ZigzagFlowProof.xAt f (j + 2)))
    rw [h1, h2]

private lemma pointsTo_eq {n : ℕ} (f g : ZigzagFlowProof.ShiftedFlow n) :
    PointsTo f g = ZigzagFlowProof.PointsTo f g := by
  apply propext
  constructor
  · rintro ⟨i, hi1, hi2, hnz, hmv⟩
    exact ⟨i, hi1, hi2, (noZeroOffsets_eq f n (i + 1) (ZigzagFlowProof.yAt f (i + 1))) ▸ hnz, hmv⟩
  · rintro ⟨i, hi1, hi2, hnz, hmv⟩
    exact ⟨i, hi1, hi2, (noZeroOffsets_eq f n (i + 1) (ZigzagFlowProof.yAt f (i + 1))).symm ▸ hnz, hmv⟩

private lemma stepCount_eq {n : ℕ} (f : ZigzagFlowProof.ShiftedFlow n) (b : Bool) :
    stepCount f b = ZigzagFlowProof.stepCount f b := by
  have hp : (fun g : ZigzagFlowProof.ShiftedFlow n => if b then PointsTo f g else PointsTo g f) =
            (fun g : ZigzagFlowProof.ShiftedFlow n => if b then ZigzagFlowProof.PointsTo f g else ZigzagFlowProof.PointsTo g f) := by
    funext g; cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, pointsTo_eq]
  exact congrArg (fun P => Nat.card (Subtype P)) hp

private lemma enumerator_eq (n : ℕ) (outward : Bool) :
    enumerator n outward = ZigzagFlowProof.enumerator n outward := by
  have hs : (fun k : ℕ => (Nat.card {f : ZigzagFlowProof.ShiftedFlow n // stepCount f outward = k} : ℤ)) =
            (fun k : ℕ => (Nat.card {f : ZigzagFlowProof.ShiftedFlow n // ZigzagFlowProof.stepCount f outward = k} : ℤ)) := by
    funext k
    have hp : (fun f : ZigzagFlowProof.ShiftedFlow n => stepCount f outward = k) =
              (fun f : ZigzagFlowProof.ShiftedFlow n => ZigzagFlowProof.stepCount f outward = k) := by
      funext f; rw [stepCount_eq]
    exact congrArg (fun P => (Nat.card (Subtype P) : ℤ)) hp
  exact congrArg PowerSeries.mk hs

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_20048.main := by
  intro n hn
  obtain ⟨ht, hf⟩ := ZigzagFlowProof.main_thm n hn
  exact ⟨(enumerator_eq n true).trans ht, (enumerator_eq n false).trans hf⟩

end Bridge
