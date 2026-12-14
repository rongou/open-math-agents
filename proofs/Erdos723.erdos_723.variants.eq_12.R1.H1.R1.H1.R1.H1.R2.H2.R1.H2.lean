import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# The 137-line residual case of `Erdos723...R2.H2.R1`

Every family of 137 lines of size 13 in a 157-point set, pairwise meeting in exactly one point,
extends by one more line. This is the deficit-20 analogue of @pourmalex's merged proof of the
138 -> 139 extension (proofs/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R1.H2.lean,
PR #84135), whose frame, Gram-transfer, Dynkin-classification and edge-model sections are reused
here with the constants of 137 lines. New for 137 lines:
* a deficit-20 profile certificate (`all_profiles_check20`, kernel `decide`);
* a rank-one bound `2n ≤ r(r+1)` replacing the spherical two-distance bound (`root_rank_one_bound`);
* the nonbipartite half-integral exclusion for `|V| ∈ [13, 20]` (`no_half_points`);
* the bipartite cases `|V| ∈ [17, 19]` and `21` (Cauchy-Schwarz / `ab = 105`);
* the bipartite case `|V| = 20`: unbalanced splits via a parity argument, and the balanced 10 + 10
  split via a sign lemma for the residual scalars (`balanced_sign_137`).
-/

/-!
# Completion of 137 partial lines in order twelve, part 1

Deficit-20 analogue of @pourmalex's Stage 1 for 138 lines (proofs/Erdos723...R1.H1.R1.H1.R1.H1.R1.H2.lean):
degree-12 extension, the deficit-20 profile certificate, incidence moments and the root-graph
properties. Sections 1 and 3 reuse that file's code with the constants of 137 lines.
-/

open Finset

namespace Order12.Deficit20

/- ## Section 1: Degree-12 immediate extension -/

theorem extend_at_degree_twelve
    {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (p : P) (hdegree : (univ.filter (fun l => p ∈ B l)).card = 12) :
    ∃ N : Finset P, N.card = 13 ∧ p ∈ N ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  let D := univ.filter fun l => p ∈ B l
  let U := D.biUnion fun l => (B l).erase p
  have hpencil {l : L} (hl : l ∈ D) : p ∈ B l := (mem_filter.mp hl).2
  have hdisj : (D : Set L).PairwiseDisjoint fun l => (B l).erase p := by
    intro l hl m hm e
    apply Finset.disjoint_left.mpr
    intro z hzl hzm
    have h := Finset.card_eq_one_iff_existsUnique.mp (hmeet l m e)
    exact (mem_erase.mp hzl).1 (h.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzl).2, (mem_erase.mp hzm).2⟩)
      (mem_inter.mpr ⟨hpencil hl, hpencil hm⟩))
  have hpU : p ∉ U := by simp [U]
  refine ⟨univ \ U, ?_, by simpa using hpU, ?_⟩
  · have hu : U.card = 144 := by
      rw [card_biUnion hdisj]
      have h : ∀ l ∈ D, ((B l).erase p).card = 12 := fun l hl => by
        rw [card_erase_of_mem (hpencil hl), hsize]
      calc _ = ∑ _l ∈ D, 12 := sum_congr rfl h
        _ = 144 := by simp [D, hdegree]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hp, hu]
  · intro l
    have heq : (univ \ U) ∩ B l = B l \ U := by ext z; simp [and_comm]
    rw [heq]
    by_cases hl : p ∈ B l
    · suffices he : B l \ U = {p} by simp [he]
      ext z
      by_cases e : z = p
      · subst z; simp [hl, hpU]
      · have hu (hz : z ∈ B l) : z ∈ U := mem_biUnion.mpr
          ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, mem_erase.mpr ⟨e, hz⟩⟩
        simpa [e, mem_sdiff] using hu
    · have hrestrict : (D : Set L).PairwiseDisjoint fun m => B l ∩ (B m).erase p :=
        fun x hx y hy hxy => (hdisj hx hy hxy).mono inter_subset_right inter_subset_right
      have hsum : (B l ∩ U).card = 12 := by
        rw [inter_biUnion, card_biUnion hrestrict]
        have heach (m) (hm : m ∈ D) : (B l ∩ (B m).erase p).card = 1 := by
          have e : B l ∩ (B m).erase p = B l ∩ B m := by
            ext z; by_cases h : z = p
            · subst z; simp [hl]
            · simp [h]
          rw [e]; exact hmeet l m (fun e => hl (e ▸ hpencil hm))
        calc _ = ∑ _m ∈ D, 1 := sum_congr rfl heach
          _ = 12 := by simp [D, hdegree]
      have h := card_sdiff_add_card_inter (B l) U
      rw [hsum, hsize] at h
      omega


/- ## Section 2: deficit-20 certificate -/


/-- How many points of deficit `j` a point of deficit `d` can have among its unjoined points. -/
def bnd (n3 n4 n5 n6 n7 n8 d j : ℕ) : ℕ :=
  let nj := match j with
    | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | 7 => n7 | 8 => n8 | _ => 0
  if j * (8 - j) < d - 2 then 0 else if d = j then nj - 1 else nj

/-- Some heavy-neighbour vector fits the budget of a deficit-`d` point, leaving a feasible number
of light unjoined points. -/
def validBudget (n2 n3 n4 n5 n6 n7 n8 d : ℕ) : Bool :=
  let b3 := bnd n3 n4 n5 n6 n7 n8 d 3
  let b4 := bnd n3 n4 n5 n6 n7 n8 d 4
  let b5 := bnd n3 n4 n5 n6 n7 n8 d 5
  let b6 := bnd n3 n4 n5 n6 n7 n8 d 6
  let b7 := bnd n3 n4 n5 n6 n7 n8 d 7
  let b8 := bnd n3 n4 n5 n6 n7 n8 d 8
  let T := d * (8 - d)
  (List.range (min b8 (T / 6) + 1)).any fun a8 =>
    (List.range (min b7 ((T - 6 * a8) / 5) + 1)).any fun a7 =>
      (List.range (min b6 ((T - 6 * a8 - 5 * a7) / 4) + 1)).any fun a6 =>
        (List.range (min b5 ((T - 6 * a8 - 5 * a7 - 4 * a6) / 3) + 1)).any fun a5 =>
          (List.range (min b4 ((T - 6 * a8 - 5 * a7 - 4 * a6 - 3 * a5) / 2) + 1)).any fun a4 =>
            let used := 6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4
            let heavy := (T - used) + a4 + a5 + a6 + a7 + a8
            decide (used ≤ T ∧ T - used ≤ b3 ∧ heavy ≤ 12 * d ∧
              12 * d - heavy + (if d = 2 then 1 else 0) ≤ n2)

/-- The largest possible number of heavy unjoined points of a light point. -/
def maxHigh2 (n3 n4 n5 n6 n7 n8 : ℕ) : ℕ :=
  (List.range (min n8 2 + 1)).foldl (fun acc a8 =>
    (List.range (min n7 ((12 - 6 * a8) / 5) + 1)).foldl (fun acc a7 =>
      (List.range (min n6 ((12 - 6 * a8 - 5 * a7) / 4) + 1)).foldl (fun acc a6 =>
        (List.range (min n5 ((12 - 6 * a8 - 5 * a7 - 4 * a6) / 3) + 1)).foldl (fun acc a5 =>
          (List.range (min n4 ((12 - 6 * a8 - 5 * a7 - 4 * a6 - 3 * a5) / 2) + 1)).foldl
            (fun acc a4 =>
              let used := 6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4
              if used ≤ 12 && 12 - used ≤ n3 then
                max acc ((12 - used) + a4 + a5 + a6 + a7 + a8) else acc)
          acc) acc) acc) acc) 0

/-- The smallest possible number of heavy unjoined points of a deficit-`d` point. -/
def minHigh (n3 n4 n5 n6 n7 n8 d : ℕ) : ℕ :=
  let b3 := bnd n3 n4 n5 n6 n7 n8 d 3
  let b4 := bnd n3 n4 n5 n6 n7 n8 d 4
  let b5 := bnd n3 n4 n5 n6 n7 n8 d 5
  let b6 := bnd n3 n4 n5 n6 n7 n8 d 6
  let b7 := bnd n3 n4 n5 n6 n7 n8 d 7
  let b8 := bnd n3 n4 n5 n6 n7 n8 d 8
  let T := d * (8 - d)
  (List.range (min b8 (T / 6) + 1)).foldl (fun acc a8 =>
    (List.range (min b7 ((T - 6 * a8) / 5) + 1)).foldl (fun acc a7 =>
      (List.range (min b6 ((T - 6 * a8 - 5 * a7) / 4) + 1)).foldl (fun acc a6 =>
        (List.range (min b5 ((T - 6 * a8 - 5 * a7 - 4 * a6) / 3) + 1)).foldl (fun acc a5 =>
          (List.range (min b4 ((T - 6 * a8 - 5 * a7 - 4 * a6 - 3 * a5) / 2) + 1)).foldl
            (fun acc a4 =>
              let used := 6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4
              if used ≤ T && T - used ≤ b3 then
                min acc ((T - used) + a4 + a5 + a6 + a7 + a8) else acc)
          acc) acc) acc) acc) 1000

/-- Lagrange right-hand side for a light component of `s` points. -/
def lagrangeRHS (n3 n4 n5 n6 n7 n8 d3 d4 d5 d6 d7 d8 lam s : ℕ) : ℕ :=
  48 * lam * s + n3 * (d3 - lam) ^ 2 + n4 * (d4 - 2 * lam) ^ 2 + n5 * (d5 - 3 * lam) ^ 2 +
    n6 * (d6 - 4 * lam) ^ 2 + n7 * (d7 - 5 * lam) ^ 2 + n8 * (d8 - 6 * lam) ^ 2

/-- The largest possible number of light unjoined points of a deficit-`j` point. -/
def dmax (n2 n3 n4 n5 n6 n7 n8 j : ℕ) : ℕ :=
  let nj := match j with
    | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | 7 => n7 | 8 => n8 | _ => 0
  if nj = 0 then 0 else min n2 (12 * j - minHigh n3 n4 n5 n6 n7 n8 j)

/-- Half-integral exclusion for a root frame with `V` coordinates. -/
def halfOk (n2 n3 n4 n5 n6 n7 n8 V : ℕ) : Bool :=
  if 2 * n2 > 13 * V || 2 * n2 > V * (V - 1) then true
  else
    let minDef := (V + 3) / 4
    let avail := (if 3 ≥ minDef then n3 else 0) + (if 4 ≥ minDef then n4 else 0) +
      (if 5 ≥ minDef then n5 else 0) + (if 6 ≥ minDef then n6 else 0) +
      (if 7 ≥ minDef then n7 else 0) + n8
    (List.range 6).all fun j =>
      let kl := 3 + j
      let cnt := match kl with | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | 7 => n7 | _ => n8
      if kl < minDef || cnt == 0 then true
      else decide (¬ (14 - kl ≤ avail ∧ (14 - kl) * V ≤ 4 * (13 * V - 2 * n2)))

/-- Lower bound for the number of unjoined (light, heavy) pairs. -/
def ebound (n2 n3 n4 n5 n6 n7 n8 : ℕ) : ℕ :=
  let U := n4 * 1 * (48 - minHigh n3 n4 n5 n6 n7 n8 4) +
    n5 * 2 * (60 - minHigh n3 n4 n5 n6 n7 n8 5) + n6 * 3 * (72 - minHigh n3 n4 n5 n6 n7 n8 6) +
    n7 * 4 * (84 - minHigh n3 n4 n5 n6 n7 n8 7) + n8 * 5 * (96 - minHigh n3 n4 n5 n6 n7 n8 8)
  max (n2 * minHigh n3 n4 n5 n6 n7 n8 2) (12 * n2 - U)

def okAll20 (n2 n3 n4 n5 n6 n7 n8 : ℕ) : Bool :=
  validBudget n2 n3 n4 n5 n6 n7 n8 2 &&
  (n3 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 3) &&
  (n4 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 4) &&
  (n5 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 5) &&
  (n6 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 6) &&
  (n7 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 7) &&
  (n8 == 0 || validBudget n2 n3 n4 n5 n6 n7 n8 8)

def connOk20 (n2 n3 n4 n5 n6 n7 n8 : ℕ) : Bool :=
  (List.range (n2 / 2 + 1)).all fun sz =>
    decide (sz < 1 + (24 - maxHigh2 n3 n4 n5 n6 n7 n8)) || (List.range 61).any fun lam =>
      decide (lagrangeRHS n3 n4 n5 n6 n7 n8 (dmax n2 n3 n4 n5 n6 n7 n8 3)
        (dmax n2 n3 n4 n5 n6 n7 n8 4) (dmax n2 n3 n4 n5 n6 n7 n8 5) (dmax n2 n3 n4 n5 n6 n7 n8 6)
        (dmax n2 n3 n4 n5 n6 n7 n8 7) (dmax n2 n3 n4 n5 n6 n7 n8 8) lam sz < 16 * sz * (n2 - sz))

def halfAll20 (n2 n3 n4 n5 n6 n7 n8 : ℕ) : Bool :=
  (List.range 8).all fun idx => halfOk n2 n3 n4 n5 n6 n7 n8 (13 + idx)

def bipSmall20 (n2 n3 n4 n5 n6 n7 n8 : ℕ) : Bool :=
  [17, 18, 19].all fun V =>
    decide (4 * n2 > V * V ∨ V * (26 * n2 - ebound n2 n3 n4 n5 n6 n7 n8) < 4 * n2 * n2)

def bip20Ok (n2 n3 n4 n5 n6 n7 n8 : ℕ) : Bool :=
  (List.range 10).all fun i =>
    decide ((i + 1) * (20 - (i + 1)) < n2 ∨
      (i + 1) * (20 - (i + 1)) * (26 * n2 - ebound n2 n3 n4 n5 n6 n7 n8) < 20 * n2 * n2 ∨
      8 ≤ i + 1)

def profileCheck20 (n4 n5 n6 n7 n8 : ℕ) : Bool :=
  let used := 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8
  if used > 120 || (120 - used) % 3 != 0 then true
  else
    let n3 := (120 - used) / 3
    let s := 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8
    if s > 260 || (260 - s) % 2 != 0 then true
    else
      let n2 := (260 - s) / 2
      if !okAll20 n2 n3 n4 n5 n6 n7 n8 then true
      else
        decide (70 ≤ n2 ∧ 12 ≤ 24 - maxHigh2 n3 n4 n5 n6 n7 n8) &&
        connOk20 n2 n3 n4 n5 n6 n7 n8 && halfAll20 n2 n3 n4 n5 n6 n7 n8 &&
        bipSmall20 n2 n3 n4 n5 n6 n7 n8 && bip20Ok n2 n3 n4 n5 n6 n7 n8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_profiles_check20 :
    ∀ n4 : Fin 16, ∀ n5 : Fin 9, ∀ n6 : Fin 6, ∀ n7 : Fin 4, ∀ n8 : Fin 3,
      profileCheck20 n4.val n5.val n6.val n7.val n8.val = true := by
  decide +kernel

/-- Unpacking the certificate for an actual profile. -/
theorem cert_facts {n2 n3 n4 n5 n6 n7 n8 : ℕ}
    (hex : 3 * n3 + 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 = 120)
    (hmass : 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 260)
    (hok : okAll20 n2 n3 n4 n5 n6 n7 n8 = true) :
    70 ≤ n2 ∧ 12 ≤ 24 - maxHigh2 n3 n4 n5 n6 n7 n8 ∧ connOk20 n2 n3 n4 n5 n6 n7 n8 = true ∧
      halfAll20 n2 n3 n4 n5 n6 n7 n8 = true ∧ bipSmall20 n2 n3 n4 n5 n6 n7 n8 = true ∧
      bip20Ok n2 n3 n4 n5 n6 n7 n8 = true := by
  have hc := all_profiles_check20 ⟨n4, by omega⟩ ⟨n5, by omega⟩ ⟨n6, by omega⟩ ⟨n7, by omega⟩
    ⟨n8, by omega⟩
  dsimp only [profileCheck20] at hc
  have e1 : (8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 > 120 ||
      (120 - (8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8)) % 3 != 0) = false := by
    have h1 : ¬ 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 > 120 := by omega
    have h2 : (120 - (8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8)) % 3 = 0 := by omega
    simp [h1, h2]
  have e2 : (120 - (8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8)) / 3 = n3 := by omega
  simp only [e1, Bool.false_eq_true, ↓reduceIte, e2] at hc
  have e3 : (3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 > 260 ||
      (260 - (3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8)) % 2 != 0) = false := by
    have h1 : ¬ 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 > 260 := by omega
    have h2 : (260 - (3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8)) % 2 = 0 := by omega
    simp [h1, h2]
  have e4 : (260 - (3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8)) / 2 = n2 := by omega
  simp only [e3, Bool.false_eq_true, ↓reduceIte, e4, hok, Bool.not_true] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h70, h12⟩, hconn⟩, hhalf⟩, hsmall⟩, h20⟩ := hc
  exact ⟨h70, h12, hconn, hhalf, hsmall, h20⟩

/- ## Section 2b: certificate helper lemmas -/

private lemma foldl_ge_init {α : Type*} (l : List α) (f : ℕ → α → ℕ) (init : ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x) : init ≤ l.foldl f init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a t ih => exact (hmono init a).trans (ih (f init a))

private lemma le_foldl_of_mem {α : Type*} (l : List α) (f : ℕ → α → ℕ) (init k : ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x)
    (x : α) (hx : x ∈ l) (hval : ∀ acc, k ≤ f acc x) : k ≤ l.foldl f init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact (hval init).trans (foldl_ge_init t f (f init x) hmono)
    · exact ih (f init a) hxt

private lemma foldl_le_init {α : Type*} (l : List α) (f : ℕ → α → ℕ) (init : ℕ)
    (hanti : ∀ acc x, f acc x ≤ acc) : l.foldl f init ≤ init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a t ih => exact (ih (f init a)).trans (hanti init a)

private lemma foldl_le_of_mem {α : Type*} (l : List α) (f : ℕ → α → ℕ) (init k : ℕ)
    (hanti : ∀ acc x, f acc x ≤ acc)
    (x : α) (hx : x ∈ l) (hval : ∀ acc, f acc x ≤ k) : l.foldl f init ≤ k := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact (foldl_le_init t f (f init x) hanti).trans (hval init)
    · exact ih (f init a) hxt

lemma validBudget_of_witness {n2 n3 n4 n5 n6 n7 n8 d a3 a4 a5 a6 a7 a8 : ℕ}
    (h3 : a3 ≤ bnd n3 n4 n5 n6 n7 n8 d 3) (h4 : a4 ≤ bnd n3 n4 n5 n6 n7 n8 d 4)
    (h5 : a5 ≤ bnd n3 n4 n5 n6 n7 n8 d 5) (h6 : a6 ≤ bnd n3 n4 n5 n6 n7 n8 d 6)
    (h7 : a7 ≤ bnd n3 n4 n5 n6 n7 n8 d 7) (h8 : a8 ≤ bnd n3 n4 n5 n6 n7 n8 d 8)
    (hsum : a3 + 2 * a4 + 3 * a5 + 4 * a6 + 5 * a7 + 6 * a8 = d * (8 - d))
    (hheavy : a3 + a4 + a5 + a6 + a7 + a8 ≤ 12 * d)
    (hlight : 12 * d - (a3 + a4 + a5 + a6 + a7 + a8) + (if d = 2 then 1 else 0) ≤ n2) :
    validBudget n2 n3 n4 n5 n6 n7 n8 d = true := by
  unfold validBudget
  refine List.any_eq_true.mpr ⟨a8, List.mem_range.mpr (by omega), ?_⟩
  refine List.any_eq_true.mpr ⟨a7, List.mem_range.mpr (by omega), ?_⟩
  refine List.any_eq_true.mpr ⟨a6, List.mem_range.mpr (by omega), ?_⟩
  refine List.any_eq_true.mpr ⟨a5, List.mem_range.mpr (by omega), ?_⟩
  refine List.any_eq_true.mpr ⟨a4, List.mem_range.mpr (by omega), ?_⟩
  simp only [decide_eq_true_eq]
  have ha3 : d * (8 - d) - (6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4) = a3 := by omega
  rw [ha3]
  omega

lemma le_maxHigh2 {n3 n4 n5 n6 n7 n8 a3 a4 a5 a6 a7 a8 : ℕ}
    (h3 : a3 ≤ n3) (h4 : a4 ≤ n4) (h5 : a5 ≤ n5) (h6 : a6 ≤ n6) (h7 : a7 ≤ n7) (h8 : a8 ≤ n8)
    (hsum : a3 + 2 * a4 + 3 * a5 + 4 * a6 + 5 * a7 + 6 * a8 = 12) :
    a3 + a4 + a5 + a6 + a7 + a8 ≤ maxHigh2 n3 n4 n5 n6 n7 n8 := by
  unfold maxHigh2
  have hm4 : ∀ b8 b7 b6 b5 acc b4,
      acc ≤ (let used := 6 * b8 + 5 * b7 + 4 * b6 + 3 * b5 + 2 * b4;
        if used ≤ 12 && 12 - used ≤ n3 then max acc ((12 - used) + b4 + b5 + b6 + b7 + b8)
        else acc) := by
    intro b8 b7 b6 b5 acc b4; dsimp only; split_ifs <;> omega
  have hm5 : ∀ b8 b7 b6 acc b5,
      acc ≤ (List.range (min n4 ((12 - 6 * b8 - 5 * b7 - 4 * b6 - 3 * b5) / 2) + 1)).foldl _ acc :=
    fun b8 b7 b6 acc b5 => foldl_ge_init _ _ _ (hm4 b8 b7 b6 b5)
  have hm6 : ∀ b8 b7 acc b6,
      acc ≤ (List.range (min n5 ((12 - 6 * b8 - 5 * b7 - 4 * b6) / 3) + 1)).foldl _ acc :=
    fun b8 b7 acc b6 => foldl_ge_init _ _ _ (hm5 b8 b7 b6)
  have hm7 : ∀ b8 acc b7,
      acc ≤ (List.range (min n6 ((12 - 6 * b8 - 5 * b7) / 4) + 1)).foldl _ acc :=
    fun b8 acc b7 => foldl_ge_init _ _ _ (hm6 b8 b7)
  have hm8 : ∀ acc b8, acc ≤ (List.range (min n7 ((12 - 6 * b8) / 5) + 1)).foldl _ acc :=
    fun acc b8 => foldl_ge_init _ _ _ (hm7 b8)
  refine le_foldl_of_mem _ _ _ _ hm8 a8 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine le_foldl_of_mem _ _ _ _ (hm7 a8) a7 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine le_foldl_of_mem _ _ _ _ (hm6 a8 a7) a6 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine le_foldl_of_mem _ _ _ _ (hm5 a8 a7 a6) a5 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine le_foldl_of_mem _ _ _ _ (hm4 a8 a7 a6 a5) a4 (List.mem_range.mpr (by omega))
    fun acc4 => ?_
  have hcond : (6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4 ≤ 12 &&
      12 - (6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4) ≤ n3) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  dsimp only
  rw [hcond, if_pos rfl]
  omega

lemma minHigh_le {n3 n4 n5 n6 n7 n8 d a3 a4 a5 a6 a7 a8 : ℕ}
    (h3 : a3 ≤ bnd n3 n4 n5 n6 n7 n8 d 3) (h4 : a4 ≤ bnd n3 n4 n5 n6 n7 n8 d 4)
    (h5 : a5 ≤ bnd n3 n4 n5 n6 n7 n8 d 5) (h6 : a6 ≤ bnd n3 n4 n5 n6 n7 n8 d 6)
    (h7 : a7 ≤ bnd n3 n4 n5 n6 n7 n8 d 7) (h8 : a8 ≤ bnd n3 n4 n5 n6 n7 n8 d 8)
    (hsum : a3 + 2 * a4 + 3 * a5 + 4 * a6 + 5 * a7 + 6 * a8 = d * (8 - d)) :
    minHigh n3 n4 n5 n6 n7 n8 d ≤ a3 + a4 + a5 + a6 + a7 + a8 := by
  unfold minHigh
  dsimp only
  set B3 := bnd n3 n4 n5 n6 n7 n8 d 3
  set B4 := bnd n3 n4 n5 n6 n7 n8 d 4
  set B5 := bnd n3 n4 n5 n6 n7 n8 d 5
  set B6 := bnd n3 n4 n5 n6 n7 n8 d 6
  set B7 := bnd n3 n4 n5 n6 n7 n8 d 7
  set B8 := bnd n3 n4 n5 n6 n7 n8 d 8
  set T := d * (8 - d)
  have hm4 : ∀ b8 b7 b6 b5 acc b4,
      (let used := 6 * b8 + 5 * b7 + 4 * b6 + 3 * b5 + 2 * b4;
        if used ≤ T && T - used ≤ B3 then min acc ((T - used) + b4 + b5 + b6 + b7 + b8)
        else acc) ≤ acc := by
    intro b8 b7 b6 b5 acc b4; dsimp only; split_ifs <;> omega
  have hm5 : ∀ b8 b7 b6 acc b5,
      (List.range (min B4 ((T - 6 * b8 - 5 * b7 - 4 * b6 - 3 * b5) / 2) + 1)).foldl _ acc ≤ acc :=
    fun b8 b7 b6 acc b5 => foldl_le_init _ _ _ (hm4 b8 b7 b6 b5)
  have hm6 : ∀ b8 b7 acc b6,
      (List.range (min B5 ((T - 6 * b8 - 5 * b7 - 4 * b6) / 3) + 1)).foldl _ acc ≤ acc :=
    fun b8 b7 acc b6 => foldl_le_init _ _ _ (hm5 b8 b7 b6)
  have hm7 : ∀ b8 acc b7,
      (List.range (min B6 ((T - 6 * b8 - 5 * b7) / 4) + 1)).foldl _ acc ≤ acc :=
    fun b8 acc b7 => foldl_le_init _ _ _ (hm6 b8 b7)
  have hm8 : ∀ acc b8, (List.range (min B7 ((T - 6 * b8) / 5) + 1)).foldl _ acc ≤ acc :=
    fun acc b8 => foldl_le_init _ _ _ (hm7 b8)
  refine foldl_le_of_mem _ _ _ _ hm8 a8 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine foldl_le_of_mem _ _ _ _ (hm7 a8) a7 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine foldl_le_of_mem _ _ _ _ (hm6 a8 a7) a6 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine foldl_le_of_mem _ _ _ _ (hm5 a8 a7 a6) a5 (List.mem_range.mpr (by omega)) fun _ => ?_
  refine foldl_le_of_mem _ _ _ _ (hm4 a8 a7 a6 a5) a4 (List.mem_range.mpr (by omega))
    fun acc4 => ?_
  have hcond : (6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4 ≤ T &&
      T - (6 * a8 + 5 * a7 + 4 * a6 + 3 * a5 + 2 * a4) ≤ B3) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hcond, if_pos rfl]
  omega

/- ## Section 3: Incidence moments, hole-neighbor budgets, and root graph connectedness -/

section Incidence

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

def deg (B : L → Finset P) (p : P) : ℕ :=
  (univ.filter fun l => p ∈ B l).card

def defic (B : L → Finset P) (p : P) : ℤ :=
  13 - (deg B p : ℤ)

def IsHole (B : L → Finset P) (p q : P) : Prop :=
  p ≠ q ∧ ∀ l, ¬ (p ∈ B l ∧ q ∈ B l)

def coveredNbrs (B : L → Finset P) (p : P) : Finset P :=
  (univ.filter fun l => p ∈ B l).biUnion fun l => (B l).erase p

def holeNbrs (B : L → Finset P) (p : P) : Finset P :=
  (univ.erase p) \ coveredNbrs B p

lemma mem_coveredNbrs {B : L → Finset P} {p q : P} :
    q ∈ coveredNbrs B p ↔ q ≠ p ∧ ∃ l, p ∈ B l ∧ q ∈ B l := by
  simp only [coveredNbrs, mem_biUnion, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨l, hp, hne, hq⟩; exact ⟨hne, l, hp, hq⟩
  · rintro ⟨hne, l, hp, hq⟩; exact ⟨l, hp, hne, hq⟩

lemma mem_holeNbrs {B : L → Finset P} {p q : P} :
    q ∈ holeNbrs B p ↔ IsHole B p q := by
  simp only [holeNbrs, mem_sdiff, mem_erase, mem_univ, and_true, mem_coveredNbrs, IsHole]
  constructor
  · rintro ⟨hqp, hnc⟩
    exact ⟨hqp.symm, fun l ⟨hp, hq⟩ => hnc ⟨hqp, l, hp, hq⟩⟩
  · rintro ⟨hpq, hnl⟩
    exact ⟨hpq.symm, fun ⟨_, l, hp, hq⟩ => hnl l ⟨hp, hq⟩⟩

lemma pencil_pairwiseDisjoint (B : L → Finset P)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    ((univ.filter fun l => p ∈ B l) : Set L).PairwiseDisjoint fun l => (B l).erase p := by
  intro l hl m hm e
  apply Finset.disjoint_left.mpr
  intro z hzl hzm
  have h := Finset.card_eq_one_iff_existsUnique.mp (hmeet l m e)
  exact (mem_erase.mp hzl).1 (h.unique
    (mem_inter.mpr ⟨(mem_erase.mp hzl).2, (mem_erase.mp hzm).2⟩)
    (mem_inter.mpr ⟨(mem_filter.mp hl).2, (mem_filter.mp hm).2⟩))

lemma card_coveredNbrs (B : L → Finset P)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    (coveredNbrs B p).card = 12 * deg B p := by
  rw [coveredNbrs, card_biUnion (pencil_pairwiseDisjoint B hmeet p)]
  have heach : ∀ l ∈ univ.filter (fun l => p ∈ B l), ((B l).erase p).card = 12 := fun l hl => by
    rw [card_erase_of_mem (mem_filter.mp hl).2, hsize]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]; rfl

lemma deg_le_13 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    deg B p ≤ 13 := by
  have hsub : coveredNbrs B p ⊆ univ.erase p := fun q hq =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hq).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [card_coveredNbrs B hsize hmeet p, card_erase_of_mem (mem_univ p), card_univ, hp] at hle
  omega

lemma card_holeNbrs (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    (holeNbrs B p).card = 12 * (13 - deg B p) := by
  have hsub : coveredNbrs B p ⊆ univ.erase p := fun q hq =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hq).1, mem_univ _⟩
  have hle := deg_le_13 B hp hsize hmeet p
  rw [holeNbrs, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ p), card_univ, hp,
    card_coveredNbrs B hsize hmeet p]
  omega


theorem moments_of_137
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    (∑ p, defic B p = 260) ∧
    (∑ p, defic B p * (defic B p - 2) = 120) ∧
    (∀ l, ∑ p ∈ B l, defic B p = 20) := by
  let w (l : L) (p : P) : ℤ := if p ∈ B l then 1 else 0
  have hr_eq (p : P) : (deg B p : ℤ) = ∑ l, w l p := by simp [deg, w, sum_boole]
  have hrow (l : L) : ∑ p, w l p = 13 := by
    simpa [w] using (show ((B l).card : ℤ) = 13 by exact_mod_cast hsize l)
  have hdot (l m : L) : ∑ p, w l p * w m p = 1 + (if l = m then 12 else 0) := by
    have h : ∑ p, w l p * w m p = ((B l ∩ B m).card : ℤ) := by
      calc _ = ∑ p : P, (if p ∈ B l ∩ B m then (1 : ℤ) else 0) := by
            apply sum_congr rfl; intro p _
            by_cases h1 : p ∈ B l <;> by_cases h2 : p ∈ B m <;> simp [w, h1, h2]
        _ = _ := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h]
    by_cases e : l = m
    · subst m; simp [hsize]
    · simp [e, hmeet l m e]
  have hw_mul (l : L) (f : P → ℤ) : ∑ p, w l p * f p = ∑ p ∈ B l, f p := by
    calc ∑ p, w l p * f p = ∑ p, if p ∈ B l then f p else 0 := by
          apply sum_congr rfl; intro p _; by_cases h : p ∈ B l <;> simp [w, h]
      _ = ∑ p ∈ univ.filter (· ∈ B l), f p := by rw [← Finset.sum_filter]
      _ = ∑ p ∈ B l, f p := by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hrline (l : L) : ∑ p ∈ B l, (deg B p : ℤ) = 149 := by
    calc ∑ p ∈ B l, (deg B p : ℤ) = ∑ p, w l p * (deg B p : ℤ) := (hw_mul l _).symm
      _ = ∑ p, ∑ m, w l p * w m p := by apply sum_congr rfl; intro p _; rw [hr_eq p, mul_sum]
      _ = ∑ m, ∑ p, w l p * w m p := sum_comm
      _ = 149 := by simp [hdot, sum_add_distrib, hl]
  have hdline (l : L) : ∑ p ∈ B l, defic B p = 20 := by
    have hsum : ∑ p ∈ B l, defic B p = ∑ p ∈ B l, (13 : ℤ) - ∑ p ∈ B l, (deg B p : ℤ) := by
      simp [defic, sum_sub_distrib]
    rw [hsum, sum_const, hsize l, hrline l]; norm_num
  have hrmass : ∑ p, (deg B p : ℤ) = 1781 := by
    simp_rw [hr_eq]; rw [sum_comm]; simp [hrow, hl]
  have hdmass : ∑ p, defic B p = 260 := by
    simp [defic, sum_sub_distrib, hp, hrmass]
  have hrsq : ∑ p, (deg B p : ℤ) * (deg B p : ℤ) = 20413 := by
    calc ∑ p, (deg B p : ℤ) * (deg B p : ℤ)
        = ∑ p, ∑ l, w l p * (deg B p : ℤ) := by
          apply sum_congr rfl; intro p _; rw [← sum_mul, hr_eq p]
      _ = ∑ l, ∑ p, w l p * (deg B p : ℤ) := sum_comm
      _ = ∑ l, ∑ p ∈ B l, (deg B p : ℤ) := by apply sum_congr rfl; intro l _; exact hw_mul l _
      _ = 20413 := by simp [hrline, hl]
  have hexcess : ∑ p, defic B p * (defic B p - 2) = 120 := by
    calc ∑ p, defic B p * (defic B p - 2)
        = ∑ p, ((143 : ℤ) - 24 * (deg B p : ℤ) + (deg B p : ℤ) * (deg B p : ℤ)) := by
          apply sum_congr rfl; intro p _; dsimp [defic]; ring
      _ = 120 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hrmass, hrsq]
          simp [hp]
  exact ⟨hdmass, hexcess, hdline⟩

theorem hole_neighbor_budget_137
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    ∑ q ∈ holeNbrs B p, (defic B q - 2) = defic B p * (8 - defic B p) := by
  obtain ⟨hdmass, _, hdline⟩ := moments_of_137 B hp hl hsize hmeet
  have hcov_sum : ∑ q ∈ coveredNbrs B p, defic B q = (deg B p : ℤ) * (20 - defic B p) := by
    rw [coveredNbrs, sum_biUnion (pencil_pairwiseDisjoint B hmeet p)]
    have heach : ∀ l ∈ univ.filter (fun l => p ∈ B l),
        ∑ q ∈ (B l).erase p, defic B q = 20 - defic B p := by
      intro l hl
      have h := add_sum_erase (B l) (defic B) (mem_filter.mp hl).2
      linarith [hdline l]
    rw [sum_congr rfl heach, sum_const, nsmul_eq_mul, deg]
  have hsub : coveredNbrs B p ⊆ univ.erase p := fun q hq =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hq).1, mem_univ _⟩
  have hsplit := sum_sdiff hsub (f := defic B)
  have herase : ∑ q ∈ univ.erase p, defic B q = 260 - defic B p := by
    have h := add_sum_erase univ (defic B) (mem_univ p); linarith
  have hhole_sum : ∑ q ∈ holeNbrs B p, defic B q =
      260 - defic B p - (deg B p : ℤ) * (20 - defic B p) := by
    rw [holeNbrs]; linarith
  have hcard : ((holeNbrs B p).card : ℤ) = 12 * defic B p := by
    rw [card_holeNbrs B hp hsize hmeet p]
    have hd := deg_le_13 B hp hsize hmeet p
    dsimp [defic]; omega
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, hhole_sum]
  dsimp [defic]; ring

theorem defic_le_8_of_no_deg12
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (hno12 : ∀ q, deg B q ≠ 12) (p : P) :
    defic B p ≤ 8 := by
  have hnn : 0 ≤ ∑ q ∈ holeNbrs B p, (defic B q - 2) := by
    apply sum_nonneg; intro q hq
    have hdeg_le := deg_le_13 B hp hsize hmeet q
    have hdeg_ne12 := hno12 q
    have hdeg_ne13 : deg B q ≠ 13 := by
      intro h13
      have hcard := card_holeNbrs B hp hsize hmeet q
      rw [h13] at hcard
      have hpq : p ∈ holeNbrs B q := by
        rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp hq
        exact ⟨hne.symm, fun l ⟨hq1, hp1⟩ => hnl l ⟨hp1, hq1⟩⟩
      have hpos := card_pos.mpr ⟨p, hpq⟩
      omega
    dsimp [defic]; omega
  rw [hole_neighbor_budget_137 B hp hl hsize hmeet p] at hnn
  have hdp_nn : 0 ≤ defic B p := by
    have := deg_le_13 B hp hsize hmeet p; dsimp [defic]; omega
  nlinarith


theorem card_common_holes_of_hole
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    {p q : P} (h : IsHole B p q) :
    ((holeNbrs B p ∩ holeNbrs B q).card : ℤ) =
      defic B p * defic B q + 12 - defic B p - defic B q := by
  let Dp := univ.filter fun l => p ∈ B l
  let Dq := univ.filter fun l => q ∈ B l
  have hcov_inter : (coveredNbrs B p ∩ coveredNbrs B q).card = deg B p * deg B q := by
    have hdisj_p := pencil_pairwiseDisjoint B hmeet p
    rw [coveredNbrs, biUnion_inter, card_biUnion]
    · have heach : ∀ l ∈ Dp, ((B l).erase p ∩ coveredNbrs B q).card = deg B q := by
        intro l hl
        have hpl : p ∈ B l := (mem_filter.mp hl).2
        have hql : q ∉ B l := fun hq => h.2 l ⟨hpl, hq⟩
        rw [coveredNbrs, inter_biUnion, card_biUnion]
        · have heach2 : ∀ m ∈ Dq, ((B l).erase p ∩ (B m).erase q).card = 1 := by
            intro m hm
            have hqm : q ∈ B m := (mem_filter.mp hm).2
            have hpm : p ∉ B m := fun hp' => h.2 m ⟨hp', hqm⟩
            have hlm : l ≠ m := fun e => hql (e ▸ hqm)
            have heq : (B l).erase p ∩ (B m).erase q = B l ∩ B m := by
              ext z; simp only [mem_inter, mem_erase]
              constructor
              · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                exact ⟨⟨fun ez => hpm (ez ▸ h2), h1⟩, ⟨fun ez => hql (ez ▸ h1), h2⟩⟩
            rw [heq, hmeet l m hlm]
          rw [sum_congr rfl heach2, sum_const, smul_eq_mul, mul_one]; rfl
        · intro m1 hm1 m2 hm2 hm12
          exact (pencil_pairwiseDisjoint B hmeet q hm1 hm2 hm12).mono
            inter_subset_right inter_subset_right
      rw [sum_congr rfl heach, sum_const, smul_eq_mul]; rfl
    · intro l1 hl1 l2 hl2 hl12
      exact (hdisj_p hl1 hl2 hl12).mono inter_subset_left inter_subset_left
  let U : Finset P := (univ.erase p).erase q
  have hq_not_cov_p : q ∉ coveredNbrs B p := fun hc => by
    obtain ⟨_, l, hp1, hq1⟩ := mem_coveredNbrs.mp hc; exact h.2 l ⟨hp1, hq1⟩
  have hp_not_cov_q : p ∉ coveredNbrs B q := fun hc => by
    obtain ⟨_, l, hq1, hp1⟩ := mem_coveredNbrs.mp hc; exact h.2 l ⟨hp1, hq1⟩
  have hsub_p : coveredNbrs B p ⊆ U := fun z hz =>
    mem_erase.mpr ⟨fun ez => hq_not_cov_p (ez ▸ hz),
      mem_erase.mpr ⟨(mem_coveredNbrs.mp hz).1, mem_univ _⟩⟩
  have hsub_q : coveredNbrs B q ⊆ U := fun z hz =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hz).1,
      mem_erase.mpr ⟨fun ez => hp_not_cov_q (ez ▸ hz), mem_univ _⟩⟩
  have hinter_eq : holeNbrs B p ∩ holeNbrs B q = U \ (coveredNbrs B p ∪ coveredNbrs B q) := by
    ext z; simp only [mem_inter, holeNbrs, mem_sdiff, mem_erase, mem_univ, and_true, mem_union, U]; tauto
  have hU_card : U.card = 155 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.1.symm, mem_univ _⟩), card_erase_of_mem (mem_univ p), card_univ, hp]
  have hunion := card_union_add_card_inter (coveredNbrs B p) (coveredNbrs B q)
  rw [hinter_eq, card_sdiff_of_subset (union_subset hsub_p hsub_q), hU_card]
  have hcp := card_coveredNbrs B hsize hmeet p
  have hcq := card_coveredNbrs B hsize hmeet q
  have hcast : ((155 - (coveredNbrs B p ∪ coveredNbrs B q).card : ℕ) : ℤ) =
      155 - ((coveredNbrs B p ∪ coveredNbrs B q).card : ℤ) := by
    have hle : (coveredNbrs B p ∪ coveredNbrs B q).card ≤ 155 := by
      simpa [hU_card] using card_le_card (union_subset hsub_p hsub_q)
    omega
  rw [hcast]
  have hunion_z : ((coveredNbrs B p ∪ coveredNbrs B q).card : ℤ) =
      12 * (deg B p : ℤ) + 12 * (deg B q : ℤ) - (deg B p : ℤ) * (deg B q : ℤ) := by
    have hz : ((coveredNbrs B p ∪ coveredNbrs B q).card : ℤ) +
        ((coveredNbrs B p ∩ coveredNbrs B q).card : ℤ) =
        ((coveredNbrs B p).card : ℤ) + ((coveredNbrs B q).card : ℤ) := by exact_mod_cast hunion
    rw [hcp, hcq, hcov_inter] at hz; push_cast at hz; linarith
  rw [hunion_z]; dsimp [defic]; ring

theorem card_common_holes_of_covered
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    {p q : P} (hne : p ≠ q) {l0 : L} (hp0 : p ∈ B l0) (hq0 : q ∈ B l0) :
    ((holeNbrs B p ∩ holeNbrs B q).card : ℤ) = defic B p * defic B q := by
  have huniq_line : ∀ l, p ∈ B l → q ∈ B l → l = l0 := by
    intro l hpl hql; by_contra hne_l
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet l l0 hne_l)
    exact hne (h1.unique (mem_inter.mpr ⟨hpl, hp0⟩) (mem_inter.mpr ⟨hql, hq0⟩))
  let Dp' := (univ.filter fun l => p ∈ B l).erase l0
  let Dq' := (univ.filter fun l => q ∈ B l).erase l0
  have hl0_p : l0 ∈ univ.filter fun l => p ∈ B l := mem_filter.mpr ⟨mem_univ _, hp0⟩
  have hl0_q : l0 ∈ univ.filter fun l => q ∈ B l := mem_filter.mpr ⟨mem_univ _, hq0⟩
  have hDp'_card : Dp'.card = deg B p - 1 := by rw [card_erase_of_mem hl0_p, deg]
  have hDq'_card : Dq'.card = deg B q - 1 := by rw [card_erase_of_mem hl0_q, deg]
  have hcov_inter : (coveredNbrs B p ∩ coveredNbrs B q).card = 11 + (deg B p - 1) * (deg B q - 1) := by
    let S0 := ((B l0).erase p).erase q
    let S1 := Dp'.biUnion fun l => Dq'.biUnion fun m => B l ∩ B m
    have hS0_card : S0.card = 11 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hq0⟩), card_erase_of_mem hp0, hsize]
    have hS1_card : S1.card = Dp'.card * Dq'.card := by
      have hdisj1 : (Dp' : Set L).PairwiseDisjoint fun l => Dq'.biUnion fun m => B l ∩ B m := by
        intro l1 hl1 l2 hl2 hl12
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨m1, hm1, hz1'⟩ := mem_biUnion.mp hz1
        obtain ⟨m2, hm2, hz2'⟩ := mem_biUnion.mp hz2
        have hp1 : p ∈ B l1 := (mem_filter.mp (mem_erase.mp hl1).2).2
        have hp2 : p ∈ B l2 := (mem_filter.mp (mem_erase.mp hl2).2).2
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet l1 l2 hl12)
        have hzp : z = p := h1.unique (mem_inter.mpr ⟨(mem_inter.mp hz1').1, (mem_inter.mp hz2').1⟩)
          (mem_inter.mpr ⟨hp1, hp2⟩)
        have hqm1 : q ∈ B m1 := (mem_filter.mp (mem_erase.mp hm1).2).2
        have hpm1 : p ∈ B m1 := hzp ▸ (mem_inter.mp hz1').2
        exact (mem_erase.mp hm1).1 (huniq_line m1 hpm1 hqm1)
      rw [card_biUnion hdisj1]
      have heach : ∀ l ∈ Dp', (Dq'.biUnion fun m => B l ∩ B m).card = Dq'.card := by
        intro l hl
        have hdisj2 : (Dq' : Set L).PairwiseDisjoint fun m => B l ∩ B m := by
          intro m1 hm1 m2 hm2 hm12
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          have hq1 : q ∈ B m1 := (mem_filter.mp (mem_erase.mp hm1).2).2
          have hq2 : q ∈ B m2 := (mem_filter.mp (mem_erase.mp hm2).2).2
          have h1 := card_eq_one_iff_existsUnique.mp (hmeet m1 m2 hm12)
          have hzq : z = q := h1.unique (mem_inter.mpr ⟨(mem_inter.mp hz1).2, (mem_inter.mp hz2).2⟩)
            (mem_inter.mpr ⟨hq1, hq2⟩)
          have hpl : p ∈ B l := (mem_filter.mp (mem_erase.mp hl).2).2
          have hql : q ∈ B l := hzq ▸ (mem_inter.mp hz1).1
          exact (mem_erase.mp hl).1 (huniq_line l hpl hql)
        rw [card_biUnion hdisj2]
        have heach2 : ∀ m ∈ Dq', (B l ∩ B m).card = 1 := fun m hm => by
          apply hmeet l m
          intro e; subst e
          exact (mem_erase.mp hl).1 (huniq_line l (mem_filter.mp (mem_erase.mp hl).2).2
            (mem_filter.mp (mem_erase.mp hm).2).2)
        rw [sum_congr rfl heach2, sum_const, smul_eq_mul, mul_one]
      rw [sum_congr rfl heach, sum_const, smul_eq_mul]
    have hdisj01 : Disjoint S0 S1 := by
      refine Finset.disjoint_left.mpr fun z hz0 hz1 => ?_
      obtain ⟨l, hl, hz1'⟩ := mem_biUnion.mp hz1
      obtain ⟨m, _, hzm⟩ := mem_biUnion.mp hz1'
      have hzl0 : z ∈ B l0 := (mem_erase.mp (mem_erase.mp hz0).2).2
      have hzp : z ≠ p := (mem_erase.mp (mem_erase.mp hz0).2).1
      have hpl : p ∈ B l := (mem_filter.mp (mem_erase.mp hl).2).2
      have h1 := card_eq_one_iff_existsUnique.mp (hmeet l l0 (mem_erase.mp hl).1)
      exact hzp (h1.unique (mem_inter.mpr ⟨(mem_inter.mp hzm).1, hzl0⟩) (mem_inter.mpr ⟨hpl, hp0⟩))
    have heq_inter : coveredNbrs B p ∩ coveredNbrs B q = S0 ∪ S1 := by
      ext z
      simp only [mem_inter, mem_coveredNbrs, mem_union, S0, S1, mem_erase, mem_biUnion]
      constructor
      · rintro ⟨⟨hzp, l, hpl, hzl⟩, ⟨hzq, m, hqm, hzm⟩⟩
        by_cases hl0 : l = l0
        · subst hl0; exact Or.inl ⟨hzq, hzp, hzl⟩
        · by_cases hm0 : m = l0
          · subst hm0; exact Or.inl ⟨hzq, hzp, hzm⟩
          · exact Or.inr ⟨l, mem_erase.mpr ⟨hl0, mem_filter.mpr ⟨mem_univ _, hpl⟩⟩,
              m, mem_erase.mpr ⟨hm0, mem_filter.mpr ⟨mem_univ _, hqm⟩⟩, ⟨hzl, hzm⟩⟩
      · rintro (⟨hzq, hzp, hzl0⟩ | ⟨l, hl, m, hm, hlm⟩)
        · exact ⟨⟨hzp, l0, hp0, hzl0⟩, ⟨hzq, l0, hq0, hzl0⟩⟩
        · have hpl : p ∈ B l := (mem_filter.mp (mem_erase.mp hl).2).2
          have hqm : q ∈ B m := (mem_filter.mp (mem_erase.mp hm).2).2
          have ⟨hzl, hzm⟩ := hlm
          have hzp : z ≠ p := fun e => (mem_erase.mp hm).1 (huniq_line m (e ▸ hzm) hqm)
          have hzq : z ≠ q := fun e => (mem_erase.mp hl).1 (huniq_line l hpl (e ▸ hzl))
          exact ⟨⟨hzp, l, hpl, hzl⟩, ⟨hzq, m, hqm, hzm⟩⟩
    rw [heq_inter, card_union_of_disjoint hdisj01, hS0_card, hS1_card, hDp'_card, hDq'_card]
  -- Inclusion-exclusion on U = (univ.erase p).erase q (size 155), noting q ∈ coveredNbrs B p, p ∈ coveredNbrs B q.
  let U : Finset P := (univ.erase p).erase q
  have hq_cov_p : q ∈ coveredNbrs B p := mem_coveredNbrs.mpr ⟨hne.symm, l0, hp0, hq0⟩
  have hp_cov_q : p ∈ coveredNbrs B q := mem_coveredNbrs.mpr ⟨hne, l0, hq0, hp0⟩
  let Cp := (coveredNbrs B p).erase q
  let Cq := (coveredNbrs B q).erase p
  have hsub_p : Cp ⊆ U := fun z hz =>
    mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_erase.mpr ⟨(mem_coveredNbrs.mp (mem_erase.mp hz).2).1, mem_univ _⟩⟩
  have hsub_q : Cq ⊆ U := fun z hz =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp (mem_erase.mp hz).2).1, mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ _⟩⟩
  have hinter_eq : holeNbrs B p ∩ holeNbrs B q = U \ (Cp ∪ Cq) := by
    ext z; simp only [mem_inter, holeNbrs, mem_sdiff, mem_erase, mem_univ, and_true, mem_union, U, Cp, Cq]; tauto
  have hCpCq_inter : Cp ∩ Cq = coveredNbrs B p ∩ coveredNbrs B q := by
    ext z; simp only [Cp, Cq, mem_inter, mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(mem_coveredNbrs.mp h2).1, h1⟩, ⟨(mem_coveredNbrs.mp h1).1, h2⟩⟩
  have hU_card : U.card = 155 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ p), card_univ, hp]
  have hdeg_p_pos : 1 ≤ deg B p := card_pos.mpr ⟨l0, hl0_p⟩
  have hdeg_q_pos : 1 ≤ deg B q := card_pos.mpr ⟨l0, hl0_q⟩
  have hCp_card : Cp.card = 12 * deg B p - 1 := by
    rw [card_erase_of_mem hq_cov_p, card_coveredNbrs B hsize hmeet p]
  have hCq_card : Cq.card = 12 * deg B q - 1 := by
    rw [card_erase_of_mem hp_cov_q, card_coveredNbrs B hsize hmeet q]
  have hunion := card_union_add_card_inter Cp Cq
  rw [hinter_eq, card_sdiff_of_subset (union_subset hsub_p hsub_q), hU_card]
  have hcast : ((155 - (Cp ∪ Cq).card : ℕ) : ℤ) = 155 - ((Cp ∪ Cq).card : ℤ) := by
    have hle : (Cp ∪ Cq).card ≤ 155 := by simpa [hU_card] using card_le_card (union_subset hsub_p hsub_q)
    omega
  rw [hcast]
  have hunion_z : ((Cp ∪ Cq).card : ℤ) + ((Cp ∩ Cq).card : ℤ) = (Cp.card : ℤ) + (Cq.card : ℤ) := by
    exact_mod_cast hunion
  rw [hCpCq_inter, hcov_inter, hCp_card, hCq_card] at hunion_z
  have hdp1 : ((deg B p - 1 : ℕ) : ℤ) = (deg B p : ℤ) - 1 := by omega
  have hdq1 : ((deg B q - 1 : ℕ) : ℤ) = (deg B q : ℤ) - 1 := by omega
  have h12p : ((12 * deg B p - 1 : ℕ) : ℤ) = 12 * (deg B p : ℤ) - 1 := by omega
  have h12q : ((12 * deg B q - 1 : ℕ) : ℤ) = 12 * (deg B q : ℤ) - 1 := by omega
  push_cast at hunion_z
  rw [hdp1, hdq1, h12p, h12q] at hunion_z
  dsimp [defic]; linarith

/-- Elementary graph walk. -/
inductive Walk {α : Type*} (E : α → α → Prop) : ℕ → α → α → Prop
  | nil (a : α) : Walk E 0 a a
  | cons {n : ℕ} {a b c : α} : E a b → Walk E n b c → Walk E (n + 1) a c

lemma Walk.append {α : Type*} {E : α → α → Prop} {m n : ℕ} {a b c : α}
    (w1 : Walk E m a b) (w2 : Walk E n b c) : Walk E (m + n) a c := by
  induction w1 with
  | nil _ => simpa using w2
  | @cons k x y z hxy _ ih =>
    have := Walk.cons hxy (ih w2)
    simpa [Nat.succ_add] using this

lemma Walk.reverse {α : Type*} {E : α → α → Prop} (hsym : Symmetric E)
    {n : ℕ} {a b : α} (w : Walk E n a b) : Walk E n b a := by
  induction w with
  | nil x => exact Walk.nil x
  | @cons k x y z hxy _ ih =>
    exact ih.append (Walk.cons (hsym hxy) (Walk.nil x))

private lemma lagrange_pointwise (c d A : ℤ) (hc : 0 ≤ c) (hd : c ≤ d) :
    4 * c * (d - c) ≤ 4 * (d - A) * c + (max 0 A) ^ 2 := by
  rcases le_or_gt A 0 with hA | hA
  · rw [max_eq_left hA]; nlinarith
  · rw [max_eq_right (le_of_lt hA)]; nlinarith [sq_nonneg (A - 2 * c)]

private instance instDecIsHole {P L : Type*} [Fintype L] [DecidableEq P]
    (B : L → Finset P) (p q : P) : Decidable (IsHole B p q) := by
  unfold IsHole; infer_instance


/-- Number of points of deficit `k`. -/
def nOf (B : L → Finset P) (k : ℤ) : ℕ := (univ.filter fun p => defic B p = k).card

/-- The light points (deficit two). -/
def lightSet (B : L → Finset P) : Finset P := univ.filter fun p => defic B p = 2

theorem defic_cases_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12) (p : P) :
    defic B p = 0 ∨ defic B p = 2 ∨ defic B p = 3 ∨ defic B p = 4 ∨ defic B p = 5 ∨
      defic B p = 6 ∨ defic B p = 7 ∨ defic B p = 8 := by
  have hle13 := deg_le_13 B hp hsize hmeet p
  have hne12 := hno12 p
  have hle8 := defic_le_8_of_no_deg12 B hp hl hsize hmeet hno12 p
  dsimp [defic] at hle8 ⊢; omega

theorem hole_defic_ge2 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    {p q : P} (hq : q ∈ holeNbrs B p) : 2 ≤ defic B q := by
  rcases defic_cases_137 B hp hl hsize hmeet hno12 q with h0 | h | h | h | h | h | h | h
  · exfalso
    have hdeg13 : deg B q = 13 := by dsimp [defic] at h0; omega
    have hcard := card_holeNbrs B hp hsize hmeet q
    rw [hdeg13] at hcard
    have hpq : p ∈ holeNbrs B q := by
      rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp hq
      exact ⟨hne.symm, fun l ⟨hq1, hp1⟩ => hnl l ⟨hp1, hq1⟩⟩
    have hpos := card_pos.mpr ⟨p, hpq⟩
    omega
  all_goals omega

/-- The heavy unjoined points of a point of deficit `d`, by deficit class. -/
theorem local_budget_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    (p : P) (d : ℕ) (hdp : defic B p = (d : ℤ)) (hd2 : 2 ≤ d) :
    let a : ℤ → ℕ := fun j => ((holeNbrs B p).filter fun q => defic B q = j).card
    (a 3 + 2 * a 4 + 3 * a 5 + 4 * a 6 + 5 * a 7 + 6 * a 8 = d * (8 - d)) ∧
    (a 3 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 3) ∧
    (a 4 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 4) ∧
    (a 5 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 5) ∧
    (a 6 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 6) ∧
    (a 7 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 7) ∧
    (a 8 ≤ bnd (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d 8) ∧
    ((holeNbrs B p ∩ lightSet B).card + (a 3 + a 4 + a 5 + a 6 + a 7 + a 8) = 12 * d) := by
  intro a
  have hdef_cases := defic_cases_137 B hp hl hsize hmeet hno12
  have hhole_pos : ∀ q ∈ holeNbrs B p, 2 ≤ defic B q :=
    fun q hq => hole_defic_ge2 B hp hl hsize hmeet hno12 hq
  have hd8 : d ≤ 8 := by
    have := defic_le_8_of_no_deg12 B hp hl hsize hmeet hno12 p; omega
  let A : ℤ → Finset P := fun j => (holeNbrs B p).filter fun q => defic B q = j
  have hsplit : ∀ q ∈ holeNbrs B p, defic B q - 2 =
      (if defic B q = 3 then 1 else 0) + (if defic B q = 4 then 2 else 0) +
      (if defic B q = 5 then 3 else 0) + (if defic B q = 6 then 4 else 0) +
      (if defic B q = 7 then 5 else 0) + (if defic B q = 8 then 6 else 0) := by
    intro q hq; have h2 := hhole_pos q hq
    rcases hdef_cases q with h | h | h | h | h | h | h | h <;> simp_all
  have hbud := hole_neighbor_budget_137 B hp hl hsize hmeet p
  have hsum_eq : ∑ q ∈ holeNbrs B p, (defic B q - 2) =
      ((A 3).card : ℤ) + 2 * ((A 4).card : ℤ) + 3 * ((A 5).card : ℤ) +
      4 * ((A 6).card : ℤ) + 5 * ((A 7).card : ℤ) + 6 * ((A 8).card : ℤ) := by
    rw [sum_congr rfl hsplit]; simp only [sum_add_distrib]
    have hite (j c : ℤ) : ∑ q ∈ holeNbrs B p, (if defic B q = j then c else 0) =
        ((A j).card : ℤ) * c := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hite 3 1, hite 4 2, hite 5 3, hite 6 4, hite 7 5, hite 8 6]; ring
  have hbud_nat : (A 3).card + 2 * (A 4).card + 3 * (A 5).card + 4 * (A 6).card +
      5 * (A 7).card + 6 * (A 8).card = d * (8 - d) := by
    have : (((A 3).card + 2 * (A 4).card + 3 * (A 5).card + 4 * (A 6).card + 5 * (A 7).card +
        6 * (A 8).card : ℕ) : ℤ) = ((d * (8 - d) : ℕ) : ℤ) := by
      push_cast; rw [← hsum_eq, hbud, hdp]
      have : ((8 - d : ℕ) : ℤ) = 8 - (d : ℤ) := by omega
      rw [this]
    exact_mod_cast this
  have hbound_aux : ∀ (j nj : ℕ), 3 ≤ j → j ≤ 8 → nj = nOf B j →
      (A j).card ≤ if j * (8 - j) < d - 2 then 0 else if d = j then nj - 1 else nj := by
    intro j nj hj3 hj8 hnj
    rw [hnj]
    split_ifs with hlt heq
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro q hq hqj
      have hp_in_q : p ∈ holeNbrs B q := by
        rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp hq
        exact ⟨hne.symm, fun l ⟨h1, h2⟩ => hnl l ⟨h2, h1⟩⟩
      have hqbud := hole_neighbor_budget_137 B hp hl hsize hmeet q
      have hterm_le : defic B p - 2 ≤ ∑ r ∈ holeNbrs B q, (defic B r - 2) :=
        Finset.single_le_sum (f := fun r => defic B r - 2)
          (fun r hr => by have := hole_defic_ge2 B hp hl hsize hmeet hno12 hr; omega) hp_in_q
      rw [hqbud, hqj, hdp] at hterm_le
      have hmul_z : ((j * (8 - j) : ℕ) : ℤ) = (j : ℤ) * (8 - (j : ℤ)) := by
        have : ((8 - j : ℕ) : ℤ) = 8 - (j : ℤ) := by omega
        push_cast; rw [this]
      have hlt_z : ((j * (8 - j) : ℕ) : ℤ) < (d : ℤ) - 2 := by omega
      omega
    · have hsub : A j ⊆ (univ.filter fun q => defic B q = (j : ℤ)).erase p := fun q hq => by
        have ⟨hqh, hqj⟩ := mem_filter.mp hq
        exact mem_erase.mpr ⟨(mem_holeNbrs.mp hqh).1.symm, mem_filter.mpr ⟨mem_univ _, hqj⟩⟩
      have hp_in_D : p ∈ univ.filter fun q => defic B q = (j : ℤ) :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hp_in_D] at hc; exact hc
    · exact card_le_card fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩
  have hb3 := hbound_aux 3 (nOf B 3) (by omega) (by omega) rfl
  have hb4 := hbound_aux 4 (nOf B 4) (by omega) (by omega) rfl
  have hb5 := hbound_aux 5 (nOf B 5) (by omega) (by omega) rfl
  have hb6 := hbound_aux 6 (nOf B 6) (by omega) (by omega) rfl
  have hb7 := hbound_aux 7 (nOf B 7) (by omega) (by omega) rfl
  have hb8 := hbound_aux 8 (nOf B 8) (by omega) (by omega) rfl
  have htot_hole : (holeNbrs B p ∩ lightSet B).card + ((A 3).card + (A 4).card + (A 5).card +
      (A 6).card + (A 7).card + (A 8).card) = 12 * d := by
    have hcard := card_holeNbrs B hp hsize hmeet p
    have hcard_d : (holeNbrs B p).card = 12 * d := by
      have hle := deg_le_13 B hp hsize hmeet p; dsimp [defic] at hdp; omega
    have hcount : ∑ q ∈ holeNbrs B p, (1 : ℕ) =
        (holeNbrs B p ∩ lightSet B).card + (A 3).card + (A 4).card + (A 5).card + (A 6).card +
          (A 7).card + (A 8).card := by
      have h1 : ∀ q ∈ holeNbrs B p, (1 : ℕ) =
          (if defic B q = 2 then 1 else 0) + (if defic B q = 3 then 1 else 0) +
          (if defic B q = 4 then 1 else 0) + (if defic B q = 5 then 1 else 0) +
          (if defic B q = 6 then 1 else 0) + (if defic B q = 7 then 1 else 0) +
          (if defic B q = 8 then 1 else 0) := by
        intro q hq; have h2 := hhole_pos q hq
        rcases hdef_cases q with h | h | h | h | h | h | h | h <;> simp_all
      rw [sum_congr rfl h1]
      simp only [sum_add_distrib, sum_boole, Nat.cast_id]
      have hR : (holeNbrs B p).filter (fun q => defic B q = 2) = holeNbrs B p ∩ lightSet B := by
        ext q; simp [lightSet]
      rw [hR]
    simp only [sum_const, smul_eq_mul, mul_one, hcard_d] at hcount; omega
  exact ⟨hbud_nat, hb3, hb4, hb5, hb6, hb7, hb8, htot_hole⟩


theorem profile_moments_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12) :
    (3 * nOf B 3 + 8 * nOf B 4 + 15 * nOf B 5 + 24 * nOf B 6 + 35 * nOf B 7 + 48 * nOf B 8
      = 120) ∧
    (2 * (lightSet B).card + 3 * nOf B 3 + 4 * nOf B 4 + 5 * nOf B 5 + 6 * nOf B 6 +
      7 * nOf B 7 + 8 * nOf B 8 = 260) := by
  classical
  obtain ⟨hdmass, hexcess, _⟩ := moments_of_137 B hp hl hsize hmeet
  have hdef_cases := defic_cases_137 B hp hl hsize hmeet hno12
  have hsum_by_def : ∀ (f : ℤ → ℤ), ∑ p : P, f (defic B p) =
      (nOf B 0 : ℤ) * f 0 + (nOf B 2 : ℤ) * f 2 + (nOf B 3 : ℤ) * f 3 + (nOf B 4 : ℤ) * f 4 +
      (nOf B 5 : ℤ) * f 5 + (nOf B 6 : ℤ) * f 6 + (nOf B 7 : ℤ) * f 7 + (nOf B 8 : ℤ) * f 8 := by
    intro f
    have hpart : ∀ p : P, f (defic B p) =
        (if defic B p = 0 then f 0 else 0) + (if defic B p = 2 then f 2 else 0) +
        (if defic B p = 3 then f 3 else 0) + (if defic B p = 4 then f 4 else 0) +
        (if defic B p = 5 then f 5 else 0) + (if defic B p = 6 then f 6 else 0) +
        (if defic B p = 7 then f 7 else 0) + (if defic B p = 8 then f 8 else 0) := by
      intro p; rcases hdef_cases p with h | h | h | h | h | h | h | h <;> simp [h]
    simp_rw [hpart, sum_add_distrib]
    have hite (k : ℤ) : ∑ p : P, (if defic B p = k then f k else 0) = (nOf B k : ℤ) * f k := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    simp_rw [hite]
  have hn2 : (lightSet B).card = nOf B 2 := rfl
  refine ⟨?_, ?_⟩
  · have h := hsum_by_def (fun d => d * (d - 2)); rw [hexcess] at h
    have : (3 * nOf B 3 + 8 * nOf B 4 + 15 * nOf B 5 + 24 * nOf B 6 + 35 * nOf B 7 +
        48 * nOf B 8 : ℤ) = 120 := by linarith
    exact_mod_cast this
  · have h := hsum_by_def (fun d => d); rw [hdmass] at h
    have : (2 * nOf B 2 + 3 * nOf B 3 + 4 * nOf B 4 + 5 * nOf B 5 + 6 * nOf B 6 + 7 * nOf B 7 +
        8 * nOf B 8 : ℤ) = 260 := by linarith
    rw [hn2]; exact_mod_cast this

/-- Every occurring deficit class has a valid neighbourhood budget. -/
theorem okAll_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12) :
    okAll20 (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      = true := by
  classical
  have hvb : ∀ (p : P) (d : ℕ), defic B p = (d : ℤ) → 2 ≤ d →
      validBudget (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) d
        = true := by
    intro p d hdp hd2
    obtain ⟨hsum, h3, h4, h5, h6, h7, h8, htot⟩ :=
      local_budget_137 B hp hl hsize hmeet hno12 p d hdp hd2
    have hlc : (holeNbrs B p ∩ lightSet B).card + (if d = 2 then 1 else 0) ≤ (lightSet B).card := by
      split_ifs with hd
      · have hpR : p ∈ lightSet B := mem_filter.mpr ⟨mem_univ _, by rw [hdp, hd]; rfl⟩
        have hsub : holeNbrs B p ∩ lightSet B ⊆ (lightSet B).erase p := fun q hq =>
          mem_erase.mpr ⟨(mem_holeNbrs.mp (mem_inter.mp hq).1).1.symm, (mem_inter.mp hq).2⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hpR] at h1
        have h2 := card_pos.mpr ⟨p, hpR⟩
        omega
      · have := card_le_card (inter_subset_right (s₁ := holeNbrs B p) (s₂ := lightSet B))
        omega
    exact validBudget_of_witness h3 h4 h5 h6 h7 h8 hsum (by omega) (by omega)
  obtain ⟨hex, hmass⟩ := profile_moments_137 B hp hl hsize hmeet hno12
  have hR_pos : 0 < (lightSet B).card := by omega
  obtain ⟨p0, hp0⟩ := card_pos.mp hR_pos
  have hv2 := hvb p0 2 (mem_filter.mp hp0).2 le_rfl
  have hvk : ∀ (k : ℤ) (d : ℕ), k = (d : ℤ) → 3 ≤ d →
      (nOf B k == 0 || validBudget (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
        (nOf B 7) (nOf B 8) d) = true := by
    intro k d hkd hd3
    by_cases h0 : nOf B k = 0
    · simp [h0]
    · obtain ⟨p1, hp1⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have := hvb p1 d (by rw [(mem_filter.mp hp1).2, hkd]) (by omega)
      simp [this]
  unfold okAll20
  rw [hv2, hvk 3 3 rfl (by omega), hvk 4 4 rfl (by omega), hvk 5 5 rfl (by omega),
    hvk 6 6 rfl (by omega), hvk 7 7 rfl (by omega), hvk 8 8 rfl (by omega)]
  rfl

theorem light_degree_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    (p : P) (hpR : p ∈ lightSet B) :
    24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) ≤
        (holeNbrs B p ∩ lightSet B).card ∧
      minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 2 +
        (holeNbrs B p ∩ lightSet B).card ≤ 24 := by
  have hdp : defic B p = ((2 : ℕ) : ℤ) := (mem_filter.mp hpR).2
  obtain ⟨hsum, h3, h4, h5, h6, h7, h8, htot⟩ := local_budget_137 B hp hl hsize hmeet hno12 p 2 hdp le_rfl
  beta_reduce at hsum h3 h4 h5 h6 h7 h8 htot
  have hmin := minHigh_le h3 h4 h5 h6 h7 h8 hsum
  simp only [bnd, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte] at h3 h4 h5 h6 h7 h8
  have hmax := le_maxHigh2 (by simpa using h3) (by simpa using h4) (by simpa using h5)
    (by simpa using h6) (by simpa using h7) (by simpa using h8) (by simpa using hsum)
  constructor <;> omega


/-- Sums over points by deficit class. -/
theorem sum_by_defic_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    (f : ℤ → ℤ) :
    ∑ h ∈ univ.filter (fun h : P => 3 ≤ defic B h), f (defic B h) =
      (nOf B 3 : ℤ) * f 3 + (nOf B 4 : ℤ) * f 4 + (nOf B 5 : ℤ) * f 5 + (nOf B 6 : ℤ) * f 6 +
      (nOf B 7 : ℤ) * f 7 + (nOf B 8 : ℤ) * f 8 := by
  classical
  have hdef_cases := defic_cases_137 B hp hl hsize hmeet hno12
  rw [sum_filter]
  have hpart : ∀ p : P, (if 3 ≤ defic B p then f (defic B p) else 0) =
      (if defic B p = 3 then f 3 else 0) + (if defic B p = 4 then f 4 else 0) +
      (if defic B p = 5 then f 5 else 0) + (if defic B p = 6 then f 6 else 0) +
      (if defic B p = 7 then f 7 else 0) + (if defic B p = 8 then f 8 else 0) := by
    intro p; rcases hdef_cases p with h | h | h | h | h | h | h | h <;> simp [h]
  simp_rw [hpart, sum_add_distrib]
  have hite (k : ℤ) : ∑ p : P, (if defic B p = k then f k else 0) = (nOf B k : ℤ) * f k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  simp_rw [hite]

/-- Light degrees plus the certified number of (light, heavy) unjoined pairs. -/
theorem ebound_le_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12) :
    ∑ p ∈ lightSet B, (holeNbrs B p ∩ lightSet B).card +
      ebound (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      ≤ 24 * (lightSet B).card := by
  classical
  set R := lightSet B with hR
  set H := univ.filter fun h : P => 3 ≤ defic B h with hH
  have hhole_pos : ∀ {p q : P}, q ∈ holeNbrs B p → 2 ≤ defic B q :=
    fun hq => hole_defic_ge2 B hp hl hsize hmeet hno12 hq
  have hsym : ∀ {p q : P}, q ∈ holeNbrs B p → p ∈ holeNbrs B q := by
    intro p q hq
    rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp hq
    exact ⟨hne.symm, fun l ⟨h1, h2⟩ => hnl l ⟨h2, h1⟩⟩
  have hsplit_p : ∀ p ∈ R, (holeNbrs B p ∩ R).card + ((holeNbrs B p).filter
      fun h => 3 ≤ defic B h).card = 24 := by
    intro p hpR
    have hdeg : deg B p = 11 := by
      have := (mem_filter.mp hpR).2; dsimp [defic] at this; omega
    have hcard := card_holeNbrs B hp hsize hmeet p
    rw [hdeg] at hcard
    have hdisj : Disjoint (holeNbrs B p ∩ R) ((holeNbrs B p).filter fun h => 3 ≤ defic B h) := by
      rw [disjoint_left]; intro q hq hq'
      have h2 := (mem_filter.mp (mem_inter.mp hq).2).2
      have h3 := (mem_filter.mp hq').2
      omega
    have hunion : (holeNbrs B p ∩ R) ∪ ((holeNbrs B p).filter fun h => 3 ≤ defic B h) =
        holeNbrs B p := by
      ext q; simp only [mem_union, mem_inter, mem_filter, hR, lightSet, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hq; have := hhole_pos hq
        by_cases h2 : defic B q = 2
        · exact Or.inl ⟨hq, h2⟩
        · exact Or.inr ⟨hq, by omega⟩
    rw [← card_union_of_disjoint hdisj, hunion, hcard]
  set E := ∑ p ∈ R, ((holeNbrs B p).filter fun h => 3 ≤ defic B h).card with hE
  have hGE : ∑ p ∈ R, (holeNbrs B p ∩ R).card + E = 24 * R.card := by
    rw [hE, ← sum_add_distrib, sum_congr rfl hsplit_p, sum_const, smul_eq_mul, mul_comm]
  -- (a) each light point has at least `minHigh 2` heavy unjoined points
  have ha : R.card * minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 2 ≤ E := by
    rw [hE]
    calc R.card * minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 2
        = ∑ _p ∈ R, minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 2 := by
          rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun p hpR => by
          have h1 := (light_degree_137 B hp hl hsize hmeet hno12 p hpR).2
          rw [← hR] at h1
          have h2 := hsplit_p p hpR
          omega
  -- (b) double counting over heavy points
  let T : P → ℕ := fun h => (holeNbrs B h ∩ R).card
  have hE_T : (E : ℤ) = ∑ h ∈ H, (T h : ℤ) := by
    have h1 : E = ∑ p ∈ R, ∑ h ∈ H, if h ∈ holeNbrs B p then 1 else 0 := by
      rw [hE]; apply sum_congr rfl; intro p _
      rw [sum_boole, Nat.cast_id]
      have hfe : ((holeNbrs B p).filter fun h => 3 ≤ defic B h) =
          H.filter fun h => h ∈ holeNbrs B p := by
        ext h; simp only [mem_filter, hH, mem_univ, true_and]; exact and_comm
      rw [hfe]
    have h2 : ∀ h ∈ H, (∑ p ∈ R, if h ∈ holeNbrs B p then 1 else 0) = T h := by
      intro h _
      rw [sum_boole, Nat.cast_id]; congr 1; ext p
      simp only [mem_filter, mem_inter, T]
      exact ⟨fun ⟨hpR, hh⟩ => ⟨hsym hh, hpR⟩, fun ⟨hh, hpR⟩ => ⟨hpR, hsym hh⟩⟩
    rw [h1, sum_comm]; push_cast
    exact sum_congr rfl fun h hh => by exact_mod_cast h2 h hh
  have hW : ∑ h ∈ H, (defic B h - 2) * (T h : ℤ) = 12 * (R.card : ℤ) := by
    have h1 : ∀ h ∈ H, (defic B h - 2) * (T h : ℤ) =
        ∑ p ∈ R, if h ∈ holeNbrs B p then defic B h - 2 else 0 := by
      intro h _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hfe : (R.filter fun p => h ∈ holeNbrs B p).card = T h := by
        dsimp only [T]; congr 1; ext p
        simp only [mem_filter, mem_inter]
        exact ⟨fun ⟨hpR, hh⟩ => ⟨hsym hh, hpR⟩, fun ⟨hh, hpR⟩ => ⟨hpR, hsym hh⟩⟩
      rw [hfe]; ring
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ p ∈ R, (∑ h ∈ H, if h ∈ holeNbrs B p then defic B h - 2 else 0) = 12 := by
      intro p hpR
      have hbud := hole_neighbor_budget_137 B hp hl hsize hmeet p
      rw [(mem_filter.mp hpR).2] at hbud
      have heq : (∑ h ∈ H, if h ∈ holeNbrs B p then defic B h - 2 else 0) =
          ∑ h ∈ holeNbrs B p, (defic B h - 2) := by
        rw [← sum_filter]
        apply sum_subset
        · intro h hh; exact (mem_filter.mp hh).2
        · intro h hh hnot
          have hge2 := hhole_pos hh
          by_contra hne0
          exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hh⟩)
      rw [heq, hbud]; norm_num
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]; ring
  have hT_le : ∀ h ∈ H, (defic B h - 3) * (T h : ℤ) ≤ (defic B h - 3) *
      (12 * defic B h - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
        (defic B h).toNat : ℤ)) := by
    intro h hh
    have h3 := (mem_filter.mp hh).2
    have hd : defic B h = (((defic B h).toNat : ℕ) : ℤ) := by omega
    obtain ⟨hsum, b3, b4, b5, b6, b7, b8, htot⟩ :=
      local_budget_137 B hp hl hsize hmeet hno12 h (defic B h).toNat hd (by omega)
    beta_reduce at hsum b3 b4 b5 b6 b7 b8 htot
    rw [← hR] at htot
    have hmin := minHigh_le b3 b4 b5 b6 b7 b8 hsum
    apply mul_le_mul_of_nonneg_left _ (by omega)
    have : T h + minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
        (defic B h).toNat ≤ 12 * (defic B h).toNat := by
      dsimp only [T]; omega
    have hcast : ((12 * (defic B h).toNat : ℕ) : ℤ) = 12 * defic B h := by push_cast; omega
    omega
  have hU : ∑ h ∈ H, (defic B h - 3) *
      (12 * defic B h - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
        (defic B h).toNat : ℤ)) =
      (nOf B 4 : ℤ) * (1 * (48 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 4 : ℤ))) +
      (nOf B 5 : ℤ) * (2 * (60 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 5 : ℤ))) +
      (nOf B 6 : ℤ) * (3 * (72 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 6 : ℤ))) +
      (nOf B 7 : ℤ) * (4 * (84 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 7 : ℤ))) +
      (nOf B 8 : ℤ) * (5 * (96 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 8 : ℤ))) := by
    rw [sum_by_defic_137 B hp hl hsize hmeet hno12
      (fun d => (d - 3) * (12 * d - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) d.toNat : ℤ)))]
    norm_num
    all_goals rfl
  -- each occurring class has `minHigh j ≤ 12 j`, so the truncated subtractions in `ebound` agree
  have hmin_le : ∀ j : ℕ, 3 ≤ j → j ≤ 8 → nOf B j ≠ 0 →
      minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j ≤ 12 * j := by
    intro j hj3 hj8 hne
    obtain ⟨h, hh⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hsum, b3, b4, b5, b6, b7, b8, htot⟩ :=
      local_budget_137 B hp hl hsize hmeet hno12 h j (mem_filter.mp hh).2 (by omega)
    beta_reduce at hsum b3 b4 b5 b6 b7 b8 htot
    have hmin := minHigh_le b3 b4 b5 b6 b7 b8 hsum
    omega
  have hb : (12 * R.card : ℤ) - ((nOf B 4 : ℤ) * (1 * (48 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
      (nOf B 6) (nOf B 7) (nOf B 8) 4 : ℤ))) +
      (nOf B 5 : ℤ) * (2 * (60 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 5 : ℤ))) +
      (nOf B 6 : ℤ) * (3 * (72 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 6 : ℤ))) +
      (nOf B 7 : ℤ) * (4 * (84 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 7 : ℤ))) +
      (nOf B 8 : ℤ) * (5 * (96 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
        (nOf B 8) 8 : ℤ)))) ≤ (E : ℤ) := by
    rw [← hU, hE_T]
    have hsplitW : ∑ h ∈ H, (T h : ℤ) = ∑ h ∈ H, (defic B h - 2) * (T h : ℤ) -
        ∑ h ∈ H, (defic B h - 3) * (T h : ℤ) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun h _ => by ring
    rw [hsplitW, hW]
    have := sum_le_sum hT_le
    linarith
  -- convert to the natural-number `ebound`
  unfold ebound
  dsimp only
  have h4 := hmin_le 4 (by omega) (by omega)
  have h5 := hmin_le 5 (by omega) (by omega)
  have h6 := hmin_le 6 (by omega) (by omega)
  have h7 := hmin_le 7 (by omega) (by omega)
  have h8 := hmin_le 8 (by omega) (by omega)
  have hb_nat : 12 * R.card - (nOf B 4 * 1 * (48 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 4) + nOf B 5 * 2 * (60 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 5) + nOf B 6 * 3 * (72 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 6) + nOf B 7 * 4 * (84 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 7) + nOf B 8 * 5 * (96 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 8)) ≤ E := by
    have key : ∀ (n m c : ℕ), (n ≠ 0 → m ≤ c) →
        ((n * (c - m) : ℕ) : ℤ) = (n : ℤ) * ((c : ℤ) - (m : ℤ)) := by
      intro n m c hnm
      by_cases hn : n = 0
      · simp [hn]
      · have := hnm hn; push_cast [Nat.cast_sub this]; ring
    have e4 := key (nOf B 4) _ 48 h4
    have e5 := key (nOf B 5) _ 60 h5
    have e6 := key (nOf B 6) _ 72 h6
    have e7 := key (nOf B 7) _ 84 h7
    have e8 := key (nOf B 8) _ 96 h8
    rw [Nat.sub_le_iff_le_add]
    have : ((12 * R.card : ℕ) : ℤ) ≤ ((E + (nOf B 4 * 1 * (48 - minHigh (nOf B 3) (nOf B 4) (nOf B 5)
        (nOf B 6) (nOf B 7) (nOf B 8) 4) + nOf B 5 * 2 * (60 - minHigh (nOf B 3) (nOf B 4) (nOf B 5)
        (nOf B 6) (nOf B 7) (nOf B 8) 5) + nOf B 6 * 3 * (72 - minHigh (nOf B 3) (nOf B 4) (nOf B 5)
        (nOf B 6) (nOf B 7) (nOf B 8) 6) + nOf B 7 * 4 * (84 - minHigh (nOf B 3) (nOf B 4) (nOf B 5)
        (nOf B 6) (nOf B 7) (nOf B 8) 7) + nOf B 8 * 5 * (96 - minHigh (nOf B 3) (nOf B 4) (nOf B 5)
        (nOf B 6) (nOf B 7) (nOf B 8) 8)) : ℕ) : ℤ) := by
      push_cast
      have q4 : ((nOf B 4 * 1 * (48 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
          (nOf B 8) 4) : ℕ) : ℤ) = (nOf B 4 : ℤ) * (1 * (48 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
          (nOf B 6) (nOf B 7) (nOf B 8) 4 : ℤ))) := by rw [mul_one, e4]; ring
      have q5 : ((nOf B 5 * 2 * (60 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
          (nOf B 8) 5) : ℕ) : ℤ) = (nOf B 5 : ℤ) * (2 * (60 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
          (nOf B 6) (nOf B 7) (nOf B 8) 5 : ℤ))) := by
        rw [mul_comm (nOf B 5) 2, mul_assoc, Nat.cast_mul, e5]; push_cast; ring
      have q6 : ((nOf B 6 * 3 * (72 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
          (nOf B 8) 6) : ℕ) : ℤ) = (nOf B 6 : ℤ) * (3 * (72 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
          (nOf B 6) (nOf B 7) (nOf B 8) 6 : ℤ))) := by
        rw [mul_comm (nOf B 6) 3, mul_assoc, Nat.cast_mul, e6]; push_cast; ring
      have q7 : ((nOf B 7 * 4 * (84 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
          (nOf B 8) 7) : ℕ) : ℤ) = (nOf B 7 : ℤ) * (4 * (84 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
          (nOf B 6) (nOf B 7) (nOf B 8) 7 : ℤ))) := by
        rw [mul_comm (nOf B 7) 4, mul_assoc, Nat.cast_mul, e7]; push_cast; ring
      have q8 : ((nOf B 8 * 5 * (96 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7)
          (nOf B 8) 8) : ℕ) : ℤ) = (nOf B 8 : ℤ) * (5 * (96 - (minHigh (nOf B 3) (nOf B 4) (nOf B 5)
          (nOf B 6) (nOf B 7) (nOf B 8) 8 : ℤ))) := by
        rw [mul_comm (nOf B 8) 5, mul_assoc, Nat.cast_mul, e8]; push_cast; ring
      push_cast at q4 q5 q6 q7 q8
      linarith
    exact_mod_cast this
  have hmax : max (R.card * minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 2)
      (12 * R.card - (nOf B 4 * 1 * (48 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 4) + nOf B 5 * 2 * (60 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 5) + nOf B 6 * 3 * (72 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 6) + nOf B 7 * 4 * (84 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 7) + nOf B 8 * 5 * (96 - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
      (nOf B 7) (nOf B 8) 8))) ≤ E := max_le ha hb_nat
  omega


theorem light_comm_nonadj_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (p q : {p : P // p ∈ lightSet B}) (hpq : p ≠ q) (hna : ¬ IsHole B p.1 q.1) :
    (univ.filter (fun r : {p : P // p ∈ lightSet B} => IsHole B p.1 r.1) ∩
      univ.filter (fun r : {p : P // p ∈ lightSet B} => IsHole B q.1 r.1)).card ≤ 4 := by
  classical
  have hle : (univ.filter (fun r : {p : P // p ∈ lightSet B} => IsHole B p.1 r.1) ∩
      univ.filter (fun r : {p : P // p ∈ lightSet B} => IsHole B q.1 r.1)).card ≤
      (holeNbrs B p.1 ∩ holeNbrs B q.1).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun r hr => by
      have ⟨hr1, hr2⟩ := mem_inter.mp hr
      exact mem_inter.mpr ⟨mem_holeNbrs.mpr (mem_filter.mp hr1).2,
        mem_holeNbrs.mpr (mem_filter.mp hr2).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  have hne : p.1 ≠ q.1 := fun e => hpq (Subtype.ext e)
  have hcov : ∃ l0, p.1 ∈ B l0 ∧ q.1 ∈ B l0 := by
    by_contra hno; push Not at hno; exact hna ⟨hne, fun l ⟨h1, h2⟩ => hno l h1 h2⟩
  obtain ⟨l0, hp0, hq0⟩ := hcov
  have h4 := card_common_holes_of_covered B hp hsize hmeet hne hp0 hq0
  rw [(mem_filter.mp p.2).2, (mem_filter.mp q.2).2] at h4; omega

set_option maxHeartbeats 4000000 in
theorem light_graph_connected_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12) :
    ∀ p q : {p : P // p ∈ lightSet B},
      ∃ m, Walk (fun a b : {p : P // p ∈ lightSet B} => IsHole B a.1 b.1) m p q := by
  classical
  set R := lightSet B with hR
  let adjR : {p : P // p ∈ R} → {p : P // p ∈ R} → Prop := fun a b => IsHole B a.1 b.1
  let D : ℤ → Finset P := fun k => univ.filter fun p => defic B p = k
  have hdef_cases := defic_cases_137 B hp hl hsize hmeet hno12
  have hhole_pos : ∀ {p q : P}, q ∈ holeNbrs B p → 2 ≤ defic B q :=
    fun hq => hole_defic_ge2 B hp hl hsize hmeet hno12 hq
  obtain ⟨hex, hmass⟩ := profile_moments_137 B hp hl hsize hmeet hno12
  obtain ⟨_, _, hconn_bool, _, _, _⟩ :=
    cert_facts hex hmass (okAll_137 B hp hl hsize hmeet hno12)
  have hadjR_sym : Symmetric adjR :=
    fun a b ⟨hne, hnl⟩ => ⟨hne.symm, fun l ⟨h1, h2⟩ => hnl l ⟨h2, h1⟩⟩
  have hdeg_eq_inter : ∀ p : {p : P // p ∈ R},
      (univ.filter (adjR p)).card = (holeNbrs B p.1 ∩ R).card := by
    intro p
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq; exact mem_inter.mpr ⟨mem_holeNbrs.mpr (mem_filter.mp hq).2, q.2⟩
    · intro q1 _ q2 _ h; exact Subtype.ext h
    · intro q hq
      have ⟨hqh, hqR⟩ := mem_inter.mp hq
      exact ⟨⟨q, hqR⟩, mem_filter.mpr ⟨mem_univ _, mem_holeNbrs.mp hqh⟩, rfl⟩
  have hdeg_root : ∀ p : {p : P // p ∈ R}, 24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) ≤ (univ.filter (adjR p)).card := by
    intro p; rw [hdeg_eq_inter p]
    have := (light_degree_137 B hp hl hsize hmeet hno12 p.1 p.2).1
    rw [← hR] at this; exact this
  have hcomp_lb : ∀ (C : Finset {p : P // p ∈ R}), C.Nonempty →
      (∀ a ∈ C, ∀ b, adjR a b → b ∈ C) → 1 + (24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) ≤ C.card := by
    intro C ⟨p0, hp0C⟩ hclosed
    have hsub : insert p0 (univ.filter (adjR p0)) ⊆ C :=
      insert_subset_iff.mpr ⟨hp0C, fun q hq => hclosed p0 hp0C q (mem_filter.mp hq).2⟩
    have hnot : p0 ∉ univ.filter (adjR p0) := fun h => (mem_filter.mp h).2.1 rfl
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h1
    have h2 := hdeg_root p0
    omega
  intro p0 q0
  by_contra hnot
  let C1 : Finset {p : P // p ∈ R} := univ.filter fun x => ∃ m, Walk adjR m p0 x
  let C2 : Finset {p : P // p ∈ R} := univ \ C1
  have hp0C1 : p0 ∈ C1 := mem_filter.mpr ⟨mem_univ _, 0, Walk.nil _⟩
  have hq0C2 : q0 ∈ C2 := mem_sdiff.mpr ⟨mem_univ _, fun h => hnot (mem_filter.mp h).2⟩
  have hcl1 : ∀ a ∈ C1, ∀ b, adjR a b → b ∈ C1 := fun a ha b hab => by
    obtain ⟨m, wm⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, m + 1, wm.append (Walk.cons hab (Walk.nil _))⟩
  have hcl2 : ∀ a ∈ C2, ∀ b, adjR a b → b ∈ C2 := fun a ha b hab =>
    mem_sdiff.mpr ⟨mem_univ _, fun hb1 => (mem_sdiff.mp ha).2 (hcl1 b hb1 a (hadjR_sym hab))⟩
  have hz1 : 1 + (24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) ≤ C1.card := hcomp_lb C1 ⟨p0, hp0C1⟩ hcl1
  have hz2 : 1 + (24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) ≤ C2.card := hcomp_lb C2 ⟨q0, hq0C2⟩ hcl2
  have hsum12 : C1.card + C2.card = R.card := by
    have htot : (univ : Finset {p : P // p ∈ R}).card = R.card := by simp
    have hle : C1.card ≤ R.card := by rw [← htot]; exact card_le_card (subset_univ C1)
    dsimp only [C2]; rw [card_sdiff_of_subset (subset_univ C1), htot]; omega
  let C := if C1.card ≤ C2.card then C1 else C2
  let C' := if C1.card ≤ C2.card then C2 else C1
  have hx_ge_z : 1 + (24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) ≤ C.card := by dsimp [C]; split_ifs <;> omega
  have h2x_le : 2 * C.card ≤ R.card := by dsimp [C]; split_ifs <;> omega
  have hC'_card : C'.card = R.card - C.card := by dsimp [C, C']; split_ifs <;> omega
  have hno_cross : ∀ a ∈ C, ∀ b ∈ C', ¬ adjR a b := by
    intro a ha b hb hab; dsimp [C, C'] at ha hb; split_ifs at ha hb
    · exact (mem_sdiff.mp hb).2 (hcl1 a ha b hab)
    · exact (mem_sdiff.mp ha).2 (hcl1 b hb a (hadjR_sym hab))
  have hdisj_CC' : Disjoint C C' := by
    dsimp [C, C']; split_ifs
    · exact disjoint_sdiff_self_right
    · exact disjoint_sdiff_self_left
  set s := C.card with hs
  -- the certificate gives a multiplier for this component size
  have hlam_ex : ∃ lam, lagrangeRHS (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 3)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 4) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 5)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 6) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 7)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 8) lam s < 16 * s * (R.card - s) := by
    unfold connOk20 at hconn_bool
    have hmem : s ∈ List.range (R.card / 2 + 1) := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp hconn_bool s hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨lam, _, hlam⟩
    · omega
    · exact ⟨lam, hlam⟩
  obtain ⟨lam, hstrict_s⟩ := hlam_ex
  -- double count cross pairs (a ∈ C, b ∈ C') via their four common heavy unjoined points
  let H := univ.filter fun h : P => 3 ≤ defic B h
  let cH : P → ℕ := fun h => (C.filter fun a => h ∈ holeNbrs B a.1).card
  let cH' : P → ℕ := fun h => (C'.filter fun b => h ∈ holeNbrs B b.1).card
  have hcross_eq : 4 * s * (R.card - s) = ∑ h ∈ H, cH h * cH' h := by
    have hpair : ∀ a ∈ C, ∀ b ∈ C',
        (H.filter fun h => h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1).card = 4 := by
      intro a ha b hb
      have hab_ne : a ≠ b := fun e => Finset.disjoint_left.mp hdisj_CC' ha (e ▸ hb)
      have hab_na : ¬ adjR a b := hno_cross a ha b hb
      have hne' : a.1 ≠ b.1 := fun e => hab_ne (Subtype.ext e)
      have hcov : ∃ l0, a.1 ∈ B l0 ∧ b.1 ∈ B l0 := by
        by_contra hno; push Not at hno; exact hab_na ⟨hne', fun l ⟨h1, h2⟩ => hno l h1 h2⟩
      obtain ⟨l0, ha0, hb0⟩ := hcov
      have h4 := card_common_holes_of_covered B hp hsize hmeet hne' ha0 hb0
      rw [(mem_filter.mp a.2).2, (mem_filter.mp b.2).2] at h4
      have heq : H.filter (fun h => h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1) =
          holeNbrs B a.1 ∩ holeNbrs B b.1 := by
        ext h; simp only [mem_filter, H, mem_univ, true_and, mem_inter]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          have hge2 := hhole_pos h1
          by_contra hlt3
          have hd2 : defic B h = 2 := by omega
          let hR' : {p : P // p ∈ R} := ⟨h, mem_filter.mpr ⟨mem_univ _, hd2⟩⟩
          have hah : adjR a hR' := mem_holeNbrs.mp h1
          have hbh : adjR b hR' := mem_holeNbrs.mp h2
          have hhC : hR' ∈ C := by
            dsimp [C] at ha ⊢; split_ifs at ha ⊢
            · exact hcl1 a ha hR' hah
            · exact hcl2 a ha hR' hah
          have hhC' : hR' ∈ C' := by
            dsimp [C'] at hb ⊢; split_ifs at hb ⊢
            · exact hcl2 b hb hR' hbh
            · exact hcl1 b hb hR' hbh
          exact Finset.disjoint_left.mp hdisj_CC' hhC hhC'
      rw [heq]; omega
    calc 4 * s * (R.card - s) = ∑ _a ∈ C, ∑ _b ∈ C', 4 := by
          rw [sum_const, sum_const, hC'_card]; simp [s]; ring
      _ = ∑ a ∈ C, ∑ b ∈ C', (H.filter fun h => h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1).card := by
          apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
          exact (hpair a ha b hb).symm
      _ = ∑ a ∈ C, ∑ b ∈ C', ∑ h ∈ H,
            if h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1 then 1 else 0 := by
          apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
          rw [sum_boole, Nat.cast_id]
      _ = ∑ h ∈ H, ∑ a ∈ C, ∑ b ∈ C',
            if h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1 then 1 else 0 := by
          trans (∑ a ∈ C, ∑ h ∈ H, ∑ b ∈ C',
            if h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1 then 1 else 0)
          · apply sum_congr rfl; intro a _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
      _ = ∑ h ∈ H, cH h * cH' h := by
          apply sum_congr rfl; intro h _
          have h1 : ∀ a ∈ C, (∑ b ∈ C', if h ∈ holeNbrs B a.1 ∧ h ∈ holeNbrs B b.1 then 1 else 0) =
              (if h ∈ holeNbrs B a.1 then 1 else 0) * cH' h := by
            intro a _
            by_cases ha : h ∈ holeNbrs B a.1
            · simp [ha, cH', sum_boole]
            · simp [ha]
          rw [sum_congr rfl h1, ← sum_mul, sum_boole, Nat.cast_id]
  have hweight_cH : ∑ h ∈ H, (defic B h - 2) * (cH h : ℤ) = 12 * (s : ℤ) := by
    calc ∑ h ∈ H, (defic B h - 2) * (cH h : ℤ)
        = ∑ h ∈ H, ∑ a ∈ C, if h ∈ holeNbrs B a.1 then defic B h - 2 else 0 := by
          apply sum_congr rfl; intro h _
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ a ∈ C, ∑ h ∈ H, if h ∈ holeNbrs B a.1 then defic B h - 2 else 0 := Finset.sum_comm
      _ = ∑ a ∈ C, (12 : ℤ) := by
          apply sum_congr rfl; intro a _
          have hbud := hole_neighbor_budget_137 B hp hl hsize hmeet a.1
          rw [(mem_filter.mp a.2).2] at hbud
          have heq : (∑ h ∈ H, if h ∈ holeNbrs B a.1 then defic B h - 2 else 0) =
              ∑ h ∈ holeNbrs B a.1, (defic B h - 2) := by
            rw [← sum_filter]
            apply sum_subset
            · intro h hh; exact (mem_filter.mp hh).2
            · intro h hh hnot
              have hge2 := hhole_pos hh
              by_contra hne0
              exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hh⟩)
          rw [heq, hbud]; norm_num
      _ = 12 * (s : ℤ) := by simp [s, mul_comm]
  have hsum_cH_le : ∀ (j : ℕ), 3 ≤ j → j ≤ 8 → ∀ h ∈ D j,
      cH h + cH' h ≤ min R.card (12 * j - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j) := by
    intro j hj3 hj8 h hh
    have htot : cH h + cH' h = (holeNbrs B h ∩ R).card := by
      have hdisj_sub : Disjoint (C.filter fun a => h ∈ holeNbrs B a.1)
          (C'.filter fun b => h ∈ holeNbrs B b.1) :=
        hdisj_CC'.mono (filter_subset _ _) (filter_subset _ _)
      rw [← card_union_of_disjoint hdisj_sub]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        have ha' : h ∈ holeNbrs B a.1 := by
          rcases mem_union.mp ha with h1 | h1 <;> exact (mem_filter.mp h1).2
        have ha_sym : a.1 ∈ holeNbrs B h := by
          rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp ha'
          exact ⟨hne.symm, fun l ⟨h1, h2⟩ => hnl l ⟨h2, h1⟩⟩
        exact mem_inter.mpr ⟨ha_sym, a.2⟩
      · intro a1 _ a2 _ e; exact Subtype.ext e
      · intro p hp'
        have ⟨hph, hpR⟩ := mem_inter.mp hp'
        let a : {p : P // p ∈ R} := ⟨p, hpR⟩
        have ha_sym : h ∈ holeNbrs B a.1 := by
          rw [mem_holeNbrs]; have ⟨hne, hnl⟩ := mem_holeNbrs.mp hph
          exact ⟨hne.symm, fun l ⟨h1, h2⟩ => hnl l ⟨h2, h1⟩⟩
        have ha_in : a ∈ C ∪ C' := by
          dsimp [C, C']; split_ifs
          · by_cases h1 : a ∈ C1
            · exact mem_union_left _ h1
            · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h1⟩)
          · by_cases h1 : a ∈ C1
            · exact mem_union_right _ h1
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h1⟩)
        refine ⟨a, ?_, rfl⟩
        rcases mem_union.mp ha_in with hC | hC'
        · exact mem_union_left _ (mem_filter.mpr ⟨hC, ha_sym⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hC', ha_sym⟩)
    rw [htot]
    refine le_min (card_le_card inter_subset_right) ?_
    obtain ⟨hsum, b3, b4, b5, b6, b7, b8, htot_h⟩ :=
      local_budget_137 B hp hl hsize hmeet hno12 h j (mem_filter.mp hh).2 (by omega)
    beta_reduce at hsum b3 b4 b5 b6 b7 b8 htot_h
    rw [← hR] at htot_h
    have hmin := minHigh_le b3 b4 b5 b6 b7 b8 hsum
    omega
  have hclass_bound : ∀ (j : ℕ) (dj : ℕ), 3 ≤ j → j ≤ 8 →
      ((D j).card = 0 ∨ dj = min R.card (12 * j - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j)) →
      ∑ h ∈ D j, (4 * (cH h : ℤ) * (cH' h : ℤ) - 4 * (lam : ℤ) * ((j : ℤ) - 2) * (cH h : ℤ)) ≤
        ((D j).card : ℤ) * ((dj - (j - 2) * lam : ℕ) : ℤ) ^ 2 := by
    intro j dj hj3 hj8 hdj
    rcases hdj with h0 | hdj_eq
    · rw [card_eq_zero.mp h0]; simp
    · calc ∑ h ∈ D j, (4 * (cH h : ℤ) * (cH' h : ℤ) - 4 * (lam : ℤ) * ((j : ℤ) - 2) * (cH h : ℤ))
          ≤ ∑ _h ∈ D j, ((dj - (j - 2) * lam : ℕ) : ℤ) ^ 2 := by
            apply sum_le_sum; intro h hh
            have hle : cH h + cH' h ≤ dj := hdj_eq ▸ hsum_cH_le j hj3 hj8 h hh
            have h1 : (cH' h : ℤ) ≤ (dj : ℤ) - (cH h : ℤ) := by omega
            have h2 : 4 * (cH h : ℤ) * (cH' h : ℤ) ≤ 4 * (cH h : ℤ) * ((dj : ℤ) - (cH h : ℤ)) :=
              mul_le_mul_of_nonneg_left h1 (by omega)
            have h3 := lagrange_pointwise (cH h : ℤ) (dj : ℤ) ((dj : ℤ) - (lam : ℤ) * ((j : ℤ) - 2))
              (Int.natCast_nonneg (cH h)) (by omega)
            have hmax : max (0 : ℤ) ((dj : ℤ) - (lam : ℤ) * ((j : ℤ) - 2)) =
                ((dj - (j - 2) * lam : ℕ) : ℤ) := by
              by_cases hcmp : (j - 2) * lam ≤ dj
              · have hsub : ((dj - (j - 2) * lam : ℕ) : ℤ) =
                    (dj : ℤ) - ((j - 2 : ℕ) : ℤ) * (lam : ℤ) := by omega
                have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
                have hnn : 0 ≤ (dj : ℤ) - (lam : ℤ) * ((j : ℤ) - 2) := by
                  have : ((j - 2 : ℕ) : ℤ) * (lam : ℤ) ≤ (dj : ℤ) := by exact_mod_cast hcmp
                  rw [hj2] at this; linarith
                rw [hsub, hj2, max_eq_right hnn]; ring
              · have hzero : dj - (j - 2) * lam = 0 := by omega
                rw [hzero]; simp only [Nat.cast_zero]
                apply max_eq_left
                have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
                have : (dj : ℤ) < ((j - 2 : ℕ) : ℤ) * (lam : ℤ) := by
                  exact_mod_cast (show dj < (j - 2) * lam by omega)
                rw [hj2] at this; linarith
            rw [hmax] at h3
            linarith
        _ = ((D j).card : ℤ) * ((dj - (j - 2) * lam : ℕ) : ℤ) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
  have hH_split : ∀ (f : P → ℤ), ∑ h ∈ H, f h =
      ∑ h ∈ D 3, f h + ∑ h ∈ D 4, f h + ∑ h ∈ D 5, f h + ∑ h ∈ D 6, f h + ∑ h ∈ D 7, f h +
        ∑ h ∈ D 8, f h := by
    intro f
    have hpart : ∀ h ∈ H, f h =
        (if defic B h = 3 then f h else 0) + (if defic B h = 4 then f h else 0) +
        (if defic B h = 5 then f h else 0) + (if defic B h = 6 then f h else 0) +
        (if defic B h = 7 then f h else 0) + (if defic B h = 8 then f h else 0) := by
      intro h hh
      have h3 := (mem_filter.mp hh).2
      rcases hdef_cases h with hd | hd | hd | hd | hd | hd | hd | hd <;> simp_all
    rw [sum_congr rfl hpart]
    simp only [sum_add_distrib]
    have hite (j : ℤ) (hj3 : 3 ≤ j) : ∑ h ∈ H, (if defic B h = j then f h else 0) =
        ∑ h ∈ D j, f h := by
      rw [← sum_filter]; congr 1; ext h; simp [H, D]; omega
    rw [hite 3 (by omega), hite 4 (by omega), hite 5 (by omega), hite 6 (by omega),
      hite 7 (by omega), hite 8 (by omega)]
  have hdm : ∀ (j : ℕ) (nj : ℕ), 3 ≤ j → j ≤ 8 → nj = (D j).card →
      dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j =
        (if nj = 0 then 0 else
          min R.card (12 * j - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j)) →
      ((D j).card = 0 ∨ dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j = min R.card (12 * j - minHigh (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) j)) := by
    intro j nj _ _ hnj hd
    by_cases h0 : nj = 0
    · left; omega
    · right; rw [hd, if_neg h0]
  have hb3 := hclass_bound 3 _ (by omega) (by omega) (hdm 3 (nOf B 3) (by omega) (by omega) rfl rfl)
  have hb4 := hclass_bound 4 _ (by omega) (by omega) (hdm 4 (nOf B 4) (by omega) (by omega) rfl rfl)
  have hb5 := hclass_bound 5 _ (by omega) (by omega) (hdm 5 (nOf B 5) (by omega) (by omega) rfl rfl)
  have hb6 := hclass_bound 6 _ (by omega) (by omega) (hdm 6 (nOf B 6) (by omega) (by omega) rfl rfl)
  have hb7 := hclass_bound 7 _ (by omega) (by omega) (hdm 7 (nOf B 7) (by omega) (by omega) rfl rfl)
  have hb8 := hclass_bound 8 _ (by omega) (by omega) (hdm 8 (nOf B 8) (by omega) (by omega) rfl rfl)
  have htotal : 4 * ((4 * s * (R.card - s) : ℕ) : ℤ) - 4 * (lam : ℤ) * (12 * (s : ℤ)) ≤
      ((D 3).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 3 - (3 - 2) * lam : ℕ) : ℤ) ^ 2 +
      ((D 4).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 4 - (4 - 2) * lam : ℕ) : ℤ) ^ 2 +
      ((D 5).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 5 - (5 - 2) * lam : ℕ) : ℤ) ^ 2 +
      ((D 6).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 6 - (6 - 2) * lam : ℕ) : ℤ) ^ 2 +
      ((D 7).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 7 - (7 - 2) * lam : ℕ) : ℤ) ^ 2 +
      ((D 8).card : ℤ) * ((dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 8 - (8 - 2) * lam : ℕ) : ℤ) ^ 2 := by
    have hlhs : 4 * ((4 * s * (R.card - s) : ℕ) : ℤ) - 4 * (lam : ℤ) * (12 * (s : ℤ)) =
        ∑ h ∈ H, (4 * (cH h : ℤ) * (cH' h : ℤ) - 4 * (lam : ℤ) * (defic B h - 2) * (cH h : ℤ)) := by
      have hc_z : ((4 * s * (R.card - s) : ℕ) : ℤ) = ∑ h ∈ H, (cH h : ℤ) * (cH' h : ℤ) := by
        exact_mod_cast hcross_eq
      rw [hc_z, ← hweight_cH, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro h _; ring
    rw [hlhs, hH_split]
    have hrew (j : ℤ) : ∑ h ∈ D j, (4 * (cH h : ℤ) * (cH' h : ℤ) -
        4 * (lam : ℤ) * (defic B h - 2) * (cH h : ℤ)) =
        ∑ h ∈ D j, (4 * (cH h : ℤ) * (cH' h : ℤ) - 4 * (lam : ℤ) * (j - 2) * (cH h : ℤ)) :=
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]
    rw [hrew 3, hrew 4, hrew 5, hrew 6, hrew 7, hrew 8]
    push_cast at hb3 hb4 hb5 hb6 hb7 hb8 ⊢
    linarith
  have hcontra : ((16 * s * (R.card - s) : ℕ) : ℤ) ≤
      ((lagrangeRHS (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 3)
        (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 4) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 5)
        (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 6) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 7)
        (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 8) lam s : ℕ) : ℤ) := by
    have h16 : ((16 * s * (R.card - s) : ℕ) : ℤ) = 4 * ((4 * s * (R.card - s) : ℕ) : ℤ) := by
      push_cast; ring
    have hD : ∀ j : ℤ, ((D j).card : ℤ) = (nOf B j : ℤ) := fun _ => rfl
    rw [h16]
    simp only [hD] at htotal
    dsimp only [lagrangeRHS]
    push_cast at htotal ⊢
    norm_num at htotal ⊢
    linarith
  have hcontra_nat := (show 16 * s * (R.card - s) ≤ lagrangeRHS (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 3) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 4)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 5) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 6)
      (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 7) (dmax R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 8) lam s
    from by exact_mod_cast hcontra)
  omega


/-- If every point has all coordinates integral or all half-integral, with the frame identities
of an orthonormal family of `V` coordinates, then no point is half-integral. -/
theorem no_half_points (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    {V : Type*} [Fintype V] (coord : P → V → ℝ) (v0 : V)
    (hdich : ∀ q, (∀ i, ∃ k : ℤ, coord q i = (k : ℝ)) ∨ (∀ i, ∃ k : ℤ, coord q i = (k : ℝ) + 1 / 2))
    (hblock : ∀ l, ∑ q ∈ B l, coord q v0 = 1)
    (hbessel : ∀ q, ∑ i, coord q i ^ 2 ≤ (defic B q : ℝ))
    (hlight : ∀ q ∈ lightSet B, ∑ i, coord q i ^ 2 = 2)
    (htot : ∑ q, ∑ i, coord q i ^ 2 = 13 * (Fintype.card V : ℝ))
    (h13 : 2 * (lightSet B).card ≤ 13 * Fintype.card V)
    (hVV : 2 * (lightSet B).card ≤ Fintype.card V * (Fintype.card V - 1))
    (hV13 : 13 ≤ Fintype.card V) (hV20 : Fintype.card V ≤ 20)
    (hhalf : halfOk (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      (Fintype.card V) = true) :
    ∀ q i, ∃ k : ℤ, coord q i = (k : ℝ) := by
  classical
  let H : Finset P := univ.filter fun q => ¬ ∀ i, ∃ k : ℤ, coord q i = (k : ℝ)
  by_contra hcon
  push Not at hcon
  obtain ⟨qa, ia, hqa⟩ := hcon
  have hqaH : qa ∈ H := mem_filter.mpr ⟨mem_univ _, fun h => by
    obtain ⟨k, hk⟩ := h ia; exact hqa k hk⟩
  have hH_half : ∀ q ∈ H, ∀ i, ∃ k : ℤ, coord q i = (k : ℝ) + 1 / 2 := fun q hq =>
    (hdich q).resolve_left (mem_filter.mp hq).2
  have hH_sq_lb : ∀ q ∈ H, (Fintype.card V : ℝ) / 4 ≤ ∑ i, coord q i ^ 2 := by
    intro q hq
    have heach : ∀ i, (1 / 4 : ℝ) ≤ coord q i ^ 2 := fun i => by
      obtain ⟨k, hk⟩ := hH_half q hq i
      rw [hk]
      have h1 : (1 : ℤ) ≤ (2 * k + 1) ^ 2 := by
        rcases le_or_gt 0 k with h | h <;> nlinarith
      have h1r : (1 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
      push_cast at h1r; nlinarith
    calc (Fintype.card V : ℝ) / 4 = ∑ _i : V, (1 / 4 : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ i, coord q i ^ 2 := sum_le_sum fun i _ => heach i
  have hH_def : ∀ q ∈ H, Fintype.card V ≤ 4 * (defic B q).toNat ∧ 4 ≤ (defic B q).toNat ∧
      (defic B q).toNat ≤ 8 := by
    intro q hq
    have h1 := hH_sq_lb q hq
    have h2 := hbessel q
    have h3 : (Fintype.card V : ℝ) ≤ 4 * (defic B q : ℝ) := by linarith
    have h3z : (Fintype.card V : ℤ) ≤ 4 * defic B q := by exact_mod_cast h3
    have hle8 := defic_le_8_of_no_deg12 B hp hl hsize hmeet hno12 q
    refine ⟨by omega, by omega, by omega⟩
  have hH_disj_R : Disjoint H (lightSet B) := Finset.disjoint_left.mpr fun q hqH hqR => by
    have h4 := (hH_def q hqH).2.1
    have h2 := (mem_filter.mp hqR).2
    omega
  have hH_budget : H.card * Fintype.card V ≤ 4 * (13 * Fintype.card V - 2 * (lightSet B).card) := by
    have hsum_R : ∑ q ∈ lightSet B, ∑ i, coord q i ^ 2 = (2 * (lightSet B).card : ℝ) := by
      rw [sum_congr rfl fun q hq => hlight q hq, sum_const, nsmul_eq_mul]; ring
    have hsum_H : (H.card : ℝ) * ((Fintype.card V : ℝ) / 4) ≤ ∑ q ∈ H, ∑ i, coord q i ^ 2 := by
      calc (H.card : ℝ) * ((Fintype.card V : ℝ) / 4) = ∑ _q ∈ H, (Fintype.card V : ℝ) / 4 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hH_sq_lb
    have hle_tot : ∑ q ∈ H ∪ lightSet B, ∑ i, coord q i ^ 2 ≤ ∑ q : P, ∑ i, coord q i ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun q => sum_nonneg fun i _ => sq_nonneg _
    rw [sum_union hH_disj_R, hsum_R, htot] at hle_tot
    have hreal : ((H.card * Fintype.card V : ℕ) : ℝ) ≤
        ((4 * (13 * Fintype.card V - 2 * (lightSet B).card) : ℕ) : ℝ) := by
      have hsub : ((13 * Fintype.card V - 2 * (lightSet B).card : ℕ) : ℝ) =
          13 * (Fintype.card V : ℝ) - 2 * ((lightSet B).card : ℝ) := by
        rw [Nat.cast_sub h13]; push_cast; ring
      push_cast; rw [hsub]; linarith
    exact_mod_cast hreal
  -- pencil lower bound at `qa`
  have ⟨hV_le_4kl, hkl4, hkl8⟩ := hH_def qa hqaH
  set kl := (defic B qa).toNat with hkl
  have hpencil_lb : 14 - kl ≤ H.card := by
    let D0 := univ.filter fun l : L => qa ∈ B l
    have hD0_card : D0.card = 13 - kl := by
      have hle13 := deg_le_13 B hp hsize hmeet qa
      dsimp [D0, kl, defic, deg] at *; omega
    have hex_other : ∀ l ∈ D0, ∃ q ∈ H, q ≠ qa ∧ q ∈ B l := by
      intro l hlD
      have hq0_in : qa ∈ B l := (mem_filter.mp hlD).2
      by_contra hno; push Not at hno
      have hrest_int : ∀ q ∈ (B l).erase qa, ∃ k : ℤ, coord q v0 = (k : ℝ) := by
        intro q hq
        have hqne := (mem_erase.mp hq).1
        have hqB := (mem_erase.mp hq).2
        have hqnotH : q ∉ H := fun h => hno q h hqne hqB
        have hall : ∀ i, ∃ k : ℤ, coord q i = (k : ℝ) := by
          by_contra hn; exact hqnotH (mem_filter.mpr ⟨mem_univ _, hn⟩)
        exact hall v0
      obtain ⟨k0, hk0⟩ := hH_half qa hqaH v0
      have hsum1 := hblock l
      rw [← add_sum_erase _ _ hq0_in, hk0] at hsum1
      have hsum_int : ∃ K : ℤ, ∑ q ∈ (B l).erase qa, coord q v0 = (K : ℝ) := by
        refine ⟨∑ q ∈ (B l).erase qa,
          if h : q ∈ (B l).erase qa then (hrest_int q h).choose else 0, ?_⟩
        rw [Int.cast_sum]
        apply sum_congr rfl; intro q hq; rw [dif_pos hq]; exact (hrest_int q hq).choose_spec
      obtain ⟨K, hK⟩ := hsum_int
      rw [hK] at hsum1
      have h2eq : ((2 * (k0 + K) + 1 : ℤ) : ℝ) = (2 : ℝ) := by push_cast; linarith
      have h2z : 2 * (k0 + K) + 1 = 2 := by exact_mod_cast h2eq
      omega
    let pick : L → P := fun l => if h : l ∈ D0 then (hex_other l h).choose else qa
    let S := insert qa (D0.image pick)
    have hS_sub : S ⊆ H := by
      intro q hq; rcases mem_insert.mp hq with rfl | hqi
      · exact hqaH
      · obtain ⟨l, hlD, rfl⟩ := mem_image.mp hqi
        dsimp [pick]; rw [dif_pos hlD]; exact (hex_other l hlD).choose_spec.1
    have hq0_not_img : qa ∉ D0.image pick := by
      intro h; obtain ⟨l, hlD, hlq⟩ := mem_image.mp h
      dsimp [pick] at hlq; rw [dif_pos hlD] at hlq
      exact (hex_other l hlD).choose_spec.2.1 hlq
    have hinj : Set.InjOn pick D0 := by
      intro l1 hl1 l2 hl2 heq
      by_contra hne
      have hl1' : l1 ∈ D0 := hl1
      have hl2' : l2 ∈ D0 := hl2
      dsimp [pick] at heq; rw [dif_pos hl1', dif_pos hl2'] at heq
      set x := (hex_other l1 hl1').choose
      have hx_ne : x ≠ qa := (hex_other l1 hl1').choose_spec.2.1
      have hx1 : x ∈ B l1 := (hex_other l1 hl1').choose_spec.2.2
      have hx2 : x ∈ B l2 := heq ▸ (hex_other l2 hl2').choose_spec.2.2
      have h1 := card_eq_one_iff_existsUnique.mp (hmeet l1 l2 hne)
      exact hx_ne (h1.unique (mem_inter.mpr ⟨hx1, hx2⟩)
        (mem_inter.mpr ⟨(mem_filter.mp hl1').2, (mem_filter.mp hl2').2⟩))
    have hcardS : S.card = 1 + D0.card := by
      dsimp [S]; rw [card_insert_of_notMem hq0_not_img, card_image_of_injOn hinj]; omega
    have hle := card_le_card hS_sub
    omega
  -- every half-integral point has deficit at least ⌈|V| / 4⌉ ≥ 4
  have hH_le4 : H.card ≤ nOf B 4 + nOf B 5 + nOf B 6 + nOf B 7 + nOf B 8 := by
    have hsub : H ⊆ (univ.filter fun q : P => defic B q = 4) ∪ (univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6) ∪ (univ.filter fun q : P => defic B q = 7) ∪
        (univ.filter fun q : P => defic B q = 8) := fun q hq => by
      have ⟨h1, h2, h3⟩ := hH_def q hq
      have hd : defic B q = 4 ∨ defic B q = 5 ∨ defic B q = 6 ∨ defic B q = 7 ∨ defic B q = 8 := by omega
      simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    have e1 := card_le_card hsub
    have e2 := card_union_le ((univ.filter fun q : P => defic B q = 4) ∪ (univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6) ∪ (univ.filter fun q : P => defic B q = 7))
        (univ.filter fun q : P => defic B q = 8)
    have e3 := card_union_le ((univ.filter fun q : P => defic B q = 4) ∪ (univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6)) (univ.filter fun q : P => defic B q = 7)
    have e4 := card_union_le ((univ.filter fun q : P => defic B q = 4) ∪ (univ.filter fun q : P => defic B q = 5))
        (univ.filter fun q : P => defic B q = 6)
    have e5 := card_union_le (univ.filter fun q : P => defic B q = 4) (univ.filter fun q : P => defic B q = 5)
    unfold nOf; omega
  have hH_le5 : 17 ≤ Fintype.card V → H.card ≤ nOf B 5 + nOf B 6 + nOf B 7 + nOf B 8 := by
    intro hV17
    have hsub : H ⊆ (univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6) ∪ (univ.filter fun q : P => defic B q = 7) ∪
        (univ.filter fun q : P => defic B q = 8) := fun q hq => by
      have ⟨h1, h2, h3⟩ := hH_def q hq
      have hd : defic B q = 5 ∨ defic B q = 6 ∨ defic B q = 7 ∨ defic B q = 8 := by omega
      simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    have e1 := card_le_card hsub
    have e2 := card_union_le ((univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6) ∪ (univ.filter fun q : P => defic B q = 7))
        (univ.filter fun q : P => defic B q = 8)
    have e3 := card_union_le ((univ.filter fun q : P => defic B q = 5) ∪
        (univ.filter fun q : P => defic B q = 6)) (univ.filter fun q : P => defic B q = 7)
    have e4 := card_union_le (univ.filter fun q : P => defic B q = 5) (univ.filter fun q : P => defic B q = 6)
    unfold nOf; omega
  -- the deficit class of `qa` is occupied
  let cntFn : ℕ → ℕ := fun k => match k with
    | 3 => nOf B 3 | 4 => nOf B 4 | 5 => nOf B 5 | 6 => nOf B 6 | 7 => nOf B 7 | _ => nOf B 8
  have hcnt_pos : cntFn kl ≠ 0 := by
    have hq0_in : ∀ (d : ℕ), kl = d → (univ.filter fun p : P => defic B p = (d : ℤ)).card ≠ 0 := by
      intro d hd
      have hmem : qa ∈ univ.filter fun p : P => defic B p = (d : ℤ) :=
        mem_filter.mpr ⟨mem_univ _, by have := hkl4; omega⟩
      exact Nat.ne_of_gt (card_pos.mpr ⟨qa, hmem⟩)
    interval_cases kl
    · exact hq0_in 4 rfl
    · exact hq0_in 5 rfl
    · exact hq0_in 6 rfl
    · exact hq0_in 7 rfl
    · exact hq0_in 8 rfl
  -- decode the certificate at `|V|` and `kl`
  unfold halfOk at hhalf
  have hcond1 : (2 * (lightSet B).card > 13 * Fintype.card V ||
      2 * (lightSet B).card > Fintype.card V * (Fintype.card V - 1)) = false := by
    have ha : ¬ 2 * (lightSet B).card > 13 * Fintype.card V := by omega
    have hb : ¬ 2 * (lightSet B).card > Fintype.card V * (Fintype.card V - 1) := by omega
    simp [ha, hb]
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hhalf
  have h2 := List.all_eq_true.mp hhalf (kl - 3) (List.mem_range.mpr (by omega))
  have hkl_eq : 3 + (kl - 3) = kl := by omega
  simp only [hkl_eq] at h2
  have hnotlt : ¬ kl < (Fintype.card V + 3) / 4 := by omega
  have hcnt_beq : (cntFn kl == 0) = false := by simp [hcnt_pos]
  change (if (decide (kl < (Fintype.card V + 3) / 4) || cntFn kl == 0) = true then true
    else decide (¬ (14 - kl ≤ (if 3 ≥ (Fintype.card V + 3) / 4 then nOf B 3 else 0) +
      (if 4 ≥ (Fintype.card V + 3) / 4 then nOf B 4 else 0) +
      (if 5 ≥ (Fintype.card V + 3) / 4 then nOf B 5 else 0) +
      (if 6 ≥ (Fintype.card V + 3) / 4 then nOf B 6 else 0) +
      (if 7 ≥ (Fintype.card V + 3) / 4 then nOf B 7 else 0) + nOf B 8 ∧
      (14 - kl) * Fintype.card V ≤ 4 * (13 * Fintype.card V - 2 * (lightSet B).card)))) = true at h2
  simp only [hnotlt, decide_false, Bool.false_or, hcnt_beq, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at h2
  have hmul : (14 - kl) * Fintype.card V ≤ H.card * Fintype.card V :=
    Nat.mul_le_mul_right _ hpencil_lb
  rcases (show (Fintype.card V + 3) / 4 = 4 ∨ (Fintype.card V + 3) / 4 = 5 by omega) with hm | hm
  · rw [hm] at h2
    simp only [show ¬ (3 ≥ 4) from by omega, show (4 ≥ 4) from le_rfl, show (5 ≥ 4) from by omega,
      show (6 ≥ 4) from by omega, show (7 ≥ 4) from by omega, ↓reduceIte, zero_add] at h2
    exact h2 ⟨by omega, by omega⟩
  · rw [hm] at h2
    simp only [show ¬ (3 ≥ 5) from by omega, show ¬ (4 ≥ 5) from by omega, show (5 ≥ 5) from le_rfl,
      show (6 ≥ 5) from by omega, show (7 ≥ 5) from by omega, ↓reduceIte, zero_add] at h2
    have h17 : 17 ≤ Fintype.card V := by omega
    have := hH_le5 h17
    exact h2 ⟨by omega, by omega⟩

end Incidence


/- ## Section 4: Explicit 138-block Euclidean frame, Gram transfer, and two-distance bound -/

section Frame137

def dot {α : Type*} [Fintype α] (x y : α → ℝ) : ℝ := ∑ a : α, x a * y a

lemma dot_comm {α : Type*} [Fintype α] (x y : α → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left {α : Type*} [Fintype α] (x y z : α → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_add_right {α : Type*} [Fintype α] (x y z : α → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_sub_left {α : Type*} [Fintype α] (x y z : α → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_sub_right {α : Type*} [Fintype α] (x y z : α → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma dot_smul_left {α : Type*} [Fintype α] (c : ℝ) (x y : α → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

lemma dot_smul_right {α : Type*} [Fintype α] (c : ℝ) (x y : α → ℝ) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left {α : Type*} [Fintype α] (x y : α → ℝ) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

lemma dot_neg_right {α : Type*} [Fintype α] (x y : α → ℝ) : dot x (-y) = -dot x y := by
  rw [dot_comm, dot_neg_left, dot_comm]

lemma dot_zero_left {α : Type*} [Fintype α] (y : α → ℝ) : dot 0 y = 0 := by simp [dot]
lemma dot_zero_right {α : Type*} [Fintype α] (x : α → ℝ) : dot x 0 = 0 := by simp [dot]

lemma dot_sum_left {α ι : Type*} [Fintype α] (s : Finset ι) (g : ι → α → ℝ) (y : α → ℝ) :
    dot (∑ i ∈ s, g i) y = ∑ i ∈ s, dot (g i) y := by
  simp only [dot, Finset.sum_apply, sum_mul]; rw [Finset.sum_comm]

lemma dot_sum_right {α ι : Type*} [Fintype α] (s : Finset ι) (x : α → ℝ) (g : ι → α → ℝ) :
    dot x (∑ i ∈ s, g i) = ∑ i ∈ s, dot x (g i) := by
  rw [dot_comm, dot_sum_left]; exact sum_congr rfl fun i _ => dot_comm _ _

lemma dot_self_nonneg {α : Type*} [Fintype α] (x : α → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun a _ => mul_self_nonneg (x a)

lemma dot_self_eq_zero {α : Type*} [Fintype α] {x : α → ℝ} : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h; ext a
    have h0 : x a * x a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (x b)).mp h a (mem_univ a)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [dot]

lemma dot_sq_le {α : Type*} [Fintype α] (x y : α → ℝ) : dot x y ^ 2 ≤ dot x x * dot y y := by
  by_cases hy : dot y y = 0
  · have hy0 : y = 0 := dot_self_eq_zero.mp hy
    rw [hy0, dot_zero_right, dot_zero_left]; norm_num
  · have hypos : 0 < dot y y := lt_of_le_of_ne (dot_self_nonneg y) (Ne.symm hy)
    have hnn := dot_self_nonneg (dot y y • x - dot x y • y)
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_comm y x] at hnn
    nlinarith

lemma dot_basis_left {α : Type*} [Fintype α] [DecidableEq α] (i : α) (y : α → ℝ) :
    dot (fun a => if a = i then (1 : ℝ) else 0) y = y i := by
  simp [dot]

lemma sum_smul_eq_zero_iff_of_gram {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) (c : R → ℝ) :
    (∑ p, c p • u p = 0) ↔ (∑ p, c p • w p = 0) := by
  rw [← dot_self_eq_zero, ← dot_self_eq_zero]
  have heq : dot (∑ p, c p • u p) (∑ p, c p • u p) = dot (∑ p, c p • w p) (∑ p, c p • w p) := by
    simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hgram]
  rw [heq]

noncomputable def gramEquiv {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) :
    Submodule.span ℝ (Set.range w) ≃ₗ[ℝ] Submodule.span ℝ (Set.range u) := by
  classical
  let toFun : Submodule.span ℝ (Set.range w) → Submodule.span ℝ (Set.range u) := fun x =>
    let c := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose
    ⟨∑ p, c p • u p, Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)⟩
  let invFun : Submodule.span ℝ (Set.range u) → Submodule.span ℝ (Set.range w) := fun y =>
    let c := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose
    ⟨∑ p, c p • w p, Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)⟩
  have hto_eq : ∀ (x : Submodule.span ℝ (Set.range w)) (c : R → ℝ),
      ∑ p, c p • w p = x.1 → (toFun x).1 = ∑ p, c p • u p := by
    intro x c hc
    dsimp [toFun]
    have hspec := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose_spec
    have hdiff : ∑ p, (((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose p - c p) • w p = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, hspec, hc, sub_self]
    have hdiff_u := (sum_smul_eq_zero_iff_of_gram u w hgram _).mpr hdiff
    simp_rw [sub_smul, sum_sub_distrib] at hdiff_u
    exact sub_eq_zero.mp hdiff_u
  have hinv_eq : ∀ (y : Submodule.span ℝ (Set.range u)) (c : R → ℝ),
      ∑ p, c p • u p = y.1 → (invFun y).1 = ∑ p, c p • w p := by
    intro y c hc
    dsimp [invFun]
    have hspec := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose_spec
    have hdiff : ∑ p, (((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose p - c p) • u p = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, hspec, hc, sub_self]
    have hdiff_w := (sum_smul_eq_zero_iff_of_gram u w hgram _).mp hdiff
    simp_rw [sub_smul, sum_sub_distrib] at hdiff_w
    exact sub_eq_zero.mp hdiff_w
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
        apply Subtype.ext
        rw [hto_eq (x + y) (cx + cy) (by simp [add_smul, sum_add_distrib, hcx, hcy]),
          Submodule.coe_add, hto_eq x cx hcx, hto_eq y cy hcy]
        simp [add_smul, sum_add_distrib]
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        apply Subtype.ext
        rw [hto_eq (r • x) (r • cx) (by simp [mul_smul, ← smul_sum, hcx]),
          RingHom.id_apply, Submodule.coe_smul_of_tower, hto_eq x cx hcx]
        simp [mul_smul, ← smul_sum]
      left_inv := fun x => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        apply Subtype.ext
        rw [hinv_eq (toFun x) cx (hto_eq x cx hcx).symm, hcx]
      right_inv := fun y => by
        obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
        apply Subtype.ext
        rw [hto_eq (invFun y) cy (hinv_eq y cy hcy).symm, hcy] }

lemma gramEquiv_apply_of_eq {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q))
    (x : Submodule.span ℝ (Set.range w)) (c : R → ℝ)
    (hc : ∑ p, c p • w p = x.1) :
    (gramEquiv u w hgram x).1 = ∑ p, c p • u p := by
  classical
  dsimp [gramEquiv]
  have hmem_u : ∃ c' : R → ℝ, ∑ p, c' p • w p = x.1 :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
  have hdiff : ∑ p, (hmem_u.choose p - c p) • w p = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, hmem_u.choose_spec, hc, sub_self]
  have hdiff_u := (sum_smul_eq_zero_iff_of_gram u w hgram _).mpr hdiff
  simp_rw [sub_smul, sum_sub_distrib] at hdiff_u
  exact sub_eq_zero.mp hdiff_u

lemma gramEquiv_apply_gen {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) (p : R) :
    (gramEquiv u w hgram ⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩).1 = u p := by
  classical
  rw [gramEquiv_apply_of_eq u w hgram _ (fun q => if q = p then 1 else 0) (by simp)]
  simp

lemma gramEquiv_dot {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q))
    (x y : Submodule.span ℝ (Set.range w)) :
    dot (gramEquiv u w hgram x).1 (gramEquiv u w hgram y).1 = dot x.1 y.1 := by
  obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
  obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
  rw [gramEquiv_apply_of_eq u w hgram x cx hcx, gramEquiv_apply_of_eq u w hgram y cy hcy,
    ← hcx, ← hcy]
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hgram]

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

noncomputable def T (x : P → ℝ) (p : P) : ℝ :=
  Real.sqrt 12 * x p + ((13 - Real.sqrt 12) / 157) * ∑ q : P, x q

noncomputable def Tinv (x : P → ℝ) (p : P) : ℝ :=
  (1 / Real.sqrt 12) * x p + ((1 / 13 - 1 / Real.sqrt 12) / 157) * ∑ q : P, x q

private lemma sq_sqrt12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
private lemma sqrt12_ne_zero : Real.sqrt 12 ≠ 0 := by positivity

lemma T_symm (x y : P → ℝ) : dot (T x) y = dot x (T y) := by
  simp only [dot, T, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h1 : ∑ a : P, Real.sqrt 12 * x a * y a = ∑ a : P, x a * (Real.sqrt 12 * y a) :=
    sum_congr rfl fun a _ => by ring
  rw [h1]; ring

lemma Tinv_symm (x y : P → ℝ) : dot (Tinv x) y = dot x (Tinv y) := by
  simp only [dot, Tinv, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h1 : ∑ a : P, 1 / Real.sqrt 12 * x a * y a = ∑ a : P, x a * (1 / Real.sqrt 12 * y a) :=
    sum_congr rfl fun a _ => by ring
  rw [h1]; ring

lemma T_sum (hp : Fintype.card P = 157) (x : P → ℝ) : ∑ p : P, T x p = 13 * ∑ p : P, x p := by
  simp only [T, sum_add_distrib, ← mul_sum, sum_const, card_univ, hp, nsmul_eq_mul]; ring

lemma Tinv_sum (hp : Fintype.card P = 157) (x : P → ℝ) : ∑ p : P, Tinv x p = (1 / 13) * ∑ p : P, x p := by
  simp only [Tinv, sum_add_distrib, ← mul_sum, sum_const, card_univ, hp, nsmul_eq_mul]; ring

lemma T_Tinv (hp : Fintype.card P = 157) (x : P → ℝ) : T (Tinv x) = x := by
  ext p; simp only [T, Tinv_sum hp]; dsimp [Tinv]
  have hs := sqrt12_ne_zero; field_simp [hs]
  have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num); nlinarith

lemma Tinv_T (hp : Fintype.card P = 157) (x : P → ℝ) : Tinv (T x) = x := by
  ext p; simp only [Tinv, T_sum hp]; dsimp [T]
  have hs := sqrt12_ne_zero; field_simp [hs]
  have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num); nlinarith

lemma T_T (hp : Fintype.card P = 157) (x : P → ℝ) (p : P) : T (T x) p = 12 * x p + ∑ q : P, x q := by
  rw [T, T_sum hp]; dsimp [T]
  have hsq : Real.sqrt 12 * Real.sqrt 12 = 12 := sq_sqrt12
  linear_combination (x p - (∑ q : P, x q) / 157) * hsq

lemma Tinv_Tinv (hp : Fintype.card P = 157) (x : P → ℝ) (p : P) :
    Tinv (Tinv x) p = (1 / 12) * x p - (1 / (12 * 169)) * ∑ q : P, x q := by
  rw [Tinv, Tinv_sum hp]; dsimp [Tinv]
  have hs := sqrt12_ne_zero; have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  field_simp [hs]; ring_nf; rw [hsq]; ring

lemma T_ones (hp : Fintype.card P = 157) : T (fun _ : P => (1 : ℝ)) = fun _ => 13 := by
  ext p; simp [T, hp]

lemma Tinv_ones (hp : Fintype.card P = 157) : Tinv (fun _ : P => (1 : ℝ)) = fun _ => 1 / 13 := by
  ext p; simp [Tinv, hp]

lemma dot_T_T (hp : Fintype.card P = 157) (x y : P → ℝ) :
    dot (T x) (T y) = 12 * dot x y + (∑ p : P, x p) * (∑ q : P, y q) := by
  rw [T_symm]; simp only [dot, T_T hp, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
  have h1 : ∑ a : P, x a * (12 * y a) = 12 * ∑ a : P, x a * y a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h1]

lemma dot_Tinv_Tinv (hp : Fintype.card P = 157) (x y : P → ℝ) :
    dot (Tinv x) (Tinv y) =
      (1 / 12) * dot x y - (1 / (12 * 169)) * (∑ p : P, x p) * (∑ q : P, y q) := by
  rw [Tinv_symm]; simp only [dot, Tinv_Tinv hp, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
  have h1 : ∑ a : P, x a * (1 / 12 * y a) = 1 / 12 * ∑ a : P, x a * y a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h1]; ring

def indR (S : Finset P) (p : P) : ℝ := if p ∈ S then 1 else 0
def basisE (p : P) (q : P) : ℝ := if q = p then 1 else 0
noncomputable def colF (B : L → Finset P) (l : L) : P → ℝ := Tinv (indR (B l))
noncomputable def proj (B : L → Finset P) (x : P → ℝ) : P → ℝ :=
  x - ∑ l : L, dot x (colF B l) • colF B l

noncomputable def projLin (B : L → Finset P) : (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun := proj B
  map_add' x y := by simp only [proj, dot_add_left, add_smul, sum_add_distrib]; abel
  map_smul' c x := by simp only [proj, dot_smul_left, mul_smul, ← smul_sum, smul_sub, RingHom.id_apply]

noncomputable def uVec (B : L → Finset P) (p : P) : P → ℝ := proj B (T (basisE p))
noncomputable def vVec (B : L → Finset P) : P → ℝ := proj B (fun _ => 1)

lemma colF_orthonormal (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (l m : L) :
    dot (colF B l) (colF B m) = if l = m then 1 else 0 := by
  dsimp [colF]; rw [dot_Tinv_Tinv hp]
  have hsum (k : L) : ∑ p : P, indR (B k) p = 13 := by
    simp [indR, sum_boole, filter_mem_eq_inter, hsize k]
  have hdot : dot (indR (B l)) (indR (B m)) = ((B l ∩ B m).card : ℝ) := by
    have : dot (indR (B l)) (indR (B m)) = ∑ p : P, if p ∈ B l ∩ B m then (1 : ℝ) else 0 := by
      dsimp [dot, indR]; apply sum_congr rfl; intro p _
      by_cases h1 : p ∈ B l <;> by_cases h2 : p ∈ B m <;> simp [h1, h2]
    rw [this, sum_boole, filter_mem_eq_inter, univ_inter]
  rw [hsum l, hsum m, hdot]
  by_cases e : l = m
  · subst e; simp [hsize l]; norm_num
  · simp [e, hmeet l m e]; norm_num

lemma proj_colF (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (m : L) :
    proj B (colF B m) = 0 := by
  dsimp [proj]
  have h : ∑ l : L, dot (colF B m) (colF B l) • colF B l = colF B m := by
    have heq : ∀ l : L, dot (colF B m) (colF B l) • colF B l = if l = m then colF B m else 0 := by
      intro l; rw [colF_orthonormal B hp hsize hmeet m l]
      by_cases e : l = m
      · subst e; simp
      · have e' : m ≠ l := Ne.symm e; simp [e, e']
    simp_rw [heq]; simp
  rw [h, sub_self]

lemma proj_symm (B : L → Finset P) (x y : P → ℝ) : dot (proj B x) y = dot x (proj B y) := by
  simp only [proj, dot_sub_left, dot_sub_right, dot_sum_left, dot_sum_right,
    dot_smul_left, dot_smul_right]
  congr 1; apply sum_congr rfl; intro l _; rw [dot_comm (colF B l) y]; ring

lemma proj_idem (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (x : P → ℝ) :
    proj B (proj B x) = proj B x := by
  have hlin : proj B (proj B x) = proj B x - ∑ l : L, dot x (colF B l) • proj B (colF B l) := by
    change projLin B (x - ∑ l : L, dot x (colF B l) • colF B l) = _
    rw [map_sub, map_sum]; congr 1; exact sum_congr rfl fun l _ => by rw [map_smul]; rfl
  rw [hlin]; simp [proj_colF B hp hsize hmeet]

lemma dot_proj_proj (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (x y : P → ℝ) :
    dot (proj B x) (proj B y) = dot x y - ∑ l : L, dot x (colF B l) * dot y (colF B l) := by
  rw [proj_symm, proj_idem B hp hsize hmeet]
  simp only [proj, dot_sub_right, dot_sum_right, dot_smul_right]
  congr 1; exact sum_congr rfl fun l _ => by ring

lemma dot_T_basisE_colF (B : L → Finset P) (hp : Fintype.card P = 157) (p : P) (l : L) :
    dot (T (basisE p)) (colF B l) = if p ∈ B l then 1 else 0 := by
  dsimp [colF]; rw [T_symm, T_Tinv hp]; unfold basisE indR; rw [dot_basis_left]

lemma dot_ones_colF (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (l : L) :
    dot (fun _ : P => (1 : ℝ)) (colF B l) = 1 := by
  dsimp [colF]; rw [← Tinv_symm, Tinv_ones hp]
  have hsum : ∑ p : P, indR (B l) p = 13 := by simp [indR, hsize l]
  simp only [dot, one_div]; rw [← mul_sum, hsum]; norm_num

theorem dot_uVec (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p q : P) :
    dot (uVec B p) (uVec B q) =
      (if p = q then 13 else 1) - ((univ.filter fun l => p ∈ B l ∧ q ∈ B l).card : ℝ) := by
  dsimp [uVec]; rw [dot_proj_proj B hp hsize hmeet, dot_T_T hp]
  have hbe : dot (basisE p) (basisE q) = if p = q then 1 else 0 := by unfold basisE; rw [dot_basis_left]
  have hs (r : P) : ∑ a : P, basisE r a = 1 := by simp [basisE]
  have hcol : ∑ l : L, dot (T (basisE p)) (colF B l) * dot (T (basisE q)) (colF B l) =
      ((univ.filter fun l => p ∈ B l ∧ q ∈ B l).card : ℝ) := by
    simp_rw [dot_T_basisE_colF B hp]
    have h1 : (∑ l : L, (if p ∈ B l then (1 : ℝ) else 0) * (if q ∈ B l then 1 else 0)) =
        ∑ l : L, if p ∈ B l ∧ q ∈ B l then (1 : ℝ) else 0 :=
      sum_congr rfl fun l _ => by by_cases h1 : p ∈ B l <;> by_cases h2 : q ∈ B l <;> simp [h1, h2]
    rw [h1, sum_boole]
  rw [hbe, hs p, hs q, hcol]
  by_cases e : p = q <;> simp [e] <;> ring

theorem dot_uVec_self (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    dot (uVec B p) (uVec B p) = (defic B p : ℝ) := by
  rw [dot_uVec B hp hsize hmeet p p]; simp [defic, deg]

theorem dot_uVec_ne (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    {p q : P} (hne : p ≠ q) :
    dot (uVec B p) (uVec B q) = if (∃ l, p ∈ B l ∧ q ∈ B l) then 0 else 1 := by
  rw [dot_uVec B hp hsize hmeet p q, if_neg hne]
  by_cases h : ∃ l, p ∈ B l ∧ q ∈ B l
  · rw [if_pos h]; obtain ⟨l0, hp0, hq0⟩ := h
    have hcard : (univ.filter fun l => p ∈ B l ∧ q ∈ B l).card = 1 := by
      refine card_eq_one.mpr ⟨l0, ?_⟩
      ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hpl, hql⟩; by_contra hne_l
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet l l0 hne_l)
        exact hne (h1.unique (mem_inter.mpr ⟨hpl, hp0⟩) (mem_inter.mpr ⟨hql, hq0⟩))
      · rintro rfl; exact ⟨hp0, hq0⟩
    rw [hcard]; norm_num
  · rw [if_neg h]
    have hcard : (univ.filter fun l => p ∈ B l ∧ q ∈ B l).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro l _ hc; exact h ⟨l, hc⟩
    rw [hcard]; norm_num

theorem dot_vVec_self_137 (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    dot (vVec B) (vVec B) = 20 := by
  dsimp [vVec]; rw [dot_proj_proj B hp hsize hmeet]
  simp_rw [dot_ones_colF B hp hsize]; simp [dot, hp, hl]; norm_num

theorem dot_uVec_vVec (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    dot (uVec B p) (vVec B) = (defic B p : ℝ) := by
  dsimp [uVec, vVec]; rw [dot_proj_proj B hp hsize hmeet]
  have h1 : dot (T (basisE p)) (fun _ => 1) = 13 := by rw [T_symm, T_ones hp]; simp [dot, basisE]
  simp_rw [dot_T_basisE_colF B hp, dot_ones_colF B hp hsize, mul_one, sum_boole]
  rw [h1]; simp [defic, deg]

theorem sum_uVec_block (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (l : L) :
    ∑ p ∈ B l, uVec B p = vVec B := by
  have hsum_basis : ∑ p ∈ B l, basisE p = indR (B l) := by
    ext q; simp only [Finset.sum_apply, basisE, indR]
    by_cases hq : q ∈ B l
    · rw [if_pos hq, sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Ne.symm hpq]
      · intro h; exact absurd hq h
    · rw [if_neg hq]; apply sum_eq_zero; intro p hpB
      have : q ≠ p := fun e => hq (e ▸ hpB); simp [this]
  have hT_lin : ∑ p ∈ B l, T (basisE p) = T (indR (B l)) := by
    rw [← hsum_basis]; ext q; simp only [Finset.sum_apply, T, sum_add_distrib, ← mul_sum]
    congr 1; rw [Finset.sum_comm]
  have hT_ind : T (indR (B l)) = (12 : ℝ) • colF B l + fun _ => 1 := by
    have hC : T (T (indR (B l))) = (12 : ℝ) • indR (B l) + (13 : ℝ) • fun _ => 1 := by
      ext q; rw [T_T hp]
      have hsum : ∑ p : P, indR (B l) p = 13 := by simp [indR, sum_boole, filter_mem_eq_inter, hsize l]
      simp [hsum]
    have hinv := congrArg Tinv hC; rw [Tinv_T hp] at hinv; rw [hinv]
    ext q; dsimp [colF]
    have hlin : Tinv ((12 : ℝ) • indR (B l) + (13 : ℝ) • fun _ => 1) q =
        12 * Tinv (indR (B l)) q + 13 * Tinv (fun _ => 1) q := by
      simp only [Tinv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]; ring
    rw [hlin, Tinv_ones hp]; simp
  have hproj_sum : ∑ p ∈ B l, uVec B p = proj B (∑ p ∈ B l, T (basisE p)) := by
    change ∑ p ∈ B l, projLin B (T (basisE p)) = projLin B (∑ p ∈ B l, T (basisE p)); rw [map_sum]
  rw [hproj_sum, hT_lin, hT_ind]
  change projLin B ((12 : ℝ) • colF B l + fun _ => 1) = vVec B
  rw [map_add, map_smul]
  change (12 : ℝ) • proj B (colF B l) + vVec B = vVec B
  rw [proj_colF B hp hsize hmeet l, smul_zero, zero_add]

theorem frame_identity (B : L → Finset P) (hp : Fintype.card P = 157)
    (x : P → ℝ) (hx : proj B x = x) :
    ∑ p : P, dot (uVec B p) x ^ 2 = 12 * dot x x + dot (vVec B) x ^ 2 := by
  have h1 : ∀ p : P, dot (uVec B p) x = T x p := fun p => by
    dsimp [uVec]; rw [proj_symm, hx, T_symm]; unfold basisE; rw [dot_basis_left]
  simp_rw [h1]
  have hlhs : ∑ p : P, T x p ^ 2 = dot (T x) (T x) := by simp only [dot, sq]
  rw [hlhs, dot_T_T hp]
  have hV : dot (vVec B) x = ∑ p : P, x p := by dsimp [vVec]; rw [proj_symm, hx]; simp [dot]
  rw [hV, sq]

theorem finrank_range_projLin_137 (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    Module.finrank ℝ (LinearMap.range (projLin B)) = 20 := by
  have hli : LinearIndependent ℝ (colF B) := by
    rw [Fintype.linearIndependent_iff]; intro c hc m
    have h0 : dot (∑ l : L, c l • colF B l) (colF B m) = 0 := by rw [hc, dot_zero_left]
    rw [dot_sum_left] at h0
    have hterm : ∀ l : L, dot (c l • colF B l) (colF B m) = if l = m then c m else 0 := fun l => by
      rw [dot_smul_left, colF_orthonormal B hp hsize hmeet l m]
      by_cases e : l = m
      · subst e; simp
      · simp [e]
    simp_rw [hterm] at h0; simpa using h0
  have hker : LinearMap.ker (projLin B) = Submodule.span ℝ (Set.range (colF B)) := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · intro hx; refine ⟨fun l => dot x (colF B l), ?_⟩
      exact (sub_eq_zero.mp (show x - ∑ l : L, dot x (colF B l) • colF B l = 0 from hx)).symm
    · rintro ⟨c, rfl⟩
      change projLin B (∑ l : L, c l • colF B l) = 0; rw [map_sum]
      apply sum_eq_zero; intro l _; rw [map_smul]
      change c l • proj B (colF B l) = 0; rw [proj_colF B hp hsize hmeet l, smul_zero]
  have hrank := LinearMap.finrank_range_add_finrank_ker (projLin B)
  rw [Module.finrank_pi, hp, hker, finrank_span_eq_card hli, hl] at hrank; omega

theorem root_two_distance_bound {n r : ℕ} (u : Fin n → Fin r → ℝ)
    (hdiag : ∀ i, ∑ a : Fin r, u i a * u i a = 2)
    (hoff : ∀ i j, i ≠ j →
      (∑ a : Fin r, u i a * u j a = 0) ∨ (∑ a : Fin r, u i a * u j a = 1)) :
    2 * n ≤ r * (r + 3) := by
  let Q := { p : Fin r × Fin r // p.1 ≤ p.2 }
  let Φ : Fin n → (Fin r ⊕ Q) → ℝ := fun i k =>
    match k with
    | Sum.inl a => -u i a
    | Sum.inr ⟨⟨a, b⟩, _⟩ => if a = b then u i a * u i b else 2 * (u i a * u i b)
  let Ψ : Fin n → (Fin r ⊕ Q) → ℝ := fun j k =>
    match k with
    | Sum.inl a => u j a
    | Sum.inr ⟨⟨a, b⟩, _⟩ => u j a * u j b
  have hpair : ∀ i j : Fin n, ∑ k : Fin r ⊕ Q, Φ i k * Ψ j k =
      (∑ a : Fin r, u i a * u j a) * ((∑ a : Fin r, u i a * u j a) - 1) := by
    intro i j; rw [Fintype.sum_sum_type]
    have hlin : ∑ a : Fin r, Φ i (Sum.inl a) * Ψ j (Sum.inl a) = -(∑ a : Fin r, u i a * u j a) := by
      simp [Φ, Ψ, Finset.sum_neg_distrib]
    have hquad : ∑ q : Q, Φ i (Sum.inr q) * Ψ j (Sum.inr q) =
        (∑ a : Fin r, u i a * u j a) * (∑ b : Fin r, u i b * u j b) := by
      rw [Finset.sum_mul_sum]
      let g : Fin r × Fin r → ℝ := fun p => (u i p.1 * u i p.2) * (u j p.1 * u j p.2)
      have hsym_g : ∀ a b : Fin r, g (a, b) = g (b, a) := fun a b => by dsimp [g]; ring
      have hfull : (∑ a : Fin r, ∑ b : Fin r, (u i a * u j a) * (u i b * u j b)) = ∑ p : Fin r × Fin r, g p := by
        rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; dsimp [g]; ring
      rw [hfull]
      have hQsum : ∑ q : Q, Φ i (Sum.inr q) * Ψ j (Sum.inr q) =
          ∑ p ∈ univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2), if p.1 = p.2 then g p else 2 * g p := by
        refine Finset.sum_bij (fun q _ => q.1) (fun q _ => mem_filter.mpr ⟨mem_univ _, q.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
          (fun ⟨⟨a, b⟩, _⟩ _ => by by_cases e : a = b <;> simp [Φ, Ψ, g, e] <;> ring)
      rw [hQsum]
      let EqS := univ.filter fun p : Fin r × Fin r => p.1 = p.2
      let LtS := univ.filter fun p : Fin r × Fin r => p.1 < p.2
      let GtS := univ.filter fun p : Fin r × Fin r => p.2 < p.1
      have hLe : univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2) = EqS ∪ LtS := by
        ext ⟨a, b⟩; simp [EqS, LtS, le_iff_eq_or_lt]
      have hdisj1 : Disjoint EqS LtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp [EqS, LtS] at h1 h2; omega
      have hAll : (univ : Finset (Fin r × Fin r)) = (EqS ∪ LtS) ∪ GtS := by
        ext ⟨a, b⟩; simp only [mem_univ, mem_union, EqS, LtS, GtS, mem_filter, true_and, true_iff]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hdisj2 : Disjoint (EqS ∪ LtS) GtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp [EqS, LtS, GtS] at h1 h2; omega
      have hGt_eq_Lt : ∑ p ∈ GtS, g p = ∑ p ∈ LtS, g p :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun ⟨a, b⟩ hp => by simp [GtS, LtS] at hp ⊢; exact hp)
          (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.2 h.1)
          (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [GtS, LtS] at hp ⊢; exact hp, rfl⟩)
          (fun ⟨a, b⟩ _ => hsym_g a b)
      rw [hLe, sum_union hdisj1, hAll, sum_union hdisj2, sum_union hdisj1, hGt_eq_Lt]
      have hEq_simp : ∑ p ∈ EqS, (if p.1 = p.2 then g p else 2 * g p) = ∑ p ∈ EqS, g p :=
        sum_congr rfl fun p hp => by simp [(mem_filter.mp hp).2]
      have hLt_simp : ∑ p ∈ LtS, (if p.1 = p.2 then g p else 2 * g p) = 2 * ∑ p ∈ LtS, g p := by
        rw [mul_sum]; exact sum_congr rfl fun p hp => by simp [ne_of_lt (mem_filter.mp hp).2]
      rw [hEq_simp, hLt_simp]; ring
    rw [hlin, hquad]; ring
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have heval : ∑ k : Fin r ⊕ Q, (∑ i : Fin n, c i • Φ i) k * Ψ j k = 0 := by rw [hc]; simp
    have hswap : ∑ k : Fin r ⊕ Q, (∑ i : Fin n, c i • Φ i) k * Ψ j k =
        ∑ i : Fin n, c i * ∑ k : Fin r ⊕ Q, Φ i k * Ψ j k := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [hswap] at heval
    have hterm : ∀ i : Fin n, c i * ∑ k : Fin r ⊕ Q, Φ i k * Ψ j k = if i = j then 2 * c j else 0 := by
      intro i; rw [hpair i j]
      by_cases e : i = j
      · subst e; rw [hdiag i]; simp; ring
      · rcases hoff i j e with h | h <;> rw [h] <;> simp [e]
    simp_rw [hterm] at heval; simp at heval; exact heval
  have hcard_le : n ≤ Fintype.card (Fin r ⊕ Q) := by
    have h := hli.fintype_card_le_finrank; simpa [Module.finrank_pi] using h
  have hQ_card : 2 * Fintype.card Q = r * (r + 1) := by
    have hQeq : Fintype.card Q = (univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card := by
      rw [Fintype.card_subtype]
    let EqS := univ.filter fun p : Fin r × Fin r => p.1 = p.2
    let LtS := univ.filter fun p : Fin r × Fin r => p.1 < p.2
    let GtS := univ.filter fun p : Fin r × Fin r => p.2 < p.1
    have hLe : univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2) = EqS ∪ LtS := by
      ext ⟨a, b⟩; simp [EqS, LtS, le_iff_eq_or_lt]
    have hdisj1 : Disjoint EqS LtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS] at h1 h2; omega
    have hAll : (univ : Finset (Fin r × Fin r)) = (EqS ∪ LtS) ∪ GtS := by
      ext ⟨a, b⟩; simp only [mem_univ, mem_union, EqS, LtS, GtS, mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hdisj2 : Disjoint (EqS ∪ LtS) GtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS, GtS] at h1 h2; omega
    have hGt_eq : GtS.card = LtS.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun ⟨a, b⟩ hp => by simp [GtS, LtS] at hp ⊢; exact hp)
        (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.2 h.1)
        (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [GtS, LtS] at hp ⊢; exact hp, rfl⟩)
    have hEq_card : EqS.card = r := by
      have : EqS.card = (univ : Finset (Fin r)).card :=
        Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
          (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 e => by
            simp [EqS] at h1 h2; dsimp at e; exact Prod.ext e (by rw [← h1, ← h2, e]))
          (fun a _ => ⟨(a, a), by simp [EqS], rfl⟩)
      simpa using this
    have htot := congrArg Finset.card hAll
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_univ,
      Fintype.card_prod, Fintype.card_fin, hGt_eq, hEq_card] at htot
    rw [hQeq, hLe, card_union_of_disjoint hdisj1, hEq_card]; nlinarith
  rw [Fintype.card_sum, Fintype.card_fin] at hcard_le; nlinarith

/-- Rank-one bound for norm-two vectors with inner products `0` or `1`: the matrices `u_i u_iᵀ`
are linearly independent, because their Gram matrix `(u_i · u_j)^2 = 2 δ_ij + u_i · u_j` is the
sum of `2 I` and a Gram matrix. Hence `n ≤ r (r + 1) / 2`. -/
theorem root_rank_one_bound {n r : ℕ} (u : Fin n → Fin r → ℝ)
    (hdiag : ∀ i, ∑ a : Fin r, u i a * u i a = 2)
    (hoff : ∀ i j, i ≠ j →
      (∑ a : Fin r, u i a * u j a = 0) ∨ (∑ a : Fin r, u i a * u j a = 1)) :
    2 * n ≤ r * (r + 1) := by
  let Q := { p : Fin r × Fin r // p.1 ≤ p.2 }
  let Φ : Fin n → Q → ℝ := fun i q =>
    if q.1.1 = q.1.2 then u i q.1.1 * u i q.1.2 else 2 * (u i q.1.1 * u i q.1.2)
  let Ψ : Fin n → Q → ℝ := fun j q => u j q.1.1 * u j q.1.2
  have hpair : ∀ i j : Fin n, ∑ q : Q, Φ i q * Ψ j q =
      (∑ a : Fin r, u i a * u j a) * (∑ b : Fin r, u i b * u j b) := by
    intro i j
    rw [Finset.sum_mul_sum]
    let g : Fin r × Fin r → ℝ := fun p => (u i p.1 * u i p.2) * (u j p.1 * u j p.2)
    have hsym_g : ∀ a b : Fin r, g (a, b) = g (b, a) := fun a b => by dsimp [g]; ring
    have hfull : (∑ a : Fin r, ∑ b : Fin r, (u i a * u j a) * (u i b * u j b)) =
        ∑ p : Fin r × Fin r, g p := by
      rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro a _; apply sum_congr rfl
      intro b _; dsimp [g]; ring
    rw [hfull]
    have hQsum : ∑ q : Q, Φ i q * Ψ j q =
        ∑ p ∈ univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2),
          if p.1 = p.2 then g p else 2 * g p := by
      refine Finset.sum_bij (fun q _ => q.1) (fun q _ => mem_filter.mpr ⟨mem_univ _, q.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
        (fun ⟨⟨a, b⟩, _⟩ _ => by by_cases e : a = b <;> simp [Φ, Ψ, g, e] <;> ring)
    rw [hQsum]
    let EqS := univ.filter fun p : Fin r × Fin r => p.1 = p.2
    let LtS := univ.filter fun p : Fin r × Fin r => p.1 < p.2
    let GtS := univ.filter fun p : Fin r × Fin r => p.2 < p.1
    have hLe : univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2) = EqS ∪ LtS := by
      ext ⟨a, b⟩; simp [EqS, LtS, le_iff_eq_or_lt]
    have hdisj1 : Disjoint EqS LtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS] at h1 h2; omega
    have hAll : (univ : Finset (Fin r × Fin r)) = (EqS ∪ LtS) ∪ GtS := by
      ext ⟨a, b⟩; simp only [mem_univ, mem_union, EqS, LtS, GtS, mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hdisj2 : Disjoint (EqS ∪ LtS) GtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS, GtS] at h1 h2; omega
    have hGt_eq_Lt : ∑ p ∈ GtS, g p = ∑ p ∈ LtS, g p :=
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun ⟨a, b⟩ hp => by simp [GtS, LtS] at hp ⊢; exact hp)
        (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.2 h.1)
        (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [GtS, LtS] at hp ⊢; exact hp, rfl⟩)
        (fun ⟨a, b⟩ _ => hsym_g a b)
    rw [hLe, sum_union hdisj1, hAll, sum_union hdisj2, sum_union hdisj1, hGt_eq_Lt]
    have hEq_simp : ∑ p ∈ EqS, (if p.1 = p.2 then g p else 2 * g p) = ∑ p ∈ EqS, g p :=
      sum_congr rfl fun p hp => by simp [(mem_filter.mp hp).2]
    have hLt_simp : ∑ p ∈ LtS, (if p.1 = p.2 then g p else 2 * g p) = 2 * ∑ p ∈ LtS, g p := by
      rw [mul_sum]; exact sum_congr rfl fun p hp => by simp [ne_of_lt (mem_filter.mp hp).2]
    rw [hEq_simp, hLt_simp]; ring
  have hsq : ∀ i j : Fin n, (∑ a : Fin r, u i a * u j a) * (∑ b : Fin r, u i b * u j b) =
      (if i = j then 2 else 0) + ∑ a : Fin r, u i a * u j a := by
    intro i j
    by_cases e : i = j
    · subst e; rw [hdiag i]; norm_num
    · rcases hoff i j e with h | h <;> rw [h] <;> simp [e]
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hrow : ∀ j : Fin n, ∑ i : Fin n, c i * ((if i = j then 2 else 0) +
        ∑ a : Fin r, u i a * u j a) = 0 := by
      intro j
      have heval : ∑ q : Q, (∑ i : Fin n, c i • Φ i) q * Ψ j q = 0 := by rw [hc]; simp
      have hswap : ∑ q : Q, (∑ i : Fin n, c i • Φ i) q * Ψ j q =
          ∑ i : Fin n, c i * ∑ q : Q, Φ i q * Ψ j q := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      rw [hswap] at heval
      simpa [hpair, hsq] using heval
    have htot : ∑ j : Fin n, c j * ∑ i : Fin n, c i * ((if i = j then 2 else 0) +
        ∑ a : Fin r, u i a * u j a) = 0 := by simp [hrow]
    have hexp : ∑ j : Fin n, c j * ∑ i : Fin n, c i * ((if i = j then 2 else 0) +
        ∑ a : Fin r, u i a * u j a) =
        2 * ∑ i : Fin n, c i ^ 2 + ∑ a : Fin r, (∑ i : Fin n, c i * u i a) ^ 2 := by
      have h1 : ∀ j : Fin n, c j * ∑ i : Fin n, c i * ((if i = j then 2 else 0) +
          ∑ a : Fin r, u i a * u j a) =
          2 * c j ^ 2 + ∑ i : Fin n, ∑ a : Fin r, c j * c i * (u i a * u j a) := by
        intro j
        rw [mul_sum]
        simp_rw [mul_add, sum_add_distrib]
        congr 1
        · rw [sum_eq_single j]
          · simp; ring
          · intro i _ hij; simp [hij]
          · intro h; exact absurd (mem_univ j) h
        · apply sum_congr rfl; intro i _; rw [mul_sum, mul_sum]
          exact sum_congr rfl fun a _ => by ring
      rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, ← mul_sum]
      congr 1
      calc ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin r, c j * c i * (u i a * u j a)
          = ∑ j : Fin n, ∑ a : Fin r, ∑ i : Fin n, c j * c i * (u i a * u j a) :=
            sum_congr rfl fun j _ => sum_comm
        _ = ∑ a : Fin r, ∑ j : Fin n, ∑ i : Fin n, c j * c i * (u i a * u j a) := sum_comm
        _ = ∑ a : Fin r, ∑ i : Fin n, ∑ j : Fin n, c j * c i * (u i a * u j a) :=
            sum_congr rfl fun a _ => sum_comm
        _ = ∑ a : Fin r, (∑ i : Fin n, c i * u i a) ^ 2 := by
            apply sum_congr rfl; intro a _
            rw [sq, Finset.sum_mul_sum]
            apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    rw [hexp] at htot
    have hnn : 0 ≤ ∑ a : Fin r, (∑ i : Fin n, c i * u i a) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hc0 : ∑ i : Fin n, c i ^ 2 = 0 := by
      have : 0 ≤ ∑ i : Fin n, c i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).mp hc0 i (mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hcard_le : n ≤ Fintype.card Q := by
    have h := hli.fintype_card_le_finrank; simpa [Module.finrank_pi] using h
  have hQ_card : 2 * Fintype.card Q = r * (r + 1) := by
    have hQeq : Fintype.card Q = (univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2).card := by
      rw [Fintype.card_subtype]
    let EqS := univ.filter fun p : Fin r × Fin r => p.1 = p.2
    let LtS := univ.filter fun p : Fin r × Fin r => p.1 < p.2
    let GtS := univ.filter fun p : Fin r × Fin r => p.2 < p.1
    have hLe : univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2) = EqS ∪ LtS := by
      ext ⟨a, b⟩; simp [EqS, LtS, le_iff_eq_or_lt]
    have hdisj1 : Disjoint EqS LtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS] at h1 h2; omega
    have hAll : (univ : Finset (Fin r × Fin r)) = (EqS ∪ LtS) ∪ GtS := by
      ext ⟨a, b⟩; simp only [mem_univ, mem_union, EqS, LtS, GtS, mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hdisj2 : Disjoint (EqS ∪ LtS) GtS := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp [EqS, LtS, GtS] at h1 h2; omega
    have hGt_eq : GtS.card = LtS.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun ⟨a, b⟩ hp => by simp [GtS, LtS] at hp ⊢; exact hp)
        (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.2 h.1)
        (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [GtS, LtS] at hp ⊢; exact hp, rfl⟩)
    have hEq_card : EqS.card = r := by
      have : EqS.card = (univ : Finset (Fin r)).card :=
        Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
          (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 e => by
            simp [EqS] at h1 h2; dsimp at e; exact Prod.ext e (by rw [← h1, ← h2, e]))
          (fun a _ => ⟨(a, a), by simp [EqS], rfl⟩)
      simpa using this
    have htot := congrArg Finset.card hAll
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_univ,
      Fintype.card_prod, Fintype.card_fin, hGt_eq, hEq_card] at htot
    rw [hQeq, hLe, card_union_of_disjoint hdisj1, hEq_card]; nlinarith
  nlinarith

theorem new_block_of_zero_one_coord
    (B : L → Finset P) (x : P → ℕ) (h01 : ∀ p, x p = 0 ∨ x p = 1)
    (hcard : ∑ p, x p = 13) (hmeet_sum : ∀ l, ∑ p ∈ B l, x p = 1) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  let N := univ.filter fun p => x p = 1
  have hboole : ∀ S : Finset P, ∑ p ∈ S, x p = (S ∩ N).card := by
    intro S
    have h : ∑ p ∈ S, x p = ∑ p ∈ S, if p ∈ N then 1 else 0 :=
      sum_congr rfl fun p _ => by rcases h01 p with h | h <;> simp [N, h]
    rw [h, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  refine ⟨N, ?_, ?_⟩
  · have h1 := hboole univ; rw [univ_inter] at h1; omega
  · intro l; have h1 := hboole (B l); have h2 := hmeet_sum l; rw [inter_comm] at h1; omega

end Frame137

end Order12.Deficit20


namespace Order12.Deficit20

lemma Walk.toFun {α : Type*} {E : α → α → Prop} {n : ℕ} {a b : α} (w : Walk E n a b) :
    ∃ f : Fin (n + 1) → α, f 0 = a ∧ f ⟨n, Nat.lt_succ_self n⟩ = b ∧
      ∀ (i : Fin n), E (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction w with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | @cons k x y z hxy w' ih =>
    obtain ⟨f, hf0, hfk, hfstep⟩ := ih
    refine ⟨fun i => if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩, by simp, ?_, ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      exact hfk
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self]
        have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, hf0]; exact hxy
      · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hi' : i.val - 1 < k := by omega
        have hstep := hfstep ⟨i.val - 1, hi'⟩
        have heq : (⟨i.val - 1 + 1, Nat.succ_lt_succ hi'⟩ : Fin (k + 1)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [heq] at hstep; exact hstep

/- ## Step 1: Generic separating vector avoiding a finite set of nonzero vectors -/

end Order12.Deficit20

namespace Order12.Deficit20Roots

open Finset Order12.Deficit20

lemma exists_dot_ne_zero {P : Type*} [Fintype P] (S : Finset (P → ℝ))
    (hne : ∀ v ∈ S, v ≠ 0) :
    ∃ h : P → ℝ, ∀ v ∈ S, dot h v ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨h, hh⟩ := ih (fun v hv => hne v (mem_insert_of_mem hv))
    by_cases ha : dot h a ≠ 0
    · refine ⟨h, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hvs
      · exact ha
      · exact hh v hvs
    · push Not at ha
      have ha_pos : 0 < dot a a :=
        lt_of_le_of_ne (dot_self_nonneg a) (Ne.symm fun h0 => hne a (mem_insert_self a s) (dot_self_eq_zero.mp h0))
      let ratio : (P → ℝ) → ℝ := fun v => |dot h v| / (|dot a v| + 1)
      have hratio_pos : ∀ v ∈ s, 0 < ratio v := fun v hv =>
        div_pos (abs_pos.mpr (hh v hv)) (by positivity)
      let ε : ℝ := if hs : s.Nonempty then (s.image ratio).min' (hs.image ratio) / 2 else 1
      have hε_pos : 0 < ε := by
        dsimp [ε]; split_ifs with hs
        · obtain ⟨v, hv, hrv⟩ := mem_image.mp (Finset.min'_mem (s.image ratio) (hs.image ratio))
          rw [← hrv]; linarith [hratio_pos v hv]
        · norm_num
      refine ⟨h + ε • a, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hvs
      · rw [dot_add_left, dot_smul_left, ha, zero_add]
        exact mul_ne_zero (ne_of_gt hε_pos) (ne_of_gt ha_pos)
      · rw [dot_add_left, dot_smul_left]
        have hs : s.Nonempty := ⟨v, hvs⟩
        have hε_le : ε ≤ ratio v / 2 := by
          dsimp [ε]; rw [dif_pos hs]
          linarith [Finset.min'_le (s.image ratio) (ratio v) (mem_image_of_mem ratio hvs)]
        have hlt : |ε * dot a v| < |dot h v| := by
          rw [abs_mul, abs_of_pos hε_pos]
          have hden : 0 < |dot a v| + 1 := by positivity
          have h1 : ε * |dot a v| ≤ (ratio v / 2) * |dot a v| :=
            mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
          have h2 : ratio v * |dot a v| < |dot h v| := by
            dsimp [ratio]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith [abs_pos.mpr (hh v hvs)]
          have h3 : 0 < |dot h v| := abs_pos.mpr (hh v hvs)
          nlinarith
        intro h0
        have heq : dot h v = -(ε * dot a v) := by linarith
        rw [heq, abs_neg] at hlt; exact lt_irrefl _ hlt

/- ## Step 2: Finite root system and connected simple (obtuse) basis -/

section SimpleBasis

variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

lemma int_span_dot_int
    (u : R → P → ℝ) (hint : ∀ p q, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ)) (c d : R → ℤ) :
    ∃ k : ℤ, dot (∑ p, (c p : ℝ) • u p) (∑ q, (d q : ℝ) • u q) = (k : ℝ) := by
  classical
  let g : R → R → ℤ := fun p q => (hint p q).choose
  have hg : ∀ p q, dot (u p) (u q) = (g p q : ℝ) := fun p q => (hint p q).choose_spec
  refine ⟨∑ p : R, ∑ q : R, c p * d q * g p q, ?_⟩
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hg]
  push_cast; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

lemma int_span_norm_even
    (u : R → P → ℝ) (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hint : ∀ p q, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ)) (c : R → ℤ) :
    ∃ m : ℤ, dot (∑ p, (c p : ℝ) • u p) (∑ p, (c p : ℝ) • u p) = (2 * m : ℝ) := by
  classical
  let g : R → R → ℤ := fun p q => (hint p q).choose
  have hg : ∀ p q, dot (u p) (u q) = (g p q : ℝ) := fun p q => (hint p q).choose_spec
  have hgsym : ∀ p q, g p q = g q p := fun p q => by
    have : (g p q : ℝ) = (g q p : ℝ) := by rw [← hg, ← hg, dot_comm]
    exact_mod_cast this
  have hgdiag : ∀ p, g p p = 2 := fun p => by
    have : (g p p : ℝ) = 2 := by rw [← hg, hnorm p]
    exact_mod_cast this
  have heven : ∀ s : Finset R, ∃ m : ℤ, ∑ p ∈ s, ∑ q ∈ s, c p * c q * g p q = 2 * m := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a s has ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + c a * c a + ∑ q ∈ s, c a * c q * g a q, ?_⟩
      rw [sum_insert has]; simp_rw [sum_insert has]
      rw [sum_add_distrib, hm, hgdiag a]
      have hsym_sum : ∑ p ∈ s, c p * c a * g p a = ∑ q ∈ s, c a * c q * g a q :=
        sum_congr rfl fun q _ => by rw [hgsym q a]; ring
      rw [hsym_sum]; ring
  obtain ⟨m, hm⟩ := heven univ
  refine ⟨m, ?_⟩
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hg]
  have : (∑ p : R, ∑ q : R, (c p : ℝ) * ((c q : ℝ) * (g p q : ℝ))) =
      ((∑ p : R, ∑ q : R, c p * c q * g p q : ℤ) : ℝ) := by
    push_cast; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [this, hm]; push_cast; ring

theorem exists_connected_simple_basis
    (u : R → P → ℝ) (adj : R → R → Prop)
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (hconnR : ∀ p q : R, ∃ m, Walk adj m p q) :
    ∃ (m : ℕ) (α : Fin m → P → ℝ),
      LinearIndependent ℝ α ∧
      (∀ i, dot (α i) (α i) = 2) ∧
      (∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1) ∧
      (∀ p : R, ∃ c : Fin m → ℤ, u p = ∑ i : Fin m, (c i : ℝ) • α i) ∧
      (∀ i : Fin m, α i ∈ Submodule.span ℝ (Set.range u)) ∧
      (∀ i j : Fin m, ∃ k, Walk (fun a b : Fin m => a ≠ b ∧ dot (α a) (α b) = -1) k i j) := by
  classical
  have hint_u : ∀ p q : R, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ) := fun p q => by
    by_cases e : p = q
    · subst e; exact ⟨2, by rw [hnorm p]; norm_num⟩
    · rcases hgram p q e with h0 | h1
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨1, by simpa using h1⟩
  let Lset : Set (P → ℝ) := {v | ∃ c : R → ℤ, v = ∑ p, (c p : ℝ) • u p}
  let PhiSet : Set (P → ℝ) := {v ∈ Lset | dot v v = 2}
  have hPhi_dot_bound : ∀ v ∈ PhiSet, ∀ p : R,
      ∃ k : ℤ, dot v (u p) = (k : ℝ) ∧ -2 ≤ k ∧ k ≤ 2 := by
    rintro v ⟨⟨c, rfl⟩, hv2⟩ p
    obtain ⟨k, hk⟩ := int_span_dot_int u hint_u c (fun q => if q = p then 1 else 0)
    have hsum : ∑ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = u p := by
      have : ∀ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    rw [hsum] at hk
    have hsq := dot_sq_le (∑ q, (c q : ℝ) • u q) (u p)
    rw [hv2, hnorm p, hk] at hsq
    have hkz : k * k ≤ 4 := by
      have : ((k * k : ℤ) : ℝ) ≤ 4 := by push_cast; nlinarith
      exact_mod_cast this
    refine ⟨k, hk, ?_, ?_⟩ <;> nlinarith
  have hPhi_finite : PhiSet.Finite := by
    let φ : PhiSet → (R → Fin 5) := fun v p =>
      let k := (hPhi_dot_bound v.1 v.2 p).choose
      let hk := (hPhi_dot_bound v.1 v.2 p).choose_spec.2
      ⟨(k + 2).toNat, by omega⟩
    have hφ_inj : Function.Injective φ := by
      intro v1 v2 heq
      apply Subtype.ext
      have hdot_eq : ∀ p : R, dot (v1.1 - v2.1) (u p) = 0 := by
        intro p
        have hp := congrArg Fin.val (congrFun heq p)
        dsimp [φ] at hp
        set k1 := (hPhi_dot_bound v1.1 v1.2 p).choose
        set k2 := (hPhi_dot_bound v2.1 v2.2 p).choose
        have hk1 := (hPhi_dot_bound v1.1 v1.2 p).choose_spec
        have hk2 := (hPhi_dot_bound v2.1 v2.2 p).choose_spec
        have hk_eq : k1 = k2 := by omega
        have h1 : dot v1.1 (u p) = (k1 : ℝ) := hk1.1
        have h2 : dot v2.1 (u p) = (k2 : ℝ) := hk2.1
        rw [dot_sub_left, h1, h2, hk_eq, sub_self]
      obtain ⟨⟨c1, hc1⟩, _⟩ := v1.2
      obtain ⟨⟨c2, hc2⟩, _⟩ := v2.2
      have hdiff_eq : v1.1 - v2.1 = ∑ p, ((c1 p - c2 p : ℤ) : ℝ) • u p := by
        rw [hc1, hc2, ← sum_sub_distrib]
        exact sum_congr rfl fun p _ => by push_cast; rw [sub_smul]
      have hself0 : dot (v1.1 - v2.1) (v1.1 - v2.1) = 0 := by
        conv_lhs => rw [hdiff_eq]
        rw [dot_sum_right]
        exact sum_eq_zero fun p _ => by
          rw [dot_smul_right, ← hdiff_eq, hdot_eq p, mul_zero]
      exact sub_eq_zero.mp (dot_self_eq_zero.mp hself0)
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)
  let Phi : Finset (P → ℝ) := hPhi_finite.toFinset
  have hmem_Phi : ∀ v, v ∈ Phi ↔ v ∈ PhiSet := fun v => Set.Finite.mem_toFinset hPhi_finite
  have hPhi_ne0 : ∀ v ∈ Phi, v ≠ 0 := fun v hv h0 => by
    have h2 := ((hmem_Phi v).mp hv).2; rw [h0, dot_zero_left] at h2; norm_num at h2
  obtain ⟨h, hh⟩ := exists_dot_ne_zero Phi hPhi_ne0
  let PhiPos : Finset (P → ℝ) := Phi.filter fun v => 0 < dot h v
  let Delta : Finset (P → ℝ) := PhiPos.filter fun v => ∀ a ∈ PhiPos, ∀ b ∈ PhiPos, v ≠ a + b
  have hPhi_dot_Phi : ∀ a ∈ Phi, ∀ b ∈ Phi, ∃ k : ℤ, dot a b = (k : ℝ) ∧ -2 ≤ k ∧ k ≤ 2 := by
    intro a ha b hb
    obtain ⟨⟨ca, rfl⟩, ha2⟩ := (hmem_Phi a).mp ha
    obtain ⟨⟨cb, rfl⟩, hb2⟩ := (hmem_Phi b).mp hb
    obtain ⟨k, hk⟩ := int_span_dot_int u hint_u ca cb
    have hsq := dot_sq_le (∑ p, (ca p : ℝ) • u p) (∑ q, (cb q : ℝ) • u q)
    rw [ha2, hb2, hk] at hsq
    have hkz : k * k ≤ 4 := by
      have : ((k * k : ℤ) : ℝ) ≤ 4 := by push_cast; nlinarith
      exact_mod_cast this
    refine ⟨k, hk, ?_, ?_⟩ <;> nlinarith
  have hPhi_sub : ∀ a ∈ Phi, ∀ b ∈ Phi, dot a b = 1 → a - b ∈ Phi := by
    intro a ha b hb h1; rw [hmem_Phi]
    obtain ⟨⟨ca, rfl⟩, ha2⟩ := (hmem_Phi a).mp ha
    obtain ⟨⟨cb, rfl⟩, hb2⟩ := (hmem_Phi b).mp hb
    refine ⟨⟨fun p => ca p - cb p, ?_⟩, ?_⟩
    · rw [← sum_sub_distrib]; exact sum_congr rfl fun p _ => by push_cast; rw [sub_smul]
    · rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm (∑ q, (cb q : ℝ) • u q),
        ha2, hb2, h1]; ring
  have hDelta_obtuse : ∀ a ∈ Delta, ∀ b ∈ Delta, a ≠ b → dot a b = 0 ∨ dot a b = -1 := by
    intro a ha b hb hab
    have haP : a ∈ PhiPos := (mem_filter.mp ha).1
    have hbP : b ∈ PhiPos := (mem_filter.mp hb).1
    have haPhi : a ∈ Phi := (mem_filter.mp haP).1
    have hbPhi : b ∈ Phi := (mem_filter.mp hbP).1
    have ha_pos : 0 < dot h a := (mem_filter.mp haP).2
    have hb_pos : 0 < dot h b := (mem_filter.mp hbP).2
    have ha2 : dot a a = 2 := ((hmem_Phi a).mp haPhi).2
    have hb2 : dot b b = 2 := ((hmem_Phi b).mp hbPhi).2
    obtain ⟨k, hk, hklo, hkhi⟩ := hPhi_dot_Phi a haPhi b hbPhi
    have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h0 : dot (a + b) (a + b) = 0 := by
        rw [dot_add_left, dot_add_right, dot_add_right, dot_comm b a, ha2, hb2, hk]; norm_num
      have hab0 : a + b = 0 := dot_self_eq_zero.mp h0
      have hd0 : dot h (a + b) = 0 := by rw [hab0, dot_zero_right]
      rw [dot_add_right] at hd0; linarith
    · exact Or.inr (by simpa using hk)
    · exact Or.inl (by simpa using hk)
    · exfalso
      have h1 : dot a b = 1 := by simpa using hk
      have hab_mem : a - b ∈ Phi := hPhi_sub a haPhi b hbPhi h1
      have hba_mem : b - a ∈ Phi := hPhi_sub b hbPhi a haPhi (by rw [dot_comm]; exact h1)
      have hne0 := hh (a - b) hab_mem; rw [dot_sub_right] at hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact (mem_filter.mp hb).2 a haP (b - a) (mem_filter.mpr ⟨hba_mem, by rw [dot_sub_right]; linarith⟩) (by abel)
      · exact (mem_filter.mp ha).2 b hbP (a - b) (mem_filter.mpr ⟨hab_mem, by rw [dot_sub_right]; linarith⟩) (by abel)
    · exfalso
      have h0 : dot (a - b) (a - b) = 0 := by
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm b a, ha2, hb2, hk]; norm_num
      exact hab (sub_eq_zero.mp (dot_self_eq_zero.mp h0))
  let m := Delta.card
  let e : Fin m ≃ {v // v ∈ Delta} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let α : Fin m → P → ℝ := fun i => (e i).1
  have hα_mem : ∀ i, α i ∈ Delta := fun i => (e i).2
  have hα_inj : Function.Injective α := fun i j hij => e.injective (Subtype.ext hij)
  have hα_norm : ∀ i, dot (α i) (α i) = 2 := fun i =>
    ((hmem_Phi (α i)).mp (mem_filter.mp (mem_filter.mp (hα_mem i)).1).1).2
  have hα_obtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1 := fun i j hij =>
    hDelta_obtuse (α i) (hα_mem i) (α j) (hα_mem j) (fun heq => hij (hα_inj heq))
  have hα_hpos : ∀ i, 0 < dot h (α i) := fun i => (mem_filter.mp (mem_filter.mp (hα_mem i)).1).2
  have hα_li : LinearIndependent ℝ α := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let Pos := univ.filter fun i : Fin m => 0 < c i
    let Neg := univ.filter fun i : Fin m => c i < 0
    let wP : P → ℝ := ∑ i ∈ Pos, c i • α i
    let wN : P → ℝ := ∑ j ∈ Neg, (-c j) • α j
    have hw_eq : wP = wN := by
      have hsplit : ∑ i : Fin m, c i • α i = wP - wN := by
        have hpart : ∀ i : Fin m, c i • α i =
            (if 0 < c i then c i • α i else 0) - (if c i < 0 then (-c i) • α i else 0) := by
          intro i; rcases lt_trichotomy (c i) 0 with hlt | heq | hgt
          · rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt]; simp [neg_smul]
          · simp [heq]
          · rw [if_pos hgt, if_neg (not_lt.mpr (le_of_lt hgt))]; simp
        rw [sum_congr rfl fun i _ => hpart i, sum_sub_distrib, ← sum_filter, ← sum_filter]
      rw [hsplit] at hc; exact sub_eq_zero.mp hc
    have hdot_le0 : dot wP wN ≤ 0 := by
      dsimp [wP, wN]; rw [dot_sum_left]
      apply sum_nonpos; intro i hi; rw [dot_sum_right]
      apply sum_nonpos; intro j hj; rw [dot_smul_left, dot_smul_right]
      have hci : 0 < c i := (mem_filter.mp hi).2
      have hcj : 0 < -c j := by have := (mem_filter.mp hj).2; linarith
      have hij : i ≠ j := by rintro rfl; linarith
      have hle0 : dot (α i) (α j) ≤ 0 := by rcases hα_obtuse i j hij with h0 | h1 <;> linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hci) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcj) hle0)
    have hwP0 : wP = 0 := by
      apply dot_self_eq_zero.mp
      have hnn := dot_self_nonneg wP
      have h1 : dot wP wP = dot wP wN := by conv_rhs => rw [← hw_eq]
      linarith
    have hwN0 : wN = 0 := hw_eq.symm.trans hwP0
    have hPos_empty : Pos = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro i hi
      have hsum0 : dot h wP = 0 := by rw [hwP0, dot_zero_right]
      dsimp [wP] at hsum0; rw [dot_sum_right] at hsum0
      have hpos_i : 0 < dot h (c i • α i) := by rw [dot_smul_right]; exact mul_pos (mem_filter.mp hi).2 (hα_hpos i)
      have hge := Finset.single_le_sum (f := fun j => dot h (c j • α j))
        (fun j hj => by rw [dot_smul_right]; exact le_of_lt (mul_pos (mem_filter.mp hj).2 (hα_hpos j))) hi
      linarith
    have hNeg_empty : Neg = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro j hj
      have hsum0 : dot h wN = 0 := by rw [hwN0, dot_zero_right]
      dsimp [wN] at hsum0; rw [dot_sum_right] at hsum0
      have hpos_j : 0 < dot h ((-c j) • α j) := by rw [dot_smul_right]; exact mul_pos (by have := (mem_filter.mp hj).2; linarith) (hα_hpos j)
      have hge := Finset.single_le_sum (f := fun k => dot h ((-c k) • α k))
        (fun k hk => by rw [dot_smul_right]; exact le_of_lt (mul_pos (by have := (mem_filter.mp hk).2; linarith) (hα_hpos k))) hj
      linarith
    intro i
    have h1 : ¬ 0 < c i := fun hp => by have : i ∈ Pos := mem_filter.mpr ⟨mem_univ _, hp⟩; rw [hPos_empty] at this; exact notMem_empty i this
    have h2 : ¬ c i < 0 := fun hn => by have : i ∈ Neg := mem_filter.mpr ⟨mem_univ _, hn⟩; rw [hNeg_empty] at this; exact notMem_empty i this
    linarith
  have hPhiPos_span : ∀ n : ℕ, ∀ v ∈ PhiPos, (PhiPos.filter fun w => dot h w < dot h v).card ≤ n →
      ∃ c : Fin m → ℤ, v = ∑ i : Fin m, (c i : ℝ) • α i := by
    intro n; induction n with
    | zero =>
      intro v hv hcard0
      have hvD : v ∈ Delta := by
        refine mem_filter.mpr ⟨hv, fun a ha b hb hveq => ?_⟩
        have hlt : dot h a < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp hb).2]
        have hpos : 0 < (PhiPos.filter fun w => dot h w < dot h v).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hlt⟩⟩
        omega
      let i0 := e.symm ⟨v, hvD⟩
      refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
      have hαi0 : α i0 = v := by simp [α, i0]
      have hterm : ∀ i : Fin m, ((if i = i0 then (1 : ℤ) else 0 : ℤ) : ℝ) • α i =
          if i = i0 then α i0 else 0 := fun i => by by_cases h : i = i0 <;> simp [h]
      simp_rw [hterm]; simp [hαi0]
    | succ n ih =>
      intro v hv hcard
      by_cases hvD : v ∈ Delta
      · let i0 := e.symm ⟨v, hvD⟩
        refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
        have hαi0 : α i0 = v := by simp [α, i0]
        have hterm : ∀ i : Fin m, ((if i = i0 then (1 : ℤ) else 0 : ℤ) : ℝ) • α i =
            if i = i0 then α i0 else 0 := fun i => by by_cases h : i = i0 <;> simp [h]
        simp_rw [hterm]; simp [hαi0]
      · simp only [Delta, mem_filter, hv, true_and, not_forall, Classical.not_not] at hvD
        obtain ⟨a, ha, b, hb, hveq⟩ := hvD
        have ha_lt : dot h a < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp hb).2]
        have hb_lt : dot h b < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp ha).2]
        have hsub_a : (PhiPos.filter fun w => dot h w < dot h a) ⊂ (PhiPos.filter fun w => dot h w < dot h v) :=
          (Finset.ssubset_iff_of_subset fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 ha_lt⟩).mpr
            ⟨a, mem_filter.mpr ⟨ha, ha_lt⟩, by simp⟩
        have hsub_b : (PhiPos.filter fun w => dot h w < dot h b) ⊂ (PhiPos.filter fun w => dot h w < dot h v) :=
          (Finset.ssubset_iff_of_subset fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 hb_lt⟩).mpr
            ⟨b, mem_filter.mpr ⟨hb, hb_lt⟩, by simp⟩
        obtain ⟨ca, hca⟩ := ih a ha (by have := card_lt_card hsub_a; omega)
        obtain ⟨cb, hcb⟩ := ih b hb (by have := card_lt_card hsub_b; omega)
        refine ⟨fun i => ca i + cb i, ?_⟩
        rw [hveq, hca, hcb, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  have hu_span : ∀ p : R, ∃ c : Fin m → ℤ, u p = ∑ i : Fin m, (c i : ℝ) • α i := by
    intro p
    have hup_Phi : u p ∈ Phi := by
      rw [hmem_Phi]; refine ⟨⟨fun q => if q = p then 1 else 0, ?_⟩, hnorm p⟩
      have : ∀ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    have hneg_Phi : -u p ∈ Phi := by
      rw [hmem_Phi]; refine ⟨⟨fun q => if q = p then -1 else 0, ?_⟩, by rw [dot_neg_left, dot_neg_right, neg_neg, hnorm p]⟩
      have : ∀ q : R, ((if q = p then (-1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then -u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    have hne0 := hh (u p) hup_Phi
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hpos : -u p ∈ PhiPos := mem_filter.mpr ⟨hneg_Phi, by rw [dot_neg_right]; linarith⟩
      obtain ⟨c, hc⟩ := hPhiPos_span PhiPos.card (-u p) hpos (card_le_card (filter_subset _ _))
      refine ⟨fun i => -c i, ?_⟩
      have : u p = -(-u p) := by abel
      rw [this, hc, ← Finset.sum_neg_distrib]
      exact sum_congr rfl fun i _ => by push_cast; rw [neg_smul]
    · exact hPhiPos_span PhiPos.card (u p) (mem_filter.mpr ⟨hup_Phi, hgt⟩) (card_le_card (filter_subset _ _))
  have hα_in_span : ∀ i : Fin m, α i ∈ Submodule.span ℝ (Set.range u) := by
    intro i
    obtain ⟨⟨c, hc⟩, _⟩ := (hmem_Phi (α i)).mp (mem_filter.mp (mem_filter.mp (hα_mem i)).1).1
    rw [hc]; exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let adjD : Fin m → Fin m → Prop := fun i j => i ≠ j ∧ dot (α i) (α j) = -1
  have hconnD : ∀ i j : Fin m, ∃ k, Walk adjD k i j := by
    intro i0 j0
    by_contra hnot
    let C1 : Finset (Fin m) := univ.filter fun x => ∃ k, Walk adjD k i0 x
    let C2 : Finset (Fin m) := univ \ C1
    have hi0C1 : i0 ∈ C1 := mem_filter.mpr ⟨mem_univ _, 0, Walk.nil _⟩
    have hj0C2 : j0 ∈ C2 := mem_sdiff.mpr ⟨mem_univ _, fun h => hnot (mem_filter.mp h).2⟩
    have hcl1 : ∀ a ∈ C1, ∀ b, adjD a b → b ∈ C1 := fun a ha b hab => by
      obtain ⟨k, wk⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, k + 1, wk.append (Walk.cons hab (Walk.nil _))⟩
    have horth12 : ∀ a ∈ C1, ∀ b ∈ C2, dot (α a) (α b) = 0 := by
      intro a ha b hb
      have hab : a ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
      rcases hα_obtuse a b hab with h0 | h1
      · exact h0
      · exfalso; exact (mem_sdiff.mp hb).2 (hcl1 a ha b ⟨hab, h1⟩)
    have hint_α : ∀ a b : Fin m, ∃ k : ℤ, dot (α a) (α b) = (k : ℝ) := fun a b => by
      by_cases e : a = b
      · subst e; exact ⟨2, by rw [hα_norm a]; norm_num⟩
      · rcases hα_obtuse a b e with h0 | h1
        · exact ⟨0, by simpa using h0⟩
        · exact ⟨-1, by simpa using h1⟩
    let inC1 : (P → ℝ) → Prop := fun v => ∃ c : Fin m → ℤ, v = ∑ a ∈ C1, (c a : ℝ) • α a
    let inC2 : (P → ℝ) → Prop := fun v => ∃ c : Fin m → ℤ, v = ∑ b ∈ C2, (c b : ℝ) • α b
    have hdot_C1_C2 : ∀ v1 v2, inC1 v1 → inC2 v2 → dot v1 v2 = 0 := by
      rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
      rw [dot_sum_left]; exact sum_eq_zero fun a ha => by
        rw [dot_sum_right]; exact sum_eq_zero fun b hb => by
          rw [dot_smul_left, dot_smul_right, horth12 a ha b hb, mul_zero, mul_zero]
    have hsplit_u : ∀ p : R, inC1 (u p) ∨ inC2 (u p) := by
      intro p
      obtain ⟨c, hc⟩ := hu_span p
      let v1 : P → ℝ := ∑ a ∈ C1, (c a : ℝ) • α a
      let v2 : P → ℝ := ∑ b ∈ C2, (c b : ℝ) • α b
      have hup_eq : u p = v1 + v2 := by
        rw [hc]; dsimp [v1, v2]
        have hunion : (univ : Finset (Fin m)) = C1 ∪ C2 := by ext x; simp [C2]
        rw [hunion, sum_union disjoint_sdiff_self_right]
      have hdot12 : dot v1 v2 = 0 := hdot_C1_C2 v1 v2 ⟨c, rfl⟩ ⟨c, rfl⟩
      have hnorm_sum : dot v1 v1 + dot v2 v2 = 2 := by
        have h2 := hnorm p
        rw [hup_eq, dot_add_left, dot_add_right, dot_add_right, dot_comm v2 v1, hdot12] at h2
        linarith
      obtain ⟨m1, hm1⟩ := int_span_norm_even α hα_norm hint_α (fun i => if i ∈ C1 then c i else 0)
      obtain ⟨m2, hm2⟩ := int_span_norm_even α hα_norm hint_α (fun i => if i ∈ C2 then c i else 0)
      have hv1_eq : v1 = ∑ i : Fin m, ((if i ∈ C1 then c i else 0 : ℤ) : ℝ) • α i := by
        dsimp [v1]
        have : ∀ i : Fin m, ((if i ∈ C1 then c i else 0 : ℤ) : ℝ) • α i =
            if i ∈ C1 then (c i : ℝ) • α i else 0 := fun i => by by_cases h : i ∈ C1 <;> simp [h]
        simp_rw [this]; rw [← sum_filter]; congr 1; ext i; simp
      have hv2_eq : v2 = ∑ i : Fin m, ((if i ∈ C2 then c i else 0 : ℤ) : ℝ) • α i := by
        dsimp [v2]
        have : ∀ i : Fin m, ((if i ∈ C2 then c i else 0 : ℤ) : ℝ) • α i =
            if i ∈ C2 then (c i : ℝ) • α i else 0 := fun i => by by_cases h : i ∈ C2 <;> simp [h]
        simp_rw [this]; rw [← sum_filter]; congr 1; ext i; simp
      rw [← hv1_eq] at hm1; rw [← hv2_eq] at hm2
      have hm1_nn : 0 ≤ m1 := by
        have hnn := dot_self_nonneg v1; rw [hm1] at hnn
        have : (0 : ℝ) ≤ (2 * m1 : ℤ) := by exact_mod_cast hnn
        have : (0 : ℤ) ≤ 2 * m1 := by exact_mod_cast this
        omega
      have hm2_nn : 0 ≤ m2 := by
        have hnn := dot_self_nonneg v2; rw [hm2] at hnn
        have : (0 : ℝ) ≤ (2 * m2 : ℤ) := by exact_mod_cast hnn
        have : (0 : ℤ) ≤ 2 * m2 := by exact_mod_cast this
        omega
      have hsum_m : m1 + m2 = 1 := by
        rw [hm1, hm2] at hnorm_sum
        have : ((2 * (m1 + m2) : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by push_cast; linarith
        have : 2 * (m1 + m2) = 2 := by exact_mod_cast this
        omega
      have hm_cases : m2 = 0 ∨ m1 = 0 := by omega
      rcases hm_cases with rfl | rfl
      · left; have hv20 : v2 = 0 := dot_self_eq_zero.mp (by rw [hm2]; norm_num)
        exact ⟨c, by rw [hup_eq, hv20, add_zero]⟩
      · right; have hv10 : v1 = 0 := dot_self_eq_zero.mp (by rw [hm1]; norm_num)
        exact ⟨c, by rw [hup_eq, hv10, zero_add]⟩
    have hall_or : (∀ p : R, inC1 (u p)) ∨ (∀ p : R, inC2 (u p)) := by
      by_cases hneR : Nonempty R
      · obtain ⟨p0⟩ := hneR
        rcases hsplit_u p0 with h1 | h2
        · left; intro q; obtain ⟨k, wk⟩ := hconnR p0 q
          have hstep : ∀ {n : ℕ} {x y : R}, Walk adj n x y → inC1 (u x) → inC1 (u y) := by
            intro n x y w hx; induction w with
            | nil _ => exact hx
            | @cons t x1 x2 x3 h12 _ ih =>
              apply ih
              rcases hsplit_u x2 with hx2 | hx2
              · exact hx2
              · exfalso
                have hd0 := hdot_C1_C2 (u x1) (u x2) hx hx2
                have h1 := ((hadj x1 x2).mp h12).2; linarith
          exact hstep wk h1
        · right; intro q; obtain ⟨k, wk⟩ := hconnR p0 q
          have hstep : ∀ {n : ℕ} {x y : R}, Walk adj n x y → inC2 (u x) → inC2 (u y) := by
            intro n x y w hx; induction w with
            | nil _ => exact hx
            | @cons t x1 x2 x3 h12 _ ih =>
              apply ih
              rcases hsplit_u x2 with hx2 | hx2
              · exfalso
                have hd0 := hdot_C1_C2 (u x2) (u x1) hx2 hx
                rw [dot_comm] at hd0
                have h1 := ((hadj x1 x2).mp h12).2; linarith
              · exact hx2
          exact hstep wk h2
      · left; intro p; exact False.elim (hneR ⟨p⟩)
    rcases hall_or with hC1 | hC2
    · have h0 : dot (α j0) (α j0) = 0 := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hα_in_span j0)
        conv_lhs => arg 1; rw [← hc]
        rw [dot_sum_left]
        refine sum_eq_zero fun p _ => ?_
        rw [dot_smul_left]
        have hdot0 : dot (u p) (α j0) = 0 := by
          obtain ⟨cp, hcp⟩ := hC1 p; rw [hcp, dot_sum_left]
          exact sum_eq_zero fun a ha => by rw [dot_smul_left, horth12 a ha j0 hj0C2, mul_zero]
        rw [hdot0, mul_zero]
      linarith [hα_norm j0]
    · have h0 : dot (α i0) (α i0) = 0 := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hα_in_span i0)
        conv_lhs => arg 1; rw [← hc]
        rw [dot_sum_left]
        refine sum_eq_zero fun p _ => ?_
        rw [dot_smul_left]
        have hdot0 : dot (u p) (α i0) = 0 := by
          obtain ⟨cp, hcp⟩ := hC2 p; rw [hcp, dot_sum_left]
          exact sum_eq_zero fun b hb => by rw [dot_smul_left, dot_comm, horth12 i0 hi0C1 b hb, mul_zero]
        rw [hdot0, mul_zero]
      linarith [hα_norm i0]
  exact ⟨m, α, hα_li, hα_norm, hα_obtuse, hu_span, hα_in_span, hconnD⟩

end SimpleBasis

/- ## Step 3: Positive-definite connected Dynkin diagram classification (m >= 12 => A_m or D_m) -/

section ADEClassify

variable {P : Type*} [Fintype P] {m : ℕ}

/-- Key quadratic positivity lemma: if `c : Fin m → ℝ` is nonzero, then `dot (∑ c_i α_i) (∑ c_i α_i) > 0`.
Furthermore, if `c ≥ 0` everywhere, then any pair `i ≠ j` with `adj i j` contributes `-c_i c_j`,
and all other pairs contribute `≤ 0`. -/
private lemma pos_of_nonzero_comb (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (c : Fin m → ℝ) (hne : ∃ i, c i ≠ 0) :
    0 < dot (∑ i : Fin m, c i • α i) (∑ i : Fin m, c i • α i) := by
  have hne0 : ∑ i : Fin m, c i • α i ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hne
    exact hi ((Fintype.linearIndependent_iff.mp hli) c h0 i)
  exact lt_of_le_of_ne (dot_self_nonneg _) (Ne.symm fun h => hne0 (dot_self_eq_zero.mp h))

/-- Upper bound for `dot (∑_{i ∈ S} c i • α i)` using only a chosen subset `E` of ordered adjacent pairs
(actually unordered pairs via `c_i c_j * (-1)`): if `c ≥ 0` on all of `Fin m`, and `E_pairs ⊆ Finset (Fin m × Fin m)`
consists of pairs `(a, b)` with `a ≠ b` and `dot (α a) (α b) = -1`, then
`dot (∑ c_i α_i) ≤ 2 * ∑ c_i^2 - ∑_{(a,b) ∈ E_pairs} c_a * c_b`. -/
private lemma dot_comb_le_of_edges (α : Fin m → P → ℝ)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (c : Fin m → ℝ) (hc_nn : ∀ i, 0 ≤ c i)
    (Ep : Finset (Fin m × Fin m))
    (hEp : ∀ p ∈ Ep, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1) :
    dot (∑ i : Fin m, c i • α i) (∑ i : Fin m, c i • α i) ≤
      2 * ∑ i : Fin m, c i * c i - ∑ p ∈ Ep, c p.1 * c p.2 := by
  classical
  rw [dot_sum_left]
  simp_rw [dot_sum_right, dot_smul_left, dot_smul_right]
  have hfull : (∑ i : Fin m, ∑ j : Fin m, c i * (c j * dot (α i) (α j))) =
      ∑ p : Fin m × Fin m, c p.1 * c p.2 * dot (α p.1) (α p.2) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hfull]
  let Diag : Finset (Fin m × Fin m) := univ.filter fun p => p.1 = p.2
  have hdisj : Disjoint Diag Ep := Finset.disjoint_left.mpr fun p h1 h2 =>
    (hEp p h2).1 (mem_filter.mp h1).2
  have hrest_nonpos : ∀ p ∈ (univ : Finset (Fin m × Fin m)) \ (Diag ∪ Ep),
      c p.1 * c p.2 * dot (α p.1) (α p.2) ≤ 0 := by
    intro p hp
    have hnotD : p.1 ≠ p.2 := fun e => (mem_sdiff.mp hp).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    have hd_le0 : dot (α p.1) (α p.2) ≤ 0 := by rcases hobtuse p.1 p.2 hnotD with h0 | h1 <;> linarith
    have hcc : 0 ≤ c p.1 * c p.2 := mul_nonneg (hc_nn p.1) (hc_nn p.2)
    nlinarith
  have hsplit := Finset.sum_sdiff (subset_univ (Diag ∪ Ep))
    (f := fun p : Fin m × Fin m => c p.1 * c p.2 * dot (α p.1) (α p.2))
  have hle_union : ∑ p : Fin m × Fin m, c p.1 * c p.2 * dot (α p.1) (α p.2) ≤
      ∑ p ∈ Diag ∪ Ep, c p.1 * c p.2 * dot (α p.1) (α p.2) := by
    have hsum_rest : ∑ p ∈ univ \ (Diag ∪ Ep), c p.1 * c p.2 * dot (α p.1) (α p.2) ≤ 0 :=
      sum_nonpos hrest_nonpos
    linarith
  rw [sum_union hdisj] at hle_union
  have hDiag_eq : ∑ p ∈ Diag, c p.1 * c p.2 * dot (α p.1) (α p.2) = 2 * ∑ i : Fin m, c i * c i := by
    rw [mul_sum]
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
      (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 e => by
        have e1 : a1 = b1 := (mem_filter.mp h1).2
        have e2 : a2 = b2 := (mem_filter.mp h2).2
        dsimp at e
        exact Prod.ext e (by rw [← e1, ← e2, e]))
      (fun i _ => ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
      (fun ⟨a, b⟩ h => by
        have e : a = b := (mem_filter.mp h).2
        subst e; rw [hnorm a]; ring)
  have hEp_eq : ∑ p ∈ Ep, c p.1 * c p.2 * dot (α p.1) (α p.2) = -(∑ p ∈ Ep, c p.1 * c p.2) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun p hp => by rw [(hEp p hp).2]; ring
  rw [hDiag_eq, hEp_eq] at hle_union
  linarith

/-- Symmetric helper: given a finite set of distinct vertices `S` with weights `w : Fin m → ℝ` (`≥ 0`, nonzero)
and an undirected edge list `L` (each `(a, b) ∈ L` has `a ≠ b`, `dot (α a) (α b) = -1`, and unordered pairs distinct),
if `2 * ∑ w_i^2 ≤ 2 * ∑_{(a,b) ∈ L} w_a w_b`, contradiction! -/
private lemma contra_of_weighted_edges (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (c : Fin m → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_ne : ∃ i, c i ≠ 0)
    (E0 : Finset (Fin m × Fin m))
    (hE0_adj : ∀ p ∈ E0, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1)
    (hE0_asym : ∀ p ∈ E0, (p.2, p.1) ∉ E0)
    (hineq : ∑ i : Fin m, c i * c i ≤ ∑ p ∈ E0, c p.1 * c p.2) :
    False := by
  classical
  let Erev : Finset (Fin m × Fin m) := E0.image fun p => (p.2, p.1)
  have hdisj : Disjoint E0 Erev := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
    exact hE0_asym q hq h1
  let Ep := E0 ∪ Erev
  have hEp : ∀ p ∈ Ep, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1 := by
    intro p hp; rcases mem_union.mp hp with h1 | h2
    · exact hE0_adj p h1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
      exact ⟨(hE0_adj q hq).1.symm, by rw [dot_comm]; exact (hE0_adj q hq).2⟩
  have hsum_Ep : ∑ p ∈ Ep, c p.1 * c p.2 = 2 * ∑ p ∈ E0, c p.1 * c p.2 := by
    rw [sum_union hdisj]
    have hrev : ∑ p ∈ Erev, c p.1 * c p.2 = ∑ p ∈ E0, c p.1 * c p.2 :=
      Finset.sum_image (fun p _ q _ h => by simp at h; exact Prod.ext h.2 h.1) |>.trans
        (sum_congr rfl fun p _ => by ring)
    rw [hrev]; ring
  have hpos := pos_of_nonzero_comb α hli c hc_ne
  have hle := dot_comb_le_of_edges α hnorm hobtuse c hc_nn Ep hEp
  rw [hsum_Ep] at hle
  linarith

/-- Helper: given a simple injective cycle `f : Fin k → Fin m` (`k ≥ 3`) in `adjD`, contradiction! -/
private lemma no_cycle_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    {k : ℕ} (hk : 3 ≤ k) (f : Fin k → Fin m) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, dot (α (f i)) (α (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) = -1) :
    False := by
  classical
  let nxt : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let S : Finset (Fin m) := univ.image f
  let c : Fin m → ℝ := fun v => if v ∈ S then 1 else 0
  let E0 : Finset (Fin m × Fin m) := univ.image fun i : Fin k => (f i, f (nxt i))
  have hnxt_ne : ∀ i : Fin k, i ≠ nxt i := fun i e => by
    have h := congrArg Fin.val e; dsimp [nxt] at h
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h; omega
  have hnxt_no2 : ∀ i j : Fin k, nxt i = j → nxt j = i → False := fun i j h1 h2 => by
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp [nxt] at hv1 hv2
    have hlt1 : i.val < k := i.isLt; have hlt2 : j.val < k := j.isLt
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi] at hv1; rw [Nat.mod_eq_of_lt hj] at hv2; omega
    · rw [Nat.mod_eq_of_lt hi] at hv1
      have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv2; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hj] at hv2; omega
    · have h1' : i.val + 1 = k := by omega
      have h2' : j.val + 1 = k := by omega
      rw [h1', Nat.mod_self] at hv1; omega
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun v => by dsimp [c]; split_ifs <;> norm_num)
    ⟨f ⟨0, by omega⟩, by simp [c, S]⟩ E0 ?_ ?_ ?_
  · intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact ⟨fun e => hnxt_ne i (hinj e), hadj i⟩
  · intro p hp hrev
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hrev
    simp only [Prod.mk.injEq] at hj
    exact hnxt_no2 i j (hinj hj.1.symm) (hinj hj.2)
  · have hScard : S.card = k := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hEcard : E0.card = k := by
      rw [card_image_of_injective _ (fun i j h => hinj (congrArg Prod.fst h)), card_univ, Fintype.card_fin]
    have hlhs : ∑ v : Fin m, c v * c v = (k : ℝ) := by
      have : ∀ v : Fin m, c v * c v = if v ∈ S then 1 else 0 := fun v => by dsimp [c]; split_ifs <;> norm_num
      rw [sum_congr rfl fun v _ => this v, sum_boole, filter_mem_eq_inter, univ_inter, hScard]
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = (k : ℝ) := by
      have : ∀ p ∈ E0, c p.1 * c p.2 = 1 := fun p hp => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        simp [c, S]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, hEcard]
    rw [hlhs, hrhs]

/-- No vertex in a positive-definite Dynkin diagram has degree `≥ 4` (`D̃_4` obstruction). -/
private lemma deg_le_three_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (v : Fin m) :
    (univ.filter fun u : Fin m => v ≠ u ∧ dot (α v) (α u) = -1).card ≤ 3 := by
  classical
  by_contra hgt
  set N := univ.filter fun u : Fin m => v ≠ u ∧ dot (α v) (α u) = -1
  have h4 : 4 ≤ N.card := by omega
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq h4
  have hv_not_S : v ∉ S := fun hvS => (mem_filter.mp (hSN hvS)).2.1 rfl
  let c : Fin m → ℝ := fun x => if x = v then 2 else if x ∈ S then 1 else 0
  let E0 : Finset (Fin m × Fin m) := S.image fun u => (v, u)
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun x => by dsimp [c]; split_ifs <;> norm_num)
    ⟨v, by simp [c]⟩ E0 ?_ ?_ ?_
  · intro p hp; obtain ⟨u, huS, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp (hSN huS)).2
  · intro p hp hrev
    obtain ⟨u, huS, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hwS, hw⟩ := mem_image.mp hrev
    simp only [Prod.mk.injEq] at hw
    exact hv_not_S (hw.1 ▸ huS)
  · have hlhs : ∑ x : Fin m, c x * c x = 8 := by
      have hpart : ∀ x : Fin m, c x * c x = (if x = v then 4 else 0) + (if x ∈ S then 1 else 0) := by
        intro x; by_cases hx : x = v
        · subst hx; simp [c, hv_not_S]; norm_num
        · by_cases hxs : x ∈ S <;> simp [c, hx, hxs]
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, sum_ite_eq', if_pos (mem_univ v),
        sum_boole, filter_mem_eq_inter, univ_inter, hScard]; norm_num
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = 8 := by
      have h1 : ∀ p ∈ E0, c p.1 * c p.2 = 2 := fun p hp => by
        obtain ⟨u, huS, rfl⟩ := mem_image.mp hp
        have huv : u ≠ v := fun e => hv_not_S (e ▸ huS)
        simp [c, huv, huS]
      have hEcard : E0.card = 4 := by
        rw [card_image_of_injective _ (fun a b h => by simpa using h), hScard]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hEcard]; norm_num
    rw [hlhs, hrhs]

/-- At most one vertex in a connected positive-definite Dynkin diagram has degree 3 (`D̃_k` obstruction). -/
private lemma at_most_one_deg3_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (hconn : ∀ i j : Fin m, ∃ k, Walk (fun a b => a ≠ b ∧ dot (α a) (α b) = -1) k i j)
    (a b : Fin m)
    (ha : (univ.filter fun u : Fin m => a ≠ u ∧ dot (α a) (α u) = -1).card = 3)
    (hb : (univ.filter fun u : Fin m => b ≠ u ∧ dot (α b) (α u) = -1).card = 3) :
    a = b := by
  classical
  by_contra hab
  let adjD : Fin m → Fin m → Prop := fun x y => x ≠ y ∧ dot (α x) (α y) = -1
  have hsym : Symmetric adjD := fun x y ⟨hne, hd⟩ => ⟨hne.symm, by rw [dot_comm]; exact hd⟩
  -- Pick a shortest walk from a to b.
  let t := Nat.find (hconn a b)
  have ht_walk : Walk adjD t a b := Nat.find_spec (hconn a b)
  have ht_min : ∀ k < t, ¬ Walk adjD k a b := fun k hk => Nat.find_min (hconn a b) hk
  have ht_pos : 1 ≤ t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0] at ht_walk; cases ht_walk; exact hab rfl
  obtain ⟨f, hf0, hft, hfstep⟩ := ht_walk.toFun
  -- By minimality of t, f is injective!
  have hf_inj : Function.Injective f := by
    have hlt_contra : ∀ i j : Fin (t + 1), f i = f j → i.val < j.val → False := by
      intro i j hij hlt
      have hwalk_prefix : ∀ (k : ℕ) (hk : k ≤ t), Walk adjD k a (f ⟨k, by omega⟩) := by
        intro k; induction k with
        | zero => intro _; have h0 : f ⟨0, by omega⟩ = a := hf0; rw [h0]; exact Walk.nil a
        | succ k ih =>
          intro hk
          exact (ih (by omega)).append (Walk.cons (hfstep ⟨k, by omega⟩) (Walk.nil _))
      have hwalk_suffix : ∀ (k : ℕ) (hk : k ≤ t), Walk adjD (t - k) (f ⟨k, by omega⟩) b := by
        intro k hk
        induction h : t - k generalizing k with
        | zero =>
          have hkt : k = t := by omega
          subst hkt; rw [hft]; exact Walk.nil b
        | succ d ih =>
          have hklt : k < t := by omega
          have hw1 := hfstep ⟨k, hklt⟩
          have hw2 := ih (k + 1) (by omega) (by omega)
          exact Walk.cons hw1 hw2
      have hshort := (hwalk_prefix i.val (by omega)).append (hij ▸ hwalk_suffix j.val (by omega))
      exact ht_min (i.val + (t - j.val)) (by omega) hshort
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (hlt_contra i j hij hlt)
    · exact Fin.ext heq
    · exact False.elim (hlt_contra j i hij.symm hgt)
  let Pset : Finset (Fin m) := univ.image f
  have hPcard : Pset.card = t + 1 := by rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hf1_adj : adjD a (f ⟨1, by omega⟩) := by
    have h0 : f ⟨0, by omega⟩ = a := hf0
    have h := hfstep ⟨0, by omega⟩
    rw [h0] at h; exact h
  have hft1_adj : adjD b (f ⟨t - 1, by omega⟩) := by
    have h := hfstep ⟨t - 1, by omega⟩
    have heq : (⟨t - 1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ := by ext; dsimp; omega
    rw [heq, hft] at h; exact hsym h
  -- Any neighbor x of a with x ≠ f 1 is NOT in Pset (else we get a cycle of length ≥ 3!).
  have hnbr_a_off : ∀ x : Fin m, adjD a x → x ≠ f ⟨1, by omega⟩ → x ∉ Pset := by
    intro x hax hx1 hxP
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hxP
    have hidx0 : idx.val ≠ 0 := fun h0 => hax.1 (by rw [← hf0]; congr 1; ext; exact h0.symm)
    have hidx1 : idx.val ≠ 1 := fun h1 => hx1 (by congr 1; ext; exact h1)
    have hidx2 : 2 ≤ idx.val := by omega
    let k := idx.val + 1
    let cyc : Fin k → Fin m := fun r => f ⟨r.val, by omega⟩
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc
      (fun r1 r2 hr => by have h := congrArg Fin.val (hf_inj hr); dsimp at h; exact Fin.ext h) ?_
    intro r
    by_cases hlast : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨r.val + 1, by omega⟩ := by
        dsimp [cyc]; congr 1; ext; exact hmod
      rw [hnxt]; exact (hfstep ⟨r.val, by omega⟩).2
    · have hr_eq : r.val = idx.val := by omega
      have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
      have hcur : cyc r = f idx := by dsimp [cyc]; congr 1; ext; exact hr_eq
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a := by
        dsimp [cyc]; trans f 0
        · congr 1; ext; exact hmod
        · exact hf0
      rw [hcur, hnxt, dot_comm]; exact hax.2
  -- Similarly any neighbor y of b with y ≠ f (t-1) is NOT in Pset!
  have hnbr_b_off : ∀ y : Fin m, adjD b y → y ≠ f ⟨t - 1, by omega⟩ → y ∉ Pset := by
    intro y hby hy1 hyP
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hyP
    have hidxt : idx.val ≠ t := fun ht' => hby.1 (by rw [← hft]; congr 1; ext; exact ht'.symm)
    have hidxt1 : idx.val ≠ t - 1 := fun ht' => hy1 (by congr 1; ext; exact ht')
    have hidx_le : idx.val + 2 ≤ t := by omega
    let k := t - idx.val + 1
    let cyc : Fin k → Fin m := fun r => f ⟨idx.val + r.val, by omega⟩
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc
      (fun r1 r2 hr => by have h := congrArg Fin.val (hf_inj hr); dsimp at h; ext; omega) ?_
    intro r
    by_cases hlast : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨idx.val + r.val + 1, by omega⟩ := by
        dsimp [cyc]; congr 1; ext; dsimp; omega
      rw [hnxt]; exact (hfstep ⟨idx.val + r.val, by omega⟩).2
    · have hr_eq : idx.val + r.val = t := by omega
      have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
      have hcur : cyc r = b := by rw [← hft]; dsimp [cyc]; congr 1; ext; exact hr_eq
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f idx := by
        dsimp [cyc]; congr 1; ext; dsimp; omega
      rw [hcur, hnxt]; exact hby.2
  -- Moreover, no vertex outside Pset can be adjacent to BOTH a and b (else cycle f 0..f t, x, f 0)!
  have hno_common_off : ∀ x : Fin m, x ∉ Pset → adjD a x → adjD b x → False := by
    intro x hxP hax hbx
    let k := t + 2
    let cyc : Fin k → Fin m := fun r => if h : r.val < t + 1 then f ⟨r.val, h⟩ else x
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc ?_ ?_
    · intro r1 r2 hr
      dsimp [cyc] at hr
      split_ifs at hr with h1 h2 h2
      · have h := congrArg Fin.val (hf_inj hr); ext; exact h
      · exact False.elim (hxP (hr ▸ mem_image_of_mem f (mem_univ _)))
      · exact False.elim (hxP (hr.symm ▸ mem_image_of_mem f (mem_univ _)))
      · ext; omega
    · intro r
      by_cases hlt : r.val < t
      · have hcur : cyc r = f ⟨r.val, by omega⟩ := dif_pos (by omega)
        have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨r.val + 1, by omega⟩ := by
          have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp [cyc]; rw [dif_pos (by omega)]; congr 1; ext; exact hmod
        rw [hcur, hnxt]; exact (hfstep ⟨r.val, hlt⟩).2
      · by_cases hrt : r.val = t
        · have hcur : cyc r = b := by
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans f ⟨t, Nat.lt_succ_self t⟩
            · congr 1; ext; exact hrt
            · exact hft
          have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
            have hmod : (r.val + 1) % k = t + 1 := by rw [hrt]; exact Nat.mod_eq_of_lt (by omega)
            dsimp [cyc]; rw [dif_neg (by omega)]
          rw [hcur, hnxt]; exact hbx.2
        · have hr1 : r.val = t + 1 := by omega
          have hcur : cyc r = x := dif_neg (by omega)
          have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a := by
            have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans f 0
            · congr 1; ext; exact hmod
            · exact hf0
          rw [hcur, hnxt, dot_comm]; exact hax.2
  -- Extract the 2 off-path neighbors of a and 2 off-path neighbors of b!
  let Na := (univ.filter fun u => adjD a u).erase (f ⟨1, by omega⟩)
  let Nb := (univ.filter fun u => adjD b u).erase (f ⟨t - 1, by omega⟩)
  have hNa_card : Na.card = 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf1_adj⟩), ha]
  have hNb_card : Nb.card = 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hft1_adj⟩), hb]
  have hdisj_Pa : Disjoint Pset Na := Finset.disjoint_left.mpr fun x hxP hxNa =>
    hnbr_a_off x (mem_filter.mp (mem_erase.mp hxNa).2).2 (mem_erase.mp hxNa).1 hxP
  have hdisj_Pb : Disjoint Pset Nb := Finset.disjoint_left.mpr fun y hyP hyNb =>
    hnbr_b_off y (mem_filter.mp (mem_erase.mp hyNb).2).2 (mem_erase.mp hyNb).1 hyP
  have hdisj_ab : Disjoint Na Nb := Finset.disjoint_left.mpr fun x hxa hxb =>
    hno_common_off x (fun hP => Finset.disjoint_left.mp hdisj_Pa hP hxa)
      (mem_filter.mp (mem_erase.mp hxa).2).2 (mem_filter.mp (mem_erase.mp hxb).2).2
  -- Put weight 2 on Pset, weight 1 on Na ∪ Nb, weight 0 elsewhere!
  let c : Fin m → ℝ := fun v => if v ∈ Pset then 2 else if v ∈ Na ∪ Nb then 1 else 0
  let EpPath : Finset (Fin m × Fin m) := univ.image fun i : Fin t =>
    (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  let Ea : Finset (Fin m × Fin m) := Na.image fun x => (a, x)
  let Eb : Finset (Fin m × Fin m) := Nb.image fun y => (b, y)
  let E0 := EpPath ∪ Ea ∪ Eb
  have haP : a ∈ Pset := hf0 ▸ mem_image_of_mem f (mem_univ _)
  have hbP : b ∈ Pset := hft ▸ mem_image_of_mem f (mem_univ _)
  have hdisj_Epa : Disjoint EpPath Ea := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨x, hxNa, hx⟩ := mem_image.mp hp2
    simp only [Prod.mk.injEq] at hx
    have hxP : x ∈ Pset := hx.2 ▸ mem_image_of_mem f (mem_univ _)
    exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
  have hdisj_Epb : Disjoint (EpPath ∪ Ea) Eb := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp2
    rcases mem_union.mp hp1 with h1 | h2
    · obtain ⟨i, _, hi⟩ := mem_image.mp h1
      simp only [Prod.mk.injEq] at hi
      have hyP : y ∈ Pset := hi.2 ▸ mem_image_of_mem f (mem_univ _)
      exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
    · obtain ⟨x, hxNa, hx⟩ := mem_image.mp h2
      simp only [Prod.mk.injEq] at hx
      exact Finset.disjoint_left.mp hdisj_ab hxNa (hx.2 ▸ hyNb)
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun v => by dsimp [c]; split_ifs <;> norm_num)
    ⟨a, by simp [c, haP]⟩ E0 ?_ ?_ ?_
  · intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · rcases mem_union.mp hp1 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact hfstep i
      · obtain ⟨x, hxNa, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp (mem_erase.mp hxNa).2).2
    · obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp2; exact (mem_filter.mp (mem_erase.mp hyNb).2).2
  · intro p hp hrev
    have hnotin_rev : ∀ q ∈ E0, (q.2, q.1) ∉ E0 := by
      intro q hq hqr
      rcases mem_union.mp hq with hq1 | hq2
      · rcases mem_union.mp hq1 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
          rcases mem_union.mp hqr with hr1 | hr2
          · rcases mem_union.mp hr1 with hr11 | hr12
            · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
              simp only [Prod.mk.injEq] at hj
              have h1' := congrArg Fin.val (hf_inj hj.1)
              have h2' := congrArg Fin.val (hf_inj hj.2)
              dsimp at h1' h2'; omega
            · obtain ⟨x, hxNa, hx⟩ := mem_image.mp hr12
              simp only [Prod.mk.injEq] at hx
              have hxP : x ∈ Pset := hx.2 ▸ mem_image_of_mem f (mem_univ _)
              exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
          · obtain ⟨y, hyNb, hy⟩ := mem_image.mp hr2
            simp only [Prod.mk.injEq] at hy
            have hyP : y ∈ Pset := hy.2 ▸ mem_image_of_mem f (mem_univ _)
            exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
        · obtain ⟨x, hxNa, rfl⟩ := mem_image.mp h2
          rcases mem_union.mp hqr with hr1 | hr2
          · rcases mem_union.mp hr1 with hr11 | hr12
            · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
              simp only [Prod.mk.injEq] at hj
              have hxP : x ∈ Pset := hj.1 ▸ mem_image_of_mem f (mem_univ _)
              exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
            · obtain ⟨x', _, hx'⟩ := mem_image.mp hr12
              simp only [Prod.mk.injEq] at hx'
              exact Finset.disjoint_left.mp hdisj_Pa (hx'.1 ▸ haP) hxNa
          · obtain ⟨y, _, hy⟩ := mem_image.mp hr2
            simp only [Prod.mk.injEq] at hy
            exact Finset.disjoint_left.mp hdisj_Pa (hy.1 ▸ hbP) hxNa
      · obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hq2
        rcases mem_union.mp hqr with hr1 | hr2
        · rcases mem_union.mp hr1 with hr11 | hr12
          · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
            simp only [Prod.mk.injEq] at hj
            have hyP : y ∈ Pset := hj.1 ▸ mem_image_of_mem f (mem_univ _)
            exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
          · obtain ⟨x', _, hx'⟩ := mem_image.mp hr12
            simp only [Prod.mk.injEq] at hx'
            exact Finset.disjoint_left.mp hdisj_Pb (hx'.1 ▸ haP) hyNb
        · obtain ⟨y', _, hy'⟩ := mem_image.mp hr2
          simp only [Prod.mk.injEq] at hy'
          exact Finset.disjoint_left.mp hdisj_Pb (hy'.1 ▸ hbP) hyNb
    exact hnotin_rev p hp hrev
  · have hlhs : ∑ v : Fin m, c v * c v = 4 * (t : ℝ) + 8 := by
      have hdisj_Pab : Disjoint Pset (Na ∪ Nb) := Finset.disjoint_union_right.mpr ⟨hdisj_Pa, hdisj_Pb⟩
      have hpart : ∀ v : Fin m, c v * c v = (if v ∈ Pset then 4 else 0) + (if v ∈ Na ∪ Nb then 1 else 0) := by
        intro v; by_cases hvP : v ∈ Pset
        · have hvN : v ∉ Na ∪ Nb := Finset.disjoint_left.mp hdisj_Pab hvP
          dsimp [c]; rw [if_pos hvP, if_pos hvP, if_neg hvN]; norm_num
        · by_cases hvN : v ∈ Na ∪ Nb
          · simp only [c, hvP, hvN, ↓reduceIte]; norm_num
          · simp only [c, hvP, hvN, ↓reduceIte]; norm_num
      rw [sum_congr rfl fun v _ => hpart v, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
        sum_boole, filter_mem_eq_inter, univ_inter, filter_mem_eq_inter, univ_inter,
        hPcard, card_union_of_disjoint hdisj_ab, hNa_card, hNb_card]
      push_cast; ring
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = 4 * (t : ℝ) + 8 := by
      rw [sum_union hdisj_Epb, sum_union hdisj_Epa]
      have hEp_sum : ∑ p ∈ EpPath, c p.1 * c p.2 = 4 * (t : ℝ) := by
        have hval : ∀ p ∈ EpPath, c p.1 * c p.2 = 4 := fun p hp => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hp
          have h1 : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ Pset := mem_image_of_mem f (mem_univ _)
          have h2 : f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ∈ Pset := mem_image_of_mem f (mem_univ _)
          dsimp [c]; rw [if_pos h1, if_pos h2]; norm_num
        have hcard : EpPath.card = t := by
          rw [card_image_of_injective _ (fun i j h => by
            have := congrArg Fin.val (hf_inj (congrArg Prod.fst h)); dsimp at this; ext; exact this),
            card_univ, Fintype.card_fin]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; ring
      have hEa_sum : ∑ p ∈ Ea, c p.1 * c p.2 = 4 := by
        have hval : ∀ p ∈ Ea, c p.1 * c p.2 = 2 := fun p hp => by
          obtain ⟨x, hxNa, rfl⟩ := mem_image.mp hp
          have hxP : x ∉ Pset := Finset.disjoint_left.mp hdisj_Pa.symm hxNa
          dsimp [c]; rw [if_pos haP, if_neg hxP, if_pos (mem_union_left Nb hxNa)]; norm_num
        have hcard : Ea.card = 2 := by rw [card_image_of_injective _ (fun x y h => by simpa using h), hNa_card]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; norm_num
      have hEb_sum : ∑ p ∈ Eb, c p.1 * c p.2 = 4 := by
        have hval : ∀ p ∈ Eb, c p.1 * c p.2 = 2 := fun p hp => by
          obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp
          have hyP : y ∉ Pset := Finset.disjoint_left.mp hdisj_Pb.symm hyNb
          dsimp [c]; rw [if_pos hbP, if_neg hyP, if_pos (mem_union_right Na hyNb)]; norm_num
        have hcard : Eb.card = 2 := by rw [card_image_of_injective _ (fun x y h => by simpa using h), hNb_card]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; norm_num
      rw [hEp_sum, hEa_sum, hEb_sum]; ring
    rw [hlhs, hrhs]

end ADEClassify

/- Step 4: Tree arm decomposition, Ẽ_6/Ẽ_7/Ẽ_8 exclusions, A_m/D_m embedding, and unsigned edge model -/

namespace ADEModel

open Order12.Deficit20Roots

/-- Given an injective path `p : List (Fin m)` in `adjD` (starting with `p.head`, every vertex after
the first having degree `≤ 2` in `adjD`), extend greedily to a maximal simple path whose tail has
no neighbors outside the path (hence has degree 1 if `p.length ≥ 2`). -/
private lemma extend_simple_path {m : ℕ} (adjD : Fin m → Fin m → Prop) [DecidableRel adjD]
    (h_irrefl : ∀ x, ¬ adjD x x)
    (p : List (Fin m)) (hne : p ≠ []) (hnodup : p.Nodup)
    (hchain : ∀ i (hi : i + 1 < p.length), adjD (p[i]'(by omega)) (p[i + 1]'hi)) :
    ∃ (q : List (Fin m)) (hqlen : p.length ≤ q.length), q.Nodup ∧
      (∀ i (hi : i < p.length), q[i]'(Nat.lt_of_lt_of_le hi hqlen) = p[i]'hi) ∧
      (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
      (∀ y : Fin m, adjD (q[q.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) y → y ∈ q) := by
  classical
  suffices h : ∀ rem : ℕ, ∀ p : List (Fin m), m - p.length ≤ rem → (hne : p ≠ []) → p.Nodup →
      (∀ i (hi : i + 1 < p.length), adjD (p[i]'(by omega)) (p[i + 1]'hi)) →
      ∃ (q : List (Fin m)) (hqlen : p.length ≤ q.length), q.Nodup ∧
        (∀ i (hi : i < p.length), q[i]'(Nat.lt_of_lt_of_le hi hqlen) = p[i]'hi) ∧
        (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD (q[q.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) y → y ∈ q) by
    exact h (m - p.length) p (le_refl _) hne hnodup hchain
  intro rem
  induction rem with
  | zero =>
    intro p hrem hne hnodup hchain
    have hplen : p.length ≤ m := by
      have hcard := List.toFinset_card_of_nodup hnodup
      have hle : p.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle; omega
    have hpeq : p.length = m := by omega
    refine ⟨p, le_refl _, hnodup, fun _ _ => rfl, hchain, fun y _ => ?_⟩
    have huniv : p.toFinset = univ := Finset.eq_univ_of_card p.toFinset (by rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin, hpeq])
    exact List.mem_toFinset.mp (huniv ▸ mem_univ y)
  | succ rem ih =>
    intro p hrem hne hnodup hchain
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    let last := p[p.length - 1]'(by omega)
    by_cases hex : ∃ y : Fin m, adjD last y ∧ y ∉ p
    · obtain ⟨y, hly, hynot⟩ := hex
      let p' := p ++ [y]
      have hp'len : p'.length = p.length + 1 := by simp [p']
      have hp'nodup : p'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton y, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun e => hynot (e ▸ ha)⟩
      have hp'chain : ∀ i (hi : i + 1 < p'.length), adjD (p'[i]'(by omega)) (p'[i + 1]'hi) := by
        intro i hi
        by_cases hlt : i + 1 < p.length
        · simp only [p', List.getElem_append_left (by omega : i < p.length), List.getElem_append_left hlt]
          exact hchain i hlt
        · have hi_eq : i = p.length - 1 := by omega
          simp only [p', List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_right (by omega : p.length ≤ i + 1)]
          have hidx0 : i + 1 - p.length = 0 := by omega
          have hgety : ([y] : List (Fin m))[i + 1 - p.length]'(by simp [hidx0]) = y := by simp [hidx0]
          have hgetl : p[i]'(by omega) = last := by dsimp [last]; congr 1
          rw [hgetl, hgety]; exact hly
      have hplen : p'.length ≤ m := by
        have hcard := List.toFinset_card_of_nodup hp'nodup
        have hle : p'.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle; omega
      obtain ⟨q, hqlen, hqnodup, hqpref, hqchain, hqmax⟩ :=
        ih p' (by omega) (by simp [p']) hp'nodup hp'chain
      refine ⟨q, by omega, hqnodup, fun i hi => ?_, hqchain, hqmax⟩
      rw [hqpref i (by omega)]
      simp [p', List.getElem_append_left hi]
    · push Not at hex
      exact ⟨p, le_refl _, hnodup, fun _ _ => rfl, hchain, hex⟩

/-- In an acyclic graph, if `q` is a simple path (`q.length ≥ 2`) and `y ∈ q` is adjacent to the last
vertex `q[q.length - 1]`, then `y` MUST be the predecessor `q[q.length - 2]`! -/
private lemma last_nbr_is_pred {P : Type*} [Fintype P] {m : ℕ}
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (q : List (Fin m)) (hlen : 2 ≤ q.length) (hnodup : q.Nodup)
    (hchain : ∀ i (hi : i + 1 < q.length), q[i]'(by omega) ≠ q[i + 1]'hi ∧ dot (α (q[i]'(by omega))) (α (q[i + 1]'hi)) = -1)
    (y : Fin m) (hyq : y ∈ q)
    (hyadj : q[q.length - 1]'(by omega) ≠ y ∧ dot (α (q[q.length - 1]'(by omega))) (α y) = -1) :
    y = q[q.length - 2]'(by omega) := by
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hyq
  by_contra hne_pred
  have hidx_ne_last : idx ≠ q.length - 1 := fun e => hyadj.1 (by congr 1; exact e.symm)
  have hidx_ne_pred : idx ≠ q.length - 2 := fun e => hne_pred (by congr 1)
  have hidx_le : idx + 2 ≤ q.length - 1 := by omega
  let k := q.length - idx
  have hk3 : 3 ≤ k := by omega
  let cyc : Fin k → Fin m := fun r => q[idx + r.val]'(by omega)
  have hinj : Function.Injective cyc := fun r1 r2 hr => by
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hr
    ext; omega
  refine Order12.Deficit20Roots.no_cycle_dynkin α hli hnorm hobtuse hk3 cyc hinj ?_
  intro r
  by_cases hlast : r.val + 1 < k
  · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
    have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = q[idx + r.val + 1]'(by omega) := by
      dsimp [cyc]; congr 1; omega
    rw [hnxt]; exact (hchain (idx + r.val) (by omega)).2
  · have hr_eq : idx + r.val = q.length - 1 := by omega
    have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
    have hcur : cyc r = q[q.length - 1]'(by omega) := by dsimp [cyc]; congr 1
    have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = q[idx]'hidx_lt := by
      dsimp [cyc]; congr 1; omega
    rw [hcur, hnxt]; exact hyadj.2

/-- Explicit weighted-edge exclusion of the 3 affine tripods `Ẽ_6` (`(2,2,2)`), `Ẽ_7` (`(1,3,3)`),
and `Ẽ_8` (`(1,2,5)`). Given `t` distinct vertices `v : Fin t → Fin m` and weights `w : Fin t → ℝ` (`≥ 0`),
and `e : Fin (t - 1) → Fin t × Fin t` encoding `t - 1` directed edges `(a, b)` with `a < b`,
if `∑ w_i^2 ≤ ∑ w_{a} w_{b}`, contradiction! -/
private lemma contra_of_indexed_tree {P : Type*} [Fintype P] {m t : ℕ}
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (v : Fin t → Fin m) (hv_inj : Function.Injective v)
    (w : Fin t → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_ne : ∃ i, w i ≠ 0)
    (edges : List (Fin t × Fin t))
    (hedges_lt : ∀ p ∈ edges, p.1.val < p.2.val)
    (hedges_nodup : edges.Nodup)
    (hedges_adj : ∀ p ∈ edges, dot (α (v p.1)) (α (v p.2)) = -1)
    (hineq : ∑ i : Fin t, w i * w i ≤ (edges.map fun p => w p.1 * w p.2).sum) :
    False := by
  classical
  let c : Fin m → ℝ := fun x => if h : ∃ i : Fin t, v i = x then w h.choose else 0
  have hc_v : ∀ i : Fin t, c (v i) = w i := fun i => by
    dsimp [c]; rw [dif_pos ⟨i, rfl⟩]; congr 1
    exact hv_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j : Fin t, v j = v i))
  let E0 : Finset (Fin m × Fin m) := (edges.map fun p => (v p.1, v p.2)).toFinset
  have hmap_inj : Function.Injective (fun p : Fin t × Fin t => (v p.1, v p.2)) :=
    fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (hv_inj h.1) (hv_inj h.2)
  have hE0_nodup : (edges.map fun p => (v p.1, v p.2)).Nodup :=
    List.Nodup.map hmap_inj hedges_nodup
  obtain ⟨i0, hi0⟩ := hw_ne
  refine Order12.Deficit20Roots.contra_of_weighted_edges α hli hnorm hobtuse c
    (fun x => by dsimp [c]; split_ifs with h; exact hw_nn h.choose; norm_num)
    ⟨v i0, by rw [hc_v i0]; exact hi0⟩ E0 ?_ ?_ ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact ⟨fun e => by have := congrArg Fin.val (hv_inj e); have := hedges_lt p hp; omega, hedges_adj p hp⟩
  · intro q hq hrev
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨p2, hp2, h2⟩ := List.mem_map.mp (List.mem_toFinset.mp hrev)
    simp only [Prod.mk.injEq] at h2
    have hlt1 := hedges_lt p1 hp1; have hlt2 := hedges_lt p2 hp2
    have e1 := congrArg Fin.val (hv_inj h2.1); have e2 := congrArg Fin.val (hv_inj h2.2)
    omega
  · have hlhs : ∑ x : Fin m, c x * c x = ∑ i : Fin t, w i * w i := by
      have hsupp : ∀ x : Fin m, x ∉ (univ.image v) → c x * c x = 0 := fun x hx => by
        dsimp [c]; rw [dif_neg (fun ⟨i, hi⟩ => hx (hi ▸ mem_image_of_mem v (mem_univ i)))]; norm_num
      rw [← sum_subset (subset_univ (univ.image v)) (fun x _ hx => hsupp x hx)]
      rw [sum_image (fun i _ j _ h => hv_inj h)]
      exact sum_congr rfl fun i _ => by rw [hc_v i]
    have hrhs : ∑ q ∈ E0, c q.1 * c q.2 = (edges.map fun p => w p.1 * w p.2).sum := by
      dsimp [E0]
      rw [List.sum_toFinset _ hE0_nodup, List.map_map]
      congr 1; apply List.map_congr_left; intro p _; dsimp; rw [hc_v p.1, hc_v p.2]
    rw [hlhs, hrhs]; exact hineq

set_option maxHeartbeats 4000000 in
/-- Full ADE integral coordinate model for any connected positive-definite Dynkin diagram
of size `12 ≤ m`: produces `emb : Fin m → Fin (m + 1) → ℤ` matching the exact Gram matrix! -/
theorem dynkin_integral_model {P : Type*} [Fintype P] {m : ℕ} (hm : 12 ≤ m)
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (hconn : ∀ i j : Fin m, ∃ k, Walk (fun a b => a ≠ b ∧ dot (α a) (α b) = -1) k i j) :
    ∃ emb : Fin m → Fin (m + 1) → ℤ,
      ∀ i j : Fin m, dot (α i) (α j) = ∑ k : Fin (m + 1), (emb i k : ℝ) * (emb j k : ℝ) := by
  classical
  let adjD : Fin m → Fin m → Prop := fun a b => a ≠ b ∧ dot (α a) (α b) = -1
  have hsym : Symmetric adjD := fun a b ⟨hne, hd⟩ => ⟨hne.symm, by rw [dot_comm]; exact hd⟩
  have hirr : ∀ x, ¬ adjD x x := fun x h => h.1 rfl
  have hdeg_le3 : ∀ v : Fin m, (univ.filter (adjD v)).card ≤ 3 :=
    Order12.Deficit20Roots.deg_le_three_dynkin α hli hnorm hobtuse
  -- Helper: any nonempty subset S ⊆ Fin m closed under adjD equals univ.
  have hclosed_univ : ∀ (S : Finset (Fin m)), S.Nonempty →
      (∀ a ∈ S, ∀ b, adjD a b → b ∈ S) → S = univ := by
    intro S ⟨a0, ha0⟩ hcl
    ext x; simp only [mem_univ, iff_true]
    obtain ⟨k, wk⟩ := hconn a0 x
    have hwalk : ∀ {n : ℕ} {a b : Fin m}, Walk adjD n a b → a ∈ S → b ∈ S := by
      intro n a b w ha; induction w with
      | nil _ => exact ha
      | @cons _ x y _ hxy _ ih => exact ih (hcl x ha y hxy)
    exact hwalk wk ha0
  -- Helper: given a path q whose internal vertices all have deg ≤ 2 and last vertex has no nbr outside q,
  -- if q.length ≥ 2 and q[0] also has no nbr outside q, then q.toFinset = univ!
  -- Split on whether there exists a vertex of degree 3.
  by_cases hdeg3 : ∃ c : Fin m, (univ.filter (adjD c)).card = 3
  · -- Case D_m: unique degree-3 vertex c!
    obtain ⟨c, hc3⟩ := hdeg3
    have hdeg_other : ∀ v : Fin m, v ≠ c → (univ.filter (adjD v)).card ≤ 2 := by
      intro v hvc
      have hle := hdeg_le3 v
      have hne3 : (univ.filter (adjD v)).card ≠ 3 := fun h3 =>
        hvc (Order12.Deficit20Roots.at_most_one_deg3_dynkin α hli hnorm hobtuse hconn v c h3 hc3)
      omega
    -- Enumerate the 3 neighbors of c.
    let Nc := univ.filter (adjD c)
    let eN : Fin 3 ≃ {x : Fin m // x ∈ Nc} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc3)).symm
    let nbr : Fin 3 → Fin m := fun r => (eN r).1
    have hnbr_adj : ∀ r : Fin 3, adjD c (nbr r) := fun r => (mem_filter.mp (eN r).2).2
    have hnbr_inj : Function.Injective nbr := fun r1 r2 h => eN.injective (Subtype.ext h)
    -- Extend each [c, nbr r] to a maximal simple path arm r.
    have harm_ex : ∀ r : Fin 3, ∃ (q : List (Fin m)) (hqlen : 2 ≤ q.length), q.Nodup ∧
        q[0]'(by omega) = c ∧ q[1]'(by omega) = nbr r ∧
        (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD (q[q.length - 1]'(by omega)) y → y ∈ q) := by
      intro r
      have hnd : ([c, nbr r] : List (Fin m)).Nodup := by simp [(hnbr_adj r).1]
      have hch : ∀ i (hi : i + 1 < ([c, nbr r] : List (Fin m)).length),
          adjD ([c, nbr r][i]'(by omega)) ([c, nbr r][i + 1]'hi) := by
        intro i hi; simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0; exact hnbr_adj r
      obtain ⟨q, hqlen, hqnd, hqpref, hqch, hqmax⟩ :=
        extend_simple_path adjD hirr [c, nbr r] (by simp) hnd hch
      exact ⟨q, by simpa using hqlen, hqnd, by simpa using hqpref 0 (by simp),
        by simpa using hqpref 1 (by simp), hqch, hqmax⟩
    let arm : Fin 3 → List (Fin m) := fun r => (harm_ex r).choose
    have harm_len : ∀ r : Fin 3, 2 ≤ (arm r).length := fun r => (harm_ex r).choose_spec.choose
    have harm_spec : ∀ r : Fin 3, (arm r).Nodup ∧
        (arm r)[0]'(by have := harm_len r; omega) = c ∧
        (arm r)[1]'(by have := harm_len r; omega) = nbr r ∧
        (∀ i (hi : i + 1 < (arm r).length), adjD ((arm r)[i]'(by omega)) ((arm r)[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD ((arm r)[(arm r).length - 1]'(by have := harm_len r; omega)) y → y ∈ arm r) :=
      fun r => (harm_ex r).choose_spec.choose_spec
    -- Also bundle harm_spec with harm_len via a single wrapper so all existing projections (.1, .2.1, etc.) work identically!
    have harm_all : ∀ r : Fin 3, (arm r).length ≥ 2 ∧ (arm r).Nodup ∧
        (arm r)[0]'(by have := harm_len r; omega) = c ∧
        (arm r)[1]'(by have := harm_len r; omega) = nbr r ∧
        (∀ i (hi : i + 1 < (arm r).length), adjD ((arm r)[i]'(by omega)) ((arm r)[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD ((arm r)[(arm r).length - 1]'(by have := harm_len r; omega)) y → y ∈ arm r) :=
      fun r => ⟨harm_len r, harm_spec r⟩
    have harm_closed : ∀ r : Fin 3, ∀ i (hi : 1 ≤ i) (hlt : i < (arm r).length),
        ∀ y : Fin m, adjD ((arm r)[i]'hlt) y → y ∈ arm r := by
      intro r i hi hlt y hy
      have hlen := (harm_all r).1
      have hnd := (harm_all r).2.1
      have hc0 := (harm_all r).2.2.1
      have hch := (harm_all r).2.2.2.2.1
      have hmax := (harm_all r).2.2.2.2.2
      by_cases hlast : i = (arm r).length - 1
      · subst hlast; exact hmax y hy
      · have hne_c : (arm r)[i]'hlt ≠ c := by
          rw [← hc0]; intro e
          have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
        have hdeg2 := hdeg_other _ hne_c
        let prev := (arm r)[i - 1]'(by omega)
        let next := (arm r)[i + 1]'(by omega)
        have hprev_adj : adjD ((arm r)[i]'hlt) prev := by
          have h := hch (i - 1) (by omega)
          have heq : (arm r)[i - 1 + 1]'(by omega) = (arm r)[i]'hlt := by congr 1; omega
          rw [heq] at h; exact hsym h
        have hnext_adj : adjD ((arm r)[i]'hlt) next := hch i (by omega)
        have hpn_ne : prev ≠ next := fun e => by
          have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
        have hpair_sub : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD ((arm r)[i]'hlt)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hprev_adj⟩
          · exact mem_filter.mpr ⟨mem_univ _, hnext_adj⟩
        have hpair_eq : ({prev, next} : Finset (Fin m)) = univ.filter (adjD ((arm r)[i]'hlt)) :=
          Finset.eq_of_subset_of_card_le hpair_sub (by rw [card_pair hpn_ne]; exact hdeg2)
        have hy_in : y ∈ ({prev, next} : Finset (Fin m)) := hpair_eq ▸ mem_filter.mpr ⟨mem_univ _, hy⟩
        simp only [mem_insert, mem_singleton] at hy_in
        rcases hy_in with rfl | rfl <;> exact List.getElem_mem _
    let Uall : Finset (Fin m) := (arm 0).toFinset ∪ (arm 1).toFinset ∪ (arm 2).toFinset
    have hUall_univ : Uall = univ := by
      refine hclosed_univ Uall ⟨c, mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr ((harm_all 0).2.2.1 ▸ List.getElem_mem _)))⟩ ?_
      intro a ha y hay
      by_cases hac : a = c
      · subst hac
        have hyNc : y ∈ Nc := mem_filter.mpr ⟨mem_univ _, hay⟩
        let r := eN.symm ⟨y, hyNc⟩
        have hyr : y = nbr r := by simp [nbr, r]
        have hr_val : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
        rcases hr_val with hr0 | hr1 | hr2
        · have hr : r = 0 := Fin.ext hr0
          rw [hr] at hyr
          have hmem : y ∈ (arm 0).toFinset := by
            rw [hyr, ← (harm_all 0).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_left _ (mem_union_left _ hmem)
        · have hr : r = 1 := Fin.ext hr1
          rw [hr] at hyr
          have hmem : y ∈ (arm 1).toFinset := by
            rw [hyr, ← (harm_all 1).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_left _ (mem_union_right _ hmem)
        · have hr : r = 2 := Fin.ext hr2
          rw [hr] at hyr
          have hmem : y ∈ (arm 2).toFinset := by
            rw [hyr, ← (harm_all 2).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_right _ hmem
      · have hcase : ∀ r : Fin 3, a ∈ (arm r).toFinset → y ∈ (arm r).toFinset := by
          intro r har
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp har)
          have hi1 : 1 ≤ i := by
            by_contra h0; have : i = 0 := by omega
            subst this; exact hac (harm_all r).2.2.1
          exact List.mem_toFinset.mpr (harm_closed r i hi1 hi y hay)
        rcases mem_union.mp ha with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact mem_union_left _ (mem_union_left _ (hcase 0 h0))
          · exact mem_union_left _ (mem_union_right _ (hcase 1 h1))
        · exact mem_union_right _ (hcase 2 h2)
    have harm_disj : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
        ∀ i (hi1 : 1 ≤ i) (hi : i < (arm r1).length),
        ∀ j (hj1 : 1 ≤ j) (hj : j < (arm r2).length),
          (arm r1)[i]'hi ≠ (arm r2)[j]'hj := by
      intro r1 r2 hr12 i hi1 hi j hj1 hj heq
      let bad : ℕ → Prop := fun idx => ∃ (h1 : 1 ≤ idx) (hlt : idx < (arm r1).length),
        ∃ j, ∃ (_ : 1 ≤ j), ∃ (hjlt : j < (arm r2).length), (arm r1)[idx]'hlt = (arm r2)[j]'hjlt
      have hex_bad : ∃ idx, bad idx := ⟨i, hi1, hi, j, hj1, hj, heq⟩
      set i0 := Nat.find hex_bad
      obtain ⟨hi0_1, hi0_lt, j0, hj0_1, hj0_lt, hij_eq⟩ := Nat.find_spec hex_bad
      have hi0_min : ∀ i' < i0, ¬ bad i' := fun i' hi' => Nat.find_min hex_bad hi'
      have hk3 : 3 ≤ i0 + j0 := by
        by_contra hlt3
        have h11 : i0 = 1 ∧ j0 = 1 := by omega
        have h1 : (arm r1)[1]'(by have := harm_len r1; omega) = (arm r2)[1]'(by have := harm_len r2; omega) := by
          calc (arm r1)[1]'(by have := harm_len r1; omega) = (arm r1)[i0]'hi0_lt := by congr 1; exact h11.1.symm
            _ = (arm r2)[j0]'hj0_lt := hij_eq
            _ = (arm r2)[1]'(by have := harm_len r2; omega) := by congr 1; exact h11.2
        rw [(harm_all r1).2.2.2.1, (harm_all r2).2.2.2.1] at h1
        exact hr12 (hnbr_inj h1)
      let k := i0 + j0
      let cyc : Fin k → Fin m := fun s =>
        if h : s.val ≤ i0 then (arm r1)[s.val]'(by omega)
        else (arm r2)[i0 + j0 - s.val]'(by omega)
      have hcyc_inj : Function.Injective cyc := by
        intro s1 s2 hs
        dsimp [cyc] at hs
        split_ifs at hs with h1 h2 h2
        · have := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp hs; ext; exact this
        · by_cases hs10 : s1.val = 0
          · have h1c : (arm r1)[s1.val]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
              (show (arm r1)[s1.val]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) by congr 1).trans
                ((harm_all r1).2.2.1.trans (harm_all r2).2.2.1.symm)
            rw [h1c] at hs
            have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
          · by_cases hs1i0 : s1.val = i0
            · have : (arm r1)[s1.val]'(by omega) = (arm r2)[j0]'hj0_lt := by
                trans (arm r1)[i0]'hi0_lt
                · congr 1
                · exact hij_eq
              rw [this] at hs
              have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
            · exfalso
              exact hi0_min s1.val (by omega) ⟨by omega, by omega, i0 + j0 - s2.val, by omega, by omega, hs⟩
        · by_cases hs20 : s2.val = 0
          · have h2c : (arm r1)[s2.val]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
              (show (arm r1)[s2.val]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) by congr 1).trans
                ((harm_all r1).2.2.1.trans (harm_all r2).2.2.1.symm)
            rw [h2c] at hs
            have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
          · by_cases hs2i0 : s2.val = i0
            · have : (arm r1)[s2.val]'(by omega) = (arm r2)[j0]'hj0_lt := by
                trans (arm r1)[i0]'hi0_lt
                · congr 1
                · exact hij_eq
              rw [this] at hs
              have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
            · exfalso
              exact hi0_min s2.val (by omega) ⟨by omega, by omega, i0 + j0 - s1.val, by omega, by omega, hs.symm⟩
        · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; ext; omega
      refine Order12.Deficit20Roots.no_cycle_dynkin α hli hnorm hobtuse hk3 cyc hcyc_inj ?_
      intro s
      have hs_lt : s.val < i0 + j0 := s.isLt
      by_cases hs1 : s.val < i0
      · have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hcur : cyc s = (arm r1)[s.val]'(by omega) := dif_pos (by omega)
        have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r1)[s.val + 1]'(by omega) := by
          dsimp [cyc]; rw [dif_pos (by omega)]; congr 1
        rw [hcur, hnxt]; exact ((harm_all r1).2.2.2.2.1 s.val (by omega)).2
      · by_cases hs2 : s.val = i0
        · have hcur : cyc s = (arm r2)[j0]'hj0_lt := by
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans (arm r1)[i0]'hi0_lt
            · congr 1
            · exact hij_eq
          have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[j0 - 1]'(by omega) := by
            by_cases hj1 : j0 = 1
            · have hmod : (s.val + 1) % k = 0 := by rw [show s.val + 1 = k by omega, Nat.mod_self]
              dsimp [cyc]; rw [dif_pos (by omega)]
              calc (arm r1)[(s.val + 1) % k]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) := by congr 1
                _ = c := (harm_all r1).2.2.1
                _ = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
                _ = (arm r2)[j0 - 1]'(by omega) := by congr 1; omega
            · have hmod : (s.val + 1) % k = i0 + 1 := by rw [hs2]; exact Nat.mod_eq_of_lt (by omega)
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
          rw [hcur, hnxt, dot_comm]
          have h := ((harm_all r2).2.2.2.2.1 (j0 - 1) (by omega)).2
          have heq' : (arm r2)[j0 - 1 + 1]'(by omega) = (arm r2)[j0]'hj0_lt := by congr 1; omega
          rw [heq'] at h; exact h
        · by_cases hs3 : s.val + 1 < k
          · have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt hs3
            have hcur : cyc s = (arm r2)[i0 + j0 - s.val]'(by omega) := dif_neg (by omega)
            have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[i0 + j0 - (s.val + 1)]'(by omega) := by
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
            rw [hcur, hnxt, dot_comm]
            have h := ((harm_all r2).2.2.2.2.1 (i0 + j0 - (s.val + 1)) (by omega)).2
            have heq' : (arm r2)[i0 + j0 - (s.val + 1) + 1]'(by omega) = (arm r2)[i0 + j0 - s.val]'(by omega) := by
              congr 1; omega
            rw [heq'] at h; exact h
          · have hmod : (s.val + 1) % k = 0 := by rw [show s.val + 1 = k by omega, Nat.mod_self]
            have hcur : cyc s = (arm r2)[1]'(by have := harm_len r2; omega) := by
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
            have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[0]'(by have := harm_len r2; omega) := by
              dsimp [cyc]; rw [dif_pos (by omega)]
              calc (arm r1)[(s.val + 1) % k]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) := by congr 1
                _ = c := (harm_all r1).2.2.1
                _ = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
            rw [hcur, hnxt, dot_comm]
            exact ((harm_all r2).2.2.2.2.1 0 (by have := harm_len r2; omega)).2
    let L : Fin 3 → ℕ := fun r => (arm r).length - 1
    have hL_pos : ∀ r : Fin 3, 1 ≤ L r := fun r => by have := harm_len r; dsimp [L]; omega
    have hsum_L : 1 + L 0 + L 1 + L 2 = m := by
      let T : Fin 3 → Finset (Fin m) := fun r => (arm r).toFinset.erase c
      have hT_card : ∀ r : Fin 3, (T r).card = L r := fun r => by
        dsimp [T, L]
        rw [card_erase_of_mem (List.mem_toFinset.mpr ((harm_all r).2.2.1 ▸ List.getElem_mem _)),
          List.toFinset_card_of_nodup (harm_all r).2.1]
      have hT_disj : ∀ r1 r2 : Fin 3, r1 ≠ r2 → Disjoint (T r1) (T r2) := fun r1 r2 hr =>
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have ⟨hxc, hx1'⟩ := mem_erase.mp hx1
          have ⟨_, hx2'⟩ := mem_erase.mp hx2
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx1')
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx2')
          have hi1 : 1 ≤ i := by
            by_contra h0; have hi0 : i = 0 := by omega
            subst hi0; exact hxc (harm_all r1).2.2.1
          have hj1 : 1 ≤ j := by
            by_contra h0; have hj0 : j = 0 := by omega
            subst hj0; exact hxc (heq.symm.trans (harm_all r2).2.2.1)
          exact harm_disj r1 r2 hr i hi1 hi j hj1 hj heq.symm
      have hU_eq : Uall = insert c (T 0 ∪ T 1 ∪ T 2) := by
        ext x; simp only [Uall, T, mem_union, mem_insert, mem_erase]
        by_cases hxc : x = c
        · rw [hxc]
          have hc0 : c ∈ (arm 0).toFinset := List.mem_toFinset.mpr ((harm_all 0).2.2.1 ▸ List.getElem_mem _)
          simp [hc0]
        · simp [hxc]
      have hc_not : c ∉ T 0 ∪ T 1 ∪ T 2 := by simp [T]
      have hcard := congrArg Finset.card (hU_eq.symm.trans hUall_univ)
      rw [card_insert_of_notMem hc_not, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj 0 2 (by decide), hT_disj 1 2 (by decide)⟩),
        card_union_of_disjoint (hT_disj 0 1 (by decide)), hT_card 0, hT_card 1, hT_card 2, card_univ, Fintype.card_fin] at hcard
      omega
    have hsort : ∃ r0 r1 r2 : Fin 3, r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 ∧ L r0 ≤ L r1 ∧ L r1 ≤ L r2 := by
      by_cases h01 : L 0 ≤ L 1
      · by_cases h12 : L 1 ≤ L 2
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
        · by_cases h02 : L 0 ≤ L 2
          · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
          · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
      · by_cases h02 : L 0 ≤ L 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
        · by_cases h12 : L 1 ≤ L 2
          · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
          · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩
    obtain ⟨r0, r1, r2, hr01, hr02, hr12, hL01, hL12⟩ := hsort
    have hlen_r : ∀ r : Fin 3, (arm r).length = L r + 1 := fun r => by have := harm_len r; dsimp [L]; omega
    have hlen_r0 : (arm r0).length = L r0 + 1 := hlen_r r0
    have hlen_r1 : (arm r1).length = L r1 + 1 := hlen_r r1
    have hlen_r2 : (arm r2).length = L r2 + 1 := hlen_r r2
    have hsum_L' : 1 + L r0 + L r1 + L r2 = m := by
      have hcases : (r0 = 0 ∧ r1 = 1 ∧ r2 = 2) ∨ (r0 = 0 ∧ r1 = 2 ∧ r2 = 1) ∨
          (r0 = 1 ∧ r1 = 0 ∧ r2 = 2) ∨ (r0 = 1 ∧ r1 = 2 ∧ r2 = 0) ∨
          (r0 = 2 ∧ r1 = 0 ∧ r2 = 1) ∨ (r0 = 2 ∧ r1 = 1 ∧ r2 = 0) := by
        fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> simp at hr01 hr02 hr12 ⊢
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    -- Fast generic tripod injectivity helper (avoids O(t^2) fin_cases!):
    have htripod_inj : ∀ {t : ℕ} (tag : Fin t → Option (Fin 3 × ℕ))
        (htag_inj : Function.Injective tag)
        (htag_ok : ∀ i, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length),
        Function.Injective (fun i : Fin t =>
          match h : tag i with
          | none => c
          | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)) := by
      intro t tag htag_inj htag_ok i j hij
      apply htag_inj
      dsimp only at hij
      split at hij
      · rename_i hti
        split at hij
        · rename_i htj; rw [hti, htj]
        · rename_i r k htj
          have hok := htag_ok j; rw [htj] at hok
          have heq : (arm r)[k]'hok.2 = (arm r)[0]'(by have := harm_len r; omega) := hij.symm.trans (harm_all r).2.2.1.symm
          have := (List.Nodup.getElem_inj_iff (harm_all r).2.1).mp heq; omega
      · rename_i r1 k1 hti
        have hok1 := htag_ok i; rw [hti] at hok1
        split at hij
        · rename_i htj
          have heq : (arm r1)[k1]'hok1.2 = (arm r1)[0]'(by have := harm_len r1; omega) := hij.trans (harm_all r1).2.2.1.symm
          have := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp heq; omega
        · rename_i r2 k2 htj
          have hok2 := htag_ok j; rw [htj] at hok2
          by_cases hr : r1 = r2
          · subst hr
            have hk : k1 = k2 := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp hij
            rw [hti, htj, hk]
          · exact False.elim (harm_disj r1 r2 hr k1 hok1.1 hok1.2 k2 hok2.1 hok2.2 hij)
    -- Exclude Ẽ_6: ¬ (2 ≤ L r0)
    have hL0_eq1 : L r0 = 1 := by
      by_contra hne1
      have h20 : 2 ≤ L r0 := by have := hL_pos r0; omega
      have h21 : 2 ≤ L r1 := by omega
      have h22 : 2 ≤ L r2 := by omega
      let tag : Fin 7 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r0, 2), some (r1, 1), some (r1, 2), some (r2, 1), some (r2, 2)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 7, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 7 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 7 → ℝ := ![3, 2, 1, 2, 1, 2, 1]
      let edges : List (Fin 7 × Fin 7) := [(0,1), (1,2), (0,3), (3,4), (0,5), (5,6)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r0).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
    -- Exclude Ẽ_7: ¬ (3 ≤ L r1)
    have hL1_le2 : L r1 ≤ 2 := by
      by_contra hgt2
      have h31 : 3 ≤ L r1 := by omega
      have h32 : 3 ≤ L r2 := by omega
      have h10 : 1 ≤ L r0 := hL_pos r0
      let tag : Fin 8 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r1, 1), some (r1, 2), some (r1, 3), some (r2, 1), some (r2, 2), some (r2, 3)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 8, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 8 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 8 → ℝ := ![4, 2, 3, 2, 1, 3, 2, 1]
      let edges : List (Fin 8 × Fin 8) := [(0,1), (0,2), (2,3), (3,4), (0,5), (5,6), (6,7)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 2 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 2 (by omega)).2
    -- Exclude Ẽ_8: ¬ (L r1 = 2) (since m ≥ 12 forces L r2 ≥ 8 ≥ 5!)
    have hL1_eq1 : L r1 = 1 := by
      by_contra hne1
      have h21 : L r1 = 2 := by have := hL_pos r1; omega
      have h52 : 5 ≤ L r2 := by omega
      have h10 : 1 ≤ L r0 := hL_pos r0
      let tag : Fin 9 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r1, 1), some (r1, 2), some (r2, 1), some (r2, 2), some (r2, 3), some (r2, 4), some (r2, 5)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 9, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 9 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 9 → ℝ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      let edges : List (Fin 9 × Fin 9) := [(0,1), (0,2), (2,3), (0,4), (4,5), (5,6), (6,7), (7,8)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 2 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 3 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 4 (by omega)).2
    -- Now L r0 = 1, L r1 = 1, L r2 = m - 3: explicit D_m embedding!
    have hL2_eq : (arm r2).length = m - 2 := by omega
    -- Bijection label : Fin m ≃ Fin m mapping:
    -- 0 ↦ nbr r0 (leaf 1), 1 ↦ nbr r1 (leaf 2), 2 ↦ c (center), k (3 ≤ k < m) ↦ (arm r2)[k - 2]!
    let lbl : Fin m → Fin m := fun idx =>
      if idx.val = 0 then nbr r0
      else if idx.val = 1 then nbr r1
      else (arm r2)[idx.val - 2]'(by omega)
    have hlbl_inj : Function.Injective lbl := by
      intro i j hij
      have hne_c : ∀ (r : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < (arm r).length), (arm r)[k]'hk ≠ c := by
        intro r k hk1 hk e; rw [← (harm_all r).2.2.1] at e
        have := (List.Nodup.getElem_inj_iff (harm_all r).2.1).mp e; omega
      have h0_eq : nbr r0 = (arm r0)[1]'(by omega) := (harm_all r0).2.2.2.1.symm
      have h1_eq : nbr r1 = (arm r1)[1]'(by omega) := (harm_all r1).2.2.2.1.symm
      dsimp [lbl] at hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · ext; omega
      · rw [if_pos hi0, if_neg hj0] at hij
        by_cases hj1 : j.val = 1
        · rw [if_pos hj1] at hij; exact absurd (hnbr_inj hij) hr01
        · rw [if_neg hj1] at hij
          by_cases hj2 : j.val = 2
          · have : (arm r2)[j.val - 2]'(by omega) = c :=
              (show (arm r2)[j.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h0_eq] at hij; exact absurd hij (hne_c r0 1 (by omega) _)
          · rw [h0_eq] at hij; exact absurd hij (harm_disj r0 r2 hr02 1 (by omega) _ (j.val - 2) (by omega) _)
      · rw [if_neg hi0, if_pos hj0] at hij
        by_cases hi1 : i.val = 1
        · rw [if_pos hi1] at hij; exact absurd (hnbr_inj hij) hr01.symm
        · rw [if_neg hi1] at hij
          by_cases hi2 : i.val = 2
          · have : (arm r2)[i.val - 2]'(by omega) = c :=
              (show (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h0_eq] at hij; exact absurd hij.symm (hne_c r0 1 (by omega) _)
          · rw [h0_eq] at hij; exact absurd hij.symm (harm_disj r0 r2 hr02 1 (by omega) _ (i.val - 2) (by omega) _)
      · rw [if_neg hi0, if_neg hj0] at hij
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · ext; omega
        · rw [if_pos hi1, if_neg hj1] at hij
          by_cases hj2 : j.val = 2
          · have : (arm r2)[j.val - 2]'(by omega) = c :=
              (show (arm r2)[j.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h1_eq] at hij; exact absurd hij (hne_c r1 1 (by omega) _)
          · rw [h1_eq] at hij; exact absurd hij (harm_disj r1 r2 hr12 1 (by omega) _ (j.val - 2) (by omega) _)
        · rw [if_neg hi1, if_pos hj1] at hij
          by_cases hi2 : i.val = 2
          · have : (arm r2)[i.val - 2]'(by omega) = c :=
              (show (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h1_eq] at hij; exact absurd hij.symm (hne_c r1 1 (by omega) _)
          · rw [h1_eq] at hij; exact absurd hij.symm (harm_disj r1 r2 hr12 1 (by omega) _ (i.val - 2) (by omega) _)
        · rw [if_neg hi1, if_neg hj1] at hij
          have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hij; ext; omega
    let eL : Fin m ≃ Fin m := Equiv.ofBijective lbl (Finite.injective_iff_bijective.mp hlbl_inj)
    -- Standard D_m vectors on Fin (m + 1):
    -- idx 0 -> e_0 + e_1; idx 1 -> e_1 - e_0; idx k (k ≥ 2) -> e_k - e_{k-1}
    let stdD : Fin m → Fin (m + 1) → ℤ := fun idx k =>
      if idx.val = 0 then (if k.val = 0 then 1 else 0) + (if k.val = 1 then 1 else 0)
      else if idx.val = 1 then (if k.val = 1 then 1 else 0) - (if k.val = 0 then 1 else 0)
      else (if k.val = idx.val then 1 else 0) - (if k.val = idx.val - 1 then 1 else 0)
    refine ⟨fun v => stdD (eL.symm v), fun v1 v2 => ?_⟩
    set i := eL.symm v1; set j := eL.symm v2
    have hv1 : v1 = lbl i := (eL.apply_symm_apply v1).symm
    have hv2 : v2 = lbl j := (eL.apply_symm_apply v2).symm
    rw [hv1, hv2]
    -- Compute dot of stdD i and stdD j explicitly!
    have hstd_dot : ∑ k : Fin (m + 1), (stdD i k : ℝ) * (stdD j k : ℝ) =
        if i = j then 2
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
                (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
                (2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) then -1 else 0 := by
      have hkd : ∀ a b : ℕ, a < m + 1 → b < m + 1 →
          ∑ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if a = b then 1 else 0 := by
        intro a b ha hb
        have h1 : ∀ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if k = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
          intro k; by_cases hka : k.val = a
          · have hke : k = ⟨a, ha⟩ := Fin.ext hka
            subst hke; by_cases hab : a = b <;> simp [hab]
          · have hke : k ≠ ⟨a, ha⟩ := fun e => hka (congrArg Fin.val e)
            simp [hka, hke]
        simp_rw [h1]; simp
      dsimp [stdD]
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hi0, hj0, ↓reduceIte, hij, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
        simp_rw [add_mul, mul_add, sum_add_distrib]
        rw [hkd 0 0 (by omega) (by omega), hkd 0 1 (by omega) (by omega),
            hkd 1 0 (by omega) (by omega), hkd 1 1 (by omega) (by omega)]; norm_num
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hj1, ↓reduceIte, hij, hi0, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
          rw [hkd 0 1 (by omega) (by omega), hkd 0 0 (by omega) (by omega),
              hkd 1 1 (by omega) (by omega), hkd 1 0 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hj1, ↓reduceIte, hij, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
          rw [hkd 0 j.val (by omega) (by omega), hkd 0 (j.val - 1) (by omega) (by omega),
              hkd 1 j.val (by omega) (by omega), hkd 1 (j.val - 1) (by omega) (by omega)]
          by_cases hj2 : j.val = 2
          · simp [hi0, hj0, hj1, hj2]
          · have hjm1 : j.val - 1 ≠ 1 := by omega
            have hjm0 : j.val - 1 ≠ 0 := by omega
            simp [hi0, hj0, hj1, hj2, hjm1, hjm0, Ne.symm]
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, ↓reduceIte, hij, hj0, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
          rw [hkd 1 0 (by omega) (by omega), hkd 1 1 (by omega) (by omega),
              hkd 0 0 (by omega) (by omega), hkd 0 1 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, ↓reduceIte, hij, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
          rw [hkd i.val 0 (by omega) (by omega), hkd i.val 1 (by omega) (by omega),
              hkd (i.val - 1) 0 (by omega) (by omega), hkd (i.val - 1) 1 (by omega) (by omega)]
          by_cases hi2 : i.val = 2
          · simp [hi0, hi1, hj0, hi2]
          · have him1 : i.val - 1 ≠ 1 := by omega
            have him0 : i.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hi2, him1, him0]
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · have hij : i = j := Fin.ext (by omega)
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd 1 1 (by omega) (by omega), hkd 1 0 (by omega) (by omega),
              hkd 0 1 (by omega) (by omega), hkd 0 0 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd 1 j.val (by omega) (by omega), hkd 1 (j.val - 1) (by omega) (by omega),
              hkd 0 j.val (by omega) (by omega), hkd 0 (j.val - 1) (by omega) (by omega)]
          by_cases hj2 : j.val = 2
          · simp [hi0, hi1, hj0, hj1, hj2]
          · have hjm1 : j.val - 1 ≠ 1 := by omega
            have hjm0 : j.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hj1, hj2, hjm1, hjm0, Ne.symm]
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd i.val 1 (by omega) (by omega), hkd i.val 0 (by omega) (by omega),
              hkd (i.val - 1) 1 (by omega) (by omega), hkd (i.val - 1) 0 (by omega) (by omega)]
          by_cases hi2 : i.val = 2
          · simp [hi0, hi1, hj0, hj1, hi2]
          · have him1 : i.val - 1 ≠ 1 := by omega
            have him0 : i.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hj1, hi2, him1, him0]
        · simp only [hi1, hj1, ↓reduceIte, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd i.val j.val (by omega) (by omega), hkd i.val (j.val - 1) (by omega) (by omega),
              hkd (i.val - 1) j.val (by omega) (by omega), hkd (i.val - 1) (j.val - 1) (by omega) (by omega)]
          by_cases hij : i = j
          · rw [hij]; simp [show j.val ≠ j.val - 1 by omega, show j.val - 1 ≠ j.val by omega]; norm_num
          · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
            have hne' : i.val - 1 ≠ j.val - 1 := by omega
            by_cases h1 : i.val + 1 = j.val
            · have h1a : i.val = j.val - 1 := by omega
              have h1b : i.val - 1 ≠ j.val := by omega
              rw [if_neg hne, if_pos h1a, if_neg h1b, if_neg hne']
              simp [hij, h1, hi0, hi1, hj0, hj1, show 2 ≤ i.val by omega, show 2 ≤ j.val by omega]
            · by_cases h2 : j.val + 1 = i.val
              · have h2a : i.val - 1 = j.val := by omega
                have h2b : i.val ≠ j.val - 1 := by omega
                rw [if_neg hne, if_neg h2b, if_pos h2a, if_neg hne']
                simp [hij, h1, h2, hi0, hi1, hj0, hj1, show 2 ≤ i.val by omega, show 2 ≤ j.val by omega]
              · have h3a : i.val ≠ j.val - 1 := by omega
                have h3b : i.val - 1 ≠ j.val := by omega
                simp [hij, hne, hne', h1, h2, h3a, h3b, hi0, hi1, hj0, hj1]
    dsimp only; rw [show eL.symm (lbl i) = i from eL.symm_apply_apply i,
      show eL.symm (lbl j) = j from eL.symm_apply_apply j, hstd_dot]
    by_cases hij : i = j
    · rw [hij]; simp [hnorm]
    · simp only [hij, ↓reduceIte]
      have hlbl_ne : lbl i ≠ lbl j := fun e => hij (hlbl_inj e)
      -- Every edge of D_m is an actual edge of adjD; conversely, by acyclicity / arm closure, no other pair is adjacent!
      -- Wait: if (i, j) is NOT a D_m edge, could adjD (lbl i) (lbl j) hold?
      -- NO! Because:
      -- - lbl 0 = nbr r0 has L r0 = 1, so its ONLY neighbor in arm r0 is c = lbl 2, and by harm_closed all its neighbors are in arm r0 = {c, nbr r0}!
      -- - lbl 1 = nbr r1 has L r1 = 1, so its ONLY neighbor is c = lbl 2!
      -- - lbl 2 = c has degree 3, and its 3 neighbors are nbr r0 = lbl 0, nbr r1 = lbl 1, nbr r2 = lbl 3!
      -- - lbl k (k ≥ 3) is (arm r2)[k - 2] with deg ≤ 2, whose ONLY neighbors are (arm r2)[k-3] = lbl (k-1) and (if k+1 < m) (arm r2)[k-1] = lbl (k+1)!
      have hdot_iff : adjD (lbl i) (lbl j) ↔
          (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
        constructor
        · intro hadj_ij
          by_cases hi0 : i.val = 0
          · have hli0 : lbl i = (arm r0)[1]'(by omega) := by simp [lbl, hi0, (harm_all r0).2.2.2.1]
            rw [hli0] at hadj_ij
            have hj_mem := harm_closed r0 1 (by omega) (by omega) (lbl j) hadj_ij
            have hj_eq := last_nbr_is_pred α hli hnorm hobtuse (arm r0) (harm_all r0).1 (harm_all r0).2.1
              (harm_all r0).2.2.2.2.1 (lbl j) hj_mem (by
                have : (arm r0)[(arm r0).length - 1]'(by omega) = (arm r0)[1]'(by omega) := by congr 1
                rw [this]; exact hadj_ij)
            have hjc : lbl j = c :=
              hj_eq.trans ((show (arm r0)[(arm r0).length - 2]'(by omega) = (arm r0)[0]'(by omega) by congr 1; omega).trans (harm_all r0).2.2.1)
            have hj2 : j.val = 2 := by
              have hc_lbl : lbl ⟨2, by omega⟩ = c := by simp [lbl, (harm_all r2).2.2.1]
              have := hlbl_inj (hjc.trans hc_lbl.symm); exact congrArg Fin.val this
            exact Or.inl ⟨hi0, hj2⟩
          · by_cases hi1 : i.val = 1
            · have hli1 : lbl i = (arm r1)[1]'(by omega) := by simp [lbl, hi1, (harm_all r1).2.2.2.1]
              rw [hli1] at hadj_ij
              have hj_mem := harm_closed r1 1 (by omega) (by omega) (lbl j) hadj_ij
              have hj_eq := last_nbr_is_pred α hli hnorm hobtuse (arm r1) (harm_all r1).1 (harm_all r1).2.1
                (harm_all r1).2.2.2.2.1 (lbl j) hj_mem (by
                  have : (arm r1)[(arm r1).length - 1]'(by omega) = (arm r1)[1]'(by omega) := by congr 1
                  rw [this]; exact hadj_ij)
              have hjc : lbl j = c :=
                hj_eq.trans ((show (arm r1)[(arm r1).length - 2]'(by omega) = (arm r1)[0]'(by omega) by congr 1; omega).trans (harm_all r1).2.2.1)
              have hj2 : j.val = 2 := by
                have hc_lbl : lbl ⟨2, by omega⟩ = c := by simp [lbl, (harm_all r2).2.2.1]
                have := hlbl_inj (hjc.trans hc_lbl.symm); exact congrArg Fin.val this
              exact Or.inr (Or.inr (Or.inl ⟨hi1, hj2⟩))
            · by_cases hi2 : i.val = 2
              · have hli2 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
                rw [hli2] at hadj_ij
                have hjNc : lbl j ∈ Nc := mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
                let r := eN.symm ⟨lbl j, hjNc⟩
                have hjr : lbl j = nbr r := by simp [nbr, r]
                have hr_cases : r = r0 ∨ r = r1 ∨ r = r2 := by
                  have h0 := r0.isLt; have h1 := r1.isLt; have h2 := r2.isLt; have h3 := r.isLt
                  have n01 : r0.val ≠ r1.val := fun e => hr01 (Fin.ext e)
                  have n02 : r0.val ≠ r2.val := fun e => hr02 (Fin.ext e)
                  have n12 : r1.val ≠ r2.val := fun e => hr12 (Fin.ext e)
                  rcases (show r.val = r0.val ∨ r.val = r1.val ∨ r.val = r2.val by omega) with h | h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exact Or.inr (Or.inr (Fin.ext h))
                rcases hr_cases with hr | hr | hr
                · rw [hr] at hjr
                  have hj0 : j.val = 0 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl] : nbr r0 = lbl ⟨0, by omega⟩)))
                  exact Or.inr (Or.inl ⟨hi2, hj0⟩)
                · rw [hr] at hjr
                  have hj1 : j.val = 1 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl] : nbr r1 = lbl ⟨1, by omega⟩)))
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi2, hj1⟩)))
                · rw [hr] at hjr
                  have hj3 : j.val = 3 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl, (harm_all r2).2.2.2.1] : nbr r2 = lbl ⟨3, by omega⟩)))
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)))
              · -- i.val ≥ 3: lbl i = (arm r2)[i.val - 2]
                have hli_eq : lbl i = (arm r2)[i.val - 2]'(by omega) := by simp [lbl, hi0, hi1]
                rw [hli_eq] at hadj_ij
                have hj_mem := harm_closed r2 (i.val - 2) (by omega) (by omega) (lbl j) hadj_ij
                obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_mem
                have hj_val : j.val = idx + 2 := by
                  have hlbl_idx : lbl ⟨idx + 2, by omega⟩ = (arm r2)[idx]'hidx_lt := by
                    simp [lbl]
                  have := hlbl_inj (hidx_eq.symm.trans hlbl_idx.symm)
                  exact congrArg Fin.val this
                by_cases hlast : i.val - 2 = (arm r2).length - 1
                · have hj_pred := last_nbr_is_pred α hli hnorm hobtuse (arm r2) (harm_all r2).1 (harm_all r2).2.1
                    (harm_all r2).2.2.2.2.1 (lbl j) hj_mem (by
                      have : (arm r2)[(arm r2).length - 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; exact hlast.symm
                      rw [this]; exact hadj_ij)
                  rw [← hidx_eq] at hj_pred
                  have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hj_pred
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)))
                · have hne_c : (arm r2)[i.val - 2]'(by omega) ≠ c := by
                    intro e
                    have e' : (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
                      e.trans (harm_all r2).2.2.1.symm
                    have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp e'; omega
                  have hdeg2 := hdeg_other _ hne_c
                  let prev := (arm r2)[i.val - 3]'(by omega)
                  let next := (arm r2)[i.val - 1]'(by omega)
                  have hprev : adjD ((arm r2)[i.val - 2]'(by omega)) prev := by
                    have h := (harm_all r2).2.2.2.2.1 (i.val - 3) (by omega)
                    have : (arm r2)[i.val - 3 + 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; omega
                    rw [this] at h; exact hsym h
                  have hnext : adjD ((arm r2)[i.val - 2]'(by omega)) next := by
                    have h := (harm_all r2).2.2.2.2.1 (i.val - 2) (by omega)
                    have : (arm r2)[i.val - 2 + 1]'(by omega) = (arm r2)[i.val - 1]'(by omega) := by congr 1; omega
                    rw [this] at h; exact h
                  have hpn_ne : prev ≠ next := fun e => by
                    have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp e; omega
                  have hpair_eq : ({prev, next} : Finset (Fin m)) = univ.filter (adjD ((arm r2)[i.val - 2]'(by omega))) :=
                    Finset.eq_of_subset_of_card_le (by
                      intro z hz; simp only [mem_insert, mem_singleton] at hz
                      rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩)
                      (by rw [card_pair hpn_ne]; exact hdeg2)
                  have hj_in : lbl j ∈ ({prev, next} : Finset (Fin m)) := hpair_eq ▸ mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
                  simp only [mem_insert, mem_singleton, ← hidx_eq] at hj_in
                  rcases hj_in with h1 | h2
                  · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp h1
                    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)))
                  · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp h2
                    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)))
        · rintro (⟨hi0, hj2⟩ | ⟨hi2, hj0⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩ | ⟨hi2, hj2, hstep⟩)
          · have h1 : lbl i = nbr r0 := by simp [lbl, hi0]
            have h2 : lbl j = c := by simp [lbl, hj2, (harm_all r2).2.2.1]
            rw [h1, h2]; exact hsym (hnbr_adj r0)
          · have h1 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
            have h2 : lbl j = nbr r0 := by simp [lbl, hj0]
            rw [h1, h2]; exact hnbr_adj r0
          · have h1 : lbl i = nbr r1 := by simp [lbl, hi1]
            have h2 : lbl j = c := by simp [lbl, hj2, (harm_all r2).2.2.1]
            rw [h1, h2]; exact hsym (hnbr_adj r1)
          · have h1 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
            have h2 : lbl j = nbr r1 := by simp [lbl, hj1]
            rw [h1, h2]; exact hnbr_adj r1
          · have h1 : lbl i = (arm r2)[i.val - 2]'(by omega) := by simp [lbl, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
            have h2 : lbl j = (arm r2)[j.val - 2]'(by omega) := by simp [lbl, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
            rw [h1, h2]
            rcases hstep with h12 | h21
            · have h := (harm_all r2).2.2.2.2.1 (i.val - 2) (by omega)
              have heq : (arm r2)[i.val - 2 + 1]'(by omega) = (arm r2)[j.val - 2]'(by omega) := by congr 1; omega
              rw [heq] at h; exact h
            · have h := (harm_all r2).2.2.2.2.1 (j.val - 2) (by omega)
              have heq : (arm r2)[j.val - 2 + 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; omega
              rw [heq] at h; exact hsym h
      split_ifs with hcond
      · exact (hdot_iff.mpr hcond).2
      · rcases hobtuse (lbl i) (lbl j) hlbl_ne with h0 | h1
        · exact h0
        · exact absurd (hdot_iff.mp ⟨hlbl_ne, h1⟩) hcond
  · -- Case A_m: every vertex has degree ≤ 2!
    push Not at hdeg3
    have hdeg_le2 : ∀ v : Fin m, (univ.filter (adjD v)).card ≤ 2 := fun v => by
      have := hdeg_le3 v; have := hdeg3 v; omega
    -- First extend [0] to find a leaf `a` of degree 1.
    obtain ⟨q0, hq0len, hq0nd, _, hq0ch, hq0max⟩ :=
      extend_simple_path adjD hirr [⟨0, by omega⟩] (by simp) (by simp) (by intro i hi; simp at hi)
    simp only [List.length_singleton] at hq0len
    have hq0_ge2 : 2 ≤ q0.length := by
      by_contra hlt2
      have hlen1 : q0.length = 1 := by omega
      have h1_closed : q0.toFinset = univ := hclosed_univ q0.toFinset
        ⟨q0[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩ (fun a ha y hay => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
          have hi_eq : i = q0.length - 1 := by omega
          subst hi_eq; exact List.mem_toFinset.mpr (hq0max y hay))
      have hcard := congrArg Finset.card h1_closed
      rw [List.toFinset_card_of_nodup hq0nd, card_univ, Fintype.card_fin] at hcard; omega
    let a := q0[q0.length - 1]'(by omega)
    have ha_deg1 : (univ.filter (adjD a)).card = 1 := by
      let pred := q0[q0.length - 2]'(by omega)
      have hpred : adjD a pred := by
        have h := hq0ch (q0.length - 2) (by omega)
        have : q0[q0.length - 2 + 1]'(by omega) = a := by dsimp [a]; congr 1; omega
        rw [this] at h; exact hsym h
      have heq : univ.filter (adjD a) = {pred} := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hay
          exact last_nbr_is_pred α hli hnorm hobtuse q0 hq0_ge2 hq0nd hq0ch y (hq0max y hay) hay
        · rintro rfl; exact hpred
      rw [heq, card_singleton]
    obtain ⟨q, hqlen, hqnd, hqpref, hqch, hqmax⟩ :=
      extend_simple_path adjD hirr [a] (by simp) (by simp) (by intro i hi; simp at hi)
    simp only [List.length_singleton] at hqlen
    have hq_ge2 : 2 ≤ q.length := by
      by_contra hlt2
      have hlen1 : q.length = 1 := by omega
      have h1_closed : q.toFinset = univ := hclosed_univ q.toFinset
        ⟨q[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩ (fun x hx y hxy => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
          have hi_eq : i = q.length - 1 := by omega
          subst hi_eq; exact List.mem_toFinset.mpr (hqmax y hxy))
      have hcard := congrArg Finset.card h1_closed
      rw [List.toFinset_card_of_nodup hqnd, card_univ, Fintype.card_fin] at hcard; omega
    have hq0_eq : q[0]'(by omega) = a := by simpa using hqpref 0 (by simp)
    have hq_univ : q.toFinset = univ := by
      refine hclosed_univ q.toFinset ⟨a, List.mem_toFinset.mpr (hq0_eq ▸ List.getElem_mem _)⟩ ?_
      intro x hx y hxy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : adjD a (q[1]'(by omega)) := hq0_eq ▸ hqch 0 (by omega)
        have hsub : ({q[1]'(by omega)} : Finset (Fin m)) ⊆ univ.filter (adjD a) := by
          intro z hz; rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, h1⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton, ha_deg1])
        have hy1 : y ∈ ({q[1]'(by omega)} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hq0_eq ▸ hxy⟩
        rw [mem_singleton.mp hy1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      · by_cases hlast : i = q.length - 1
        · subst hlast; exact List.mem_toFinset.mpr (hqmax y hxy)
        · let prev := q[i - 1]'(by omega); let next := q[i + 1]'(by omega)
          have hprev : adjD (q[i]'hi) prev := by
            have h := hqch (i - 1) (by omega)
            have : q[i - 1 + 1]'(by omega) = q[i]'hi := by congr 1; omega
            rw [this] at h; exact hsym h
          have hnext : adjD (q[i]'hi) next := hqch i (by omega)
          have hpn : prev ≠ next := fun e => by have := (List.Nodup.getElem_inj_iff hqnd).mp e; omega
          have hsub_pn : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD (q[i]'hi)) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, hprev⟩
            · exact mem_filter.mpr ⟨mem_univ _, hnext⟩
          have heq := Finset.eq_of_subset_of_card_le hsub_pn (by rw [card_pair hpn]; exact hdeg_le2 (q[i]'hi))
          have hyin : y ∈ ({prev, next} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hxy⟩
          simp only [mem_insert, mem_singleton] at hyin
          rcases hyin with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
    have hq_len_m : q.length = m := by
      have hcard := congrArg Finset.card hq_univ
      rw [List.toFinset_card_of_nodup hqnd, card_univ, Fintype.card_fin] at hcard; exact hcard
    let lbl : Fin m → Fin m := fun idx => q[idx.val]'(by omega)
    have hlbl_inj : Function.Injective lbl := fun i j hij => by
      have := (List.Nodup.getElem_inj_iff hqnd).mp hij; ext; exact this
    let eL : Fin m ≃ Fin m := Equiv.ofBijective lbl (Finite.injective_iff_bijective.mp hlbl_inj)
    let stdA : Fin m → Fin (m + 1) → ℤ := fun idx k =>
      (if k.val = idx.val then 1 else 0) - (if k.val = idx.val + 1 then 1 else 0)
    refine ⟨fun v => stdA (eL.symm v), fun v1 v2 => ?_⟩
    set i := eL.symm v1; set j := eL.symm v2
    have hv1 : v1 = lbl i := (eL.apply_symm_apply v1).symm
    have hv2 : v2 = lbl j := (eL.apply_symm_apply v2).symm
    rw [hv1, hv2]
    have hstd_dot : ∑ k : Fin (m + 1), (stdA i k : ℝ) * (stdA j k : ℝ) =
        if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
      have hkd : ∀ a b : ℕ, a < m + 1 → b < m + 1 →
          ∑ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if a = b then 1 else 0 := by
        intro a b ha hb
        have h1 : ∀ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if k = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
          intro k; by_cases hka : k.val = a
          · have hke : k = ⟨a, ha⟩ := Fin.ext hka
            subst hke; by_cases hab : a = b <;> simp [hab]
          · have hke : k ≠ ⟨a, ha⟩ := fun e => hka (congrArg Fin.val e)
            simp [hka, hke]
        simp_rw [h1]; simp
      dsimp [stdA]; simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      simp_rw [sub_mul, mul_sub, sum_sub_distrib]
      rw [hkd i.val j.val (by omega) (by omega), hkd i.val (j.val + 1) (by omega) (by omega),
          hkd (i.val + 1) j.val (by omega) (by omega), hkd (i.val + 1) (j.val + 1) (by omega) (by omega)]
      by_cases hij : i = j
      · rw [hij]; simp [show j.val ≠ j.val + 1 by omega, show j.val + 1 ≠ j.val by omega]; norm_num
      · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        have hne' : i.val + 1 ≠ j.val + 1 := by omega
        by_cases h1 : i.val + 1 = j.val
        · have h1a : i.val ≠ j.val + 1 := by omega
          rw [if_neg hij, if_neg hne, if_neg h1a, if_pos h1, if_neg hne', if_pos (Or.inl h1)]; norm_num
        · by_cases h2 : j.val + 1 = i.val
          · have h2a : i.val + 1 ≠ j.val := by omega
            rw [if_neg hij, if_neg hne, if_pos h2.symm, if_neg h2a, if_neg hne', if_pos (Or.inr h2)]; norm_num
          · have h3a : i.val ≠ j.val + 1 := by omega
            have h3b : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            rw [if_neg hij, if_neg hne, if_neg h3a, if_neg h1, if_neg hne', if_neg h3b]; norm_num
    dsimp only; rw [show eL.symm (lbl i) = i from eL.symm_apply_apply i,
      show eL.symm (lbl j) = j from eL.symm_apply_apply j, hstd_dot]
    by_cases hij : i = j
    · rw [hij]; simp [hnorm]
    · simp only [hij, ↓reduceIte]
      have hlbl_ne : lbl i ≠ lbl j := fun e => hij (hlbl_inj e)
      have hdot_iff : adjD (lbl i) (lbl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        constructor
        · intro hadj_ij
          by_cases hi0 : i.val = 0
          · have h1 : adjD a (q[1]'(by omega)) := hq0_eq ▸ hqch 0 (by omega)
            have hsub : ({q[1]'(by omega)} : Finset (Fin m)) ⊆ univ.filter (adjD a) := fun z hz => by
              rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, h1⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton, ha_deg1])
            have hli : lbl i = a := by dsimp [lbl]; rw [← hq0_eq]; congr 1
            have hy1 : lbl j ∈ ({q[1]'(by omega)} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hli ▸ hadj_ij⟩
            have hj1 := (List.Nodup.getElem_inj_iff hqnd).mp (mem_singleton.mp hy1)
            exact Or.inl (by omega)
          · by_cases hlast : i.val = q.length - 1
            · have hj_pred := last_nbr_is_pred α hli hnorm hobtuse q hq_ge2 hqnd hqch (lbl j)
                (List.getElem_mem _) (by
                  have : q[q.length - 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1; exact hlast.symm
                  rw [this]; exact hadj_ij)
              have := (List.Nodup.getElem_inj_iff hqnd).mp hj_pred
              exact Or.inr (by omega)
            · let prev := q[i.val - 1]'(by omega); let next := q[i.val + 1]'(by omega)
              have hprev : adjD (lbl i) prev := by
                have h := hqch (i.val - 1) (by omega)
                have : q[i.val - 1 + 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1; omega
                rw [this] at h; exact hsym h
              have hnext : adjD (lbl i) next := hqch i.val (by omega)
              have hpn : prev ≠ next := fun e => by have := (List.Nodup.getElem_inj_iff hqnd).mp e; omega
              have hsub_pn : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD (lbl i)) := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, hprev⟩
                · exact mem_filter.mpr ⟨mem_univ _, hnext⟩
              have heq := Finset.eq_of_subset_of_card_le hsub_pn (by rw [card_pair hpn]; exact hdeg_le2 (lbl i))
              have hyin : lbl j ∈ ({prev, next} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
              simp only [mem_insert, mem_singleton] at hyin
              rcases hyin with h1 | h2
              · have := (List.Nodup.getElem_inj_iff hqnd).mp h1; exact Or.inr (by omega)
              · have := (List.Nodup.getElem_inj_iff hqnd).mp h2; exact Or.inl (by omega)
        · rintro (h12 | h21)
          · have h := hqch i.val (by omega)
            have : q[i.val + 1]'(by omega) = lbl j := by dsimp [lbl]; congr 1
            rw [this] at h; exact h
          · have h := hqch j.val (by omega)
            have : q[j.val + 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1
            rw [this] at h; exact hsym h
      split_ifs with hcond
      · exact (hdot_iff.mpr hcond).2
      · rcases hobtuse (lbl i) (lbl j) hlbl_ne with h0 | h1
        · exact h0
        · exact absurd (hdot_iff.mp ⟨hlbl_ne, h1⟩) hcond

set_option maxHeartbeats 4000000 in
/-- Final Stage 2 theorem: from the actual Deficit-19 root vectors `u : R → P → ℝ`,
construct a connected simple graph `G = (V, E)` on `|V| ≤ 20` active coordinates with
distinct 2-element supports `e1 p ≠ e2 p` and exact Gram match `u p ↔ e_{e1 p} + e_{e2 p}`! -/
theorem actual_unsigned_edge_model
    {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (u : R → P → ℝ) (adj : R → R → Prop) [DecidableRel adj]
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (hR70 : 70 ≤ Fintype.card R)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 20)
    (hdeg12 : ∀ p, 12 ≤ (univ.filter (adj p)).card)
    (hcomm4 : ∀ p q, p ≠ q → ¬ adj p q → (univ.filter (adj p) ∩ univ.filter (adj q)).card ≤ 4)
    (hconnR : ∀ p q : R, ∃ k, Walk adj k p q)
    (h2dist : ∀ {n r : ℕ} (v : Fin n → Fin r → ℝ),
      (∀ i, ∑ a : Fin r, v i a * v i a = 2) →
      (∀ i j, i ≠ j → (∑ a : Fin r, v i a * v j a = 0) ∨ (∑ a : Fin r, v i a * v j a = 1)) →
      2 * n ≤ r * (r + 1)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (e1 e2 : R → V),
      Fintype.card V ≤ 21 ∧
      (∀ p, e1 p ≠ e2 p) ∧
      (∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) ∧
      (∀ p q : R, dot (u p) (u q) =
        dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
            (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0))) ∧
      (∀ v : V, ∃ p : R, e1 p = v ∨ e2 p = v) ∧
      (∀ v1 v2 : V, ∃ k, Walk (fun a b : V => ∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) k v1 v2) := by
  classical
  obtain ⟨m, α, hα_li, hα_norm, hα_obtuse, hu_span, hα_in_span, hconnD⟩ :=
    exists_connected_simple_basis u adj hnorm hgram hadj hconnR
  have hm_le19 : m ≤ 20 := by
    have hle : Submodule.span ℝ (Set.range α) ≤ Submodule.span ℝ (Set.range u) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hα_in_span i
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hα_li, Fintype.card_fin] at h1; omega
  -- Prove 12 ≤ m using h2dist on an orthonormal basis of span(range α)!
  have hm_ge12 : 12 ≤ m := by
    by_contra hlt12
    have hspan_eq : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range α) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
        obtain ⟨c, hc⟩ := hu_span p; rw [hc]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hα_in_span i
    -- Embed P → ℝ into EuclideanSpace ℝ P to get an orthonormal basis of span(range α)!
    let ESub := (Submodule.span ℝ (Set.range α)).map (EuclideanSpace.equiv P ℝ).symm.toLinearMap
    have hfinE : Module.finrank ℝ ESub = m := by
      rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card hα_li, Fintype.card_fin]
    let b := stdOrthonormalBasis ℝ ESub
    let eb : Fin m ≃ Fin (Module.finrank ℝ ESub) := finCongr hfinE.symm
    let eR : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
    let v : Fin (Fintype.card R) → Fin m → ℝ := fun i a =>
      @inner ℝ (EuclideanSpace ℝ P) _ ((EuclideanSpace.equiv P ℝ).symm (u (eR i))) (b (eb a)).1
    have hv_dot : ∀ i j : Fin (Fintype.card R), ∑ a : Fin m, v i a * v j a = dot (u (eR i)) (u (eR j)) := by
      intro i j
      have hmem : ∀ r : R, (EuclideanSpace.equiv P ℝ).symm (u r) ∈ ESub := fun r => by
        refine Submodule.mem_map.mpr ⟨u r, ?_, rfl⟩
        rw [← hspan_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      let xi : ESub := ⟨(EuclideanSpace.equiv P ℝ).symm (u (eR i)), hmem (eR i)⟩
      let xj : ESub := ⟨(EuclideanSpace.equiv P ℝ).symm (u (eR j)), hmem (eR j)⟩
      have hparseval := b.sum_inner_mul_inner xi xj
      have hsum_eq : ∑ a : Fin m, v i a * v j a = ∑ k : Fin (Module.finrank ℝ ESub), @inner ℝ ESub _ xi (b k) * @inner ℝ ESub _ (b k) xj := by
        refine Fintype.sum_equiv eb _ _ fun a => ?_
        have hsym_in : @inner ℝ ESub _ (b (eb a)) xj = @inner ℝ ESub _ xj (b (eb a)) := real_inner_comm _ _
        rw [hsym_in]; rfl
      rw [hsum_eq, hparseval]
      change @inner ℝ (EuclideanSpace ℝ P) _ ((EuclideanSpace.equiv P ℝ).symm (u (eR i)))
        ((EuclideanSpace.equiv P ℝ).symm (u (eR j))) = dot (u (eR i)) (u (eR j))
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dot, dotProduct, mul_comm]
    have hbd := h2dist v (fun i => by rw [hv_dot, hnorm]) (fun i j hij => by
      rw [hv_dot]; exact hgram _ _ (fun e => hij (eR.injective e)))
    have : m ≤ 11 := by omega
    nlinarith
  -- Apply dynkin_integral_model!
  obtain ⟨emb, hemb⟩ := dynkin_integral_model hm_ge12 α hα_li hα_norm hα_obtuse hconnD
  -- Transfer every u p to an integral vector z p : Fin (m + 1) → ℤ!
  let coeff : R → Fin m → ℤ := fun p => (hu_span p).choose
  have hcoeff : ∀ p, u p = ∑ i : Fin m, (coeff p i : ℝ) • α i := fun p => (hu_span p).choose_spec
  let z : R → Fin (m + 1) → ℤ := fun p k => ∑ i : Fin m, coeff p i * emb i k
  have hz_gram : ∀ p q : R, dot (u p) (u q) = ∑ k : Fin (m + 1), (z p k : ℝ) * (z q k : ℝ) := by
    intro p q
    rw [hcoeff p, hcoeff q, dot_sum_left]
    simp_rw [dot_sum_right, dot_smul_left, dot_smul_right, hemb]
    calc ∑ i : Fin m, ∑ j : Fin m, (coeff p i : ℝ) * ((coeff q j : ℝ) * ∑ k : Fin (m + 1), (emb i k : ℝ) * (emb j k : ℝ))
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (m + 1), (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m, (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)) := by
          trans (∑ i : Fin m, ∑ k : Fin (m + 1), ∑ j : Fin m, (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)))
          · exact sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ k : Fin (m + 1), (z p k : ℝ) * (z q k : ℝ) := by
          apply sum_congr rfl; intro k _
          dsimp [z]; push_cast; rw [sum_mul_sum]
  have hz_gram_int : ∀ p q : R, dot (u p) (u q) = ((∑ k : Fin (m + 1), z p k * z q k : ℤ) : ℝ) := fun p q => by
    rw [hz_gram p q]; push_cast; rfl
  let supp : R → Finset (Fin (m + 1)) := fun p => univ.filter fun k => z p k ≠ 0
  have hz_sq2 : ∀ p : R, ∑ k : Fin (m + 1), z p k * z p k = 2 := fun p => by
    have h := hz_gram_int p p; rw [hnorm p] at h; exact_mod_cast h.symm
  have hz_entry : ∀ p k, z p k = -1 ∨ z p k = 0 ∨ z p k = 1 := fun p k => by
    have hle : z p k * z p k ≤ 2 := by
      rw [← hz_sq2 p]; exact Finset.single_le_sum (fun a _ => mul_self_nonneg (z p a)) (mem_univ k)
    rcases le_or_gt (z p k) (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt 2 (z p k) with h2 | h2
      · nlinarith
      · omega
  have hsupp_card : ∀ p : R, (supp p).card = 2 := fun p => by
    have hsum : ∑ k : Fin (m + 1), z p k * z p k = ((supp p).card : ℤ) := by
      have h1 : ∀ k : Fin (m + 1), z p k * z p k = if z p k ≠ 0 then 1 else 0 := fun k => by
        rcases hz_entry p k with h | h | h <;> simp [h]
      rw [sum_congr rfl fun k _ => h1 k, sum_boole]
    have h2 := hz_sq2 p; rw [hsum] at h2; exact_mod_cast h2
  -- No two distinct roots share the same 2-element support!
  have hno_twin : ∀ p q : R, supp p = supp q → p = q := by
    intro p q hsup
    by_contra hpq
    obtain ⟨a, b, hab, hsp⟩ := Finset.card_eq_two.mp (hsupp_card p)
    have hsq : supp q = {a, b} := hsup.symm.trans hsp
    have hza_p : z p a = 1 ∨ z p a = -1 := by
      have hm : a ∈ supp p := hsp ▸ mem_insert_self a {b}
      have hne := (mem_filter.mp hm).2; rcases hz_entry p a with h | h | h <;> tauto
    have hzb_p : z p b = 1 ∨ z p b = -1 := by
      have hm : b ∈ supp p := hsp ▸ mem_insert_of_mem (mem_singleton_self b)
      have hne := (mem_filter.mp hm).2; rcases hz_entry p b with h | h | h <;> tauto
    have hza_q : z q a = 1 ∨ z q a = -1 := by
      have hm : a ∈ supp q := hsq ▸ mem_insert_self a {b}
      have hne := (mem_filter.mp hm).2; rcases hz_entry q a with h | h | h <;> tauto
    have hzb_q : z q b = 1 ∨ z q b = -1 := by
      have hm : b ∈ supp q := hsq ▸ mem_insert_of_mem (mem_singleton_self b)
      have hne := (mem_filter.mp hm).2; rcases hz_entry q b with h | h | h <;> tauto
    have hdot_pq : ∑ k : Fin (m + 1), z p k * z q k = z p a * z q a + z p b * z q b := by
      have h0 : ∀ k : Fin (m + 1), k ∉ ({a, b} : Finset (Fin (m + 1))) → z p k * z q k = 0 := fun k hk => by
        have hnot : k ∉ supp p := hsp ▸ hk
        have : z p k = 0 := by by_contra hne; exact hnot (mem_filter.mpr ⟨mem_univ _, hne⟩)
        rw [this, zero_mul]
      rw [← sum_subset (subset_univ {a, b}) (fun k _ hk => h0 k hk), sum_pair hab]
    have hdot01 : z p a * z q a + z p b * z q b = 0 ∨ z p a * z q a + z p b * z q b = 1 := by
      have h := hz_gram_int p q; rw [hdot_pq] at h
      rcases hgram p q hpq with h0 | h1
      · left; rw [h0] at h; exact_mod_cast h.symm
      · right; rw [h1] at h; exact_mod_cast h.symm
    have hprod_sum0 : z p a * z q a + z p b * z q b = 0 := by
      rcases hdot01 with h0 | h1
      · exact h0
      · exfalso
        rcases hza_p with h1' | h1' <;> rcases hza_q with h2' | h2' <;>
        rcases hzb_p with h3' | h3' <;> rcases hzb_q with h4' | h4' <;>
        (rw [h1', h2', h3', h4'] at h1; norm_num at h1)
    have hnot_adj : ¬ adj p q := fun h => by
      have h1 := ((hadj p q).mp h).2; rw [hz_gram_int, hdot_pq, hprod_sum0] at h1; norm_num at h1
    have hswap_wlog : ∃ i j : Fin (m + 1), i ≠ j ∧ supp p = {i, j} ∧ supp q = {i, j} ∧
        z p i = z q i ∧ z p j = -z q j := by
      by_cases hs : z p a = z q a
      · refine ⟨a, b, hab, hsp, hsq, hs, ?_⟩
        rcases hza_p with h1 | h1 <;> rcases hzb_p with h3 | h3 <;> rcases hzb_q with h4 | h4 <;>
        (rw [← hs, h1, h3, h4] at hprod_sum0; try norm_num at hprod_sum0; try omega)
      · refine ⟨b, a, hab.symm, by rw [hsp, pair_comm], by rw [hsq, pair_comm], ?_, ?_⟩ <;>
        (rcases hza_p with h1 | h1 <;> rcases hza_q with h2 | h2 <;>
         rcases hzb_p with h3 | h3 <;> rcases hzb_q with h4 | h4 <;>
         (rw [h1, h2, h3, h4] at hprod_sum0; rw [h1, h2] at hs; try norm_num at hprod_sum0; try omega))
    obtain ⟨i, j, hij, hsp', hsq', hsame, hopp⟩ := hswap_wlog
    -- Every neighbor r of p in adj is ALSO a neighbor of q!
    have hnbr_sub : univ.filter (adj p) ⊆ univ.filter (adj p) ∩ univ.filter (adj q) := by
      intro r hr
      have hpr : adj p r := (mem_filter.mp hr).2
      have hne_pr : p ≠ r := ((hadj p r).mp hpr).1
      have hne_qr : q ≠ r := fun e => hnot_adj (e ▸ hpr)
      refine mem_inter.mpr ⟨hr, mem_filter.mpr ⟨mem_univ _, (hadj q r).mpr ⟨hne_qr, ?_⟩⟩⟩
      have hdot_pr : ∑ k : Fin (m + 1), z p k * z r k = z p i * z r i + z p j * z r j := by
        have h0 : ∀ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) → z p k * z r k = 0 := fun k hk => by
          have : z p k = 0 := by by_contra hne; exact (hsp' ▸ hk) (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [this, zero_mul]
        rw [← sum_subset (subset_univ {i, j}) (fun k _ hk => h0 k hk), sum_pair hij]
      have hdot_qr : ∑ k : Fin (m + 1), z q k * z r k = z q i * z r i + z q j * z r j := by
        have h0 : ∀ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) → z q k * z r k = 0 := fun k hk => by
          have : z q k = 0 := by by_contra hne; exact (hsq' ▸ hk) (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [this, zero_mul]
        rw [← sum_subset (subset_univ {i, j}) (fun k _ hk => h0 k hk), sum_pair hij]
      have hpr1 : z p i * z r i + z p j * z r j = 1 := by
        have h := hz_gram_int p r; rw [((hadj p r).mp hpr).2, hdot_pr] at h; exact_mod_cast h.symm
      have hqr01 : z q i * z r i + z q j * z r j = 0 ∨ z q i * z r i + z q j * z r j = 1 := by
        have h := hz_gram_int q r; rw [hdot_qr] at h
        rcases hgram q r hne_qr with h0 | h1
        · left; rw [h0] at h; exact_mod_cast h.symm
        · right; rw [h1] at h; exact_mod_cast h.symm
      have hqr1 : z q i * z r i + z q j * z r j = 1 := by
        have hzi_p : z p i = 1 ∨ z p i = -1 := by
          have hm : i ∈ supp p := hsp' ▸ mem_insert_self i {j}
          have hne := (mem_filter.mp hm).2; rcases hz_entry p i with h | h | h <;> tauto
        have hzj_p : z p j = 1 ∨ z p j = -1 := by
          have hm : j ∈ supp p := hsp' ▸ mem_insert_of_mem (mem_singleton_self j)
          have hne := (mem_filter.mp hm).2; rcases hz_entry p j with h | h | h <;> tauto
        have hqi : z q i = z p i := hsame.symm
        have hqj : z q j = -z p j := by omega
        rw [hqi, hqj] at hqr01 ⊢
        rcases hzi_p with h1 | h1 <;> rcases hzj_p with h2 | h2 <;>
        rcases hz_entry r i with h3 | h3 | h3 <;> rcases hz_entry r j with h4 | h4 | h4 <;>
        (rw [h1, h2, h3, h4] at hpr1 hqr01 ⊢; try norm_num at hpr1; try norm_num at hqr01; try norm_num)
      rw [hz_gram_int, hdot_qr, hqr1]; norm_num
    have h14 := hdeg12 p
    have h4 := hcomm4 p q hpq hnot_adj
    have hle := card_le_card hnbr_sub
    omega
  -- Sign alignment at every active coordinate!
  let Vset : Finset (Fin (m + 1)) := univ.filter fun k => ∃ p : R, z p k ≠ 0
  let V := { k : Fin (m + 1) // k ∈ Vset }
  have hV_card : Fintype.card V ≤ 21 := by
    rw [Fintype.card_coe]
    have hle : Vset.card ≤ Fintype.card (Fin (m + 1)) := card_le_univ _
    rw [Fintype.card_fin] at hle; omega
  let wit : V → R := fun v => (mem_filter.mp v.2).2.choose
  have hwit : ∀ v : V, z (wit v) v.1 ≠ 0 := fun v => (mem_filter.mp v.2).2.choose_spec
  let sgn : V → ℤ := fun v => z (wit v) v.1
  have hsgn_pm : ∀ v : V, sgn v = 1 ∨ sgn v = -1 := fun v => by
    have hne := hwit v; rcases hz_entry (wit v) v.1 with h | h | h <;> tauto
  have hsgn_align : ∀ (p : R) (v : V), z p v.1 ≠ 0 → z p v.1 = sgn v := by
    intro p v hzp
    by_cases heq : p = wit v
    · subst heq; rfl
    · have hsupp_ne : supp p ≠ supp (wit v) := fun h => heq (hno_twin p (wit v) h)
      -- Their supports intersect at v.1, and cannot have size 2 intersection (since both have size 2 and are unequal),
      -- so supp p ∩ supp (wit v) = {v.1}!
      have hv_in : v.1 ∈ supp p ∩ supp (wit v) :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzp⟩, mem_filter.mpr ⟨mem_univ _, hwit v⟩⟩
      have hinter_eq : supp p ∩ supp (wit v) = {v.1} := by
        have hlt2 : (supp p ∩ supp (wit v)).card < 2 := by
          by_contra hge2
          have heq1 : supp p ∩ supp (wit v) = supp p :=
            Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hsupp_card p]; omega)
          have heq2 : supp p ∩ supp (wit v) = supp (wit v) :=
            Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hsupp_card (wit v)]; omega)
          exact hsupp_ne (heq1.symm.trans heq2)
        have hcard1 : (supp p ∩ supp (wit v)).card = 1 := by
          have := card_pos.mpr ⟨v.1, hv_in⟩; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcard1
        rw [hx] at hv_in ⊢; rw [mem_singleton.mp hv_in]
      have hdot_eq : ∑ k : Fin (m + 1), z p k * z (wit v) k = z p v.1 * sgn v := by
        have h0 : ∀ k : Fin (m + 1), k ≠ v.1 → z p k * z (wit v) k = 0 := fun k hk => by
          by_contra hne0
          have h1 : z p k ≠ 0 := left_ne_zero_of_mul hne0
          have h2 : z (wit v) k ≠ 0 := right_ne_zero_of_mul hne0
          have hmem : k ∈ supp p ∩ supp (wit v) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          rw [hinter_eq, mem_singleton] at hmem; exact hk hmem
        rw [Finset.sum_eq_single v.1 (fun k _ hk => h0 k hk) (fun h => absurd (mem_univ _) h)]
      have hdot01 : z p v.1 * sgn v = 0 ∨ z p v.1 * sgn v = 1 := by
        have h := hz_gram_int p (wit v); rw [hdot_eq] at h
        rcases hgram p (wit v) heq with h0 | h1
        · left; rw [h0] at h; exact_mod_cast h.symm
        · right; rw [h1] at h; exact_mod_cast h.symm
      rcases hsgn_pm v with h1 | h1 <;> rcases hz_entry p v.1 with h2 | h2 | h2
      · exact absurd hdot01 (by rw [h1, h2]; decide)
      · exact absurd h2 hzp
      · rw [h1, h2]
      · rw [h1, h2]
      · exact absurd h2 hzp
      · exact absurd hdot01 (by rw [h1, h2]; decide)
  -- Extract e1 p ≠ e2 p : V for every p : R!
  have hpair_ex : ∀ p : R, ∃ a b : V, a ≠ b ∧ supp p = {a.1, b.1} := by
    intro p
    obtain ⟨a, b, hab, hsp⟩ := Finset.card_eq_two.mp (hsupp_card p)
    have ha_supp : a ∈ supp p := hsp ▸ mem_insert_self a {b}
    have hb_supp : b ∈ supp p := hsp ▸ mem_insert_of_mem (mem_singleton_self b)
    have haV : a ∈ Vset := mem_filter.mpr ⟨mem_univ _, p, (mem_filter.mp ha_supp).2⟩
    have hbV : b ∈ Vset := mem_filter.mpr ⟨mem_univ _, p, (mem_filter.mp hb_supp).2⟩
    exact ⟨⟨a, haV⟩, ⟨b, hbV⟩, fun e => hab (congrArg Subtype.val e), hsp⟩
  let e1 : R → V := fun p => (hpair_ex p).choose
  let e2 : R → V := fun p => (hpair_ex p).choose_spec.choose
  have he12_ne : ∀ p : R, e1 p ≠ e2 p := fun p => (hpair_ex p).choose_spec.choose_spec.1
  have hsupp_e12 : ∀ p : R, supp p = {(e1 p).1, (e2 p).1} := fun p => (hpair_ex p).choose_spec.choose_spec.2
  have hpair_uniq : ∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q := by
    intro p q; constructor
    · intro h; apply hno_twin; rw [hsupp_e12 p, hsupp_e12 q]
      have := congrArg (Finset.image Subtype.val) h
      simpa using this
    · rintro rfl; rfl
  have hz_eq_sgn : ∀ (p : R) (v : V), z p v.1 =
      sgn v * ((if v = e1 p then 1 else 0) + (if v = e2 p then 1 else 0)) := by
    intro p v
    by_cases hv1 : v = e1 p
    · subst hv1
      have hne2 : e1 p ≠ e2 p := he12_ne p
      have hm1 : (e1 p).1 ∈ supp p := hsupp_e12 p ▸ mem_insert_self _ _
      have hzp : z p (e1 p).1 ≠ 0 := (mem_filter.mp hm1).2
      rw [if_pos rfl, if_neg hne2, hsgn_align p (e1 p) hzp]; ring
    · by_cases hv2 : v = e2 p
      · subst hv2
        have hm2 : (e2 p).1 ∈ supp p := hsupp_e12 p ▸ mem_insert_of_mem (mem_singleton_self _)
        have hzp : z p (e2 p).1 ≠ 0 := (mem_filter.mp hm2).2
        rw [if_neg hv1, if_pos rfl, hsgn_align p (e2 p) hzp]; ring
      · rw [if_neg hv1, if_neg hv2]; simp only [add_zero, mul_zero]
        by_contra hzp
        have hmem : v.1 ∈ supp p := mem_filter.mpr ⟨mem_univ _, hzp⟩
        rw [hsupp_e12 p, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hv1 (Subtype.ext h1)
        · exact hv2 (Subtype.ext h2)
  have hgram_final : ∀ p q : R, dot (u p) (u q) =
      dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
          (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) := by
    intro p q
    rw [hz_gram p q]
    have h0_out : ∀ k : Fin (m + 1), k ∉ Vset → (z p k : ℝ) * (z q k : ℝ) = 0 := fun k hk => by
      have : z p k = 0 := by by_contra hne; exact hk (mem_filter.mpr ⟨mem_univ _, p, hne⟩)
      simp [this]
    rw [← sum_subset (subset_univ Vset) (fun k _ hk => h0_out k hk)]
    dsimp [dot]
    refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : V)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun v _ => ⟨v.1, v.2, rfl⟩) (fun k hk => ?_)
    let v : V := ⟨k, hk⟩
    change (z p v.1 : ℝ) * (z q v.1 : ℝ) = _
    rw [hz_eq_sgn p v, hz_eq_sgn q v]
    have hsq1 : (sgn v : ℝ) * (sgn v : ℝ) = 1 := by rcases hsgn_pm v with h | h <;> simp [h]
    push_cast; linear_combination ((if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0)) *
      ((if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) * hsq1
  have hactive : ∀ v : V, ∃ p : R, e1 p = v ∨ e2 p = v := fun v => by
    refine ⟨wit v, ?_⟩
    have hmem : v.1 ∈ supp (wit v) := mem_filter.mpr ⟨mem_univ _, hwit v⟩
    rw [hsupp_e12 (wit v), mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Subtype.ext h1.symm)
    · exact Or.inr (Subtype.ext h2.symm)
  let adjG : V → V → Prop := fun a b => ∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)
  have hconnG : ∀ v1 v2 : V, ∃ k, Walk adjG k v1 v2 := by
    intro v1 v2
    obtain ⟨p1, hp1⟩ := hactive v1
    obtain ⟨p2, hp2⟩ := hactive v2
    -- First show if adj p q then e1 p, e2 p can reach e1 q, e2 q in adjG!
    have hstep : ∀ {p q : R}, adj p q → ∃ k, Walk adjG k (e1 p) (e1 q) := by
      intro p q hpq
      have h1 := ((hadj p q).mp hpq).2
      rw [hgram_final p q] at h1
      -- Since dot of 2-element indicator vectors is 1, they share a common endpoint!
      have hshare : e1 p = e1 q ∨ e1 p = e2 q ∨ e2 p = e1 q ∨ e2 p = e2 q := by
        by_contra hnone; push Not at hnone
        have h0 : dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
            (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) = 0 := by
          dsimp [dot]; apply sum_eq_zero; intro v _
          by_cases h1 : v = e1 p
          · have h3 : v ≠ e1 q := fun e => hnone.1 (h1.symm.trans e)
            have h4 : v ≠ e2 q := fun e => hnone.2.1 (h1.symm.trans e)
            rw [if_pos h1, if_neg h3, if_neg h4]; ring
          · by_cases h2 : v = e2 p
            · have h3 : v ≠ e1 q := fun e => hnone.2.2.1 (h2.symm.trans e)
              have h4 : v ≠ e2 q := fun e => hnone.2.2.2 (h2.symm.trans e)
              rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; ring
            · rw [if_neg h1, if_neg h2]; ring
        linarith
      rcases hshare with h | h | h | h
      · exact ⟨0, h ▸ Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨q, Or.inr ⟨rfl, h.symm⟩⟩ (Walk.nil _)⟩
      · exact ⟨1, Walk.cons ⟨p, Or.inl ⟨rfl, h⟩⟩ (Walk.nil _)⟩
      · exact ⟨2, Walk.cons ⟨p, Or.inl ⟨rfl, h⟩⟩ (Walk.cons ⟨q, Or.inr ⟨rfl, rfl⟩⟩ (Walk.nil _))⟩
    obtain ⟨n, wn⟩ := hconnR p1 p2
    have hwalk_p : ∀ {n : ℕ} {a b : R}, Walk adj n a b → ∃ k, Walk adjG k (e1 a) (e1 b) := by
      intro n a b w; induction w with
      | nil _ => exact ⟨0, Walk.nil _⟩
      | @cons _ x y _ hxy _ ih =>
        obtain ⟨k1, w1⟩ := hstep hxy; obtain ⟨k2, w2⟩ := ih; exact ⟨k1 + k2, w1.append w2⟩
    obtain ⟨k0, w0⟩ := hwalk_p wn
    have hv1_to_e1 : ∃ k, Walk adjG k v1 (e1 p1) := by
      rcases hp1 with rfl | rfl
      · exact ⟨0, Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨p1, Or.inr ⟨rfl, rfl⟩⟩ (Walk.nil _)⟩
    have he1_to_v2 : ∃ k, Walk adjG k (e1 p2) v2 := by
      rcases hp2 with rfl | rfl
      · exact ⟨0, Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨p2, Or.inl ⟨rfl, rfl⟩⟩ (Walk.nil _)⟩
    obtain ⟨k1, w1⟩ := hv1_to_e1; obtain ⟨k2, w2⟩ := he1_to_v2
    exact ⟨k1 + k0 + k2, (w1.append w0).append w2⟩
  exact ⟨V, inferInstance, inferInstance, e1, e2, hV_card, he12_ne, hpair_uniq, hgram_final, hactive, hconnG⟩

end ADEModel

end Order12.Deficit20Roots

namespace Order12.Deficit20Complete

open Finset Order12.Deficit20

section Helpers

private lemma bipartite_or_odd_closed_walk {V : Type*} [Fintype V] [DecidableEq V]
    (adjG : V → V → Prop) (hsym : ∀ a b, adjG a b → adjG b a)
    (hconn : ∀ a b : V, ∃ k, Walk adjG k a b) (v0 : V) :
    (∃ m : ℕ, m % 2 = 1 ∧ Walk adjG m v0 v0) ∨
    (∃ col : V → Bool, ∀ a b : V, adjG a b → col a ≠ col b) := by
  classical
  by_cases hodd : ∃ m : ℕ, m % 2 = 1 ∧ Walk adjG m v0 v0
  · exact Or.inl hodd
  · right
    let col : V → Bool := fun x => decide ((hconn v0 x).choose % 2 = 1)
    refine ⟨col, fun a b hab => ?_⟩
    let k1 := (hconn v0 a).choose
    let w1 : Walk adjG k1 v0 a := (hconn v0 a).choose_spec
    let k2 := (hconn v0 b).choose
    let w2 : Walk adjG k2 v0 b := (hconn v0 b).choose_spec
    have hw_closed : Walk adjG (k1 + (k2 + 1)) v0 v0 :=
      w1.append (Walk.cons hab (w2.reverse hsym))
    have heven : (k1 + (k2 + 1)) % 2 ≠ 1 := fun h1 => hodd ⟨k1 + (k2 + 1), h1, hw_closed⟩
    dsimp [col]
    by_cases h1 : k1 % 2 = 1 <;> by_cases h2 : k2 % 2 = 1 <;> simp [h1, h2] <;> omega

private lemma walk_parity_int {V : Type*} (adjG : V → V → Prop) (f : V → ℝ)
    (hstep : ∀ a b : V, adjG a b → ∃ k : ℤ, f a + f b = (k : ℝ))
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    ∃ k : ℤ, f b = (if n % 2 = 0 then f a else -f a) + (k : ℝ) := by
  induction w with
  | nil x => exact ⟨0, by simp⟩
  | @cons m x y z hxy _ ih =>
    obtain ⟨k1, hk1⟩ := hstep x y hxy
    obtain ⟨k2, hk2⟩ := ih
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      refine ⟨k1 + k2, ?_⟩
      simp only [hm, ↓reduceIte, hm1] at hk2 ⊢
      push_cast; linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      refine ⟨k2 - k1, ?_⟩
      simp only [hm, ↓reduceIte, hm1] at hk2 ⊢
      push_cast; linarith

private lemma walk_parity_zero {V : Type*} (adjG : V → V → Prop) (f : V → ℝ)
    (hstep : ∀ a b : V, adjG a b → f a + f b = 0)
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    f b = if n % 2 = 0 then f a else -f a := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    have h1 := hstep x y hxy
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; linarith

private lemma walk_col_parity {V : Type*} (adjG : V → V → Prop) (col : V → Bool)
    (hcol : ∀ a b : V, adjG a b → col a ≠ col b)
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    col b = if n % 2 = 0 then col a else !col a := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    have h1 : col y = !col x := by
      have hne := hcol x y hxy
      cases hx : col x <;> cases hy : col y <;> simp_all
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; rw [ih, h1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; rw [ih, h1, Bool.not_not]

private def basisV {V : Type*} [DecidableEq V] (a b : V) : ℝ := if b = a then 1 else 0

private lemma dot_basisV_left {V : Type*} [Fintype V] [DecidableEq V] (a : V) (y : V → ℝ) :
    dot (basisV a) y = y a := by
  unfold basisV; exact dot_basis_left a y

private lemma basisV_diff_mem_span {V R : Type*} [Fintype V] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    {n : ℕ} {a b : V}
    (w : Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) n a b) :
    basisV a - (if n % 2 = 0 then (1 : ℝ) else -1) • basisV b ∈
      Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    obtain ⟨p, hp⟩ := hxy
    have hw_xy : basisV x + basisV y ∈
        Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Submodule.subset_span ⟨p, rfl⟩
      · rw [add_comm]; exact Submodule.subset_span ⟨p, rfl⟩
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1, one_smul, neg_smul, sub_neg_eq_add] at ih ⊢
      have heq : basisV x + basisV z = (basisV x + basisV y) - (basisV y - basisV z) := by abel
      rw [heq]; exact Submodule.sub_mem _ hw_xy ih
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1, one_smul, neg_smul, sub_neg_eq_add] at ih ⊢
      have heq : basisV x - basisV z = (basisV x + basisV y) - (basisV y + basisV z) := by abel
      rw [heq]; exact Submodule.sub_mem _ hw_xy ih

private lemma span_w_eq_top_of_odd_walk {V R : Type*} [Fintype V] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (v0 : V) (m : ℕ) (hm : m % 2 = 1)
    (wodd : Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) m v0 v0) :
    Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) = ⊤ := by
  set S := Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))
  have hv0 : basisV v0 ∈ S := by
    have h := basisV_diff_mem_span e1 e2 he12 wodd
    have hm0 : m % 2 ≠ 0 := by omega
    simp only [hm0, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add] at h
    have h2 : basisV v0 = (1 / 2 : ℝ) • (basisV v0 + basisV v0) := by
      ext x; simp [Pi.add_apply]; ring
    rw [h2]; exact Submodule.smul_mem S _ h
  have hbasis : ∀ x : V, basisV x ∈ S := by
    intro x
    obtain ⟨k, wk⟩ := hconn v0 x
    have hk := basisV_diff_mem_span e1 e2 he12 wk
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, one_smul] at hk
      have heq : basisV x = basisV v0 - (basisV v0 - basisV x) := by abel
      rw [heq]; exact Submodule.sub_mem S hv0 hk
    · simp only [hke, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add] at hk
      have heq : basisV x = (basisV v0 + basisV x) - basisV v0 := by abel
      rw [heq]; exact Submodule.sub_mem S hk hv0
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ x : V, f x • basisV x := by
    ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisV]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro h; exact absurd (mem_univ y) h
  rw [hf]
  exact Submodule.sum_mem S fun x _ => Submodule.smul_mem S (f x) (hbasis x)

private lemma span_w_eq_ker_of_bipartite {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool)
    (hcol : ∀ a b : V, (∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) → col a ≠ col b)
    (v0 : V) :
    let s : V → ℝ := fun x => if col x = false then 1 else -1
    ∀ f : V → ℝ, f ∈ Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) ↔ dot f s = 0 := by
  intro s f
  set S := Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    rw [← hc, dot_sum_left]
    apply sum_eq_zero; intro p _
    rw [dot_smul_left, dot_add_left, dot_basisV_left, dot_basisV_left]
    have hne : col (e1 p) ≠ col (e2 p) := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    have h0 : s (e1 p) + s (e2 p) = 0 := by
      dsimp [s]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all
    rw [h0, mul_zero]
  · intro hfs
    have hs_sq : ∀ x : V, s x * s x = 1 := fun x => by dsimp [s]; cases col x <;> norm_num
    have hdiff : ∀ x : V, s v0 • basisV v0 - s x • basisV x ∈ S := by
      intro x
      obtain ⟨k, wk⟩ := hconn v0 x
      have hk := basisV_diff_mem_span e1 e2 he12 wk
      have hcp := walk_col_parity _ col hcol wk
      have hsign : (if k % 2 = 0 then (1 : ℝ) else -1) = s v0 * s x := by
        dsimp [s]; rw [hcp]
        by_cases hke : k % 2 = 0 <;> simp only [hke, ↓reduceIte] <;> cases col v0 <;> norm_num
      rw [hsign] at hk
      have heq : s v0 • basisV v0 - s x • basisV x = s v0 • (basisV v0 - (s v0 * s x) • basisV x) := by
        rw [smul_sub, smul_smul, show s v0 * (s v0 * s x) = (s v0 * s v0) * s x by ring, hs_sq v0, one_mul]
      rw [heq]; exact Submodule.smul_mem S (s v0) hk
    have hf : f = -(∑ x : V, (f x * s x) • (s v0 • basisV v0 - s x • basisV x)) := by
      ext y
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, basisV]
      have hsplit : ∑ x : V, f x * s x * (s v0 * (if y = v0 then 1 else 0) - s x * (if y = x then 1 else 0)) =
          (∑ x : V, f x * s x) * (s v0 * (if y = v0 then 1 else 0)) -
          ∑ x : V, f x * (s x * s x) * (if y = x then 1 else 0) := by
        rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro x _; ring
      rw [hsplit]
      have h1 : ∑ x : V, f x * s x = 0 := hfs
      rw [h1, zero_mul, zero_sub, neg_neg]
      rw [Finset.sum_eq_single y]
      · simp [hs_sq y]
      · intro x _ hxy; simp [Ne.symm hxy]
      · intro h; exact absurd (mem_univ y) h
    rw [hf]
    exact Submodule.neg_mem S (Submodule.sum_mem S fun x _ => Submodule.smul_mem S _ (hdiff x))

private lemma finrank_span_w_bipartite {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool)
    (hcol : ∀ a b : V, (∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) → col a ≠ col b)
    (v0 : V) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))) + 1 =
      Fintype.card V := by
  let s : V → ℝ := fun x => if col x = false then 1 else -1
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => dot f s
      map_add' := fun x y => dot_add_left x y s
      map_smul' := fun c x => dot_smul_left c x s }
  have hker : Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) = LinearMap.ker φ := by
    ext f; exact span_w_eq_ker_of_bipartite e1 e2 he12 hconn col hcol v0 f
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(r * s v0) • basisV v0, ?_⟩
    dsimp [φ]; rw [dot_smul_left, dot_basisV_left]
    have hsq : s v0 * s v0 = 1 := by dsimp [s]; cases col v0 <;> norm_num
    linear_combination r * hsq
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_pi] at hrank
  omega

end Helpers

end Order12.Deficit20Complete

namespace Order12.Deficit20

section Extra

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

/-- The possible values `m^2 - 20 b` (`|m| ≤ 10`, `b ∈ {0, 2, 4}`) of `a_q^2` in the balanced case. -/
def sqVal (m b : ℕ) : ℤ := ((m : ℤ) - 10) ^ 2 - 40 * (b : ℤ)

def isSqInt (n : ℤ) : Bool := decide (0 ≤ n ∧ (Int.toNat n).sqrt * (Int.toNat n).sqrt = Int.toNat n)

/-- Pairwise-square table: two nonzero admissible values whose product is a square are both
squares or equal; every nonsquare admissible value is at least 20. -/
theorem sq_table :
    ∀ m1 : Fin 21, ∀ b1 : Fin 3, ∀ m2 : Fin 21, ∀ b2 : Fin 3,
      (0 ≤ sqVal m1 b1 → 0 ≤ sqVal m2 b2 → sqVal m1 b1 ≠ 0 → sqVal m2 b2 ≠ 0 →
        isSqInt (sqVal m1 b1 * sqVal m2 b2) = true →
        (isSqInt (sqVal m1 b1) = true ∧ isSqInt (sqVal m2 b2) = true) ∨ sqVal m1 b1 = sqVal m2 b2) ∧
      (0 ≤ sqVal m1 b1 → isSqInt (sqVal m1 b1) = false → 20 ≤ sqVal m1 b1) := by
  decide +kernel

theorem isSqInt_iff {n : ℤ} : isSqInt n = true ↔ ∃ k : ℕ, n = (k : ℤ) * (k : ℤ) := by
  unfold isSqInt
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h0, hk⟩
    refine ⟨(Int.toNat n).sqrt, ?_⟩
    have h1 : ((Int.toNat n : ℕ) : ℤ) = n := Int.toNat_of_nonneg h0
    have h2 : (((Int.toNat n).sqrt : ℕ) : ℤ) * (((Int.toNat n).sqrt : ℕ) : ℤ) = n := by
      conv_rhs => rw [← h1]
      exact_mod_cast hk
    exact h2.symm
  · rintro ⟨k, rfl⟩
    refine ⟨by positivity, ?_⟩
    have h1 : Int.toNat ((k : ℤ) * (k : ℤ)) = k * k := by
      rw [show ((k : ℤ) * (k : ℤ)) = ((k * k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [h1, Nat.sqrt_eq]

theorem sq_table' {x y : ℤ} (hx : ∃ m : Fin 21, ∃ b : Fin 3, x = sqVal m b)
    (hy : ∃ m : Fin 21, ∃ b : Fin 3, y = sqVal m b) :
    (0 ≤ x → 0 ≤ y → x ≠ 0 → y ≠ 0 → isSqInt (x * y) = true →
      (isSqInt x = true ∧ isSqInt y = true) ∨ x = y) ∧
    (0 ≤ x → isSqInt x = false → 20 ≤ x) := by
  obtain ⟨m1, b1, rfl⟩ := hx
  obtain ⟨m2, b2, rfl⟩ := hy
  exact sq_table m1 b1 m2 b2


/-- The balanced 10 + 10 bipartite case: the signed scalars `a_q` (inner products with the
vector `±1` on the two parts) admit a global sign `ε` with `10 ∣ a_q - ε A_q`. -/
theorem balanced_sign_137 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    (a : P → ℝ) (A Bq : P → ℤ)
    (hsq : ∀ q, a q ^ 2 = (A q : ℝ) ^ 2 - 20 * (Bq q : ℝ))
    (hBeven : ∀ q, Even (Bq q))
    (hBshift : ∀ q (j : ℤ), 0 ≤ Bq q + 2 * j * A q + 20 * j ^ 2)
    (hpair : ∀ q q', ∃ N : ℤ, a q * a q' = (A q : ℝ) * (A q' : ℝ) + 20 * (N : ℝ))
    (htot : ∑ q, a q ^ 2 = 240) (hsum0 : ∑ q, a q = 0)
    (hline : ∀ l, ∑ q ∈ B l, a q = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ q, ∃ k : ℤ, a q = (ε : ℝ) * (A q : ℝ) + 10 * (k : ℝ) := by
  classical
  -- Step A: every `a_q^2` is an admissible table value
  have hnorm : ∀ q, ∃ m : Fin 21, ∃ b : Fin 3, a q ^ 2 = (sqVal m b : ℝ) ∧ 0 ≤ sqVal m b := by
    intro q
    set j : ℤ := -((A q + 10) / 20) with hj
    set m0 : ℤ := A q + 20 * j with hm0
    have hm0_range : -10 ≤ m0 ∧ m0 ≤ 9 := by
      constructor <;> omega
    set bb : ℤ := Bq q + 2 * j * A q + 20 * j ^ 2 with hbb
    have hbb_nn : 0 ≤ bb := hBshift q j
    have hbb_even : Even bb := by
      obtain ⟨r, hr⟩ := hBeven q
      exact ⟨r + j * A q + 10 * j ^ 2, by rw [hbb, hr]; ring⟩
    have hsq' : a q ^ 2 = (m0 : ℝ) ^ 2 - 20 * (bb : ℝ) := by
      rw [hsq q, hm0, hbb]; push_cast; ring
    have hnn : (0 : ℝ) ≤ (m0 : ℝ) ^ 2 - 20 * (bb : ℝ) := by rw [← hsq']; positivity
    have hnn' : 20 * bb ≤ m0 ^ 2 := by
      have : (20 * bb : ℝ) ≤ (m0 : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    have hm0sq : m0 ^ 2 ≤ 100 := by nlinarith [hm0_range.1, hm0_range.2]
    obtain ⟨r, hr⟩ := hbb_even
    have hbb5 : bb ≤ 5 := by nlinarith
    have hr_range : 0 ≤ r ∧ r ≤ 2 := by constructor <;> omega
    have e1 : (((m0 + 10).toNat : ℕ) : ℤ) = m0 + 10 := Int.toNat_of_nonneg (by omega)
    have e2 : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg (by omega)
    have hz : sqVal (⟨(m0 + 10).toNat, by omega⟩ : Fin 21) (⟨r.toNat, by omega⟩ : Fin 3) =
        m0 ^ 2 - 20 * bb := by
      unfold sqVal; simp only [Fin.val_mk]; rw [e1, e2, hr]; ring
    refine ⟨⟨(m0 + 10).toNat, by omega⟩, ⟨r.toNat, by omega⟩, ?_, ?_⟩
    · rw [hsq', hz]; push_cast; ring
    · rw [hz]; omega
  choose mq bq hmq using hnorm
  let n : P → ℤ := fun q => sqVal (mq q) (bq q)
  have hn : ∀ q, a q ^ 2 = (n q : ℝ) := fun q => (hmq q).1
  have hn_nn : ∀ q, 0 ≤ n q := fun q => (hmq q).2
  -- Step B: products of the values are squares
  have hprod : ∀ q q', isSqInt (n q * n q') = true := by
    intro q q'
    obtain ⟨N, hN⟩ := hpair q q'
    rw [isSqInt_iff]
    refine ⟨(A q * A q' + 20 * N).natAbs, ?_⟩
    have h1 : ((n q * n q' : ℤ) : ℝ) = ((A q * A q' + 20 * N : ℤ) : ℝ) ^ 2 := by
      push_cast; rw [← hn q, ← hn q', ← hN]; ring
    have h2 : n q * n q' = (A q * A q' + 20 * N) ^ 2 := by exact_mod_cast h1
    rw [h2, Int.natCast_natAbs, sq, ← abs_mul, abs_mul_self]
  -- Step C: no nonsquare value occurs
  have hall_sq : ∀ q, isSqInt (n q) = true := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q0, hq0⟩ := hcon
    have hq0f : isSqInt (n q0) = false := by simpa using hq0
    have hv20 : 20 ≤ n q0 :=
      (sq_table' (x := n q0) (y := n q0) ⟨mq q0, bq q0, rfl⟩ ⟨mq q0, bq q0, rfl⟩).2 (hn_nn q0) hq0f
    -- every nonzero value equals `n q0`
    have hsame : ∀ q, n q = 0 ∨ n q = n q0 := by
      intro q
      by_cases hz : n q = 0
      · exact Or.inl hz
      · right
        rcases (sq_table' (x := n q0) (y := n q) ⟨mq q0, bq q0, rfl⟩ ⟨mq q, bq q, rfl⟩).1
          (hn_nn q0) (hn_nn q) (by omega) hz (hprod q0 q) with h | h
        · exact absurd h.1 (by rw [hq0f]; decide)
        · exact h.symm
    set v : ℤ := n q0 with hv
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show (0 : ℤ) < v by omega)
    set rv := Real.sqrt (v : ℝ) with hrv
    have hrv_pos : 0 < rv := Real.sqrt_pos.mpr hvpos
    have hrv_sq : rv ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
    have hval : ∀ q, a q = 0 ∨ a q = rv ∨ a q = -rv := by
      intro q
      rcases hsame q with h | h
      · left
        have h1 := hn q; rw [h] at h1; push_cast at h1
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      · right
        have h2 : a q ^ 2 = rv ^ 2 := by rw [hn q, h, hrv_sq]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
    let Pos : Finset P := univ.filter fun q => a q = rv
    let Neg : Finset P := univ.filter fun q => a q = -rv
    have hdisjPN : Disjoint Pos Neg := Finset.disjoint_left.mpr fun q h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; linarith
    -- sums over `Pos` and `Neg`
    have hsplit_sum : ∀ (S : Finset P) (f : ℝ → ℝ), f 0 = 0 →
        ∑ q ∈ S, f (a q) = ((S.filter fun q => a q = rv).card : ℝ) * f rv +
          ((S.filter fun q => a q = -rv).card : ℝ) * f (-rv) := by
      intro S f hf0
      have hpart : ∀ q ∈ S, f (a q) = (if a q = rv then f rv else 0) + (if a q = -rv then f (-rv) else 0) := by
        intro q _
        rcases hval q with h | h | h
        · rw [if_neg (by rw [h]; intro hc; linarith), if_neg (by rw [h]; intro hc; linarith), h, hf0]
          ring
        · rw [if_pos h, if_neg (by rw [h]; intro hc; linarith), h]; ring
        · rw [if_neg (by rw [h]; intro hc; linarith), if_pos h, h]; ring
      rw [sum_congr rfl hpart, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
    have hPN_eq : Pos.card = Neg.card := by
      have h := hsplit_sum univ id rfl
      simp only [id] at h
      rw [hsum0] at h
      have : ((Pos.card : ℝ) - (Neg.card : ℝ)) * rv = 0 := by
        have hP : (univ.filter fun q => a q = rv) = Pos := rfl
        have hN : (univ.filter fun q => a q = -rv) = Neg := rfl
        rw [hP, hN] at h; linarith
      have h2 : (Pos.card : ℝ) = (Neg.card : ℝ) := by
        rcases mul_eq_zero.mp this with h3 | h3
        · linarith
        · exact absurd h3 hrv_pos.ne'
      exact_mod_cast h2
    have hPN_le : (Pos.card + Neg.card) * 20 ≤ 240 := by
      have h := hsplit_sum univ (fun x => x ^ 2) (by norm_num)
      try simp only at h
      rw [htot] at h
      have hP : (univ.filter fun q => a q = rv) = Pos := rfl
      have hN : (univ.filter fun q => a q = -rv) = Neg := rfl
      rw [hP, hN, neg_sq, hrv_sq] at h
      have hv20r : (20 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv20
      have : ((Pos.card + Neg.card : ℕ) : ℝ) * 20 ≤ 240 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) Pos.card, Nat.cast_nonneg (α := ℝ) Neg.card]
      exact_mod_cast this
    -- a positive point exists
    have hq0_ne : a q0 ≠ 0 := by
      intro h; have := hn q0; rw [h] at this; push_cast at this
      have : (v : ℝ) = 0 := by rw [hv]; linarith
      linarith
    have hPos_ne : Pos.Nonempty := by
      rcases hval q0 with h | h | h
      · exact absurd h hq0_ne
      · exact ⟨q0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · have hNe : 0 < Neg.card := card_pos.mpr ⟨q0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        exact card_pos.mp (by omega)
    -- every positive point has at least `13 - t` negative points on its lines
    have hneg_lb : ∀ q1 ∈ Pos, (univ.filter fun l : L => q1 ∈ B l).card ≤ Neg.card := by
      intro q1 hq1
      let D0 := univ.filter fun l : L => q1 ∈ B l
      have hex : ∀ l ∈ D0, ∃ q ∈ Neg, q ∈ B l := by
        intro l hl
        have hq1l : q1 ∈ B l := (mem_filter.mp hl).2
        by_contra hno; push Not at hno
        have hs := hsplit_sum (B l) id rfl
        simp only [id] at hs
        rw [hline l] at hs
        have hNl : ((B l).filter fun q => a q = -rv) = ∅ := by
          rw [filter_eq_empty_iff]; intro q hq hqa
          exact hno q (mem_filter.mpr ⟨mem_univ _, hqa⟩) hq
        have hPl : 0 < ((B l).filter fun q => a q = rv).card :=
          card_pos.mpr ⟨q1, mem_filter.mpr ⟨hq1l, (mem_filter.mp hq1).2⟩⟩
        rw [hNl, card_empty] at hs
        have : (0 : ℝ) < (((B l).filter fun q => a q = rv).card : ℝ) * rv :=
          mul_pos (by exact_mod_cast hPl) hrv_pos
        push_cast at hs
        linarith
      let pick : L → P := fun l => if h : l ∈ D0 then (hex l h).choose else q1
      have hinj : Set.InjOn pick D0 := by
        intro l1 hl1 l2 hl2 heq
        by_contra hne
        have hl1' : l1 ∈ D0 := hl1
        have hl2' : l2 ∈ D0 := hl2
        dsimp [pick] at heq; rw [dif_pos hl1', dif_pos hl2'] at heq
        set x := (hex l1 hl1').choose
        have hxN : x ∈ Neg := (hex l1 hl1').choose_spec.1
        have hx1 : x ∈ B l1 := (hex l1 hl1').choose_spec.2
        have hx2 : x ∈ B l2 := heq ▸ (hex l2 hl2').choose_spec.2
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet l1 l2 hne)
        have hxq1 : x = q1 := h1.unique (mem_inter.mpr ⟨hx1, hx2⟩)
          (mem_inter.mpr ⟨(mem_filter.mp hl1').2, (mem_filter.mp hl2').2⟩)
        exact Finset.disjoint_left.mp hdisjPN hq1 (hxq1 ▸ hxN)
      have hsub : D0.image pick ⊆ Neg := by
        intro q hq; obtain ⟨l, hlD, rfl⟩ := mem_image.mp hq
        dsimp [pick]; rw [dif_pos hlD]; exact (hex l hlD).choose_spec.1
      have := card_le_card hsub
      rwa [card_image_of_injOn hinj] at this
    -- positive points have deficit at least seven
    have hPos_def : ∀ q1 ∈ Pos, 7 ≤ defic B q1 := by
      intro q1 hq1
      have h1 := hneg_lb q1 hq1
      have hdeg := deg_le_13 B hp hsize hmeet q1
      have : deg B q1 ≤ 6 := by unfold deg; omega
      dsimp [defic]; omega
    have hPos_ge5 : 5 ≤ Pos.card := by
      obtain ⟨q1, hq1⟩ := hPos_ne
      have h1 := hneg_lb q1 hq1
      have h8 := defic_le_8_of_no_deg12 B hp hl hsize hmeet hno12 q1
      have : 5 ≤ deg B q1 := by dsimp [defic] at h8; omega
      unfold deg at this; omega
    -- but there are at most three points of deficit at least seven
    obtain ⟨hex, _⟩ := profile_moments_137 B hp hl hsize hmeet hno12
    have hsub : Pos ⊆ (univ.filter fun q : P => defic B q = 7) ∪ (univ.filter fun q : P => defic B q = 8) := by
      intro q hq
      have h7 := hPos_def q hq
      have h8 := defic_le_8_of_no_deg12 B hp hl hsize hmeet hno12 q
      simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    unfold nOf at hex
    omega
  -- Step D: the scalars are integers
  have hint : ∀ q, ∃ α : ℤ, a q = (α : ℝ) := by
    intro q
    obtain ⟨k, hk⟩ := isSqInt_iff.mp (hall_sq q)
    have h2 : a q ^ 2 = ((k : ℤ) : ℝ) ^ 2 := by rw [hn q, hk]; push_cast; ring
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp h2 with h | h
    · exact ⟨k, h⟩
    · exact ⟨-(k : ℤ), by rw [h]; push_cast; ring⟩
  choose α hα using hint
  have hcong : ∀ q q', ∃ N : ℤ, α q * α q' = A q * A q' + 20 * N := by
    intro q q'
    obtain ⟨N, hN⟩ := hpair q q'
    refine ⟨N, ?_⟩
    have : ((α q * α q' : ℤ) : ℝ) = ((A q * A q' + 20 * N : ℤ) : ℝ) := by
      push_cast; rw [← hα q, ← hα q', hN]
    exact_mod_cast this
  -- Step E: a global sign modulo 5, and the parity
  have hmod5_self : ∀ q, (5 : ℤ) ∣ (α q - A q) * (α q + A q) := by
    intro q; obtain ⟨N, hN⟩ := hcong q q
    exact ⟨4 * N, by linear_combination hN⟩
  have hpar : ∀ q, (2 : ℤ) ∣ α q - A q := by
    intro q; obtain ⟨N, hN⟩ := hcong q q
    have h4 : (4 : ℤ) ∣ (α q - A q) * (α q + A q) := ⟨5 * N, by linear_combination hN⟩
    by_contra hodd
    have h1 : ¬ (2 : ℤ) ∣ α q + A q := by
      intro h; apply hodd
      have : α q - A q = (α q + A q) - 2 * A q := by ring
      rw [this]; exact dvd_sub h (dvd_mul_right 2 _)
    have h2 : ¬ (2 : ℤ) ∣ (α q - A q) * (α q + A q) := by
      intro h
      rcases (Int.prime_two.dvd_mul).mp h with h3 | h3
      · exact hodd h3
      · exact h1 h3
    exact h2 (dvd_trans ⟨2, by norm_num⟩ h4)
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hfinal : ∀ (ε : ℤ) (q : P), (5 : ℤ) ∣ α q - ε * A q → (2 : ℤ) ∣ α q - ε * A q →
      ∃ k : ℤ, a q = (ε : ℝ) * (A q : ℝ) + 10 * (k : ℝ) := by
    intro ε q h5 h2
    generalize hx : α q - ε * A q = x at h5 h2
    obtain ⟨k, hk⟩ : (10 : ℤ) ∣ x := by omega
    refine ⟨k, ?_⟩
    have : α q = ε * A q + 10 * k := by linarith
    rw [hα q]; exact_mod_cast this
  have hpar' : ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) → ∀ q, (2 : ℤ) ∣ α q - ε * A q := by
    intro ε hε q
    rcases hε with h | h <;> rw [h]
    · simpa using hpar q
    · have : α q - -1 * A q = (α q - A q) + 2 * A q := by ring
      rw [this]; exact dvd_add (hpar q) (dvd_mul_right 2 _)
  by_cases h5 : ∃ q0, ¬ (5 : ℤ) ∣ A q0
  · obtain ⟨q0, hq0⟩ := h5
    have hε0 : (5 : ℤ) ∣ α q0 - A q0 ∨ (5 : ℤ) ∣ α q0 + A q0 := hp5.dvd_or_dvd (hmod5_self q0)
    let ε : ℤ := if (5 : ℤ) ∣ α q0 - A q0 then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
    have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have hε0' : (5 : ℤ) ∣ α q0 - ε * A q0 := by
      dsimp [ε]; split_ifs with h
      · simpa using h
      · rcases hε0 with h' | h'
        · exact absurd h' h
        · have : α q0 - -1 * A q0 = α q0 + A q0 := by ring
          rw [this]; exact h'
    refine ⟨ε, hε, fun q => hfinal ε q ?_ (hpar' ε hε q)⟩
    obtain ⟨N, hN⟩ := hcong q q0
    obtain ⟨c, hc⟩ := hε0'
    have hc' : α q0 = ε * A q0 + 5 * c := by linarith
    have hkey : (5 : ℤ) ∣ A q0 * (ε * α q - A q) :=
      ⟨4 * N - α q * c, by linear_combination hN - (α q) * hc'⟩
    rcases hp5.dvd_or_dvd hkey with h | h
    · exact absurd h hq0
    · have : α q - ε * A q = ε * (ε * α q - A q) := by
        rw [show ε * (ε * α q - A q) = (ε * ε) * α q - ε * A q by ring, hε2]; ring
      rw [this]; exact dvd_mul_of_dvd_right h ε
  · push Not at h5
    refine ⟨1, Or.inl rfl, fun q => hfinal 1 q ?_ (hpar' 1 (Or.inl rfl) q)⟩
    have h5A := h5 q
    have h5a : (5 : ℤ) ∣ α q := by
      obtain ⟨N, hN⟩ := hcong q q
      have : (5 : ℤ) ∣ α q * α q := by
        obtain ⟨c, hc⟩ := h5A
        exact ⟨5 * c * c + 4 * N, by rw [hN, hc]; ring⟩
      rcases hp5.dvd_or_dvd this with h | h <;> exact h
    simpa using dvd_sub h5a h5A

end Extra

end Order12.Deficit20

namespace Order12.Deficit20Complete

open Finset Order12.Deficit20

section FinishSec

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

theorem sum_uVec_dot (B : L → Finset P) (hp : Fintype.card P = 157)
    (x : P → ℝ) (hx : proj B x = x) :
    ∑ p : P, dot (uVec B p) x = 13 * dot (vVec B) x := by
  have h1 : ∀ p : P, dot (uVec B p) x = T x p := fun p => by
    dsimp [uVec]; rw [proj_symm, hx, T_symm]; unfold basisE; rw [dot_basis_left]
  simp_rw [h1]; rw [T_sum hp]
  have hV : dot (vVec B) x = ∑ p : P, x p := by dsimp [vVec]; rw [proj_symm, hx]; simp [dot]
  rw [hV]

/-- Parseval facts for a full orthonormal frame of the residual space. -/
theorem frame_facts (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    {V : Type*} [Fintype V] [DecidableEq V] (hV20 : Fintype.card V = 20) (E : V → P → ℝ)
    (hE_mem : ∀ x, E x ∈ LinearMap.range (projLin B))
    (hE_orth : ∀ x y, dot (E x) (E y) = if x = y then 1 else 0)
    (hE_V : ∀ x, dot (vVec B) (E x) = 1) :
    (∀ q, ∑ x, dot (uVec B q) (E x) ^ 2 = (defic B q : ℝ)) ∧
    (∀ q, ∑ x, dot (uVec B q) (E x) = (defic B q : ℝ)) ∧
    (∀ q q', ∑ x, dot (uVec B q) (E x) * dot (uVec B q') (E x) = dot (uVec B q) (uVec B q')) := by
  classical
  have hu_mem : ∀ q : P, uVec B q ∈ LinearMap.range (projLin B) := fun q => ⟨T (basisE q), rfl⟩
  have hfin := finrank_range_projLin_137 B hp hl hsize hmeet
  have hE_span_eq : Submodule.span ℝ (Set.range E) = LinearMap.range (projLin B) := by
    have hle : Submodule.span ℝ (Set.range E) ≤ LinearMap.range (projLin B) := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact hE_mem x
    have hli : LinearIndependent ℝ E := by
      rw [Fintype.linearIndependent_iff]; intro c hc x
      have h0 : dot (∑ y, c y • E y) (E x) = 0 := by rw [hc, dot_zero_left]
      have hterm : ∀ y, dot (c y • E y) (E x) = if y = x then c x else 0 := fun y => by
        rw [dot_smul_left, hE_orth y x]
        by_cases e : y = x
        · subst e; simp
        · simp [e]
      rw [dot_sum_left] at h0; simp_rw [hterm] at h0; simpa using h0
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, hV20, hfin]
  have hE_expand : ∀ y ∈ LinearMap.range (projLin B), y = ∑ x, dot y (E x) • E x := by
    intro y hy
    rw [← hE_span_eq] at hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    have hceq : ∀ x, c x = dot y (E x) := fun x => by
      rw [← hc, dot_sum_left]
      have hterm : ∀ z, dot (c z • E z) (E x) = if z = x then c x else 0 := fun z => by
        rw [dot_smul_left, hE_orth z x]
        by_cases e : z = x
        · subst e; simp
        · simp [e]
      simp_rw [hterm]; simp
    conv_lhs => rw [← hc]
    exact sum_congr rfl fun x _ => by rw [hceq x]
  have hcross : ∀ q q', ∑ x, dot (uVec B q) (E x) * dot (uVec B q') (E x) =
      dot (uVec B q) (uVec B q') := by
    intro q q'
    have hexp := hE_expand (uVec B q) (hu_mem q)
    conv_rhs => arg 1; rw [hexp]
    rw [dot_sum_left]
    exact sum_congr rfl fun x _ => by rw [dot_smul_left, dot_comm (E x) (uVec B q')]
  refine ⟨fun q => ?_, fun q => ?_, hcross⟩
  · rw [← dot_uVec_self B hp hsize hmeet q, ← hcross q q]
    exact sum_congr rfl fun x _ => by ring
  · have hexp := hE_expand (uVec B q) (hu_mem q)
    have hd := dot_uVec_vVec B hp hsize hmeet q
    conv_lhs at hd => arg 1; rw [hexp]
    rw [dot_sum_left] at hd
    have hterm : ∀ x, dot (dot (uVec B q) (E x) • E x) (vVec B) = dot (uVec B q) (E x) := fun x => by
      rw [dot_smul_left, dot_comm (E x) (vVec B), hE_V x, mul_one]
    rw [sum_congr rfl fun x _ => hterm x] at hd; exact hd

/-- A full orthonormal frame of 20 coordinates in the residual space, with every point integral
or half-integral, gives a new line. -/
theorem finish_from_frame (B : L → Finset P) (hp : Fintype.card P = 157)
    (hl : Fintype.card L = 137) (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (hno12 : ∀ p, deg B p ≠ 12)
    {V : Type*} [Fintype V] [DecidableEq V] (hV20 : Fintype.card V = 20) (E : V → P → ℝ) (v0 : V)
    (hE_mem : ∀ x, E x ∈ LinearMap.range (projLin B))
    (hE_orth : ∀ x y, dot (E x) (E y) = if x = y then 1 else 0)
    (hE_V : ∀ x, dot (vVec B) (E x) = 1)
    (hdich : ∀ q, (∀ x, ∃ k : ℤ, dot (uVec B q) (E x) = (k : ℝ)) ∨
      (∀ x, ∃ k : ℤ, dot (uVec B q) (E x) = (k : ℝ) + 1 / 2))
    (hhalf : halfOk (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 20
      = true)
    (hR100 : (lightSet B).card ≤ 100) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  have hproj_of_mem : ∀ x ∈ LinearMap.range (projLin B), proj B x = x := by
    rintro _ ⟨y, rfl⟩; exact proj_idem B hp hsize hmeet y
  have hE_proj : ∀ x, proj B (E x) = E x := fun x => hproj_of_mem (E x) (hE_mem x)
  let coord : P → V → ℝ := fun q x => dot (uVec B q) (E x)
  obtain ⟨hparseval, hsum_coord, _⟩ := frame_facts B hp hl hsize hmeet hV20 E hE_mem hE_orth hE_V
  have hcoord_sq_sum : ∀ x, ∑ q : P, coord q x ^ 2 = 13 := fun x => by
    dsimp [coord]; rw [frame_identity B hp (E x) (hE_proj x), hE_orth x x, if_pos rfl, hE_V x]
    norm_num
  have hcoord_block_sum : ∀ (l : L) (x : V), ∑ q ∈ B l, coord q x = 1 := fun l x => by
    dsimp [coord]; rw [← dot_sum_left, sum_uVec_block B hp hsize hmeet l, hE_V x]
  have hlight : ∀ q ∈ lightSet B, ∑ x, coord q x ^ 2 = 2 := fun q hq => by
    rw [hparseval q, (mem_filter.mp hq).2]; norm_num
  have htot : ∑ q, ∑ x, coord q x ^ 2 = 13 * (Fintype.card V : ℝ) := by
    rw [Finset.sum_comm]; simp_rw [hcoord_sq_sum, sum_const, card_univ, nsmul_eq_mul]; ring
  have hint := no_half_points B hp hl hsize hmeet hno12 coord v0 hdich (fun l => hcoord_block_sum l v0)
    (fun q => le_of_eq (hparseval q)) hlight htot (by rw [hV20]; omega) (by rw [hV20]; omega)
    (by omega) (by omega) (by rw [hV20]; exact hhalf)
  -- integral coordinates with equal sum and sum of squares are binary
  have hcoord_01 : ∀ q x, coord q x = 0 ∨ coord q x = 1 := by
    intro q
    let y : V → ℤ := fun x => (hint q x).choose
    have hy : ∀ x, coord q x = (y x : ℝ) := fun x => (hint q x).choose_spec
    have hsum0 : ∑ x, ((y x * (y x - 1) : ℤ) : ℝ) = 0 := by
      have h1 : ∑ x, ((y x * (y x - 1) : ℤ) : ℝ) = ∑ x, coord q x ^ 2 - ∑ x, coord q x := by
        rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _; rw [hy x]; push_cast; ring
      rw [h1, hparseval q, hsum_coord q]; ring
    have hnn : ∀ x, (0 : ℝ) ≤ ((y x * (y x - 1) : ℤ) : ℝ) := fun x => by
      have hz : (0 : ℤ) ≤ y x * (y x - 1) := by
        rcases le_or_gt (y x) 0 with h | h
        · nlinarith
        · have : 1 ≤ y x := by omega
          nlinarith
      exact_mod_cast hz
    intro x
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hsum0 x (mem_univ x)
    have hxz : y x * (y x - 1) = 0 := by exact_mod_cast hx0
    rcases mul_eq_zero.mp hxz with h | h
    · left; rw [hy x, h]; norm_num
    · right; rw [hy x, show y x = 1 by omega]; norm_num
  let xn : P → ℕ := fun q => if coord q v0 = 1 then 1 else 0
  refine new_block_of_zero_one_coord B xn (fun q => by dsimp [xn]; split_ifs <;> simp) ?_ ?_
  · have hreal : ((∑ q : P, xn q : ℕ) : ℝ) = 13 := by
      rw [Nat.cast_sum, ← hcoord_sq_sum v0]
      apply sum_congr rfl; intro q _
      rcases hcoord_01 q v0 with h0 | h1
      · simp [xn, h0]
      · simp [xn, h1]
    exact_mod_cast hreal
  · intro l
    have hreal : ((∑ q ∈ B l, xn q : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sum, ← hcoord_block_sum l v0]
      apply sum_congr rfl; intro q _
      rcases hcoord_01 q v0 with h0 | h1
      · simp [xn, h0]
      · simp [xn, h1]
    exact_mod_cast hreal

end FinishSec

section Bip20Sec

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

set_option maxHeartbeats 4000000 in
/-- The bipartite edge model on 20 vertices: a full frame with integral or half-integral points
exists, so the 137 lines extend. -/
theorem bip20_frame (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (h12 : ∀ p, deg B p ≠ 12)
    {V : Type*} [Fintype V] [DecidableEq V] (hV20 : Fintype.card V = 20)
    (e1 e2 : { p : P // p ∈ lightSet B } → V) (he12_ne : ∀ p, e1 p ≠ e2 p)
    (hconnG : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : { p : P // p ∈ lightSet B },
      (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool)
    (hcol : ∀ a b : V, (∃ p : { p : P // p ∈ lightSet B }, (e1 p = a ∧ e2 p = b) ∨
      (e1 p = b ∧ e2 p = a)) → col a ≠ col b)
    (v0 : V)
    (hgram : ∀ p q : { p : P // p ∈ lightSet B }, dot (uVec B p.1) (uVec B q.1) =
      dot (basisV (e1 p) + basisV (e2 p)) (basisV (e1 q) + basisV (e2 q)))
    (h8 : 8 ≤ (univ.filter fun x => col x = false).card ∧
      8 ≤ (univ.filter fun x => col x = true).card)
    (hhalf20 : halfOk (lightSet B).card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      20 = true)
    (hR100 : (lightSet B).card ≤ 100) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  let R := lightSet B
  let RSub := { p : P // p ∈ R }
  let uR : RSub → P → ℝ := fun p => uVec B p.1
  let w : RSub → V → ℝ := fun p => basisV (e1 p) + basisV (e2 p)
  have hgram' : ∀ p q : RSub, dot (uR p) (uR q) = dot (w p) (w q) := hgram
  let Φ := gramEquiv uR w hgram'
  let adjG : V → V → Prop := fun a b => ∃ p : RSub, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)
  have hspan_uR_le : Submodule.span ℝ (Set.range uR) ≤ LinearMap.range (projLin B) := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact ⟨T (basisE p.1), rfl⟩
  have hproj_of_mem : ∀ x ∈ LinearMap.range (projLin B), proj B x = x := by
    rintro _ ⟨y, rfl⟩; exact proj_idem B hp hsize hmeet y
  have hV_mem_range : vVec B ∈ LinearMap.range (projLin B) := ⟨fun _ => 1, rfl⟩
  let U1 : Finset V := univ.filter fun x => col x = false
  let U2 : Finset V := univ.filter fun x => col x = true
  have hsum20 : U1.card + U2.card = 20 := by
    have hdisj : Disjoint U1 U2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; cases e2
    have hunion : U1 ∪ U2 = univ := by
      ext x; simp only [U1, U2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases col x <;> simp
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, hV20] at hc; exact hc
  have h8' : 8 ≤ U1.card ∧ 8 ≤ U2.card := h8
  -- common frame ingredients
  let si : V → ℤ := fun x => if col x = false then 1 else -1
  let s : V → ℝ := fun x => if col x = false then 1 else -1
  have hsi_cast : ∀ x : V, (si x : ℝ) = s x := fun x => by dsimp [si, s]; cases col x <;> norm_num
  have hs_sq : ∀ x : V, s x * s x = 1 := fun x => by dsimp [s]; cases col x <;> norm_num
  have hsi_sq : ∀ x : V, si x * si x = 1 := fun x => by dsimp [si]; cases col x <;> norm_num
  have hdot_ss : dot s s = 20 := by
    simp only [dot, hs_sq, sum_const, card_univ, hV20, nsmul_eq_mul, mul_one]; norm_num
  have hsum_si : ∑ x : V, si x = (U1.card : ℤ) - (U2.card : ℤ) := by
    have hpart : ∀ x : V, si x = (if col x = false then (1 : ℤ) else 0) -
        (if col x = true then 1 else 0) := fun x => by dsimp [si]; cases col x <;> simp
    simp_rw [hpart, sum_sub_distrib, sum_boole]; rfl
  have hsum_s : ∑ x : V, s x = (U1.card : ℝ) - (U2.card : ℝ) := by
    have h : ∑ x : V, s x = ((∑ x : V, si x : ℤ) : ℝ) := by
      rw [Int.cast_sum]; exact sum_congr rfl fun x _ => (hsi_cast x).symm
    rw [h, hsum_si]; push_cast; ring
  let zV : V → ℝ := fun x => if col x = false then 2 * (U2.card : ℝ) / 20 else 2 * (U1.card : ℝ) / 20
  have hzV_dot_s : dot zV s = 0 := by
    have hpart : ∀ x : V, zV x * s x =
        (if col x = false then 2 * (U2.card : ℝ) / 20 else 0) -
        (if col x = true then 2 * (U1.card : ℝ) / 20 else 0) := by
      intro x; dsimp [zV, s]; cases col x <;> simp
    simp only [dot]; simp_rw [hpart, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    change (U1.card : ℝ) * (2 * (U2.card : ℝ) / 20) - (U2.card : ℝ) * (2 * (U1.card : ℝ) / 20) = 0
    ring
  have hzV_mem : zV ∈ Submodule.span ℝ (Set.range w) :=
    (span_w_eq_ker_of_bipartite e1 e2 he12_ne hconnG col hcol v0 zV).mpr hzV_dot_s
  let Z : P → ℝ := (Φ ⟨zV, hzV_mem⟩).1
  have hZ_mem : Z ∈ Submodule.span ℝ (Set.range uR) := (Φ ⟨zV, hzV_mem⟩).2
  have hsum20r : (U1.card : ℝ) + (U2.card : ℝ) = 20 := by exact_mod_cast hsum20
  have hVZ_orth_uR : ∀ p : RSub, dot (vVec B - Z) (uR p) = 0 := by
    intro p
    rw [dot_sub_left]
    have hV2 : dot (vVec B) (uR p) = 2 := by
      rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, (mem_filter.mp p.2).2]
      norm_num
    have hZ2 : dot Z (uR p) = 2 := by
      have h1 : uR p = (Φ ⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩).1 :=
        (gramEquiv_apply_gen uR w hgram' p).symm
      rw [h1]; dsimp [Z]; rw [gramEquiv_dot]
      change dot zV (basisV (e1 p) + basisV (e2 p)) = 2
      rw [dot_add_right, dot_comm zV (basisV (e1 p)), dot_comm zV (basisV (e2 p)),
        dot_basisV_left, dot_basisV_left]
      have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
      dsimp [zV]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all <;> linarith
    linarith
  have hVZ_orth_span : ∀ y ∈ Submodule.span ℝ (Set.range uR), dot (vVec B - Z) y = 0 := by
    intro y hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    rw [← hc, dot_sum_right]
    exact sum_eq_zero fun p _ => by rw [dot_smul_right, hVZ_orth_uR p, mul_zero]
  have hZ_norm : dot Z Z = 4 * (U1.card : ℝ) * (U2.card : ℝ) / 20 := by
    dsimp [Z]; rw [gramEquiv_dot]
    change dot zV zV = _
    have hpart : ∀ x : V, zV x * zV x =
        (if col x = false then (2 * (U2.card : ℝ) / 20) ^ 2 else 0) +
        (if col x = true then (2 * (U1.card : ℝ) / 20) ^ 2 else 0) := by
      intro x; dsimp [zV]; cases col x <;> simp [sq]
    simp only [dot]; simp_rw [hpart, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    change (U1.card : ℝ) * (2 * (U2.card : ℝ) / 20) ^ 2 +
      (U2.card : ℝ) * (2 * (U1.card : ℝ) / 20) ^ 2 = _
    have hfact : (U1.card : ℝ) * (2 * (U2.card : ℝ) / 20) ^ 2 +
        (U2.card : ℝ) * (2 * (U1.card : ℝ) / 20) ^ 2 =
        4 * (U1.card : ℝ) * (U2.card : ℝ) * ((U1.card : ℝ) + (U2.card : ℝ)) / 400 := by ring
    rw [hfact, hsum20r]; ring
  have hVZ_norm : dot (vVec B - Z) (vVec B - Z) = ((U2.card : ℝ) - (U1.card : ℝ)) ^ 2 / 20 := by
    have h1 : dot (vVec B - Z) Z = 0 := hVZ_orth_span Z hZ_mem
    have h2 : dot (vVec B) Z = dot Z Z := by rw [dot_sub_left] at h1; linarith
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm Z (vVec B), h2,
      dot_vVec_self_137 B hp hl hsize hmeet, hZ_norm]
    nlinarith
  let b0 : V → V → ℝ := fun x => basisV x - (s x / 20) • s
  have hb0_mem : ∀ x : V, b0 x ∈ Submodule.span ℝ (Set.range w) := fun x => by
    apply (span_w_eq_ker_of_bipartite e1 e2 he12_ne hconnG col hcol v0 (b0 x)).mpr
    dsimp [b0]; rw [dot_sub_left, dot_smul_left, dot_basisV_left, hdot_ss]; ring
  let B0 : V → P → ℝ := fun x => (Φ ⟨b0 x, hb0_mem x⟩).1
  have hB0_span : ∀ x : V, B0 x ∈ Submodule.span ℝ (Set.range uR) := fun x =>
    (Φ ⟨b0 x, hb0_mem x⟩).2
  have hB0_dot : ∀ x y : V, dot (B0 x) (B0 y) = (if x = y then 1 else 0) - s x * s y / 20 := by
    intro x y
    dsimp [B0]; rw [gramEquiv_dot]
    change dot (basisV x - (s x / 20) • s) (basisV y - (s y / 20) • s) = _
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_comm s (basisV y),
      dot_basisV_left, dot_basisV_left, dot_basisV_left, hdot_ss]
    dsimp [basisV]; by_cases e : x = y <;> simp [e, Ne.symm] <;> ring
  have hB0_uR : ∀ p : RSub, uR p = B0 (e1 p) + B0 (e2 p) := by
    intro p
    have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    have hs0 : s (e1 p) + s (e2 p) = 0 := by
      dsimp [s]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all
    have hgen := gramEquiv_apply_gen uR w hgram' p
    have hsub : (⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩ : Submodule.span ℝ (Set.range w)) =
        ⟨b0 (e1 p), hb0_mem (e1 p)⟩ + ⟨b0 (e2 p), hb0_mem (e2 p)⟩ := by
      apply Subtype.ext
      change basisV (e1 p) + basisV (e2 p) = b0 (e1 p) + b0 (e2 p)
      dsimp [b0]
      have : (s (e1 p) / 20) • s + (s (e2 p) / 20) • s = (0 : V → ℝ) := by
        rw [← add_smul, ← add_div, hs0, zero_div, zero_smul]
      rw [sub_add_sub_comm, this, sub_zero]
    rw [hsub, map_add, Submodule.coe_add] at hgen
    exact hgen.symm
  have hB0_V : ∀ x : V, dot (vVec B) (B0 x) = zV x := by
    intro x
    have h1 : dot (vVec B - Z) (B0 x) = 0 := hVZ_orth_span (B0 x) (hB0_span x)
    rw [dot_sub_left] at h1
    have h2 : dot Z (B0 x) = zV x := by
      dsimp [Z, B0]; rw [gramEquiv_dot]
      change dot zV (basisV x - (s x / 20) • s) = zV x
      rw [dot_sub_right, dot_smul_right, hzV_dot_s, dot_comm, dot_basisV_left]; ring
    linarith
  -- a frame from any unit vector orthogonal to the light span
  have hframe : ∀ (f : P → ℝ) (κ : ℝ), f ∈ LinearMap.range (projLin B) →
      (∀ y ∈ Submodule.span ℝ (Set.range uR), dot f y = 0) → dot f f = 1 → κ * κ = 1 / 20 →
      (∀ x, B0 x + (κ * s x) • f ∈ LinearMap.range (projLin B)) ∧
      (∀ x y, dot (B0 x + (κ * s x) • f) (B0 y + (κ * s y) • f) = if x = y then 1 else 0) ∧
      (∀ p : RSub, uR p = (B0 (e1 p) + (κ * s (e1 p)) • f) + (B0 (e2 p) + (κ * s (e2 p)) • f)) := by
    intro f κ hfm hfo hff hκ
    refine ⟨fun x => Submodule.add_mem _ (hspan_uR_le (hB0_span x)) (Submodule.smul_mem _ _ hfm),
      fun x y => ?_, fun p => ?_⟩
    · rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_right, dot_smul_left, dot_smul_left,
        dot_smul_right, dot_comm (B0 x) f, hfo (B0 x) (hB0_span x), hfo (B0 y) (hB0_span y), hff,
        hB0_dot]
      have : κ * s x * (κ * s y * 1) = s x * s y / 20 := by
        rw [mul_one, show κ * s x * (κ * s y) = (κ * κ) * (s x * s y) by ring, hκ]; ring
      rw [this]; ring
    · have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
      have hs0 : s (e1 p) + s (e2 p) = 0 := by
        dsimp [s]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all
      rw [hB0_uR p]
      have : (κ * s (e1 p)) • f + (κ * s (e2 p)) • f = (0 : P → ℝ) := by
        rw [← add_smul, ← mul_add, hs0, mul_zero, zero_smul]
      rw [add_add_add_comm, this, add_zero]
  -- integer decomposition of the coordinates in any such frame
  obtain ⟨x1, hx1⟩ : U1.Nonempty := card_pos.mp (by omega)
  have hx1_col : col x1 = false := (mem_filter.mp hx1).2
  have hdecomp : ∀ (E : V → P → ℝ), (∀ p : RSub, uR p = E (e1 p) + E (e2 p)) → ∀ q : P,
      ∃ (aa : V → ℤ) (τ : ℝ), ∀ x : V, dot (uVec B q) (E x) = (aa x : ℝ) + s x * τ := by
    intro E hEu q
    have hstep : ∀ a b : V, adjG a b → ∃ k : ℤ, dot (uVec B q) (E a) + dot (uVec B q) (E b) = (k : ℝ) := by
      rintro a b ⟨p, hpe⟩
      have hsum_eq : dot (uVec B q) (E a) + dot (uVec B q) (E b) = dot (uVec B q) (uR p) := by
        rw [← dot_add_right, hEu p]
        rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [add_comm]
      rw [hsum_eq]; dsimp [uR]
      by_cases hqp : q = p.1
      · refine ⟨2, ?_⟩; rw [hqp, dot_uVec_self B hp hsize hmeet p.1, (mem_filter.mp p.2).2]
        try norm_num
      · rw [dot_uVec_ne B hp hsize hmeet hqp]; split_ifs
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
    let τ : ℝ := dot (uVec B q) (E x1)
    have ha_ex : ∀ x : V, ∃ a : ℤ, dot (uVec B q) (E x) = (a : ℝ) + s x * τ := by
      intro x
      obtain ⟨k, wk⟩ := hconnG x1 x
      obtain ⟨a, ha⟩ := walk_parity_int adjG (fun y => dot (uVec B q) (E y)) hstep wk
      have hcp := walk_col_parity adjG col hcol wk
      rw [hx1_col] at hcp
      refine ⟨a, ?_⟩
      by_cases hke : k % 2 = 0
      · simp only [hke, ↓reduceIte] at hcp ha; dsimp [s, τ]; rw [hcp]; simp; linarith
      · simp only [hke, ↓reduceIte] at hcp ha; dsimp [s, τ]; rw [hcp]; simp; linarith
    exact ⟨fun x => (ha_ex x).choose, τ, fun x => (ha_ex x).choose_spec⟩
  have hsq20 : Real.sqrt 20 * Real.sqrt 20 = 20 := Real.mul_self_sqrt (by norm_num)
  have hsq20_pos : 0 < Real.sqrt 20 := by positivity
  by_cases hbal : U1.card = U2.card
  · ---------------- balanced split 10 + 10 ----------------
    have hU10 : U1.card = 10 := by omega
    have hU10' : U2.card = 10 := by omega
    have hsum_s0 : ∑ x : V, s x = 0 := by rw [hsum_s, hbal]; ring
    have hsum_si0 : ∑ x : V, si x = 0 := by rw [hsum_si, hbal]; ring
    have hVZ : vVec B = Z := by
      have h0 : dot (vVec B - Z) (vVec B - Z) = 0 := by rw [hVZ_norm, hbal]; ring
      exact sub_eq_zero.mp (dot_self_eq_zero.mp h0)
    have hzV1 : ∀ x : V, zV x = 1 := fun x => by
      dsimp [zV]; rw [hU10, hU10']; cases col x <;> norm_num
    -- a unit vector orthogonal to the light span
    have hfin_w : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = 19 := by
      have h : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) + 1 = Fintype.card V :=
        finrank_span_w_bipartite e1 e2 he12_ne hconnG col hcol v0
      omega
    have hlt : Submodule.span ℝ (Set.range uR) < LinearMap.range (projLin B) := by
      refine lt_of_le_of_ne hspan_uR_le fun heq => ?_
      have h1 := congrArg (fun S : Submodule ℝ (P → ℝ) => Module.finrank ℝ S) heq
      try simp only at h1
      rw [← LinearEquiv.finrank_eq Φ, hfin_w, finrank_range_projLin_137 B hp hl hsize hmeet] at h1
      omega
    obtain ⟨v, hv_mem, hv_not⟩ := SetLike.exists_of_lt hlt
    let f0 : P → ℝ := v - ∑ x : V, dot v (B0 x) • B0 x
    have hsB0 : ∑ x : V, s x • B0 x = 0 := by
      have hsb0 : ∑ x : V, s x • b0 x = 0 := by
        dsimp [b0]; simp_rw [smul_sub, sum_sub_distrib, smul_smul]
        rw [← sum_smul]
        have h1 : ∑ x : V, s x * (s x / 20) = 1 := by
          simp_rw [show ∀ x, s x * (s x / 20) = (s x * s x) / 20 by intro x; ring, hs_sq]
          rw [sum_const, card_univ, hV20]; norm_num
        rw [h1, one_smul]
        ext y; simp [Finset.sum_apply, basisV]
      have h2 : (∑ x : V, s x • (⟨b0 x, hb0_mem x⟩ : Submodule.span ℝ (Set.range w))) = 0 := by
        apply Subtype.ext; simp only [Submodule.coe_sum, Submodule.coe_smul]; exact hsb0
      have h3 := congrArg (fun y => (Φ y).1) h2
      simp only [map_sum, map_smul, map_zero, Submodule.coe_sum, Submodule.coe_smul,
        Submodule.coe_zero] at h3
      exact h3
    have hf0_orth_B0 : ∀ y : V, dot f0 (B0 y) = 0 := by
      intro y
      dsimp [f0]
      rw [dot_sub_left, dot_sum_left]
      have hterm : ∀ x : V, dot (dot v (B0 x) • B0 x) (B0 y) =
          dot v (B0 x) * ((if x = y then 1 else 0) - s x * s y / 20) := fun x => by
        rw [dot_smul_left, hB0_dot]
      simp_rw [hterm, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
        if_pos (mem_univ y)]
      have hsum : ∑ x : V, dot v (B0 x) * (s x * s y / 20) =
          (s y / 20) * dot v (∑ x : V, s x • B0 x) := by
        rw [dot_sum_right, mul_sum]; apply sum_congr rfl; intro x _
        rw [dot_smul_right]; ring
      rw [hsum, hsB0, dot_zero_right, mul_zero, sub_zero, sub_self]
    have hf0_orth : ∀ y ∈ Submodule.span ℝ (Set.range uR), dot f0 y = 0 := by
      intro y hy
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
      rw [← hc, dot_sum_right]
      refine sum_eq_zero fun p _ => ?_
      rw [dot_smul_right, hB0_uR p, dot_add_right, hf0_orth_B0, hf0_orth_B0]; ring
    have hf0_mem : f0 ∈ LinearMap.range (projLin B) :=
      Submodule.sub_mem _ hv_mem (Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (hspan_uR_le (hB0_span x)))
    have hf0_ne : f0 ≠ 0 := by
      intro h0
      apply hv_not
      have : v = ∑ x : V, dot v (B0 x) • B0 x := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hB0_span x)
    have hf0_pos : 0 < dot f0 f0 := by
      rcases (dot_self_nonneg f0).lt_or_eq with h | h
      · exact h
      · exact absurd (dot_self_eq_zero.mp h.symm) hf0_ne
    let f : P → ℝ := (1 / Real.sqrt (dot f0 f0)) • f0
    have hsqf : Real.sqrt (dot f0 f0) * Real.sqrt (dot f0 f0) = dot f0 f0 :=
      Real.mul_self_sqrt hf0_pos.le
    have hsqf_pos : 0 < Real.sqrt (dot f0 f0) := Real.sqrt_pos.mpr hf0_pos
    have hf_mem : f ∈ LinearMap.range (projLin B) := Submodule.smul_mem _ _ hf0_mem
    have hf_orth : ∀ y ∈ Submodule.span ℝ (Set.range uR), dot f y = 0 := fun y hy => by
      dsimp [f]; rw [dot_smul_left, hf0_orth y hy, mul_zero]
    have hff : dot f f = 1 := by
      dsimp [f]; rw [dot_smul_left, dot_smul_right, ← mul_assoc, one_div_mul_one_div, hsqf,
        one_div_mul_cancel hf0_pos.ne']
    have hVf : dot (vVec B) f = 0 := by
      rw [dot_comm, hVZ]; exact hf_orth Z hZ_mem
    clear_value f
    -- the two frames `E ε`
    let Eε : ℝ → V → P → ℝ := fun ε x => B0 x + (ε / Real.sqrt 20 * s x) • f
    have hκ : ∀ ε : ℝ, ε * ε = 1 → (ε / Real.sqrt 20) * (ε / Real.sqrt 20) = 1 / 20 := by
      intro ε hε
      rw [div_mul_div_comm, hε, hsq20]
    have hEε : ∀ ε : ℝ, ε * ε = 1 →
        (∀ x, Eε ε x ∈ LinearMap.range (projLin B)) ∧
        (∀ x y, dot (Eε ε x) (Eε ε y) = if x = y then 1 else 0) ∧
        (∀ p : RSub, uR p = Eε ε (e1 p) + Eε ε (e2 p)) ∧
        (∀ x, dot (vVec B) (Eε ε x) = 1) := by
      intro ε hε
      obtain ⟨h1, h2, h3⟩ := hframe f (ε / Real.sqrt 20) hf_mem hf_orth hff (hκ ε hε)
      refine ⟨h1, h2, h3, fun x => ?_⟩
      dsimp [Eε]; rw [dot_add_right, dot_smul_right, hVf, mul_zero, add_zero, hB0_V, hzV1]
    -- the signed scalars in the frame `E 1`
    obtain ⟨hE1m, hE1o, hE1u, hE1V⟩ := hEε 1 (by norm_num)
    obtain ⟨hpars1, hsumc1, hcross1⟩ := frame_facts B hp hl hsize hmeet hV20 (Eε 1) hE1m hE1o hE1V
    choose aa τ haa using hdecomp (Eε 1) hE1u
    let aq : P → ℝ := fun q => ∑ x : V, s x * dot (uVec B q) (Eε 1 x)
    let Aq : P → ℤ := fun q => ∑ x : V, si x * aa q x
    let Bq : P → ℤ := fun q => ∑ x : V, aa q x * (aa q x - 1)
    have haq : ∀ q, aq q = (Aq q : ℝ) + 20 * τ q := by
      intro q; dsimp [aq, Aq]; simp_rw [haa q]; push_cast
      simp_rw [mul_add, sum_add_distrib, ← hsi_cast, ← mul_assoc]
      have : ∑ x : V, (si x : ℝ) * (si x : ℝ) * τ q = 20 * τ q := by
        rw [← sum_mul]; congr 1
        have h : ∀ x : V, (si x : ℝ) * (si x : ℝ) = 1 := fun x => by exact_mod_cast hsi_sq x
        simp_rw [h, sum_const, card_univ, hV20]; norm_num
      rw [this]
    have hsumaa : ∀ q, ∑ x : V, (aa q x : ℝ) = (defic B q : ℝ) := by
      intro q
      have h := hsumc1 q
      simp_rw [haa q, sum_add_distrib, ← sum_mul, hsum_s0, zero_mul, add_zero] at h
      exact h
    have hsq_aq : ∀ q, aq q ^ 2 = (Aq q : ℝ) ^ 2 - 20 * (Bq q : ℝ) := by
      intro q
      have hp2 := hpars1 q
      simp_rw [haa q] at hp2
      have hexp : ∑ x : V, ((aa q x : ℝ) + s x * τ q) ^ 2 =
          ∑ x : V, (aa q x : ℝ) ^ 2 + 2 * τ q * (Aq q : ℝ) + 20 * τ q ^ 2 := by
        have h1 : ∀ x : V, ((aa q x : ℝ) + s x * τ q) ^ 2 =
            (aa q x : ℝ) ^ 2 + 2 * τ q * ((si x : ℝ) * (aa q x : ℝ)) + (s x * s x) * τ q ^ 2 :=
          fun x => by rw [hsi_cast]; ring
        simp_rw [h1, hs_sq, sum_add_distrib, ← mul_sum, one_mul, sum_const, card_univ, hV20]
        dsimp [Aq]; push_cast; ring
      rw [hexp] at hp2
      have hB : (Bq q : ℝ) = ∑ x : V, (aa q x : ℝ) ^ 2 - (defic B q : ℝ) := by
        dsimp [Bq]; push_cast; rw [← hsumaa q, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [haq q, hB]; nlinarith
    have hBeven : ∀ q, Even (Bq q) := by
      intro q; dsimp [Bq]
      exact Finset.even_sum _ fun x _ => Int.even_mul_pred_self (aa q x)
    have hBshift : ∀ q (j : ℤ), 0 ≤ Bq q + 2 * j * Aq q + 20 * j ^ 2 := by
      intro q j
      have h : Bq q + 2 * j * Aq q + 20 * j ^ 2 =
          ∑ x : V, (aa q x + j * si x) * (aa q x + j * si x - 1) := by
        have e1 : ∑ x : V, (aa q x + j * si x) * (aa q x + j * si x - 1) =
            ∑ x : V, aa q x * (aa q x - 1) + 2 * j * ∑ x : V, si x * aa q x +
              j ^ 2 * ∑ x : V, si x * si x - j * ∑ x : V, si x := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
        have e2 : ∑ x : V, si x * si x = 20 := by
          simp_rw [hsi_sq]; simp [hV20]
        rw [e1, e2, hsum_si0]
        dsimp only [Bq, Aq]; ring
      rw [h]
      exact sum_nonneg fun x _ => by
        rcases le_or_gt (aa q x + j * si x) 0 with h1 | h1
        · nlinarith
        · nlinarith
    have hpair : ∀ q q', ∃ N : ℤ, aq q * aq q' = (Aq q : ℝ) * (Aq q' : ℝ) + 20 * (N : ℝ) := by
      intro q q'
      have hdint : ∃ K : ℤ, dot (uVec B q) (uVec B q') = (K : ℝ) := by
        by_cases hqq : q = q'
        · subst hqq; exact ⟨defic B q, dot_uVec_self B hp hsize hmeet q⟩
        · rw [dot_uVec_ne B hp hsize hmeet hqq]; split_ifs
          · exact ⟨0, by norm_num⟩
          · exact ⟨1, by norm_num⟩
      obtain ⟨K, hK⟩ := hdint
      refine ⟨K - ∑ x : V, aa q x * aa q' x, ?_⟩
      have hc := hcross1 q q'
      simp_rw [haa q, haa q'] at hc
      have hexp : ∑ x : V, ((aa q x : ℝ) + s x * τ q) * ((aa q' x : ℝ) + s x * τ q') =
          ∑ x : V, (aa q x : ℝ) * (aa q' x : ℝ) + τ q' * (Aq q : ℝ) + τ q * (Aq q' : ℝ) +
            20 * τ q * τ q' := by
        have h1 : ∀ x : V, ((aa q x : ℝ) + s x * τ q) * ((aa q' x : ℝ) + s x * τ q') =
            (aa q x : ℝ) * (aa q' x : ℝ) + τ q' * ((si x : ℝ) * (aa q x : ℝ)) +
              τ q * ((si x : ℝ) * (aa q' x : ℝ)) + (s x * s x) * (τ q * τ q') :=
          fun x => by rw [hsi_cast]; ring
        simp_rw [h1, hs_sq, sum_add_distrib, ← mul_sum, one_mul, sum_const, card_univ, hV20]
        dsimp [Aq]; push_cast; ring
      rw [hexp, hK] at hc
      rw [haq q, haq q']; push_cast; linarith
    -- the vector `∑ s_x E_x`
    let σE : P → ℝ := ∑ x : V, s x • Eε 1 x
    have haq_dot : ∀ q, aq q = dot (uVec B q) σE := by
      intro q; dsimp [aq, σE]; rw [dot_sum_right]
      exact sum_congr rfl fun x _ => by rw [dot_smul_right]
    have hσE_mem : σE ∈ LinearMap.range (projLin B) :=
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hE1m x)
    have hσE_norm : dot σE σE = 20 := by
      dsimp [σE]; rw [dot_sum_left]
      have h1 : ∀ x : V, dot (s x • Eε 1 x) (∑ y : V, s y • Eε 1 y) = s x * s x := fun x => by
        rw [dot_smul_left, dot_sum_right]
        have h2 : ∀ y : V, dot (Eε 1 x) (s y • Eε 1 y) = if y = x then s x else 0 := fun y => by
          rw [dot_smul_right, hE1o x y]; by_cases e : y = x
          · subst e; simp
          · simp [e, Ne.symm e]
        simp_rw [h2]; simp
      simp_rw [h1, hs_sq, sum_const, card_univ, hV20]; norm_num
    have hσE_V : dot (vVec B) σE = 0 := by
      dsimp [σE]; rw [dot_sum_right]
      simp_rw [dot_smul_right, hE1V, mul_one]; exact hsum_s0
    have htot_aq : ∑ q, aq q ^ 2 = 240 := by
      simp_rw [haq_dot]
      rw [frame_identity B hp σE (hproj_of_mem σE hσE_mem), hσE_norm, hσE_V]; norm_num
    have hsum0 : ∑ q, aq q = 0 := by
      simp_rw [haq_dot]; rw [sum_uVec_dot B hp σE (hproj_of_mem σE hσE_mem), hσE_V, mul_zero]
    have hline_aq : ∀ l, ∑ q ∈ B l, aq q = 0 := by
      intro l; simp_rw [haq_dot]; rw [← dot_sum_left, sum_uVec_block B hp hsize hmeet l, hσE_V]
    obtain ⟨ε, hεpm, hεk⟩ := balanced_sign_137 B hp hl hsize hmeet h12 aq Aq Bq hsq_aq hBeven
      hBshift hpair htot_aq hsum0 hline_aq
    -- the frame `E ε` has integral or half-integral points
    have hεr : (ε : ℝ) * (ε : ℝ) = 1 := by rcases hεpm with h | h <;> rw [h] <;> norm_num
    obtain ⟨hEm, hEo, hEu, hEV⟩ := hEε (ε : ℝ) hεr
    have hσE_f : σE = Real.sqrt 20 • f := by
      dsimp [σE, Eε]
      simp_rw [smul_add, sum_add_distrib, hsB0, zero_add, smul_smul, ← sum_smul]
      congr 1
      have : ∀ x : V, s x * (1 / Real.sqrt 20 * s x) = (s x * s x) / Real.sqrt 20 := fun x => by ring
      simp_rw [this, hs_sq, sum_const, card_univ, hV20]
      rw [nsmul_eq_mul, mul_one_div, div_eq_iff hsq20_pos.ne']
      push_cast; exact hsq20.symm
    refine finish_from_frame B hp hl hsize hmeet h12 hV20 (Eε (ε : ℝ)) v0 hEm hEo hEV ?_ hhalf20 hR100
    intro q
    obtain ⟨k, hk⟩ := hεk q
    have hcoordε : ∀ x : V, dot (uVec B q) (Eε (ε : ℝ) x) = (aa q x : ℝ) + s x * ((ε : ℝ) * (k : ℝ) / 2) := by
      intro x
      have hsh : ∀ (e : ℝ) (y : V), dot (uVec B q) (Eε e y) =
          dot (uVec B q) (B0 y) + e / Real.sqrt 20 * s y * dot (uVec B q) f := fun e y => by
        show dot (uVec B q) (B0 y + (e / Real.sqrt 20 * s y) • f) = _
        rw [dot_add_right, dot_smul_right]
      have h1 : dot (uVec B q) (Eε (ε : ℝ) x) = dot (uVec B q) (Eε 1 x) +
          ((ε : ℝ) - 1) / Real.sqrt 20 * s x * dot (uVec B q) f := by
        rw [hsh, hsh]; ring
      have h2 : dot (uVec B q) f = aq q / Real.sqrt 20 := by
        rw [haq_dot q, hσE_f, dot_smul_right, mul_div_cancel_left₀ _ hsq20_pos.ne']
      rw [h1, h2, haa q]
      have h3 : aq q = (Aq q : ℝ) + 20 * τ q := haq q
      have h4 : ((ε : ℝ) - 1) / Real.sqrt 20 * s x * (aq q / Real.sqrt 20) =
          ((ε : ℝ) - 1) * s x * aq q / 20 := by
        have hinv : (1 / Real.sqrt 20) * (1 / Real.sqrt 20) = 1 / 20 := by
          rw [one_div_mul_one_div, hsq20]
        calc ((ε : ℝ) - 1) / Real.sqrt 20 * s x * (aq q / Real.sqrt 20)
            = ((ε : ℝ) - 1) * s x * aq q * ((1 / Real.sqrt 20) * (1 / Real.sqrt 20)) := by ring
          _ = ((ε : ℝ) - 1) * s x * aq q / 20 := by rw [hinv]; ring
      rw [h4]
      rcases hεpm with he | he
      · rw [he] at hk ⊢; push_cast at hk ⊢
        have : τ q = (k : ℝ) / 2 := by linarith
        rw [this]; ring
      · rw [he] at hk ⊢; push_cast at hk ⊢
        have hτ : τ q = -(Aq q : ℝ) / 10 + (k : ℝ) / 2 := by linarith
        rw [hk, hτ]; ring
    rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; intro x
      refine ⟨aa q x + si x * ε * r, ?_⟩
      rw [hcoordε x, hr, ← hsi_cast]; push_cast; ring
    · right; intro x
      have hsε : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (si x : ℝ) * (ε : ℝ) = (e : ℝ) := by
        refine ⟨si x * ε, ?_, by push_cast; ring⟩
        rcases hεpm with he | he <;> dsimp [si] <;> cases col x <;> simp [he]
      obtain ⟨e, hepm, he⟩ := hsε
      rcases hepm with h1 | h1
      · refine ⟨aa q x + r, ?_⟩
        rw [hcoordε x, ← hsi_cast, show (si x : ℝ) * ((ε : ℝ) * (k : ℝ) / 2) =
          ((si x : ℝ) * (ε : ℝ)) * (k : ℝ) / 2 by ring, he, h1, hr]; push_cast; ring
      · refine ⟨aa q x - r - 1, ?_⟩
        rw [hcoordε x, ← hsi_cast, show (si x : ℝ) * ((ε : ℝ) * (k : ℝ) / 2) =
          ((si x : ℝ) * (ε : ℝ)) * (k : ℝ) / 2 by ring, he, h1, hr]; push_cast; ring
  · ---------------- unbalanced split: |U1 - U2| ∈ {2, 4} ----------------
    have hvu_ne : (U2.card : ℝ) - (U1.card : ℝ) ≠ 0 := by
      intro h
      have : ((U2.card : ℤ) : ℝ) = ((U1.card : ℤ) : ℝ) := by push_cast; linarith
      have : (U2.card : ℤ) = (U1.card : ℤ) := by exact_mod_cast this
      omega
    let e0 : P → ℝ := (Real.sqrt 20 / ((U2.card : ℝ) - (U1.card : ℝ))) • (vVec B - Z)
    have he0_mem : e0 ∈ LinearMap.range (projLin B) :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hV_mem_range (hspan_uR_le hZ_mem))
    have he0_orth : ∀ y ∈ Submodule.span ℝ (Set.range uR), dot e0 y = 0 := fun y hy => by
      dsimp [e0]; rw [dot_smul_left, hVZ_orth_span y hy, mul_zero]
    have he0_norm : dot e0 e0 = 1 := by
      dsimp [e0]; rw [dot_smul_left, dot_smul_right, hVZ_norm]
      field_simp
      rw [show Real.sqrt 20 ^ 2 = 20 from Real.sq_sqrt (by norm_num)]
    have he0_V : dot (vVec B) e0 = ((U2.card : ℝ) - (U1.card : ℝ)) / Real.sqrt 20 := by
      dsimp [e0]; rw [dot_smul_right]
      have h1 : dot (vVec B) (vVec B - Z) = dot (vVec B - Z) (vVec B - Z) := by
        rw [dot_sub_left, dot_comm Z (vVec B - Z), hVZ_orth_span Z hZ_mem, sub_zero]
      rw [h1, hVZ_norm]; field_simp
      (rw [show Real.sqrt 20 ^ 2 = 20 from Real.sq_sqrt (by norm_num)]) <;> ring
    have hκ : (-1 / Real.sqrt 20) * (-1 / Real.sqrt 20) = 1 / 20 := by
      rw [div_mul_div_comm, hsq20]; norm_num
    obtain ⟨hEm, hEo, hEu⟩ := hframe e0 (-1 / Real.sqrt 20) he0_mem he0_orth he0_norm hκ
    let E : V → P → ℝ := fun x => B0 x + (-1 / Real.sqrt 20 * s x) • e0
    have hEV : ∀ x : V, dot (vVec B) (E x) = 1 := by
      intro x
      dsimp [E]; rw [dot_add_right, dot_smul_right, he0_V, hB0_V]
      have h1 : -1 / Real.sqrt 20 * s x * (((U2.card : ℝ) - (U1.card : ℝ)) / Real.sqrt 20) =
          -(s x) * ((U2.card : ℝ) - (U1.card : ℝ)) / 20 := by
        field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20)]; ring
      rw [h1]
      dsimp [zV, s]; cases col x <;> simp <;> linarith
    obtain ⟨hpars, hsumc, _⟩ := frame_facts B hp hl hsize hmeet hV20 E hEm hEo hEV
    refine finish_from_frame B hp hl hsize hmeet h12 hV20 E v0 hEm hEo hEV ?_ hhalf20 hR100
    intro q
    obtain ⟨aa, τ, haa⟩ := hdecomp E hEu q
    -- the difference of the part sizes is ±2 or ±4, so `4 τ` is an integer
    have hdτ : ∃ K : ℤ, ((U1.card : ℝ) - (U2.card : ℝ)) * τ = (K : ℝ) := by
      refine ⟨defic B q - ∑ x : V, aa x, ?_⟩
      have h := hsumc q
      simp_rw [haa, sum_add_distrib, ← sum_mul, hsum_s] at h
      push_cast; linarith
    obtain ⟨K, hK⟩ := hdτ
    have hd : (U1.card : ℤ) - (U2.card : ℤ) = 2 ∨ (U1.card : ℤ) - (U2.card : ℤ) = -2 ∨
        (U1.card : ℤ) - (U2.card : ℤ) = 4 ∨ (U1.card : ℤ) - (U2.card : ℤ) = -4 := by omega
    have h4τ : ∃ m : ℤ, 4 * τ = (m : ℝ) := by
      rcases hd with h | h | h | h
      · refine ⟨2 * K, ?_⟩
        have : ((U1.card : ℝ) - (U2.card : ℝ)) = 2 := by exact_mod_cast h
        rw [this] at hK; push_cast; linarith
      · refine ⟨-2 * K, ?_⟩
        have : ((U1.card : ℝ) - (U2.card : ℝ)) = -2 := by exact_mod_cast h
        rw [this] at hK; push_cast; linarith
      · refine ⟨K, ?_⟩
        have : ((U1.card : ℝ) - (U2.card : ℝ)) = 4 := by exact_mod_cast h
        rw [this] at hK; linarith
      · refine ⟨-K, ?_⟩
        have : ((U1.card : ℝ) - (U2.card : ℝ)) = -4 := by exact_mod_cast h
        rw [this] at hK; push_cast; linarith
    obtain ⟨m, hm⟩ := h4τ
    -- Parseval times 16 forces `m` even
    have hmeven : Even m := by
      have hp16 := hpars q
      simp_rw [haa] at hp16
      have hexp : ∑ x : V, ((aa x : ℝ) + s x * τ) ^ 2 =
          ∑ x : V, (aa x : ℝ) ^ 2 + 2 * τ * ((∑ x : V, si x * aa x : ℤ) : ℝ) + 20 * τ ^ 2 := by
        have h1 : ∀ x : V, ((aa x : ℝ) + s x * τ) ^ 2 =
            (aa x : ℝ) ^ 2 + 2 * τ * ((si x : ℝ) * (aa x : ℝ)) + (s x * s x) * τ ^ 2 :=
          fun x => by rw [hsi_cast]; ring
        simp_rw [h1, hs_sq, sum_add_distrib, ← mul_sum, one_mul, sum_const, card_univ, hV20]
        push_cast; ring
      rw [hexp] at hp16
      have hz : 16 * (∑ x : V, aa x ^ 2) + 8 * m * (∑ x : V, si x * aa x) + 20 * m ^ 2 =
          16 * defic B q := by
        have : ((16 * (∑ x : V, aa x ^ 2) + 8 * m * (∑ x : V, si x * aa x) + 20 * m ^ 2 : ℤ) : ℝ) =
            ((16 * defic B q : ℤ) : ℝ) := by
          push_cast
          have hτ : τ = (m : ℝ) / 4 := by linarith
          rw [hτ] at hp16
          push_cast at hp16
          nlinarith
        exact_mod_cast this
      rcases Int.even_or_odd m with h | ⟨r, hr⟩
      · exact h
      · exfalso
        rw [hr] at hz
        have : (8 : ℤ) ∣ 20 * (2 * r + 1) ^ 2 := ⟨2 * defic B q - 2 * (∑ x : V, aa x ^ 2) -
          (2 * r + 1) * (∑ x : V, si x * aa x), by linarith⟩
        have h2 : 20 * (2 * r + 1) ^ 2 = 8 * (10 * r ^ 2 + 10 * r + 2) + 4 := by ring
        omega
    obtain ⟨r, hr⟩ := hmeven
    have hτr : τ = (r : ℝ) / 2 := by
      have : (4 : ℝ) * τ = (r : ℝ) + (r : ℝ) := by rw [hm, hr]; push_cast; ring
      linarith
    rcases Int.even_or_odd r with ⟨u, hu⟩ | ⟨u, hu⟩
    · left; intro x
      refine ⟨aa x + si x * u, ?_⟩
      rw [haa x, hτr, hu, ← hsi_cast]; push_cast; ring
    · right; intro x
      rcases (show si x = 1 ∨ si x = -1 by dsimp [si]; cases col x <;> simp) with h1 | h1
      · refine ⟨aa x + u, ?_⟩
        rw [haa x, hτr, hu, ← hsi_cast, h1]; push_cast; ring
      · refine ⟨aa x - u - 1, ?_⟩
        rw [haa x, hτr, hu, ← hsi_cast, h1]; push_cast; ring

end Bip20Sec

section Main137

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

set_option maxHeartbeats 10000000 in
theorem new_block_of_137
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  -- Step 0: If any point has degree 12, extend immediately.
  by_cases h12 : ∃ p : P, deg B p = 12
  · obtain ⟨p, hp12⟩ := h12
    obtain ⟨N, hNcard, _, hNmeet⟩ := extend_at_degree_twelve B hp hsize hmeet p hp12
    exact ⟨N, hNcard, hNmeet⟩
  push Not at h12
  -- Step 1: root-graph properties and the profile certificate.
  let R := lightSet B
  let RSub := { p : P // p ∈ R }
  let adjR : RSub → RSub → Prop := fun a b => IsHole B a.1 b.1
  obtain ⟨hex, hmass⟩ := profile_moments_137 B hp hl hsize hmeet h12
  obtain ⟨hR70, hk12, _, hhalf_all, hbip_small, hbip20c⟩ :=
    cert_facts hex hmass (okAll_137 B hp hl hsize hmeet h12)
  have hdeg_eq_inter : ∀ p : RSub, (univ.filter (adjR p)).card = (holeNbrs B p.1 ∩ R).card := by
    intro p
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq; exact mem_inter.mpr ⟨mem_holeNbrs.mpr (mem_filter.mp hq).2, q.2⟩
    · intro q1 _ q2 _ h; exact Subtype.ext h
    · intro q hq
      have ⟨hqh, hqR⟩ := mem_inter.mp hq
      exact ⟨⟨q, hqR⟩, mem_filter.mpr ⟨mem_univ _, mem_holeNbrs.mp hqh⟩, rfl⟩
  have hdeg12 : ∀ p : RSub, 12 ≤ (univ.filter (adjR p)).card := fun p => by
    rw [hdeg_eq_inter p]
    have h1 : 24 - maxHigh2 (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) ≤
        (holeNbrs B p.1 ∩ R).card := (light_degree_137 B hp hl hsize hmeet h12 p.1 p.2).1
    omega
  have hcomm4 : ∀ p q : RSub, p ≠ q → ¬ adjR p q →
      (univ.filter (adjR p) ∩ univ.filter (adjR q)).card ≤ 4 :=
    fun p q hpq hna => light_comm_nonadj_137 B hp hsize hmeet p q hpq hna
  have hconnR : ∀ p q : RSub, ∃ m, Walk adjR m p q := light_graph_connected_137 B hp hl hsize hmeet h12
  have hR70' : 70 ≤ R.card := hR70
  have hbip_small' : bipSmall20 R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      = true := hbip_small
  have hbip20c' : bip20Ok R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      = true := hbip20c
  have hhalf_all' : halfAll20 R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
      = true := hhalf_all
  -- Step 2: Apply Stage 2 (`actual_unsigned_edge_model`) to root vectors `uR`.
  let uR : RSub → P → ℝ := fun p => uVec B p.1
  have huR_norm : ∀ p : RSub, dot (uR p) (uR p) = 2 := fun p => by
    dsimp [uR]; rw [dot_uVec_self B hp hsize hmeet p.1, (mem_filter.mp p.2).2]; norm_num
  have huR_gram : ∀ p q : RSub, p ≠ q → dot (uR p) (uR q) = 0 ∨ dot (uR p) (uR q) = 1 := by
    intro p q hpq
    dsimp [uR]; rw [dot_uVec_ne B hp hsize hmeet (fun e => hpq (Subtype.ext e))]
    split_ifs <;> simp
  have huR_adj : ∀ p q : RSub, adjR p q ↔ p ≠ q ∧ dot (uR p) (uR q) = 1 := by
    intro p q
    constructor
    · intro h
      have hne : p ≠ q := fun e => h.1 (congrArg Subtype.val e)
      refine ⟨hne, ?_⟩
      dsimp [uR]; rw [dot_uVec_ne B hp hsize hmeet h.1]
      have hno : ¬ ∃ l, p.1 ∈ B l ∧ q.1 ∈ B l := fun ⟨l, hl⟩ => h.2 l hl
      rw [if_neg hno]
    · rintro ⟨hne, hd1⟩
      have hne' : p.1 ≠ q.1 := fun e => hne (Subtype.ext e)
      refine ⟨hne', fun l ⟨h1, h2⟩ => ?_⟩
      dsimp [uR] at hd1; rw [dot_uVec_ne B hp hsize hmeet hne', if_pos ⟨l, h1, h2⟩] at hd1
      norm_num at hd1
  have hspan_uR_le : Submodule.span ℝ (Set.range uR) ≤ LinearMap.range (projLin B) := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact ⟨T (basisE p.1), rfl⟩
  have hdim_uR : Module.finrank ℝ (Submodule.span ℝ (Set.range uR)) ≤ 20 := by
    have h1 := Submodule.finrank_mono hspan_uR_le
    rwa [finrank_range_projLin_137 B hp hl hsize hmeet] at h1
  have hRSub_card : 70 ≤ Fintype.card RSub := by simpa [RSub] using hR70
  obtain ⟨V, instFinV, instDecV, e1, e2, hV_le21, he12_ne, hpair_uniq, hgram_raw, hactive, hconnG⟩ :=
    Order12.Deficit20Roots.ADEModel.actual_unsigned_edge_model uR adjR huR_norm huR_gram huR_adj
      hRSub_card hdim_uR hdeg12 hcomm4 hconnR (fun v hd ho => root_rank_one_bound v hd ho)
  -- Setup Gram equivalence between w and uR.
  let w : RSub → V → ℝ := fun p => basisV (e1 p) + basisV (e2 p)
  have hgram : ∀ p q : RSub, dot (uR p) (uR q) = dot (w p) (w q) := fun p q => by
    rw [hgram_raw p q]; rfl
  let Φ := gramEquiv uR w hgram
  let adjG : V → V → Prop := fun a b => ∃ p : RSub, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)
  have hadjG_sym : ∀ a b : V, adjG a b → adjG b a := fun a b ⟨p, hp⟩ => ⟨p, hp.symm⟩
  -- Nonempty RSub and V.
  obtain ⟨p0_val, hp0_val⟩ := card_pos.mp (by omega : 0 < R.card)
  let p0 : RSub := ⟨p0_val, hp0_val⟩
  let v0 : V := e1 p0
  -- Helper: any vector in range (projLin B) satisfies proj B x = x.
  have hproj_of_mem : ∀ x ∈ LinearMap.range (projLin B), proj B x = x := by
    rintro _ ⟨y, rfl⟩; exact proj_idem B hp hsize hmeet y
  have hV_mem_range : vVec B ∈ LinearMap.range (projLin B) := ⟨fun _ => 1, rfl⟩
  have hu_mem_range : ∀ q : P, uVec B q ∈ LinearMap.range (projLin B) := fun q => ⟨T (basisE q), rfl⟩
  -- Step 3: Split into nonbipartite (odd closed walk) vs bipartite (2-coloring)!
  rcases bipartite_or_odd_closed_walk adjG hadjG_sym hconnG v0 with ⟨m_odd, hm_odd, wodd⟩ | ⟨col, hcol⟩
  · -- ==========================================================================
    -- BRANCH 1: NONBIPARTITE (`|V| ∈ [13, 20]`)
    -- ==========================================================================
    have hspan_w_top : Submodule.span ℝ (Set.range w) = ⊤ :=
      span_w_eq_top_of_odd_walk e1 e2 he12_ne hconnG v0 m_odd hm_odd wodd
    have hV_le20 : Fintype.card V ≤ 20 := by
      have h1 : Fintype.card V = Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := by
        rw [hspan_w_top, finrank_top, Module.finrank_pi]
      rw [h1, LinearEquiv.finrank_eq Φ]; exact hdim_uR
    have h2R_le_VV : 2 * R.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      let S1 : Finset (V × V) := univ.image fun p : RSub => (e1 p, e2 p)
      let S2 : Finset (V × V) := univ.image fun p : RSub => (e2 p, e1 p)
      let Off : Finset (V × V) := univ.filter fun ab : V × V => ab.1 ≠ ab.2
      have hinj1 : Function.Injective (fun p : RSub => (e1 p, e2 p)) := fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact (hpair_uniq p q).mp (by rw [h.1, h.2])
      have hinj2 : Function.Injective (fun p : RSub => (e2 p, e1 p)) := fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact (hpair_uniq p q).mp (by rw [h.1, h.2])
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun ab h1 h2 => by
        obtain ⟨p, _, rfl⟩ := mem_image.mp h1
        obtain ⟨q, _, hq⟩ := mem_image.mp h2
        simp only [Prod.mk.injEq] at hq
        have hpq : p = q := (hpair_uniq p q).mp (by rw [← hq.1, ← hq.2, pair_comm])
        subst hpq; exact he12_ne p hq.1.symm
      have hsub : S1 ∪ S2 ⊆ Off := by
        intro ab hab; rcases mem_union.mp hab with h1 | h2
        · obtain ⟨p, _, rfl⟩ := mem_image.mp h1; exact mem_filter.mpr ⟨mem_univ _, he12_ne p⟩
        · obtain ⟨p, _, rfl⟩ := mem_image.mp h2; exact mem_filter.mpr ⟨mem_univ _, (he12_ne p).symm⟩
      have hOff_card : Off.card = Fintype.card V * (Fintype.card V - 1) := by
        let Diag : Finset (V × V) := univ.filter fun ab : V × V => ab.1 = ab.2
        have hDiag_card : Diag.card = Fintype.card V := by
          have : Diag.card = (univ : Finset V).card :=
            Finset.card_bij (fun ab _ => ab.1) (fun _ _ => mem_univ _)
              (fun a ha b hb e => by
                have ea := (mem_filter.mp ha).2; have eb := (mem_filter.mp hb).2
                exact Prod.ext e (by rw [← ea, ← eb, e]))
              (fun x _ => ⟨(x, x), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          simpa using this
        have htot : Off.card + Diag.card = Fintype.card V * Fintype.card V := by
          have hdisj_od : Disjoint Off Diag := Finset.disjoint_left.mpr fun ab h1 h2 =>
            (mem_filter.mp h1).2 (mem_filter.mp h2).2
          have hu : Off ∪ Diag = univ := by
            ext ab; simp only [Off, Diag, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
          have hc := congrArg Finset.card hu
          rw [card_union_of_disjoint hdisj_od, card_univ, Fintype.card_prod] at hc; exact hc
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj1, card_image_of_injective _ hinj2,
        card_univ, Fintype.card_coe, hOff_card] at hle
      omega
    have hV_ge13 : 13 ≤ Fintype.card V := by
      have h140 : 140 ≤ Fintype.card V * (Fintype.card V - 1) := by omega
      by_contra hlt
      have h12 : Fintype.card V ≤ 12 := by omega
      have h11 : Fintype.card V - 1 ≤ 11 := by omega
      have hmul : Fintype.card V * (Fintype.card V - 1) ≤ 12 * 11 := Nat.mul_le_mul h12 h11
      omega
    -- Construct orthonormal basis E : V → P → ℝ in range (projLin B).
    let E : V → P → ℝ := fun i => (Φ ⟨basisV i, hspan_w_top ▸ Submodule.mem_top⟩).1
    have hE_mem : ∀ i : V, E i ∈ LinearMap.range (projLin B) := fun i =>
      hspan_uR_le (Φ ⟨basisV i, hspan_w_top ▸ Submodule.mem_top⟩).2
    have hE_proj : ∀ i : V, proj B (E i) = E i := fun i => hproj_of_mem (E i) (hE_mem i)
    have hE_orth : ∀ i j : V, dot (E i) (E j) = if i = j then 1 else 0 := fun i j => by
      dsimp [E]; rw [gramEquiv_dot, dot_basisV_left]; rfl
    have hE_uR : ∀ p : RSub, uR p = E (e1 p) + E (e2 p) := fun p => by
      have h := gramEquiv_apply_gen uR w hgram p
      have hsplit : (⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩ : Submodule.span ℝ (Set.range w)) =
          ⟨basisV (e1 p), hspan_w_top ▸ Submodule.mem_top⟩ +
          ⟨basisV (e2 p), hspan_w_top ▸ Submodule.mem_top⟩ := Subtype.ext rfl
      rw [hsplit, map_add, Submodule.coe_add] at h
      exact h.symm
    -- Prove dot (vVec B) (E i) = 1 for all i : V via the odd closed walk!
    have hE_V : ∀ i : V, dot (vVec B) (E i) = 1 := by
      let f : V → ℝ := fun i => dot (vVec B) (E i) - 1
      have hstep : ∀ a b : V, adjG a b → f a + f b = 0 := by
        rintro a b ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have h2 : dot (vVec B) (uR p) = 2 := by
            rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, (mem_filter.mp p.2).2]; norm_num
          rw [hE_uR p, dot_add_right] at h2; dsimp [f]; linarith
        · have h2 : dot (vVec B) (uR p) = 2 := by
            rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, (mem_filter.mp p.2).2]; norm_num
          rw [hE_uR p, dot_add_right] at h2; dsimp [f]; linarith
      have hf0 : f v0 = 0 := by
        have h := walk_parity_zero adjG f hstep wodd
        have hm0 : m_odd % 2 ≠ 0 := by omega
        simp only [hm0, ↓reduceIte] at h; linarith
      intro i
      obtain ⟨k, wk⟩ := hconnG v0 i
      have hk := walk_parity_zero adjG f hstep wk
      rw [hf0] at hk
      have hfi : f i = 0 := by split_ifs at hk <;> linarith
      dsimp [f] at hfi; linarith
    -- Coordinates coord q i = dot (uVec B q) (E i).
    let coord : P → V → ℝ := fun q i => dot (uVec B q) (E i)
    have hcoord_sq_sum : ∀ i : V, ∑ q : P, coord q i ^ 2 = 13 := fun i => by
      dsimp [coord]; rw [frame_identity B hp (E i) (hE_proj i), hE_orth i i, if_pos rfl, hE_V i]; norm_num
    have hcoord_block_sum : ∀ (l : L) (i : V), ∑ q ∈ B l, coord q i = 1 := fun l i => by
      dsimp [coord]; rw [← dot_sum_left, sum_uVec_block B hp hsize hmeet l, hE_V i]
    have hcoord_root : ∀ (p : RSub) (i : V), coord p.1 i = (if i = e1 p then 1 else 0) + (if i = e2 p then 1 else 0) :=
      fun p i => by
        dsimp [coord]; change dot (uR p) (E i) = _
        rw [hE_uR p, dot_add_left, hE_orth (e1 p) i, hE_orth (e2 p) i]
        by_cases h1 : i = e1 p <;> by_cases h2 : i = e2 p <;> simp [h1, h2, eq_comm]
    have hcoord_bessel : ∀ q : P, ∑ i : V, coord q i ^ 2 ≤ (defic B q : ℝ) := by
      intro q
      let yperp := uVec B q - ∑ i : V, coord q i • E i
      have hnn := dot_self_nonneg yperp
      have hexp : dot yperp yperp = (defic B q : ℝ) - ∑ i : V, coord q i ^ 2 := by
        dsimp [yperp]
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_uVec_self B hp hsize hmeet q,
          dot_sum_left, dot_sum_left, dot_sum_right]
        have hcross : ∑ i : V, dot (coord q i • E i) (uVec B q) = ∑ i : V, coord q i ^ 2 :=
          sum_congr rfl fun i _ => by rw [dot_smul_left, dot_comm]; dsimp [coord]; ring
        have hcross2 : ∑ i : V, dot (uVec B q) (coord q i • E i) = ∑ i : V, coord q i ^ 2 :=
          sum_congr rfl fun i _ => by rw [dot_smul_right]; dsimp [coord]; ring
        have hdiag : ∑ i : V, dot (coord q i • E i) (∑ j : V, coord q j • E j) = ∑ i : V, coord q i ^ 2 := by
          apply sum_congr rfl; intro i _
          rw [dot_sum_right]
          have hterm : ∀ j : V, dot (coord q i • E i) (coord q j • E j) = if j = i then coord q i ^ 2 else 0 := by
            intro j; rw [dot_smul_left, dot_smul_right, hE_orth i j]
            by_cases e : j = i
            · subst e; simp [sq]
            · have e' : i ≠ j := Ne.symm e; simp [e, e']
          simp_rw [hterm]; simp
        rw [hcross, hcross2, hdiag]; ring
      linarith
    have h2R_le_13V : 2 * R.card ≤ 13 * Fintype.card V := by
      have hsum_R : ∑ p : RSub, ∑ i : V, coord p.1 i ^ 2 = (2 * R.card : ℝ) := by
        have heach : ∀ p : RSub, ∑ i : V, coord p.1 i ^ 2 = 2 := fun p => by
          have h1 : ∀ i : V, coord p.1 i ^ 2 = (if i = e1 p then (1 : ℝ) else 0) + (if i = e2 p then 1 else 0) := by
            intro i; rw [hcoord_root p i]
            by_cases h1 : i = e1 p
            · subst h1; simp [he12_ne p]
            · by_cases h2 : i = e2 p
              · subst h2; simp [(he12_ne p).symm]
              · simp [h1, h2]
          rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq', sum_ite_eq',
            if_pos (mem_univ _), if_pos (mem_univ _)]; norm_num
        simp_rw [heach]; rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; push_cast; ring
      have hle : ∑ p : RSub, ∑ i : V, coord p.1 i ^ 2 ≤ ∑ q : P, ∑ i : V, coord q i ^ 2 := by
        have hsub : ∑ p : RSub, ∑ i : V, coord p.1 i ^ 2 = ∑ q ∈ R, ∑ i : V, coord q i ^ 2 :=
          Finset.sum_coe_sort R (fun q => ∑ i : V, coord q i ^ 2)
        rw [hsub]
        exact Finset.sum_le_univ_sum_of_nonneg fun q => sum_nonneg fun i _ => sq_nonneg _
      have htot : ∑ q : P, ∑ i : V, coord q i ^ 2 = (13 * Fintype.card V : ℝ) := by
        rw [Finset.sum_comm]; simp_rw [hcoord_sq_sum, sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
      have hreal : (2 * R.card : ℝ) ≤ (13 * Fintype.card V : ℝ) := by linarith
      exact_mod_cast hreal
    -- Every point q : P has either all-integer or all-half-integer coordinates!
    have hcoord_dich : ∀ q : P, (∀ i : V, ∃ k : ℤ, coord q i = (k : ℝ)) ∨
        (∀ i : V, ∃ k : ℤ, coord q i = (k : ℝ) + 1 / 2) := by
      intro q
      have hstep : ∀ a b : V, adjG a b → ∃ k : ℤ, coord q a + coord q b = (k : ℝ) := by
        rintro a b ⟨p, hpe⟩
        have hsum_eq : coord q a + coord q b = dot (uVec B q) (uR p) := by
          dsimp [coord]; rw [← dot_add_right, hE_uR p]
          rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · rw [add_comm]
        rw [hsum_eq]; dsimp [uR]
        by_cases hqp : q = p.1
        · refine ⟨2, ?_⟩; rw [hqp, dot_uVec_self B hp hsize hmeet p.1, (mem_filter.mp p.2).2]
        · rw [dot_uVec_ne B hp hsize hmeet hqp]
          split_ifs
          · exact ⟨0, by norm_num⟩
          · exact ⟨1, by norm_num⟩
      obtain ⟨k0, hk0⟩ := walk_parity_int adjG (coord q) hstep wodd
      have hm0 : m_odd % 2 ≠ 0 := by omega
      simp only [hm0, ↓reduceIte] at hk0
      by_cases heven : k0 % 2 = 0
      · left; intro i
        obtain ⟨n, wn⟩ := hconnG v0 i
        obtain ⟨ki, hki⟩ := walk_parity_int adjG (coord q) hstep wn
        have hv0_int : coord q v0 = ((k0 / 2 : ℤ) : ℝ) := by
          have h2 : (2 : ℤ) * (k0 / 2) = k0 := by omega
          have h2r : (2 : ℝ) * ((k0 / 2 : ℤ) : ℝ) = (k0 : ℝ) := by exact_mod_cast h2
          linarith
        rw [hv0_int] at hki
        split_ifs at hki
        · exact ⟨k0 / 2 + ki, by push_cast; linarith⟩
        · exact ⟨ki - k0 / 2, by push_cast; linarith⟩
      · right; intro i
        obtain ⟨n, wn⟩ := hconnG v0 i
        obtain ⟨ki, hki⟩ := walk_parity_int adjG (coord q) hstep wn
        have hv0_half : coord q v0 = (((k0 - 1) / 2 : ℤ) : ℝ) + 1 / 2 := by
          have h2 : (2 : ℤ) * ((k0 - 1) / 2) + 1 = k0 := by omega
          have h2r : (2 : ℝ) * (((k0 - 1) / 2 : ℤ) : ℝ) + 1 = (k0 : ℝ) := by exact_mod_cast h2
          linarith
        rw [hv0_half] at hki
        split_ifs at hki
        · exact ⟨(k0 - 1) / 2 + ki, by push_cast; linarith⟩
        · exact ⟨ki - (k0 - 1) / 2 - 1, by push_cast; linarith⟩
    have hhalfV : halfOk R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)
        (Fintype.card V) = true := by
      have hh := hhalf_all'
      unfold halfAll20 at hh
      have h := List.all_eq_true.mp hh (Fintype.card V - 13) (List.mem_range.mpr (by omega))
      have hV_eq : 13 + (Fintype.card V - 13) = Fintype.card V := by omega
      rw [hV_eq] at h; exact h
    have htot_sq : ∑ q : P, ∑ i : V, coord q i ^ 2 = 13 * (Fintype.card V : ℝ) := by
      rw [Finset.sum_comm]; simp_rw [hcoord_sq_sum, sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
    have hlight_sq : ∀ q ∈ lightSet B, ∑ i : V, coord q i ^ 2 = 2 := by
      intro q hq
      let p : RSub := ⟨q, hq⟩
      have h1 : ∀ i : V, coord p.1 i ^ 2 = (if i = e1 p then (1 : ℝ) else 0) + (if i = e2 p then 1 else 0) := by
        intro i; rw [hcoord_root p i]
        by_cases h1 : i = e1 p
        · subst h1; simp [he12_ne p]
        · by_cases h2 : i = e2 p
          · subst h2; simp [(he12_ne p).symm]
          · simp [h1, h2]
      change ∑ i : V, coord p.1 i ^ 2 = 2
      rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        if_pos (mem_univ _), if_pos (mem_univ _)]; norm_num
    have hcoord_int : ∀ q : P, ∀ i : V, ∃ y : ℤ, coord q i = (y : ℝ) :=
      no_half_points B hp hl hsize hmeet h12 coord v0 hcoord_dich (fun l => hcoord_block_sum l v0)
        hcoord_bessel hlight_sq htot_sq h2R_le_13V h2R_le_VV hV_ge13 hV_le20 hhalfV
    -- THE 5-LINE CAUCHY-SCHWARZ GEM: every coord q i ∈ {0, 1}!
    have hcoord_01 : ∀ (q : P) (i : V), coord q i = 0 ∨ coord q i = 1 := by
      let Vperp := vVec B - ∑ i : V, E i
      have hVperp_norm : dot Vperp Vperp = 20 - (Fintype.card V : ℝ) := by
        dsimp [Vperp]
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_vVec_self_137 B hp hl hsize hmeet,
          dot_sum_left, dot_sum_left, dot_sum_right]
        have h1 : ∑ i : V, dot (E i) (vVec B) = (Fintype.card V : ℝ) := by
          simp_rw [dot_comm _ (vVec B), hE_V, sum_const, card_univ, nsmul_eq_mul, mul_one]
        have h2 : ∑ i : V, dot (vVec B) (E i) = (Fintype.card V : ℝ) := by
          simp_rw [hE_V, sum_const, card_univ, nsmul_eq_mul, mul_one]
        have h3 : ∑ i : V, dot (E i) (∑ j : V, E j) = (Fintype.card V : ℝ) := by
          have heach : ∀ i : V, dot (E i) (∑ j : V, E j) = 1 := fun i => by
            rw [dot_sum_right]; simp_rw [hE_orth i]; simp
          simp_rw [heach, sum_const, card_univ, nsmul_eq_mul, mul_one]
        rw [h1, h2, h3]; ring
      intro q
      let y : V → ℤ := fun i => (hcoord_int q i).choose
      have hy : ∀ i : V, coord q i = (y i : ℝ) := fun i => (hcoord_int q i).choose_spec
      let yperp := uVec B q - ∑ i : V, coord q i • E i
      set t := dot yperp yperp
      have ht_nn : 0 ≤ t := dot_self_nonneg yperp
      have ht_eq : t = (defic B q : ℝ) - ∑ i : V, coord q i ^ 2 := by
        dsimp [t, yperp]
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_uVec_self B hp hsize hmeet q,
          dot_sum_left, dot_sum_left, dot_sum_right]
        have hcross : ∑ i : V, dot (coord q i • E i) (uVec B q) = ∑ i : V, coord q i ^ 2 :=
          sum_congr rfl fun i _ => by rw [dot_smul_left, dot_comm]; dsimp [coord]; ring
        have hcross2 : ∑ i : V, dot (uVec B q) (coord q i • E i) = ∑ i : V, coord q i ^ 2 :=
          sum_congr rfl fun i _ => by rw [dot_smul_right]; dsimp [coord]; ring
        have hdiag : ∑ i : V, dot (coord q i • E i) (∑ j : V, coord q j • E j) = ∑ i : V, coord q i ^ 2 := by
          apply sum_congr rfl; intro i _; rw [dot_sum_right]
          have hterm : ∀ j : V, dot (coord q i • E i) (coord q j • E j) = if j = i then coord q i ^ 2 else 0 := by
            intro j; rw [dot_smul_left, dot_smul_right, hE_orth i j]
            by_cases e : j = i
            · subst e; simp [sq]
            · have e' : i ≠ j := Ne.symm e; simp [e, e']
          simp_rw [hterm]; simp
        rw [hcross, hcross2, hdiag]; ring
      have hyperp_orth : ∀ i : V, dot yperp (E i) = 0 := fun i => by
        dsimp [yperp]; rw [dot_sub_left, dot_sum_left]
        have hterm : ∀ j : V, dot (coord q j • E j) (E i) = if j = i then coord q i else 0 := fun j => by
          rw [dot_smul_left, hE_orth j i]
          by_cases e : j = i
          · subst e; simp
          · simp [e]
        simp_rw [hterm]; simp [coord]
      have hdot_yV : dot yperp Vperp = t + ∑ i : V, ((y i * (y i - 1) : ℤ) : ℝ) := by
        dsimp [Vperp]
        rw [dot_sub_right, dot_sum_right, sum_eq_zero fun i _ => hyperp_orth i, sub_zero]
        dsimp [yperp]
        rw [dot_sub_left, dot_uVec_vVec B hp hsize hmeet q, dot_sum_left]
        have hsum : ∑ i : V, dot (coord q i • E i) (vVec B) = ∑ i : V, coord q i :=
          sum_congr rfl fun i _ => by rw [dot_smul_left, dot_comm, hE_V i, mul_one]
        rw [hsum, ht_eq]
        have hdiff : ∑ i : V, ((y i * (y i - 1) : ℤ) : ℝ) = ∑ i : V, coord q i ^ 2 - ∑ i : V, coord q i := by
          rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [hy i]; push_cast; ring
        linarith
      intro i0
      by_contra hnot01
      push Not at hnot01
      have hy_ne0 : y i0 ≠ 0 := fun h => hnot01.1 (by rw [hy i0, h]; norm_num)
      have hy_ne1 : y i0 ≠ 1 := fun h => hnot01.2 (by rw [hy i0, h]; norm_num)
      have hge2 : (2 : ℝ) ≤ ((y i0 * (y i0 - 1) : ℤ) : ℝ) := by
        have h2z : (2 : ℤ) ≤ y i0 * (y i0 - 1) := by
          rcases le_or_gt (y i0) (-1) with h | h
          · nlinarith
          · have : 2 ≤ y i0 := by omega
            nlinarith
        exact_mod_cast h2z
      have hsum_ge2 : (2 : ℝ) ≤ ∑ i : V, ((y i * (y i - 1) : ℤ) : ℝ) :=
        hge2.trans (Finset.single_le_sum (f := fun i => ((y i * (y i - 1) : ℤ) : ℝ)) (fun i _ => by
          have hz : (0 : ℤ) ≤ y i * (y i - 1) := by
            rcases le_or_gt (y i) 0 with h | h
            · nlinarith
            · have : 1 ≤ y i := by omega
              nlinarith
          exact_mod_cast hz) (mem_univ i0))
      have hcs := dot_sq_le yperp Vperp
      rw [hdot_yV, hVperp_norm] at hcs
      have hV13r : (13 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV_ge13
      set S := ∑ i : V, ((y i * (y i - 1) : ℤ) : ℝ) with hS
      have hA : (t + 2) ^ 2 ≤ (t + S) ^ 2 := by nlinarith
      have hB : t * (20 - (Fintype.card V : ℝ)) ≤ 7 * t := by nlinarith
      nlinarith [sq_nonneg (2 * t - 3)]
    -- Extract the new 13-point block from `coord · v0`!
    let x : P → ℕ := fun q => if coord q v0 = 1 then 1 else 0
    refine new_block_of_zero_one_coord B x (fun q => by dsimp [x]; split_ifs <;> simp) ?_ ?_
    · have hreal : ((∑ q : P, x q : ℕ) : ℝ) = 13 := by
        rw [Nat.cast_sum, ← hcoord_sq_sum v0]
        apply sum_congr rfl; intro q _
        rcases hcoord_01 q v0 with h0 | h1
        · simp [x, h0]
        · simp [x, h1]
      exact_mod_cast hreal
    · intro l
      have hreal : ((∑ q ∈ B l, x q : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sum, ← hcoord_block_sum l v0]
        apply sum_congr rfl; intro q _
        rcases hcoord_01 q v0 with h0 | h1
        · simp [x, h0]
        · simp [x, h1]
      exact_mod_cast hreal
  · -- ==========================================================================
    -- BRANCH 2: BIPARTITE (`|V| ∈ [17, 21]`)
    -- ==========================================================================
    let U1 : Finset V := univ.filter fun x => col x = false
    let U2 : Finset V := univ.filter fun x => col x = true
    have hUV_sum : U1.card + U2.card = Fintype.card V := by
      have hdisj : Disjoint U1 U2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; cases e2
      have hunion : U1 ∪ U2 = univ := by
        ext x; simp only [U1, U2, mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases col x <;> simp
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, card_univ] at hc; exact hc
    have hR_le_uv : R.card ≤ U1.card * U2.card := by
      let toP : RSub → V × V := fun p => if col (e1 p) = false then (e1 p, e2 p) else (e2 p, e1 p)
      have hmem : ∀ p : RSub, toP p ∈ U1 ×ˢ U2 := fun p => by
        have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
        dsimp [toP]; split_ifs with h1
        · have h2 : col (e2 p) = true := by cases h : col (e2 p) <;> simp_all
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
        · have h1' : col (e1 p) = true := by cases h : col (e1 p) <;> simp_all
          have h2' : col (e2 p) = false := by cases h : col (e2 p) <;> simp_all
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2'⟩, mem_filter.mpr ⟨mem_univ _, h1'⟩⟩
      have hinj : Function.Injective toP := fun p q heq => by
        apply (hpair_uniq p q).mp
        dsimp [toP] at heq
        split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
        · rw [heq.1, heq.2]
        · rw [heq.1, heq.2, pair_comm]
        · rw [heq.1, heq.2, pair_comm]
        · rw [heq.1, heq.2]
      have hle : (univ : Finset RSub).card ≤ (U1 ×ˢ U2).card :=
        Finset.card_le_card_of_injOn toP (fun p _ => hmem p) (fun p _ q _ h => hinj h)
      rw [card_univ, Fintype.card_coe, card_product] at hle
      exact hle
    have h4uv : 4 * (U1.card * U2.card) ≤ (U1.card + U2.card) ^ 2 := by
      have : 4 * ((U1.card : ℤ) * U2.card) ≤ ((U1.card : ℤ) + U2.card) ^ 2 := by
        nlinarith [sq_nonneg ((U1.card : ℤ) - U2.card)]
      exact_mod_cast this
    have hV_ge17 : 17 ≤ Fintype.card V := by
      by_contra hlt
      have hsq : (U1.card + U2.card) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    -- degree sums of the root graph
    let degG : V → ℕ := fun x => (univ.filter fun p : RSub => e1 p = x ∨ e2 p = x).card
    have hsum_degG : ∑ x : V, degG x = 2 * R.card := by
      have h1 : ∑ x : V, degG x = ∑ p : RSub, (univ.filter fun x : V => e1 p = x ∨ e2 p = x).card := by
        simp_rw [degG, card_filter]; exact Finset.sum_comm
      have h2 : ∀ p : RSub, (univ.filter fun x : V => e1 p = x ∨ e2 p = x).card = 2 := fun p => by
        have heq : (univ.filter fun x : V => e1 p = x ∨ e2 p = x) = {e1 p, e2 p} := by
          ext x; simp [eq_comm]
        rw [heq, card_pair (he12_ne p)]
      rw [h1]; simp_rw [h2]; rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
    have hsum_degG_sq : ∑ x : V, degG x ^ 2 = ∑ p : RSub, (2 + (univ.filter (adjR p)).card) := by
      have h1 : ∑ x : V, degG x ^ 2 = ∑ p : RSub, ∑ q : RSub,
          (univ.filter fun x : V => (e1 p = x ∨ e2 p = x) ∧ (e1 q = x ∨ e2 q = x)).card := by
        have hsq : ∀ x : V, degG x ^ 2 =
            ∑ p : RSub, ∑ q : RSub, if (e1 p = x ∨ e2 p = x) ∧ (e1 q = x ∨ e2 q = x) then 1 else 0 := by
          intro x; dsimp only [degG]; rw [sq, card_filter, sum_mul_sum]
          apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
          split_ifs <;> simp_all
        simp_rw [hsq]
        trans (∑ p : RSub, ∑ x : V, ∑ q : RSub,
          if (e1 p = x ∨ e2 p = x) ∧ (e1 q = x ∨ e2 q = x) then 1 else 0)
        · exact Finset.sum_comm
        · apply sum_congr rfl; intro p _; rw [Finset.sum_comm]
          apply sum_congr rfl; intro q _; rw [card_filter]
      have hpair_card : ∀ p q : RSub,
          (univ.filter fun x : V => (e1 p = x ∨ e2 p = x) ∧ (e1 q = x ∨ e2 q = x)).card =
            if p = q then 2 else if adjR p q then 1 else 0 := by
        intro p q
        have hd := hgram p q
        have hd_card : dot (w p) (w q) =
            ((univ.filter fun x : V => (e1 p = x ∨ e2 p = x) ∧ (e1 q = x ∨ e2 q = x)).card : ℝ) := by
          dsimp [dot, w, basisV]
          rw [card_filter, Nat.cast_sum]
          apply sum_congr rfl; intro x _
          have h12p : e1 p ≠ e2 p := he12_ne p
          have h12q : e1 q ≠ e2 q := he12_ne q
          by_cases h1 : x = e1 p
          · subst h1
            by_cases h3 : e1 p = e1 q
            · rw [h3] at h12p ⊢; simp [h12p, h12q, h12p.symm, h12q.symm]
            · by_cases h4 : e1 p = e2 q
              · rw [h4] at h12p ⊢; simp [h12p, h12q, h12p.symm, h12q.symm]
              · simp [h12p, h3, h4, Ne.symm h3, Ne.symm h4]
          · by_cases h2 : x = e2 p
            · subst h2
              by_cases h3 : e2 p = e1 q
              · rw [h3] at h12p ⊢; simp [h12p, h12q, h12p.symm, h12q.symm]
              · by_cases h4 : e2 p = e2 q
                · rw [h4] at h12p ⊢; simp [h12p, h12q, h12p.symm, h12q.symm]
                · simp [h12p, h12p.symm, h3, h4, Ne.symm h3, Ne.symm h4]
            · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        by_cases hpq : p = q
        · subst hpq; rw [if_pos rfl]
          rw [huR_norm p, hd_card] at hd; exact_mod_cast hd.symm
        · rw [if_neg hpq]
          by_cases hadj : adjR p q
          · rw [if_pos hadj]
            rw [((huR_adj p q).mp hadj).2, hd_card] at hd; exact_mod_cast hd.symm
          · rw [if_neg hadj]
            rcases huR_gram p q hpq with h0 | h1
            · rw [h0, hd_card] at hd; exact_mod_cast hd.symm
            · exact absurd ((huR_adj p q).mpr ⟨hpq, h1⟩) hadj
      rw [h1]; simp_rw [hpair_card]
      apply sum_congr rfl; intro p _
      have hterm : ∀ q : RSub, (if p = q then 2 else if adjR p q then 1 else 0) =
          (if q = p then 2 else 0) + (if adjR p q then 1 else 0) := fun q => by
        by_cases e : q = p
        · subst e; have hnot : ¬ adjR q q := fun h => h.1 rfl; simp [hnot]
        · have e' : p ≠ q := Ne.symm e; simp [e, e']
      rw [sum_congr rfl fun q _ => hterm q, sum_add_distrib, sum_ite_eq', if_pos (mem_univ p),
        ← card_filter]
    -- the certified number of (light, heavy) pairs bounds the degree squares
    have hsq_bound : ∑ x : V, degG x ^ 2 + ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6)
        (nOf B 7) (nOf B 8) ≤ 26 * R.card := by
      have h : ∑ p ∈ lightSet B, (holeNbrs B p ∩ lightSet B).card +
          ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) ≤ 24 * R.card :=
        ebound_le_137 B hp hl hsize hmeet h12
      have hconv : ∑ p : RSub, (univ.filter (adjR p)).card =
          ∑ p ∈ lightSet B, (holeNbrs B p ∩ lightSet B).card := by
        rw [← Finset.sum_coe_sort (lightSet B)]; exact sum_congr rfl fun p _ => hdeg_eq_inter p
      rw [hsum_degG_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, hconv]
      omega
    -- Cauchy-Schwarz over all of `V`
    have hcs_all : 4 * R.card * R.card ≤ Fintype.card V * ∑ x : V, degG x ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ x : V, ((Fintype.card V : ℤ) * (degG x : ℤ) - 2 * (R.card : ℤ)) ^ 2 :=
        sum_nonneg fun x _ => sq_nonneg _
      have hexp : ∑ x : V, ((Fintype.card V : ℤ) * (degG x : ℤ) - 2 * (R.card : ℤ)) ^ 2 =
          (Fintype.card V : ℤ) ^ 2 * (∑ x : V, (degG x : ℤ) ^ 2) -
          4 * (R.card : ℤ) * (Fintype.card V : ℤ) * (∑ x : V, (degG x : ℤ)) +
          4 * (R.card : ℤ) ^ 2 * (Fintype.card V : ℤ) := by
        have h1 : ∀ x : V, ((Fintype.card V : ℤ) * (degG x : ℤ) - 2 * (R.card : ℤ)) ^ 2 =
            (Fintype.card V : ℤ) ^ 2 * (degG x : ℤ) ^ 2 - 4 * (R.card : ℤ) * (Fintype.card V : ℤ) *
              (degG x : ℤ) + 4 * (R.card : ℤ) ^ 2 := fun x => by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          nsmul_eq_mul]
        ring
      have hs1 : ∑ x : V, (degG x : ℤ) = 2 * (R.card : ℤ) := by exact_mod_cast hsum_degG
      rw [hexp, hs1] at hnn
      have hVpos : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have hkey : 4 * (R.card : ℤ) * (R.card : ℤ) ≤ (Fintype.card V : ℤ) * ∑ x : V, (degG x : ℤ) ^ 2 := by
        nlinarith
      exact_mod_cast hkey
    have hV_cases : (17 ≤ Fintype.card V ∧ Fintype.card V ≤ 19) ∨ Fintype.card V = 20 ∨
        Fintype.card V = 21 := by omega
    rcases hV_cases with hV1719 | hV20 | hV21
    · -- SUBCASE 2a: |V| ∈ [17, 19] -> Cauchy-Schwarz contradiction with the certificate
      exfalso
      have hbs := hbip_small'
      unfold bipSmall20 at hbs
      have hcases : Fintype.card V = 17 ∨ Fintype.card V = 18 ∨ Fintype.card V = 19 := by omega
      have hmemV : Fintype.card V ∈ [17, 18, 19] := by
        rcases hcases with h | h | h <;> simp [h]
      have h := List.all_eq_true.mp hbs (Fintype.card V) hmemV
      simp only [decide_eq_true_eq] at h
      have hR_le_sq : 4 * R.card ≤ Fintype.card V * Fintype.card V := by
        have := hR_le_uv; rw [← hUV_sum]; nlinarith
      rcases h with h | h
      · omega
      · have h1 : Fintype.card V * ∑ x : V, degG x ^ 2 ≤ Fintype.card V *
            (26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · -- SUBCASE 2b: |V| = 20
      -- each light has exactly one endpoint of each colour
      have hpart_deg : ∀ c : Bool, ∑ x ∈ univ.filter (fun x : V => col x = c), degG x = R.card := by
        intro c
        have h1 : ∀ x : V, degG x = ∑ p : RSub, (if e1 p = x ∨ e2 p = x then 1 else 0) :=
          fun x => by simp only [degG, card_filter]
        rw [sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
        have hbool : ∀ b1 b2 c : Bool, b1 ≠ b2 → ¬ b1 = c → b2 = c := by decide
        have hone : ∀ p : RSub, ∑ x ∈ univ.filter (fun x : V => col x = c),
            (if e1 p = x ∨ e2 p = x then 1 else 0) = 1 := by
          intro p
          have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
          rw [← card_filter, card_eq_one]
          by_cases h : col (e1 p) = c
          · refine ⟨e1 p, ?_⟩
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hx, h1 | h1⟩
              · exact h1.symm
              · exfalso; apply hne; rw [h, ← hx, ← h1]
            · rintro rfl; exact ⟨h, Or.inl rfl⟩
          · have h2 : col (e2 p) = c := hbool _ _ _ hne h
            refine ⟨e2 p, ?_⟩
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hx, h1 | h1⟩
              · exfalso; apply h; rw [h1]; exact hx
              · exact h1.symm
            · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [sum_congr rfl fun p _ => hone p, sum_const, card_univ, Fintype.card_coe, smul_eq_mul,
          mul_one]
      -- Cauchy-Schwarz inside each part
      have hcs_part : ∀ c : Bool, R.card * R.card ≤ (univ.filter (fun x : V => col x = c)).card *
          ∑ x ∈ univ.filter (fun x : V => col x = c), degG x ^ 2 := by
        intro c
        set U := univ.filter (fun x : V => col x = c) with hU
        have hs : ∑ x ∈ U, (degG x : ℤ) = R.card := by exact_mod_cast hpart_deg c
        have hnn : (0 : ℤ) ≤ ∑ x ∈ U, ((U.card : ℤ) * (degG x : ℤ) - (R.card : ℤ)) ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ x ∈ U, ((U.card : ℤ) * (degG x : ℤ) - (R.card : ℤ)) ^ 2 =
            (U.card : ℤ) ^ 2 * (∑ x ∈ U, (degG x : ℤ) ^ 2) -
            2 * (R.card : ℤ) * (U.card : ℤ) * (∑ x ∈ U, (degG x : ℤ)) +
            (U.card : ℤ) * (R.card : ℤ) ^ 2 := by
          have h1 : ∀ x : V, ((U.card : ℤ) * (degG x : ℤ) - (R.card : ℤ)) ^ 2 =
              (U.card : ℤ) ^ 2 * (degG x : ℤ) ^ 2 - 2 * (R.card : ℤ) * (U.card : ℤ) * (degG x : ℤ) +
              (R.card : ℤ) ^ 2 := fun x => by ring
          simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        rw [hexp, hs] at hnn
        have hpos : (0 : ℤ) < (U.card : ℤ) := by
          by_contra h0; push Not at h0
          have h0' : U = ∅ := card_eq_zero.mp (by omega)
          rw [h0', sum_empty] at hs
          have : (70 : ℤ) ≤ R.card := by exact_mod_cast hR70'
          omega
        have key : (R.card : ℤ) * R.card ≤ (U.card : ℤ) * ∑ x ∈ U, (degG x : ℤ) ^ 2 := by nlinarith
        exact_mod_cast key
      have hsum20 : U1.card + U2.card = 20 := hUV_sum.trans hV20
      have hsplitsum : ∑ x : V, degG x ^ 2 = ∑ x ∈ U1, degG x ^ 2 + ∑ x ∈ U2, degG x ^ 2 := by
        rw [← sum_filter_add_sum_filter_not univ (fun x : V => col x = false)]
        congr 1
        apply sum_congr _ (fun _ _ => rfl)
        ext x; simp only [U2, mem_filter, mem_univ, true_and]; cases col x <;> simp
      have hab : 20 * R.card * R.card ≤ U1.card * U2.card * (26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) := by
        have h1 : R.card * R.card ≤ U1.card * ∑ x ∈ U1, degG x ^ 2 := hcs_part false
        have h2 : R.card * R.card ≤ U2.card * ∑ x ∈ U2, degG x ^ 2 := hcs_part true
        have hS : ∑ x : V, degG x ^ 2 ≤ 26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) := by omega
        have e1 : U2.card * (R.card * R.card) ≤ U2.card * (U1.card * ∑ x ∈ U1, degG x ^ 2) :=
          Nat.mul_le_mul_left _ h1
        have e2 : U1.card * (R.card * R.card) ≤ U1.card * (U2.card * ∑ x ∈ U2, degG x ^ 2) :=
          Nat.mul_le_mul_left _ h2
        have e3 : U1.card * U2.card * (∑ x : V, degG x ^ 2) ≤ U1.card * U2.card * (26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) :=
          Nat.mul_le_mul_left _ hS
        rw [hsplitsum] at e3
        have e4 : (U1.card + U2.card) * (R.card * R.card) ≤ U1.card * U2.card * (26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) := by
          nlinarith
        rw [hsum20] at e4
        nlinarith
      -- both parts have at least eight vertices
      have h8 : 8 ≤ U1.card ∧ 8 ≤ U2.card := by
        have hbb := hbip20c'
        unfold bip20Ok at hbb
        have key : ∀ m n : ℕ, m + n = 20 → m ≤ 10 → R.card ≤ m * n →
            20 * R.card * R.card ≤ m * n * (26 * R.card - ebound R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8)) → 8 ≤ m := by
          intro m n hmn hm10 hRmn hcs
          have hm1 : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h | h
            · rw [h, zero_mul] at hRmn; omega
            · exact h
          have h := List.all_eq_true.mp hbb (m - 1) (List.mem_range.mpr (by omega))
          have hi : m - 1 + 1 = m := by omega
          have hn' : 20 - m = n := by omega
          simp only [hi, hn', decide_eq_true_eq] at h
          rcases h with h | h | h
          · omega
          · omega
          · exact h
        rcases le_total U1.card 10 with h | h
        · have := key U1.card U2.card hsum20 h hR_le_uv hab; omega
        · have := key U2.card U1.card (by omega) (by omega) (by rw [mul_comm]; exact hR_le_uv)
            (by rw [mul_comm U2.card]; exact hab)
          omega
      have hhalf20 : halfOk R.card (nOf B 3) (nOf B 4) (nOf B 5) (nOf B 6) (nOf B 7) (nOf B 8) 20
          = true := by
        have hh := hhalf_all'
        unfold halfAll20 at hh
        exact List.all_eq_true.mp hh 7 (List.mem_range.mpr (by norm_num))
      have hR100 : (lightSet B).card ≤ 100 := by
        have := hR_le_uv; have : U1.card * U2.card ≤ 100 := by nlinarith
        change R.card ≤ 100; omega
      exact bip20_frame B hp hl hsize hmeet h12 hV20 e1 e2 he12_ne hconnG col hcol v0 hgram h8
        hhalf20 hR100
    · -- SUBCASE 2c: |V| = 21 -> `u * v = 105` with `u + v = 21`, impossible
      exfalso
      have hfin_w : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = 20 := by
        have h : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) + 1 = Fintype.card V :=
          finrank_span_w_bipartite e1 e2 he12_ne hconnG col hcol v0
        omega
      have hspan_uR_eq : Submodule.span ℝ (Set.range uR) = LinearMap.range (projLin B) :=
        Submodule.eq_of_le_of_finrank_eq hspan_uR_le
          (by rw [← LinearEquiv.finrank_eq Φ, hfin_w, finrank_range_projLin_137 B hp hl hsize hmeet])
      let s : V → ℝ := fun x => if col x = false then 1 else -1
      let zV : V → ℝ := fun x => if col x = false then 2 * (U2.card : ℝ) / 21 else 2 * (U1.card : ℝ) / 21
      have hzV_dot_s : dot zV s = 0 := by
        have hpart : ∀ x : V, zV x * s x =
            (if col x = false then 2 * (U2.card : ℝ) / 21 else 0) -
            (if col x = true then 2 * (U1.card : ℝ) / 21 else 0) := by
          intro x; dsimp [zV, s]; cases col x <;> simp
        simp only [dot]; simp_rw [hpart, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
        change (U1.card : ℝ) * (2 * (U2.card : ℝ) / 21) - (U2.card : ℝ) * (2 * (U1.card : ℝ) / 21) = 0
        ring
      have hzV_mem : zV ∈ Submodule.span ℝ (Set.range w) :=
        (span_w_eq_ker_of_bipartite e1 e2 he12_ne hconnG col hcol v0 zV).mpr hzV_dot_s
      let Z : P → ℝ := (Φ ⟨zV, hzV_mem⟩).1
      have hVZ_orth_uR : ∀ p : RSub, dot (vVec B - Z) (uR p) = 0 := by
        intro p
        rw [dot_sub_left]
        have hV2 : dot (vVec B) (uR p) = 2 := by
          rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, (mem_filter.mp p.2).2]
          norm_num
        have hZ2 : dot Z (uR p) = 2 := by
          have h1 : uR p = (Φ ⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩).1 :=
            (gramEquiv_apply_gen uR w hgram p).symm
          rw [h1]; dsimp [Z]; rw [gramEquiv_dot]
          change dot zV (basisV (e1 p) + basisV (e2 p)) = 2
          rw [dot_add_right, dot_comm zV (basisV (e1 p)), dot_comm zV (basisV (e2 p)),
            dot_basisV_left, dot_basisV_left]
          have hne := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
          have hsum21 : (U1.card : ℝ) + (U2.card : ℝ) = 21 := by exact_mod_cast (hUV_sum.trans hV21)
          dsimp [zV]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all <;> linarith
        linarith
      have hVZ_zero : vVec B = Z := by
        have hmem : vVec B - Z ∈ Submodule.span ℝ (Set.range uR) :=
          Submodule.sub_mem _ (hspan_uR_eq ▸ hV_mem_range) (Φ ⟨zV, hzV_mem⟩).2
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
        have h0 : dot (vVec B - Z) (vVec B - Z) = 0 := by
          conv_lhs => arg 2; rw [← hc]
          rw [dot_sum_right]
          exact sum_eq_zero fun p _ => by rw [dot_smul_right, hVZ_orth_uR p, mul_zero]
        exact sub_eq_zero.mp (dot_self_eq_zero.mp h0)
      have hnorm_eq : dot (vVec B) (vVec B) = dot zV zV := by
        rw [hVZ_zero]; dsimp [Z]; rw [gramEquiv_dot]
      rw [dot_vVec_self_137 B hp hl hsize hmeet] at hnorm_eq
      have hZ_norm : dot zV zV = 4 * (U1.card : ℝ) * (U2.card : ℝ) / 21 := by
        have hpart : ∀ x : V, zV x * zV x =
            (if col x = false then (2 * (U2.card : ℝ) / 21) ^ 2 else 0) +
            (if col x = true then (2 * (U1.card : ℝ) / 21) ^ 2 else 0) := by
          intro x; dsimp [zV]; cases col x <;> simp [sq]
        simp only [dot]; simp_rw [hpart, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
        have hsum21 : (U1.card : ℝ) + (U2.card : ℝ) = 21 := by exact_mod_cast (hUV_sum.trans hV21)
        change (U1.card : ℝ) * (2 * (U2.card : ℝ) / 21) ^ 2 + (U2.card : ℝ) * (2 * (U1.card : ℝ) / 21) ^ 2 = _
        have hfact : (U1.card : ℝ) * (2 * (U2.card : ℝ) / 21) ^ 2 +
            (U2.card : ℝ) * (2 * (U1.card : ℝ) / 21) ^ 2 =
            4 * (U1.card : ℝ) * (U2.card : ℝ) * ((U1.card : ℝ) + (U2.card : ℝ)) / 441 := by ring
        rw [hfact, hsum21]; ring
      rw [hZ_norm] at hnorm_eq
      have huv105 : U1.card * U2.card = 105 := by
        have : ((U1.card * U2.card : ℕ) : ℝ) = 105 := by push_cast; linarith
        exact_mod_cast this
      have h21 : U1.card + U2.card = 21 := hUV_sum.trans hV21
      have hle21 : U1.card ≤ 21 := by omega
      interval_cases U1.card <;> omega

theorem extend_137_to_138
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 137)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 138 ∧
      (∀ b ∈ T, b.card = 13) ∧ (∀ b ∈ T, ∀ c ∈ T, b ≠ c → (b ∩ c).card = 1) := by
  let B : { b : Finset (Fin 157) // b ∈ S } → Finset (Fin 157) := Subtype.val
  have hl : Fintype.card { b : Finset (Fin 157) // b ∈ S } = 137 := by simp [hcard]
  obtain ⟨N, hNcard, hNmeet⟩ := new_block_of_137 B (by simp) hl
    (fun l => hsize l.1 l.2) (fun l m hlm => hmeet l.1 l.2 m.1 m.2 (fun e => hlm (Subtype.ext e)))
  have hN_not_S : N ∉ S := by
    intro hNS
    have h1 := hNmeet ⟨N, hNS⟩
    simp [B, hNcard] at h1
  refine ⟨insert N S, subset_insert N S, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hN_not_S, hcard]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hbS
    · exact hNcard
    · exact hsize b hbS
  · intro b hb c hc hbc
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hc with rfl | hcS
    · exact absurd rfl hbc
    · exact hNmeet ⟨c, hcS⟩
    · rw [inter_comm]; exact hNmeet ⟨b, hbS⟩
    · exact hmeet b hbS c hcS hbc

end Main137

end Order12.Deficit20Complete

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro S hcard hax _ _
  have hinter : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 := by
    intro b hb c hc hbc
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simpa using hax.2 b hb c hc hbc
  obtain ⟨T, hST, hTcard, hTsize, hTmeet⟩ :=
    Order12.Deficit20Complete.extend_137_to_138 S hcard hax.1 hinter
  refine ⟨T, hST, by rw [hTcard, hcard], hTsize, ?_⟩
  intro b hb c hc hbc
  simpa using Finset.card_eq_one_iff_existsUnique.mp (hTmeet b hb c hc hbc)
