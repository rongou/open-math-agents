/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @retiredrats (upstream commit 256a604f15ceac003ab65179a3dd36c9afe86f01).
Proof from @bufoproover (PR #227098, commit 13acb27d9d5594548b2f67c5bbec5a4ec113d241).
Source: https://github.com/bufoproover/open-math-agents/blob/13acb27d9d5594548b2f67c5bbec5a4ec113d241/proofs/mo-243917.lean
Changes: used the dimension argument directly with the upstream rule predicates.
-/

import OMAStatements.S_mo_243917

open OMA.S_mo_243917
namespace FusionAux

def IsFusionTable {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  (∀ i j, N u i j = (if i = j then 1 else 0) ∧
    N i u j = (if i = j then 1 else 0)) ∧
  Function.Involutive dual ∧
  (∀ i j, 0 < N i j u ↔ j = dual i) ∧
  (∀ i j k t, (∑ s : Fin r, N i j s * N s k t) =
    (∑ s : Fin r, N j k s * N i s t)) ∧
  (∀ i j k, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i)

def IsSimpleFusionTable {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  1 < r ∧
  ∀ S : Set (Fin r), u ∈ S →
    (∀ i, i ∈ S → dual i ∈ S) →
    (∀ i j k, i ∈ S → j ∈ S → 0 < N i j k → k ∈ S) →
    S = {u} ∨ S = Set.univ

def IsIntegralFPDimension {r : ℕ} (u : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧
  d u = 1 ∧
  (∀ i, d (dual i) = d i) ∧
  (∀ i j, d i * d j = ∑ k : Fin r, N i j k * d k)

variable {r : ℕ} {u : Fin r} {a : Fin r → Fin r} {N : Fin r → Fin r → Fin r → ℕ} {d : Fin r → ℕ}

lemma length_le (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (i j : Fin r) : (∑ k, N i j k) ≤ ∑ k, N (a i) i k := by
  calc
    (∑ k, N i j k) = ∑ k, N i j k * N (a i) k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← (F.2.2.2.2 i j k).1]
      have h := B i j k
      interval_cases N i j k <;> decide
    _ = ∑ s, N (a i) i s * N s j j := (F.2.2.2.1 (a i) i j j).symm
    _ ≤ _ := Finset.sum_le_sum fun s _ => by simpa using Nat.mul_le_mul_left (N (a i) i s) (B s j j)

lemma min_length (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) (i : Fin r) (hmin : ∀ k, k ≠ u → d i ≤ d k) : (∑ k, N (a i) i k) ≤ d i := by
  classical
  let T := (Finset.univ : Finset (Fin r)).erase u
  let f := N (a i) i
  have hu : f u = 1 := by
    have h := (F.2.2.1 (a i) i).2 (F.2.1 i).symm
    have hb := B (a i) i u
    dsimp [f]
    omega
  have total := D.2.2.2 (a i) i
  rw [D.2.2.1] at total
  change d i * d i = ∑ k, f k * d k at total
  have hsplit := Finset.sum_erase_add (s := Finset.univ) (fun k => f k * d k) (Finset.mem_univ u)
  change (∑ k ∈ T, f k * d k) + f u * d u = _ at hsplit
  rw [hu, D.2.1, one_mul, ← total] at hsplit
  have hb : (∑ k ∈ T, f k) * d i ≤ ∑ k ∈ T, f k * d k := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.mul_le_mul_left _ (hmin k (Finset.mem_erase.mp hk).1)
  have hl : (∑ k ∈ T, f k) < d i := by
    by_contra! hh
    have := Nat.mul_le_mul_right (d i) hh
    omega
  have hsplit' := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ u)
  change (∑ k ∈ T, f k) + f u = ∑ k, f k at hsplit'
  change (∑ k, f k) ≤ d i
  omega

lemma min_maps_max (F : IsFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) {i j k : Fin r} (hm : ∀ t, t ≠ u → d i ≤ d t) (hM : ∀ t, d t ≤ d j) (hk : 0 < N i j k) : d k = d j := by
  have hl := (length_le F B i j).trans (min_length F B D i hm)
  by_contra hn
  have hlt : d k < d j := lt_of_le_of_ne (hM k) hn
  have hs : (∑ t, N i j t * d t) < ∑ t, N i j t * d j := by
    apply Finset.sum_lt_sum (fun t _ => Nat.mul_le_mul_left _ (hM t))
    exact ⟨k, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left hlt hk⟩
  rw [← Finset.sum_mul, ← D.2.2.2] at hs
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (d j) hl)) hs

lemma dual_product (F : IsFusionTable u a N) (i j k : Fin r) : N (a j) (a i) (a k) = N i j k := by
  calc
    _ = N j (a k) (a i) := by simpa only [F.2.1 j] using (F.2.2.2.2 (a j) (a i) (a k)).1
    _ = N (a i) k j := by simpa only [F.2.1 k] using (F.2.2.2.2 j (a k) (a i)).2
    _ = _ := (F.2.2.2.2 i j k).1.symm

def Keeps (N : Fin r → Fin r → Fin r → ℕ) (T : Set (Fin r)) (i : Fin r) := ∀ j ∈ T, ∀ k, 0 < N i j k → k ∈ T

lemma keeps_mul (F : IsFusionTable u a N) {T : Set (Fin r)} {i j k : Fin r} (hi : Keeps N T i) (hj : Keeps N T j) (hk : 0 < N i j k) : Keeps N T k := by
  intro x hx y hy
  have h : 0 < ∑ s, N i j s * N s x y := lt_of_lt_of_le (Nat.mul_pos hk hy) (Finset.single_le_sum (fun t _ => Nat.zero_le (N i j t * N t x y)) (Finset.mem_univ k))
  rw [F.2.2.2.1] at h
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => Nat.zero_le (N j x t * N i t y))).mp h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs.ne'
  exact hi s (hj x hx s (Nat.pos_of_ne_zero h₁)) y (Nat.pos_of_ne_zero h₂)

lemma allOne (F : IsFusionTable u a N) (S : IsSimpleFusionTable u a N) (B : ∀ i j k, N i j k ≤ 1) (D : IsIntegralFPDimension u a N d) (z : Fin r) : d z = 1 := by
  classical
  by_contra hz
  have nz : z ≠ u := fun e => hz (e ▸ D.2.1)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.erase u) d ⟨z, Finset.mem_erase.mpr ⟨nz, Finset.mem_univ _⟩⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ d ⟨u, Finset.mem_univ _⟩
  let T : Set (Fin r) := {x | d x = d w}
  let A : Set (Fin r) := {x | Keeps N T x ∧ Keeps N T (a x)}
  have hu : Keeps N T u := by
    intro x hx y hy
    rw [(F.1 x y).1] at hy
    split at hy <;> simp_all
  have au : a u = u := by
    symm
    apply (F.2.2.1 u u).mp
    simp [(F.1 u u).1]
  have hclose : ∀ x y k, x ∈ A → y ∈ A → 0 < N x y k → k ∈ A := by
    intro x y k hx hy h
    exact ⟨keeps_mul F hx.1 hy.1 h, keeps_mul F hy.2 hx.2 (by rwa [dual_product F])⟩
  have hd : ∀ x, x ∈ A → a x ∈ A := by
    intro x hx
    exact ⟨hx.2, by simpa only [F.2.1 x] using hx.1⟩
  have hm : ∀ v, d v = d i → Keeps N T v := by
    intro v hv j hj k hk
    change d j = d w at hj
    change d k = d w
    apply Eq.trans _ hj
    apply min_maps_max F B D _ _ hk
    · intro t ht
      rw [hv]
      exact hmin t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩)
    · intro t
      rw [hj]
      exact hw t (Finset.mem_univ _)
  have hiA : i ∈ A := ⟨hm _ rfl, hm _ (D.2.2.1 _)⟩
  rcases S.2 A ⟨hu, by rwa [au]⟩ hd hclose with h | h
  · rw [h] at hiA
    exact (Finset.mem_erase.mp hi).1 hiA
  · have ha : a w ∈ A := h ▸ Set.mem_univ _
    have huT : u ∈ T := ha.1 w rfl u ((F.2.2.1 (a w) w).2 (F.2.1 w).symm)
    change d u = d w at huT
    have := hw z (Finset.mem_univ _)
    have := D.1 z
    have := D.2.1
    omega

end FusionAux

open FusionAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243917.main) := by
  rintro ⟨r, u, a, N, d, F, S, D, z, hz⟩
  have f : IsFusionTable u a N := by
    refine ⟨F.2.1, F.1, ?_, F.2.2.2.1, F.2.2.2.2.1⟩
    intro i j
    rw [F.2.2.1]
    by_cases h : a i = j
    · subst j
      simp
    · rw [if_neg h]
      exact ⟨fun h0 => (Nat.lt_irrefl _ h0).elim, fun he => (h he.symm).elim⟩
  have q : IsSimpleFusionTable u a N := by
    refine ⟨S.1, ?_⟩
    intro T hu hd hc
    exact S.2 T hu hd (fun i hi j hj k hk => hc i j k hi hj hk)
  have d' : IsIntegralFPDimension u a N d :=
    ⟨fun i => (D.2.1 i).1, D.1, fun i => (D.2.1 i).2.1, D.2.2⟩
  have h := allOne f q F.2.2.2.2.2 d' z
  omega
