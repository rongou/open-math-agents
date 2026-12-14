import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R2.H1.lean (same-root step reuse)

-- Source step: Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R2.H1
-- Source proof: proofs/Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R2.H1.lean (Git blob ee1fd32b5c01d7f6420f086efe9fc729ee832b83)
-- Target step: Erdos23.erdos_23.variants.n5.R2.H2.R2.H1.R2.H1
-- Normalized body SHA-256: 89e8d601bbb377d65e37188dfe42e8714d3c67f4589bece6efd1b4f762a73b1e
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

namespace _oma_reuse_ba2e12b60f49e9539d28be41

/-! A triangle-free graph of order 23 and minimum degree eight maps to the ninth
Andrásfai graph. In a maximal triangle-free completion, degree counting rules out
an induced hexagon. A maximal Andrásfai subgraph then determines a type for each
vertex by its neighbours on that subgraph.

The hexagon and attachment arguments follow Łuczak, Polcyn and Reiher,
Strong Brandt–Thomassé Theorems, Section 3. The maximal completion lemma is adapted
from the merged Erdos23.erdos_23.variants.n5.R3.H2.R1.H1 by @GoyoBjS, Apache-2.0.
-/

namespace Order23
open Finset SimpleGraph

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
private lemma hexTraceCheck : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ¬ ((b0 = true) ∧ (b4 = true)) → ¬ ((b0 = true) ∧ (b5 = true)) → ¬ ((b1 = true) ∧ (b3 = true)) → ¬ ((b1 =
          true) ∧ (b5 = true)) → ¬ ((b2 = true) ∧ (b3 = true)) → ¬ ((b2 = true) ∧ (b4 = true)) →
      2 < 1 * (if (b0 = true) then 1 else 0) + 1 * (if (b1 = true) then 1 else 0) + 1 * (if (b2 = true) then 1
          else 0) + 1 * (if (b3 = true) then 1 else 0) + 1 * (if (b4 = true) then 1 else 0) + 1 * (if (b5 =
          true) then 1 else 0) →
      ((b0 = true) ∧ (b1 = true) ∧ (b2 = true)) ∨ ((b3 = true) ∧ (b4 = true) ∧ (b5 = true)) := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
private lemma nineTraceCheck : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      ¬ ((b0 = true) ∧ (b4 = true)) → ¬ ((b0 = true) ∧ (b5 = true)) → ¬ ((b0 = true) ∧ (b6 = true)) → ¬ ((b1 =
          true) ∧ (b3 = true)) → ¬ ((b1 = true) ∧ (b5 = true)) → ¬ ((b1 = true) ∧ (b7 = true)) → ¬ ((b2 =
          true) ∧ (b3 = true)) → ¬ ((b2 = true) ∧ (b4 = true)) → ¬ ((b2 = true) ∧ (b8 = true)) → ¬ ((b3 =
          true) ∧ (b6 = true)) → ¬ ((b4 = true) ∧ (b7 = true)) → ¬ ((b5 = true) ∧ (b8 = true)) →
      3 < 1 * (if (b0 = true) then 1 else 0) + 1 * (if (b1 = true) then 1 else 0) + 1 * (if (b2 = true) then 1
          else 0) + 1 * (if (b3 = true) then 1 else 0) + 1 * (if (b4 = true) then 1 else 0) + 1 * (if (b5 =
          true) then 1 else 0) + 1 * (if (b6 = true) then 1 else 0) + 1 * (if (b7 = true) then 1 else 0) + 1 *
          (if (b8 = true) then 1 else 0) →
      ((b0 = true) ∧ (b3 = true) ∧ (b7 = true) ∧ (b8 = true)) ∨ ((b1 = true) ∧ (b4 = true) ∧ (b6 = true) ∧ (b8
          = true)) ∨ ((b2 = true) ∧ (b5 = true) ∧ (b6 = true) ∧ (b7 = true)) := by decide +kernel

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
private lemma impossibleTraceCheck : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
      ¬ ((b0 = true) ∧ (b4 = true)) → ¬ ((b0 = true) ∧ (b5 = true)) → ¬ ((b0 = true) ∧ (b6 = true)) → ¬ ((b1 =
          true) ∧ (b3 = true)) → ¬ ((b1 = true) ∧ (b5 = true)) → ¬ ((b1 = true) ∧ (b7 = true)) → ¬ ((b1 =
          true) ∧ (b10 = true)) → ¬ ((b2 = true) ∧ (b3 = true)) → ¬ ((b2 = true) ∧ (b4 = true)) → ¬ ((b2 =
          true) ∧ (b8 = true)) → ¬ ((b3 = true) ∧ (b6 = true)) → ¬ ((b3 = true) ∧ (b9 = true)) → ¬ ((b4 =
          true) ∧ (b7 = true)) → ¬ ((b4 = true) ∧ (b9 = true)) → ¬ ((b4 = true) ∧ (b10 = true)) → ¬ ((b5 =
          true) ∧ (b8 = true)) → ¬ ((b5 = true) ∧ (b9 = true)) → ¬ ((b6 = true) ∧ (b7 = true)) → ¬ ((b6 =
          true) ∧ (b8 = true)) → ¬ ((b8 = true) ∧ (b10 = true)) →
      10 < 2 * (if (b0 = true) then 1 else 0) + 3 * (if (b1 = true) then 1 else 0) + 2 * (if (b2 = true) then
          1 else 0) + 3 * (if (b3 = true) then 1 else 0) + 4 * (if (b4 = true) then 1 else 0) + 3 * (if (b5 =
          true) then 1 else 0) + 3 * (if (b6 = true) then 1 else 0) + 2 * (if (b7 = true) then 1 else 0) + 3 *
          (if (b8 = true) then 1 else 0) + 2 * (if (b9 = true) then 1 else 0) + 2 * (if (b10 = true) then 1
          else 0) →
      False := by decide +kernel


-- Index k denotes the Andrásfai graph of rank k+2 on 3k+5 vertices.
private abbrev Pt (k : ℕ) := Fin (3*k+5)
private abbrev idx (k m : ℕ) : Pt k := Fin.ofNat (3*k+5) m
private abbrev L (k : ℕ) (i j : Pt k) : Prop :=
  k+2 ≤ max i.val j.val - min i.val j.val ∧ max i.val j.val - min i.val j.val ≤ 2*k+3

private abbrev lo (k : ℕ) (j : Pt k) := j + idx k (k+2)
private abbrev hi (k : ℕ) (j : Pt k) := j + idx k (2*k+3)
private abbrev A (k : ℕ) := idx k (k+2)
private abbrev B (k : ℕ) := idx k (2*k+3)
private abbrev D (k : ℕ) := idx k (k+1)
private abbrev Mid (k : ℕ) (j : Pt k) := 2*k+4 ≤ j.val

private theorem linkSymm {k} {i j : Pt k} (h : L k i j) : L k j i := by
  simpa only [L, max_comm j.val i.val, min_comm j.val i.val] using h

private theorem sharedCheck : ∀ k : Fin 7, ∀ i j : Pt k, ¬ L k i j →
    ∃ t, L k i t ∧ L k j t := by decide +kernel

private theorem endsCheck : ∀ k : Fin 7, ∀ j m : Pt k, L k j m →
    m = lo k j ∨ m = hi k j ∨
      (∃ a, L k (lo k j) a ∧ L k a m ∧ ¬ L k a (hi k j)) ∧
      (∃ b, L k m b ∧ L k b (hi k j) ∧ ¬ L k (lo k j) b) := by decide +kernel

private theorem midCheck : ∀ k : Fin 7, ∀ j : Pt k, Mid k j →
    (∃ a, L k (B k) a ∧ L k a j ∧ ¬ L k 0 a) ∧
    (∃ b, L k j b ∧ L k 0 b ∧ ¬ L k (B k) b) := by decide +kernel

private theorem localCheck : ∀ k : Fin 7,
    L k (A k) 0 ∧ L k 0 (B k) ∧ L k (B k) (D k) ∧ ¬ L k (A k) (D k) ∧
    lo k 0 = A k ∧ hi k 0 = B k ∧ lo k (B k) = 0 ∧ hi k (B k) = D k := by decide +kernel

private theorem rotateCheck : ∀ k : Fin 7, ∀ t i j : Pt k, L k i j ↔ L k (t+i) (t+j) := by
  decide +kernel

-- The three added vertices are twins of 0 and B on the old copy and their common neighbour.
private inductive Place (k : ℕ)
  | old (j : Pt k)
  | left
  | right
  | center
  deriving DecidableEq

private def route (k : ℕ) (u : Pt (k+1)) : Place k :=
  let i := u.val
  if i = 0 then .center else
  if i = k+3 then .right else
  if i = 2*k+5 then .left else
  let j := i-1-(if k+3 ≤ i then 1 else 0)-(if 2*k+6 ≤ i then 1 else 0)
  .old (idx k (j+k+2))

private def allowed (k : ℕ) : Place k → Place k → Bool
  | .old i, .old j => decide (L k i j)
  | .left, .old j | .old j, .left => decide (L k 0 j)
  | .right, .old j | .old j, .right => decide (L k (B k) j)
  | .center, .old j | .old j, .center => decide (Mid k j)
  | .center, .left | .center, .right | .left, .center | .right, .center => true
  | _, _ => false

private theorem routeCheck : ∀ k : Fin 7, ∀ i j : Pt (k.val+1), L (k.val+1) i j →
    allowed k (route k i) (route k j) = true := by decide +kernel

private theorem noLoop (k : Fin 7) (j : Pt k) : ¬ L k j j := by simp [L]

private theorem spare : ∀ k : Fin 7, ∀ i j : Pt k, ∃ t, L k i t ∧ t ≠ j := by decide +kernel

private theorem bounds9 : ∀ k : Fin 7, ∀ i j : Pt k, L k i j →
    let a := (26*i.val)/(3*k.val+5)
    let b := (26*j.val)/(3*k.val+5)
    9 ≤ max a b - min a b ∧ max a b - min a b ≤ 17 := by decide +kernel

private theorem point9 : ∀ k : Fin 7, ∀ i : Pt k,
    (26*i.val)/(3*k.val+5) < 26 := by decide +kernel

private theorem distinct9 : ∀ i j : Pt 7, i ≠ j →
    ∃ a b, L 7 i a ∧ L 7 a b ∧ L 7 b j := by decide +kernel

private theorem boundaryShift : ∀ k : Fin 7, ∀ x : Pt k,
    (x-A k)+A k = x ∧ (x-A k)+D k=x-1 := by decide +kernel

open scoped Classical

private lemma dsum (G : SimpleGraph (Fin 23)) (v : Fin 23) :
    G.degree v = ∑ z, if G.Adj v z then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]


lemma tf {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3) {a b c : Fin 23}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
  tri {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

lemma deg_mono {G H : SimpleGraph (Fin 23)} (hGH : G ≤ H) (x : Fin 23) :
    G.degree x ≤ H.degree x := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  rw [mem_neighborFinset] at hy ⊢
  exact hGH hy

/-- every triangle-free graph lies in a maximal one, in which two distinct non-adjacent vertices
always have a common neighbour -/
lemma exists_mtf (G : SimpleGraph (Fin 23)) (tri : G.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 23), G ≤ H ∧ H.CliqueFree 3 ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v → ∃ z, H.Adj u z ∧ H.Adj v z := by
  obtain ⟨H, hGH, hmax⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite {H : SimpleGraph (Fin 23) | H.CliqueFree 3}) tri
  have htri : H.CliqueFree 3 := hmax.prop
  refine ⟨H, hGH, htri, ?_⟩
  intro u v huv hnadj
  by_contra hcon
  have hno : ∀ z, H.Adj u z → H.Adj v z → False := fun z h1 h2 => hcon ⟨z, h1, h2⟩
  let H' : SimpleGraph (Fin 23) :=
    { Adj := fun a b => H.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u)
      symm := ⟨by
        intro a b h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨by
        intro a h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.ne_of_adj h rfl
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)⟩ }
  have hle : H ≤ H' := fun a b h => Or.inl h
  have hnew2 : ∀ x y z : Fin 23, (x = u ∧ y = v ∨ x = v ∧ y = u) →
      (x = u ∧ z = v ∨ x = v ∧ z = u) → y = z := by
    intro x y z h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a2, b2]
    · exact absurd (a1.symm.trans b1) huv
    · exact absurd (b1.symm.trans a1) huv
    · rw [a2, b2]
  have hsw : ∀ x y : Fin 23, (x = u ∧ y = v ∨ x = v ∧ y = u) →
      (y = u ∧ x = v ∨ y = v ∧ x = u) := by
    intro x y h
    rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr ⟨a2, a1⟩
    · exact Or.inl ⟨a2, a1⟩
  have htri' : H'.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hs
    have hab_ne : a ≠ b := H'.ne_of_adj hab
    have hac_ne : a ≠ c := H'.ne_of_adj hac
    have hbc_ne : b ≠ c := H'.ne_of_adj hbc
    have hab' : H.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) := hab
    have hac' : H.Adj a c ∨ (a = u ∧ c = v ∨ a = v ∧ c = u) := hac
    have hbc' : H.Adj b c ∨ (b = u ∧ c = v ∨ b = v ∧ c = u) := hbc
    by_cases n1 : (a = u ∧ b = v ∨ a = v ∧ b = u)
    · have oac : H.Adj a c := by
        rcases hac' with h | h
        · exact h
        · exact absurd (hnew2 a b c n1 h) hbc_ne
      have obc : H.Adj b c := by
        rcases hbc' with h | h
        · exact h
        · exact absurd (hnew2 b a c (hsw a b n1) h) hac_ne
      rcases n1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hno c (a1 ▸ oac) (a2 ▸ obc)
      · exact hno c (a2 ▸ obc) (a1 ▸ oac)
    · have oab : H.Adj a b := by
        rcases hab' with h | h
        · exact h
        · exact absurd h n1
      by_cases n2 : (a = u ∧ c = v ∨ a = v ∧ c = u)
      · have obc : H.Adj b c := by
          rcases hbc' with h | h
          · exact h
          · exact absurd (hnew2 c a b (hsw a c n2) (hsw b c h)) hab_ne
        rcases n2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact hno b (a1 ▸ oab) (a2 ▸ obc.symm)
        · exact hno b (a2 ▸ obc.symm) (a1 ▸ oab)
      · have oac : H.Adj a c := by
          rcases hac' with h | h
          · exact h
          · exact absurd h n2
        by_cases n3 : (b = u ∧ c = v ∨ b = v ∧ c = u)
        · rcases n3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact hno a (a1 ▸ oab.symm) (a2 ▸ oac.symm)
          · exact hno a (a2 ▸ oac.symm) (a1 ▸ oab.symm)
        · have obc : H.Adj b c := by
            rcases hbc' with h | h
            · exact h
            · exact absurd h n3
          exact tf htri oab oac obc
  have hle' : H' ≤ H := hmax.le_of_ge htri' hle
  have huv' : H'.Adj u v := Or.inr (Or.inl ⟨rfl, rfl⟩)
  exact hnadj (hle' huv')


private lemma hexTrace {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (v0 v1 v2 v3 v4 v5 : Fin 23)
    (e0_4 : G.Adj v0 v4) (e0_5 : G.Adj v0 v5) (e1_3 : G.Adj v1 v3) (e1_5 : G.Adj v1 v5) (e2_3 : G.Adj v2 v3) (e2_4 : G.Adj v2 v4) :
    (∃ z, G.Adj v0 z ∧ G.Adj v1 z ∧ G.Adj v2 z) ∨ (∃ z, G.Adj v3 z ∧ G.Adj v4 z ∧ G.Adj v5 z) := by

  have high : ∃ z : Fin 23, 2 < 1 * (if G.Adj v0 z then 1 else 0) + 1 * (if G.Adj v1 z then 1 else 0) + 1 *
      (if G.Adj v2 z then 1 else 0) + 1 * (if G.Adj v3 z then 1 else 0) + 1 * (if G.Adj v4 z then 1 else 0) +
      1 * (if G.Adj v5 z then 1 else 0) := by
    by_contra! low
    have bound := Finset.sum_le_sum (s := univ) (fun z _ ↦ low z)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
    have dv0 : 8 ≤ ∑ z, if G.Adj v0 z then 1 else 0 := by
      rw [← dsum]; exact hd v0
    have dv1 : 8 ≤ ∑ z, if G.Adj v1 z then 1 else 0 := by
      rw [← dsum]; exact hd v1
    have dv2 : 8 ≤ ∑ z, if G.Adj v2 z then 1 else 0 := by
      rw [← dsum]; exact hd v2
    have dv3 : 8 ≤ ∑ z, if G.Adj v3 z then 1 else 0 := by
      rw [← dsum]; exact hd v3
    have dv4 : 8 ≤ ∑ z, if G.Adj v4 z then 1 else 0 := by
      rw [← dsum]; exact hd v4
    have dv5 : 8 ≤ ∑ z, if G.Adj v5 z then 1 else 0 := by
      rw [← dsum]; exact hd v5
    omega
  obtain ⟨z, hz⟩ := high
  have h := hexTraceCheck (decide (G.Adj v0 z)) (decide (G.Adj v1 z)) (decide (G.Adj v2 z)) (decide (G.Adj v3
      z)) (decide (G.Adj v4 z)) (decide (G.Adj v5 z))
  simp only [decide_eq_true_eq] at h
  have hits := h (fun ⟨a,b⟩ ↦ tf tri e0_4 a b) (fun ⟨a,b⟩ ↦ tf tri e0_5 a b) (fun ⟨a,b⟩ ↦ tf tri e1_3 a b)
      (fun ⟨a,b⟩ ↦ tf tri e1_5 a b) (fun ⟨a,b⟩ ↦ tf tri e2_3 a b) (fun ⟨a,b⟩ ↦ tf tri e2_4 a b) hz
  rcases hits with h | h
  · exact Or.inl ⟨z,h⟩
  · exact Or.inr (⟨z,h⟩)

private lemma nineTrace {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Fin 23)
    (e0_4 : G.Adj v0 v4) (e0_5 : G.Adj v0 v5) (e0_6 : G.Adj v0 v6) (e1_3 : G.Adj v1 v3) (e1_5 : G.Adj v1 v5)
        (e1_7 : G.Adj v1 v7) (e2_3 : G.Adj v2 v3) (e2_4 : G.Adj v2 v4) (e2_8 : G.Adj v2 v8) (e3_6 : G.Adj v3
        v6) (e4_7 : G.Adj v4 v7) (e5_8 : G.Adj v5 v8) :
    (∃ z, G.Adj v0 z ∧ G.Adj v3 z ∧ G.Adj v7 z ∧ G.Adj v8 z) ∨ (∃ z, G.Adj v1 z ∧ G.Adj v4 z ∧ G.Adj v6 z ∧
        G.Adj v8 z) ∨ (∃ z, G.Adj v2 z ∧ G.Adj v5 z ∧ G.Adj v6 z ∧ G.Adj v7 z) := by

  have high : ∃ z : Fin 23, 3 < 1 * (if G.Adj v0 z then 1 else 0) + 1 * (if G.Adj v1 z then 1 else 0) + 1 *
      (if G.Adj v2 z then 1 else 0) + 1 * (if G.Adj v3 z then 1 else 0) + 1 * (if G.Adj v4 z then 1 else 0) +
      1 * (if G.Adj v5 z then 1 else 0) + 1 * (if G.Adj v6 z then 1 else 0) + 1 * (if G.Adj v7 z then 1 else
      0) + 1 * (if G.Adj v8 z then 1 else 0) := by
    by_contra! low
    have bound := Finset.sum_le_sum (s := univ) (fun z _ ↦ low z)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
    have dv0 : 8 ≤ ∑ z, if G.Adj v0 z then 1 else 0 := by
      rw [← dsum]; exact hd v0
    have dv1 : 8 ≤ ∑ z, if G.Adj v1 z then 1 else 0 := by
      rw [← dsum]; exact hd v1
    have dv2 : 8 ≤ ∑ z, if G.Adj v2 z then 1 else 0 := by
      rw [← dsum]; exact hd v2
    have dv3 : 8 ≤ ∑ z, if G.Adj v3 z then 1 else 0 := by
      rw [← dsum]; exact hd v3
    have dv4 : 8 ≤ ∑ z, if G.Adj v4 z then 1 else 0 := by
      rw [← dsum]; exact hd v4
    have dv5 : 8 ≤ ∑ z, if G.Adj v5 z then 1 else 0 := by
      rw [← dsum]; exact hd v5
    have dv6 : 8 ≤ ∑ z, if G.Adj v6 z then 1 else 0 := by
      rw [← dsum]; exact hd v6
    have dv7 : 8 ≤ ∑ z, if G.Adj v7 z then 1 else 0 := by
      rw [← dsum]; exact hd v7
    have dv8 : 8 ≤ ∑ z, if G.Adj v8 z then 1 else 0 := by
      rw [← dsum]; exact hd v8
    omega
  obtain ⟨z, hz⟩ := high
  have h := nineTraceCheck (decide (G.Adj v0 z)) (decide (G.Adj v1 z)) (decide (G.Adj v2 z)) (decide (G.Adj v3
      z)) (decide (G.Adj v4 z)) (decide (G.Adj v5 z)) (decide (G.Adj v6 z)) (decide (G.Adj v7 z)) (decide
      (G.Adj v8 z))
  simp only [decide_eq_true_eq] at h
  have hits := h (fun ⟨a,b⟩ ↦ tf tri e0_4 a b) (fun ⟨a,b⟩ ↦ tf tri e0_5 a b) (fun ⟨a,b⟩ ↦ tf tri e0_6 a b)
      (fun ⟨a,b⟩ ↦ tf tri e1_3 a b) (fun ⟨a,b⟩ ↦ tf tri e1_5 a b) (fun ⟨a,b⟩ ↦ tf tri e1_7 a b) (fun ⟨a,b⟩ ↦
      tf tri e2_3 a b) (fun ⟨a,b⟩ ↦ tf tri e2_4 a b) (fun ⟨a,b⟩ ↦ tf tri e2_8 a b) (fun ⟨a,b⟩ ↦ tf tri e3_6 a
      b) (fun ⟨a,b⟩ ↦ tf tri e4_7 a b) (fun ⟨a,b⟩ ↦ tf tri e5_8 a b) hz
  rcases hits with h | h | h
  · exact Or.inl ⟨z,h⟩
  · exact Or.inr (Or.inl ⟨z,h⟩)
  · exact Or.inr (Or.inr (⟨z,h⟩))

-- The eleven vertices carry total weight 29. Every independent trace has weight at
-- most ten, whereas the minimum degree forces total incidence at least 8 × 29.
private lemma impossibleTrace {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Fin 23)
    (e0_4 : G.Adj v0 v4) (e0_5 : G.Adj v0 v5) (e0_6 : G.Adj v0 v6) (e1_3 : G.Adj v1 v3) (e1_5 : G.Adj v1 v5)
        (e1_7 : G.Adj v1 v7) (e1_10 : G.Adj v1 v10) (e2_3 : G.Adj v2 v3) (e2_4 : G.Adj v2 v4) (e2_8 : G.Adj v2
        v8) (e3_6 : G.Adj v3 v6) (e3_9 : G.Adj v3 v9) (e4_7 : G.Adj v4 v7) (e4_9 : G.Adj v4 v9) (e4_10 : G.Adj
        v4 v10) (e5_8 : G.Adj v5 v8) (e5_9 : G.Adj v5 v9) (e6_7 : G.Adj v6 v7) (e6_8 : G.Adj v6 v8) (e8_10 :
        G.Adj v8 v10) :
    False := by

  have high : ∃ z : Fin 23, 10 < 2 * (if G.Adj v0 z then 1 else 0) + 3 * (if G.Adj v1 z then 1 else 0) + 2 *
      (if G.Adj v2 z then 1 else 0) + 3 * (if G.Adj v3 z then 1 else 0) + 4 * (if G.Adj v4 z then 1 else 0) +
      3 * (if G.Adj v5 z then 1 else 0) + 3 * (if G.Adj v6 z then 1 else 0) + 2 * (if G.Adj v7 z then 1 else
      0) + 3 * (if G.Adj v8 z then 1 else 0) + 2 * (if G.Adj v9 z then 1 else 0) + 2 * (if G.Adj v10 z then 1
      else 0) := by
    by_contra! low
    have bound := Finset.sum_le_sum (s := univ) (fun z _ ↦ low z)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
    have dv0 : 8 ≤ ∑ z, if G.Adj v0 z then 1 else 0 := by
      rw [← dsum]; exact hd v0
    have dv1 : 8 ≤ ∑ z, if G.Adj v1 z then 1 else 0 := by
      rw [← dsum]; exact hd v1
    have dv2 : 8 ≤ ∑ z, if G.Adj v2 z then 1 else 0 := by
      rw [← dsum]; exact hd v2
    have dv3 : 8 ≤ ∑ z, if G.Adj v3 z then 1 else 0 := by
      rw [← dsum]; exact hd v3
    have dv4 : 8 ≤ ∑ z, if G.Adj v4 z then 1 else 0 := by
      rw [← dsum]; exact hd v4
    have dv5 : 8 ≤ ∑ z, if G.Adj v5 z then 1 else 0 := by
      rw [← dsum]; exact hd v5
    have dv6 : 8 ≤ ∑ z, if G.Adj v6 z then 1 else 0 := by
      rw [← dsum]; exact hd v6
    have dv7 : 8 ≤ ∑ z, if G.Adj v7 z then 1 else 0 := by
      rw [← dsum]; exact hd v7
    have dv8 : 8 ≤ ∑ z, if G.Adj v8 z then 1 else 0 := by
      rw [← dsum]; exact hd v8
    have dv9 : 8 ≤ ∑ z, if G.Adj v9 z then 1 else 0 := by
      rw [← dsum]; exact hd v9
    have dv10 : 8 ≤ ∑ z, if G.Adj v10 z then 1 else 0 := by
      rw [← dsum]; exact hd v10
    omega
  obtain ⟨z, hz⟩ := high
  have h := impossibleTraceCheck (decide (G.Adj v0 z)) (decide (G.Adj v1 z)) (decide (G.Adj v2 z)) (decide
      (G.Adj v3 z)) (decide (G.Adj v4 z)) (decide (G.Adj v5 z)) (decide (G.Adj v6 z)) (decide (G.Adj v7 z))
      (decide (G.Adj v8 z)) (decide (G.Adj v9 z)) (decide (G.Adj v10 z))
  simp only [decide_eq_true_eq] at h
  have hits := h (fun ⟨a,b⟩ ↦ tf tri e0_4 a b) (fun ⟨a,b⟩ ↦ tf tri e0_5 a b) (fun ⟨a,b⟩ ↦ tf tri e0_6 a b)
      (fun ⟨a,b⟩ ↦ tf tri e1_3 a b) (fun ⟨a,b⟩ ↦ tf tri e1_5 a b) (fun ⟨a,b⟩ ↦ tf tri e1_7 a b) (fun ⟨a,b⟩ ↦
      tf tri e1_10 a b) (fun ⟨a,b⟩ ↦ tf tri e2_3 a b) (fun ⟨a,b⟩ ↦ tf tri e2_4 a b) (fun ⟨a,b⟩ ↦ tf tri e2_8 a
      b) (fun ⟨a,b⟩ ↦ tf tri e3_6 a b) (fun ⟨a,b⟩ ↦ tf tri e3_9 a b) (fun ⟨a,b⟩ ↦ tf tri e4_7 a b) (fun ⟨a,b⟩
      ↦ tf tri e4_9 a b) (fun ⟨a,b⟩ ↦ tf tri e4_10 a b) (fun ⟨a,b⟩ ↦ tf tri e5_8 a b) (fun ⟨a,b⟩ ↦ tf tri e5_9
      a b) (fun ⟨a,b⟩ ↦ tf tri e6_7 a b) (fun ⟨a,b⟩ ↦ tf tri e6_8 a b) (fun ⟨a,b⟩ ↦ tf tri e8_10 a b) hz
  exact hits

private lemma afterNine {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3) (hd : ∀ v, 8 ≤ G.degree v)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Fin 23)
    (e0_4 : G.Adj v0 v4) (e0_5 : G.Adj v0 v5) (e0_6 : G.Adj v0 v6) (e1_3 : G.Adj v1 v3) (e1_5 : G.Adj v1 v5)
        (e1_7 : G.Adj v1 v7) (e2_3 : G.Adj v2 v3) (e2_4 : G.Adj v2 v4) (e2_8 : G.Adj v2 v8) (e3_6 : G.Adj v3
        v6) (e3_9 : G.Adj v3 v9) (e4_7 : G.Adj v4 v7) (e4_9 : G.Adj v4 v9) (e5_8 : G.Adj v5 v8) (e5_9 : G.Adj
        v5 v9) (e6_7 : G.Adj v6 v7) (e6_8 : G.Adj v6 v8)  : False := by
  rcases hexTrace tri hd v1 v4 v8 v2 v5 v7 e1_5 e1_7 e2_4.symm e4_7 e2_8.symm e5_8.symm with ⟨q,a,b,c⟩ | ⟨q,a,b,c⟩
  · exact impossibleTrace tri hd v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 q e0_4 e0_5 e0_6 e1_3 e1_5 e1_7 a e2_3 e2_4
      e2_8 e3_6 e3_9 e4_7 e4_9 b e5_8 e5_9 e6_7 e6_8 c
  · exact impossibleTrace tri hd v0 v2 v1 v3 v5 v4 v6 v8 v7 v9 q e0_5 e0_4 e0_6 e2_3 e2_4 e2_8 a e1_3 e1_5
      e1_7 e3_6 e3_9 e5_8 e5_9 b e4_7 e4_9 e6_8 e6_7 c

private lemma beforeNine {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3) (hd : ∀ v, 8 ≤ G.degree v)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Fin 23)
    (e0_4 : G.Adj v0 v4) (e0_5 : G.Adj v0 v5) (e0_6 : G.Adj v0 v6) (e1_3 : G.Adj v1 v3) (e1_5 : G.Adj v1 v5)
        (e1_7 : G.Adj v1 v7) (e2_3 : G.Adj v2 v3) (e2_4 : G.Adj v2 v4) (e2_8 : G.Adj v2 v8) (e3_6 : G.Adj v3
        v6) (e3_9 : G.Adj v3 v9) (e4_7 : G.Adj v4 v7) (e4_9 : G.Adj v4 v9) (e5_8 : G.Adj v5 v8) (e5_9 : G.Adj
        v5 v9)  : False := by
  rcases nineTrace tri hd v0 v1 v2 v3 v4 v5 v6 v7 v8 e0_4 e0_5 e0_6 e1_3 e1_5 e1_7 e2_3 e2_4 e2_8 e3_6 e4_7
      e5_8 with ⟨t,ha,hb,hc,hdc⟩ | ⟨t,ha,hb,hc,hdc⟩ | ⟨t,ha,hb,hc,hdc⟩
  · exact afterNine tri hd v0 v1 v2 v3 v4 v5 t v7 v8 v9 e0_4 e0_5 ha e1_3 e1_5 e1_7 e2_3 e2_4 e2_8 hb e3_9 e4_7 e4_9 e5_8 e5_9 hc.symm hdc.symm
  · exact afterNine tri hd v1 v0 v2 v4 v3 v5 t v6 v8 v9 e1_3 e1_5 ha e0_4 e0_5 e0_6 e2_4 e2_3 e2_8 hb e4_9 e3_6 e3_9 e5_8 e5_9 hc.symm hdc.symm
  · exact afterNine tri hd v2 v0 v1 v5 v3 v4 t v6 v7 v9 e2_3 e2_4 ha e0_5 e0_4 e0_6 e1_5 e1_3 e1_7 hb e5_9 e3_6 e3_9 e4_7 e4_9 hc.symm hdc.symm

private abbrev Common (G : SimpleGraph (Fin 23)) :=
  ∀ a b, ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z

private abbrev Chord (G : SimpleGraph (Fin 23)) :=
  ∀ a b c d e f, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e f → G.Adj f a → G.Adj a d ∨ G.Adj b e ∨ G.Adj c f

private lemma chord {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (common : Common G) : Chord G := by
  intro v0 v5 v1 v3 v2 v4 e0_5 e5_1 e1_3 e3_2 e2_4 e4_0
  by_contra! miss
  obtain ⟨v6,e0_6,e3_6⟩ := common _ _ miss.1
  obtain ⟨v8,e5_8,e2_8⟩ := common _ _ miss.2.1
  obtain ⟨v7,e1_7,e4_7⟩ := common _ _ miss.2.2
  rcases hexTrace tri hd v0 v1 v2 v3 v4 v5 e4_0.symm e0_5 e1_3 e5_1.symm e3_2.symm e2_4 with ⟨x,a,b,c⟩ | ⟨x,a,b,c⟩
  · exact beforeNine tri hd v3 v4 v5 v0 v1 v2 v6 v7 v8 x e1_3.symm e3_2 e3_6 e4_0 e2_4.symm e4_7 e0_5.symm e5_1 e5_8 e0_6 a e1_7 b e2_8 c
  · exact beforeNine tri hd v0 v1 v2 v3 v4 v5 v6 v7 v8 x e4_0.symm e0_5 e0_6 e1_3 e5_1.symm e1_7 e3_2.symm e2_4 e2_8 e3_6 a e4_7 b e5_8 c

private abbrev Models (G : SimpleGraph (Fin 23)) (k : ℕ) (p : Pt k → Fin 23) :=
  ∀ i j, L k i j → G.Adj (p i) (p j)

private abbrev Strong (G : SimpleGraph (Fin 23)) (k : ℕ) (p : Pt k → Fin 23)
    (v : Fin 23) (j : Pt k) := ∀ i, L k j i → G.Adj v (p i)

private abbrev Has (G : SimpleGraph (Fin 23)) (k : ℕ) := ∃ p, Models G k p

section Attachment

variable {G : SimpleGraph (Fin 23)} {k : Fin 7} {p : Pt k → Fin 23}

private lemma absent (tri : G.CliqueFree 3) (hp : Models G k p) {v j}
    (h : Strong G k p v j) {i} (missing : ¬ L k j i) : ¬ G.Adj v (p i) := by
  obtain ⟨a,ja,ia⟩ := sharedCheck k j i missing
  exact fun e ↦ tf tri e (h _ ja) (hp _ _ ia)

private lemma endpoints (tri : G.CliqueFree 3) (ch : Chord G) (hp : Models G k p)
    {v j} (hlo : G.Adj v (p (lo k j))) (hhi : G.Adj v (p (hi k j))) : Strong G k p v j := by
  intro m hm
  rcases endsCheck k j m hm with rfl | rfl | ⟨⟨a,ha,ham,ahn⟩, b,hmb,hb,bhn⟩
  · exact hlo
  · exact hhi
  rcases ch _ _ _ _ _ _ hlo (hp _ _ ha) (hp _ _ ham) (hp _ _ hmb)
    (hp _ _ hb) hhi.symm with win | bad | bad
  · exact win
  · exact (absent tri hp (hp _) bhn bad).elim
  · exact (absent tri hp (hp _) ahn bad).elim

private lemma extend (tri : G.CliqueFree 3) (ch : Chord G) (common : Common G)
    (hp : Models G k p) {x y} (hx : Strong G k p x 0) (hy : Strong G k p y (B k))
    (miss : ¬ G.Adj x y) : Has G (k.val+1) := by
  obtain ⟨t,xt,yt⟩ := common x y miss
  have tm (j : Pt k) (hj : Mid k j) : G.Adj t (p j) := by
    obtain ⟨⟨a,ha,haj,han⟩, b,hjb,hb,hbn⟩ := midCheck k j hj
    rcases ch _ _ _ _ _ _ xt yt.symm (hy _ ha) (hp _ _ haj) (hp _ _ hjb) (hx _ hb).symm
      with bad | win | bad
    · exact (absent tri hp hx han bad).elim
    · exact win
    · exact (absent tri hp hy hbn bad).elim
  let value : Place k → Fin 23
    | .old j => p j
    | .left => x
    | .right => y
    | .center => t
  have sound (a b : Place k) (h : allowed k a b = true) : G.Adj (value a) (value b) := by
    cases a <;> cases b <;> simp only [allowed, decide_eq_true_eq, Bool.false_eq_true] at h <;>
      dsimp only [value] <;> first
      | contradiction
      | exact hp _ _ h
      | exact hx _ h
      | exact hy _ h
      | exact tm _ h
      | exact (hx _ h).symm
      | exact (hy _ h).symm
      | exact (tm _ h).symm
      | exact xt
      | exact yt
      | exact xt.symm
      | exact yt.symm
  exact ⟨fun i ↦ value (route k i), fun i j h ↦ sound _ _ (routeCheck k i j h)⟩

private lemma replacePoint (hp : Models G k p) {z j} (hz : Strong G k p z j) :
    Models G k (Function.update p j z) := by
  intro a b h
  by_cases ha : a=j
  · subst a
    have hb : b ≠ j := fun eq ↦ noLoop k j (eq ▸ h)
    simpa only [Function.update_self, Function.update_of_ne hb] using hz b h
  by_cases hb : b=j
  · subst b
    simpa only [Function.update_self, Function.update_of_ne ha] using (hz a (linkSymm h)).symm
  simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hp _ _ h

-- If a vertex meets the copy at a cyclic boundary, a missing endpoint would
-- produce a larger Andrásfai copy by replacing one vertex with its twin.
private lemma boundaryFull (tri : G.CliqueFree 3) (ch : Chord G) (common : Common G)
    (stop : ¬ Has G (k.val+1)) (hp : Models G k p) {q}
    (hit : G.Adj q (p (A k))) (gap : ¬ G.Adj q (p (D k))) : Strong G k p q 0 := by
  obtain ⟨a0,b0,bd,ad,lo0,hi0,lob,hib⟩ := localCheck k
  apply endpoints tri ch hp
  · rwa [lo0]
  rw [hi0]
  by_contra miss
  obtain ⟨z,qz,dz⟩ := common q _ gap
  rcases ch _ _ _ _ _ _ qz.symm hit (hp _ _ a0) (hp _ _ b0) (hp _ _ bd) dz with z0 | qb | bad
  · have hz : Strong G k p z (B k) := endpoints tri ch hp (lob.symm ▸ z0) (hib.symm ▸ dz.symm)
    let p' := Function.update p (B k) z
    have hp' : Models G k p' := replacePoint hp hz
    have ne : A k ≠ B k := by
      intro eq
      exact ad (eq ▸ bd)
    have hq : Strong G k p' q 0 := by
      apply endpoints tri ch hp'
      · simpa only [lo0,p',Function.update_of_ne ne] using hit
      · simpa only [hi0,p',Function.update_self] using qz
    have old : Strong G k p' (p (B k)) (B k) := by
      intro i h
      have ni : i ≠ B k := fun e ↦ noLoop k _ (e ▸ h)
      simpa only [p', Function.update_of_ne ni] using hp _ _ h
    exact stop (extend tri ch common hp' hq old miss)
  · exact miss qb
  · exact absent tri hp (hp _) ad bad

open Fin.NatCast in
private lemma cycleBoundary {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (yes : ∃ x, P x) (no : ∃ x, ¬ P x) : ∃ x, P x ∧ ¬ P (x-1) := by
  by_contra! none
  obtain ⟨y,hy⟩ := yes
  obtain ⟨x,hx⟩ := no
  have walk (t : ℕ) : P (y - (t : Fin n)) := by
    induction t with
    | zero => simpa using hy
    | succ t ih =>
      simpa only [Nat.cast_succ, sub_add_eq_sub_sub] using none _ ih
  have h := walk (y-x).val
  exact hx (by simpa using h)

private lemma touching (tri : G.CliqueFree 3) (ch : Chord G) (common : Common G)
    (stop : ¬ Has G (k.val+1)) (hp : Models G k p) {q} (hit : ∃ i, G.Adj q (p i)) :
    ∃ j, Strong G k p q j := by
  have missing : ∃ i, ¬ G.Adj q (p i) := by
    by_contra! all
    exact tf tri (all (A k)) (all 0) (hp _ _ (localCheck k).1)
  obtain ⟨x,hx,hprev⟩ := cycleBoundary _ hit missing
  let t := x-A k
  let p' : Pt k → Fin 23 := fun i ↦ p (t+i)
  obtain ⟨atA,atD⟩ := boundaryShift k x
  have hp' : Models G k p' := fun i j h ↦ hp _ _ ((rotateCheck k t i j).mp h)
  have hfull : Strong G k p' q 0 := boundaryFull tri ch common stop hp'
    (by simpa only [p',t,atA] using hx) (by simpa only [p',t,atD] using hprev)
  refine ⟨t, fun j h ↦ ?_⟩
  have hj : L k 0 (j-t) := (rotateCheck k t 0 (j-t)).mpr (by simpa [add_comm] using h)
  simpa [p',add_comm] using hfull _ hj

private lemma classify (tri : G.CliqueFree 3) (ch : Chord G) (common : Common G)
    (stop : ¬ Has G (k.val+1)) (hp : Models G k p) (q : Fin 23) : ∃ j, Strong G k p q j := by
  by_cases hit : ∃ i, G.Adj q (p i)
  · exact touching tri ch common stop hp hit
  obtain ⟨z,qz,pz⟩ := common q (p 0) (fun e ↦ hit ⟨0,e⟩)
  obtain ⟨j,hz⟩ := touching tri ch common stop hp ⟨0,pz.symm⟩
  let p' := Function.update p j z
  have hp' : Models G k p' := replacePoint hp hz
  obtain ⟨a,ha⟩ := touching tri ch common stop hp' ⟨j,by simpa [p'] using qz⟩
  obtain ⟨i,hi,ne⟩ := spare k a j
  exact (hit ⟨i,by simpa only [p', Function.update_of_ne ne] using ha i hi⟩).elim

private abbrev Maps (G : SimpleGraph (Fin 23)) :=
  ∃ f : Fin 23 → Fin 26, ∀ u v, G.Adj u v →
    let d := max (f u).val (f v).val - min (f u).val (f v).val
    9 ≤ d ∧ d ≤ 17

private lemma finishRank (tri : G.CliqueFree 3) (ch : Chord G) (common : Common G)
    (stop : ¬ Has G (k.val+1)) (here : Has G k) : Maps G := by
  obtain ⟨p,hp⟩ := here
  choose j hj using classify tri ch common stop hp
  refine ⟨fun u ↦ ⟨_,point9 k (j u)⟩, fun u v e ↦ bounds9 k _ _ ?_⟩
  by_contra miss
  obtain ⟨t,ut,vt⟩ := sharedCheck k (j u) (j v) miss
  exact tf tri e (hj u _ ut) (hj v _ vt)

private lemma noNine (tri : G.CliqueFree 3) : ¬ Has G 7 := by
  rintro ⟨p,hp⟩
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    obtain ⟨a,b,ia,ab,bj⟩ := distinct9 i j ne
    exact tf tri (hp i a ia) (eq.symm ▸ (hp b j bj).symm) (hp a b ab)
  have size := Fintype.card_le_of_injective _ inj
  simp [Pt] at size

private lemma noFive (tri : G.CliqueFree 3) (common : Common G) (stop : ¬ Has G 0) : Maps G := by
  let color (u : Fin 23) : Fin 26 := if G.Adj 0 u then 9 else 0
  refine ⟨color, fun u v uv ↦ ?_⟩
  by_cases hu : G.Adj 0 u <;> by_cases hv : G.Adj 0 v
  · exact (tf tri hu hv uv).elim
  · simp [color,hu,hv]
  · simp [color,hu,hv]
  exfalso
  obtain ⟨a,oa,ua⟩ := common 0 u hu
  obtain ⟨b,ob,vb⟩ := common 0 v hv
  apply stop
  let p : Pt 0 → Fin 23 := ![0,v,a,b,u]
  refine ⟨p,?_⟩
  intro i j h
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> first
    | exact oa
    | exact ob
    | exact ua
    | exact vb
    | exact uv
    | exact oa.symm
    | exact ob.symm
    | exact ua.symm
    | exact vb.symm
    | exact uv.symm
    | exfalso; revert h; decide

end Attachment

end Order23

private theorem _oma_reuse_source : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2.H1 := by
  intro K tri deg
  obtain ⟨G, le, htri, common⟩ := Order23.exists_mtf K tri
  classical
  have hd (v : Fin 23) : 8 ≤ G.degree v := by
    apply le_trans _ (Order23.deg_mono le v)
    simpa [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter] using deg v
  have hc : Order23.Common G := by
    intro u v missing
    by_cases e : u=v
    · subst v
      have pos : 0 < (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]
        have := hd u
        omega
      obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
      exact ⟨z, (G.mem_neighborFinset _ _).mp hz, (G.mem_neighborFinset _ _).mp hz⟩
    exact common _ _ e missing
  have chords := Order23.chord htri hd hc
  suffices maps : Order23.Maps G by
    obtain ⟨f,hf⟩ := maps
    exact ⟨f,fun u v e ↦ hf u v (le e)⟩
  by_cases h0 : Order23.Has G 0
  swap
  · exact Order23.noFive htri hc h0
  by_cases h1 : Order23.Has G 1
  swap
  · exact Order23.finishRank (k := 0) htri chords hc h1 h0
  by_cases h2 : Order23.Has G 2
  swap
  · exact Order23.finishRank (k := 1) htri chords hc h2 h1
  by_cases h3 : Order23.Has G 3
  swap
  · exact Order23.finishRank (k := 2) htri chords hc h3 h2
  by_cases h4 : Order23.Has G 4
  swap
  · exact Order23.finishRank (k := 3) htri chords hc h4 h3
  by_cases h5 : Order23.Has G 5
  swap
  · exact Order23.finishRank (k := 4) htri chords hc h5 h4
  by_cases h6 : Order23.Has G 6
  swap
  · exact Order23.finishRank (k := 5) htri chords hc h6 h5
  exact Order23.finishRank (k := 6) htri chords hc (Order23.noNine htri) h6

end _oma_reuse_ba2e12b60f49e9539d28be41

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2.H1 := by
  exact _oma_reuse_ba2e12b60f49e9539d28be41._oma_reuse_source
