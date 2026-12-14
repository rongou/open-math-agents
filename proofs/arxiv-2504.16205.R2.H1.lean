import OMAReductions.R_arxiv_2504_16205_R2
import Mathlib

/-!
# Proof of H1 for arxiv-2504.16205 (R2): prime-order bicirculants with cross-valence `s ≥ 2`

Credit: @bigdegenenergy

Every connected `d`-regular (`2 ≤ d`) bicirculant on `ZMod m × Fin 2` of prime orbit size `m`
with at least two distinct cross-orbit neighbors `(c₁, 1)` and `(c₂, 1)` of `(0, 0)` admits an
explicit Hamiltonian cycle of length `2m`.

Setting `δ = c₁ - c₂ ≠ 0`, since `m` is prime `ZMod m` is a field, so the elements `k · δ` for
`0 ≤ k < m` are pairwise distinct. Alternating translated `c₁`-spokes `(k · δ, 0) ~ (k · δ + c₁, 1)`
and translated `c₂`-spokes `((k + 1) · δ, 0) ~ ((k + 1) · δ + c₂, 1) = (k · δ + c₁, 1)` produces
a closed walk of length `2m ≥ 4` whose tail support is duplicate-free and therefore a Hamiltonian
cycle.
-/

namespace OMA.Proof_arxiv_2504_16205_R2_H1

open SimpleGraph

/-- Vertex in the `0`-orbit at step `k`. -/
private def uVert {m : ℕ} (c₁ c₂ : ZMod m) (k : ℕ) : ZMod m × Fin 2 :=
  ((k : ZMod m) * (c₁ - c₂), 0)

/-- Vertex in the `1`-orbit at step `k`. -/
private def vVert {m : ℕ} (c₁ c₂ : ZMod m) (k : ℕ) : ZMod m × Fin 2 :=
  ((k : ZMod m) * (c₁ - c₂) + c₁, 1)

private lemma adj_u_v {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (k : ℕ) :
    G.Adj (uVert c₁ c₂ k) (vVert c₁ c₂ k) := by
  have h := OMA.R_arxiv_2504_16205_R2.adj_shift hinv ((k : ZMod m) * (c₁ - c₂)) (0, 0) (c₁, 1) hc₁
  simpa [uVert, vVert, add_comm] using h

private lemma adj_u_succ_v {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₂ : G.Adj (0, 0) (c₂, 1)) (k : ℕ) :
    G.Adj (uVert c₁ c₂ (k + 1)) (vVert c₁ c₂ k) := by
  have h := OMA.R_arxiv_2504_16205_R2.adj_shift hinv
    (((k + 1 : ℕ) : ZMod m) * (c₁ - c₂)) (0, 0) (c₂, 1) hc₂
  have h1 : (0 : ZMod m) + ((k + 1 : ℕ) : ZMod m) * (c₁ - c₂) =
      ((k + 1 : ℕ) : ZMod m) * (c₁ - c₂) := zero_add _
  have h2 : c₂ + ((k + 1 : ℕ) : ZMod m) * (c₁ - c₂) = (k : ZMod m) * (c₁ - c₂) + c₁ := by
    push_cast
    ring
  change G.Adj (0 + ((k + 1 : ℕ) : ZMod m) * (c₁ - c₂), 0)
    (c₂ + ((k + 1 : ℕ) : ZMod m) * (c₁ - c₂), 1) at h
  rw [h1, h2] at h
  exact h

/-- Alternating two-spoke walk descending from `uVert c₁ c₂ n` to `uVert c₁ c₂ 0`. -/
private def walkDown {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (hc₂ : G.Adj (0, 0) (c₂, 1)) :
    ∀ n : ℕ, G.Walk (uVert c₁ c₂ n) (uVert c₁ c₂ 0)
  | 0 => Walk.nil
  | n + 1 =>
    Walk.cons (adj_u_succ_v hinv hc₂ n)
      (Walk.cons (adj_u_v hinv hc₁ n).symm (walkDown hinv hc₁ hc₂ n))

private lemma walkDown_length {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (hc₂ : G.Adj (0, 0) (c₂, 1)) (n : ℕ) :
    (walkDown hinv hc₁ hc₂ n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [walkDown, ih]
    omega

private lemma walkDown_support_tail_succ {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (hc₂ : G.Adj (0, 0) (c₂, 1)) (n : ℕ) :
    (walkDown hinv hc₁ hc₂ (n + 1)).support.tail =
      vVert c₁ c₂ n :: uVert c₁ c₂ n :: (walkDown hinv hc₁ hc₂ n).support.tail := by
  simp [walkDown, Walk.cons_tail_support]

private lemma mem_walkDown_support_tail {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (hc₂ : G.Adj (0, 0) (c₂, 1))
    (n : ℕ) (w : ZMod m × Fin 2) :
    w ∈ (walkDown hinv hc₁ hc₂ n).support.tail ↔
      (∃ k < n, w = uVert c₁ c₂ k) ∨ (∃ k < n, w = vVert c₁ c₂ k) := by
  induction n with
  | zero =>
    simp [walkDown]
  | succ n ih =>
    rw [walkDown_support_tail_succ]
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact Or.inl ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hk', rfl⟩))
        · exact Or.inr (Or.inl rfl)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨k, hk', rfl⟩))
        · exact Or.inl rfl

private lemma natCast_mul_inj {m : ℕ} {c₁ c₂ : ZMod m} (hp : Nat.Prime m) (hne : c₁ ≠ c₂)
    {j k : ℕ} (hj : j < m) (hk : k < m)
    (heq : (j : ZMod m) * (c₁ - c₂) = (k : ZMod m) * (c₁ - c₂)) : j = k := by
  have : Fact (Nat.Prime m) := ⟨hp⟩
  have hδ : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcast : (j : ZMod m) = (k : ZMod m) := mul_right_cancel₀ hδ heq
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at hval

private lemma walkDown_support_tail_nodup {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    {c₁ c₂ : ZMod m} (hc₁ : G.Adj (0, 0) (c₁, 1)) (hc₂ : G.Adj (0, 0) (c₂, 1))
    (hp : Nat.Prime m) (hne : c₁ ≠ c₂) :
    ∀ n ≤ m, (walkDown hinv hc₁ hc₂ n).support.tail.Nodup
  | 0, _ => by simp [walkDown]
  | n + 1, hn => by
    rw [walkDown_support_tail_succ, List.nodup_cons, List.nodup_cons]
    have hnm : n < m := hn
    refine ⟨?_, ?_, walkDown_support_tail_nodup hinv hc₁ hc₂ hp hne n (Nat.le_of_lt hnm)⟩
    · simp only [List.mem_cons, mem_walkDown_support_tail]
      rintro (hvu | ⟨k, hk, hvu⟩ | ⟨k, hk, hvv⟩)
      · exact absurd (congrArg Prod.snd hvu) (by simp [uVert, vVert])
      · exact absurd (congrArg Prod.snd hvu) (by simp [uVert, vVert])
      · have h1 : (n : ZMod m) * (c₁ - c₂) + c₁ = (k : ZMod m) * (c₁ - c₂) + c₁ :=
          congrArg Prod.fst hvv
        have h2 := add_right_cancel h1
        have hnk := natCast_mul_inj hp hne hnm (lt_trans hk hnm) h2
        omega
    · rw [mem_walkDown_support_tail]
      rintro (⟨k, hk, huu⟩ | ⟨k, hk, huv⟩)
      · have h1 : (n : ZMod m) * (c₁ - c₂) = (k : ZMod m) * (c₁ - c₂) :=
          congrArg Prod.fst huu
        have hnk := natCast_mul_inj hp hne hnm (lt_trans hk hnm) h1
        omega
      · exact absurd (congrArg Prod.snd huv) (by simp [uVert, vVert])

end OMA.Proof_arxiv_2504_16205_R2_H1

open OMA.Proof_arxiv_2504_16205_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2504_16205_R2.H1 := by
  intro m _ G d hp hinv _ _ _ ⟨c₁, c₂, hne, hc₁, hc₂⟩
  have hu_m : uVert c₁ c₂ m = uVert c₁ c₂ 0 := by
    simp [uVert]
  let p : G.Walk (uVert c₁ c₂ 0) (uVert c₁ c₂ 0) :=
    (walkDown hinv hc₁ hc₂ m).copy hu_m rfl
  have hlen : p.length = 2 * m := by
    simp [p, walkDown_length]
  have hnotnil : ¬ p.Nil := by
    intro hnil
    have h0 : p.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
    have h2 : 2 ≤ m := hp.two_le
    omega
  have hnodup : p.tail.support.Nodup := by
    rw [SimpleGraph.Walk.support_tail_of_not_nil p hnotnil]
    simpa [p] using walkDown_support_tail_nodup hinv hc₁ hc₂ hp hne m le_rfl
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def]
    refine ⟨hnodup, ?_⟩
    have h2 : 2 ≤ m := hp.two_le
    omega
  refine ⟨uVert c₁ c₂ 0, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨hcyc, ?_⟩
  rw [hlen, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
