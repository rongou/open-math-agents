import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1

/-!
# Meyniel's conjecture: the small-degree core also has small diameter

The open core `OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H2` asks for a natural `K`
with `c(G)^2 ≤ K N` for connected graphs on at most `N` vertices whose degrees `d` satisfy
`d^2 < N`. This reduction adds a second smallness condition: the diameter `D` satisfies
`D^2 < N` as well.

* `H1` (guarding a geodesic, Aigner and Fromme 1984, a known lemma): one cop can guard a shortest
  path. If `k` cops win on every connected induced subgraph avoiding the vertices of a shortest
  path `p`, then `k + 1` cops win on the whole graph.
* `H2` (the open core): the integer Meyniel bound for connected graphs on at most `N` vertices in
  which every degree and every distance has square below `N`.

`main` uses the counting argument of Frankl. Let `s = ⌊√N⌋`. If two vertices are at distance at
least `√N`, put one cop on a shortest path between them. That path has at least `s + 1` vertices,
and we recurse into the components of the rest. Induced subgraphs keep the degree condition.
By strong induction on the number `m` of vertices, `M + m / (s + 1)` cops win, where
`M = ⌊√(K N)⌋` cops suffice in the core. Since `N < (s + 1)^2`, this is at most `M + s`. So
`c(G)^2 ≤ (M + s)^2 ≤ 2 M^2 + 2 s^2 ≤ (2 K + 2) N`.
-/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1

open MeynielConjecture

/-- **Guarding a shortest path (Aigner and Fromme 1984, known).** If `p` is a shortest walk in a
connected graph and `k` cops win on every connected induced subgraph avoiding the vertices of
`p`, then `k + 1` cops win on the graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V) (p : G.Walk u v) (k : ℕ),
    G.Connected → p.length = G.dist u v →
    (∀ s : Set V, s ⊆ {w | w ∉ p.support} → (G.induce s).Connected →
      CopsWin (G.induce s) k) →
    CopsWin G (k + 1)

/-- **The core with small degrees and small diameter.** Connected graphs on at most `N`
vertices with every degree and every distance of square below `N` have `c(G)^2 ≤ K N`. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (N : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V ≤ N → (∀ v : V, (G.neighborSet v).ncard ^ 2 < N) →
    (∀ u v : V, G.dist u v ^ 2 < N) →
    copNumber G ^ 2 ≤ K * N

/-- Removing the vertices of a path with `L + 1` vertices leaves `m - (L + 1)` vertices. -/
lemma ncard_off_path {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) :
    ({w | w ∉ p.support} : Set V).ncard + (p.length + 1) = Fintype.card V := by
  classical
  have hset : ({w | w ∉ p.support} : Set V) = ((p.support.toFinset : Finset V) : Set V)ᶜ := by
    ext w; simp
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have h := Set.ncard_add_ncard_compl ((p.support.toFinset : Finset V) : Set V)
  rw [Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card] at h
  rw [hset]
  omega

/-- Degrees can only drop in an induced subgraph. -/
lemma ncard_neighborSet_induce_le {V : Type} [Fintype V] (G : SimpleGraph V) (s : Set V)
    (x : s) : ((G.induce s).neighborSet x).ncard ≤ (G.neighborSet x.val).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- The induction: with `m ≤ N` vertices, `M + m / (s + 1)` cops win. -/
lemma key (h1 : H1) (N M s : ℕ) (hsN : s ^ 2 ≤ N)
    (hcore : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      Fintype.card V ≤ N → (∀ v : V, (G.neighborSet v).ncard ^ 2 < N) →
      (∀ u v : V, G.dist u v ^ 2 < N) → CopsWin G M) :
    ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = m →
      G.Connected → m ≤ N → (∀ v : V, (G.neighborSet v).ncard ^ 2 < N) →
        CopsWin G (M + m / (s + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ G hm hG hmN hdeg
  have : Nonempty V := hG.nonempty
  by_cases hdiam : ∀ u v : V, G.dist u v ^ 2 < N
  · exact R_MeynielConjecture_meyniel_conjecture_R1.copsWin_mono G (Nat.le_add_right _ _)
      (hcore V G hG (hm ▸ hmN) hdeg hdiam)
  · push Not at hdiam
    obtain ⟨u, v, huv⟩ := hdiam
    obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u v
    have hrest := ncard_off_path G p hp
    rw [hm] at hrest
    have hlens : s ≤ p.length := by
      rw [hlen]
      by_contra hlt
      push Not at hlt
      have : G.dist u v ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    have hcomp : ∀ t : Set V, t ⊆ {w | w ∉ p.support} → (G.induce t).Connected →
        CopsWin (G.induce t) (M + (m - (s + 1)) / (s + 1)) := by
      intro t ht htc
      classical
      have : Nonempty t := htc.nonempty
      have hcard : Fintype.card t ≤ ({w | w ∉ p.support} : Set V).ncard := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard ht
      have hlt : Fintype.card t < m := by omega
      have hdeg' : ∀ x : t, ((G.induce t).neighborSet x).ncard ^ 2 < N := fun x =>
        lt_of_le_of_lt (Nat.pow_le_pow_left (ncard_neighborSet_induce_le G t x) 2) (hdeg x.val)
      have hih := ih (Fintype.card t) hlt t (G.induce t) rfl htc (by omega) hdeg'
      refine R_MeynielConjecture_meyniel_conjecture_R1.copsWin_mono _ ?_ hih
      exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) M
    have hwin := h1 V G u v p _ hG hlen hcomp
    have hms : s + 1 ≤ m := by omega
    have hdiv : m / (s + 1) = (m - (s + 1)) / (s + 1) + 1 :=
      Nat.div_eq_sub_div (Nat.succ_pos s) hms
    rw [hdiv, ← Nat.add_assoc]
    exact hwin

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H2 := by
  rintro h1 ⟨K, hK1, hK⟩
  refine ⟨2 * K + 2, by omega, ?_⟩
  intro N V _ G hG hcard hdeg
  have : Nonempty V := hG.nonempty
  set s := Nat.sqrt N with hsdef
  set M := Nat.sqrt (K * N) with hMdef
  have hsN : s ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  have hNs : N < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have hMK : M ^ 2 ≤ K * N := by rw [sq]; exact Nat.sqrt_le (K * N)
  have hcore : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected →
      Fintype.card W ≤ N → (∀ v : W, (H.neighborSet v).ncard ^ 2 < N) →
      (∀ u v : W, H.dist u v ^ 2 < N) → CopsWin H M := by
    intro W _ H hH hW hdegW hdiamW
    have : Nonempty W := hH.nonempty
    have hc := hK N W H hH hW hdegW hdiamW
    have hle : copNumber H ≤ M := Nat.le_sqrt'.mpr hc
    exact R_MeynielConjecture_meyniel_conjecture_R1.copsWin_mono H hle
      (R_MeynielConjecture_meyniel_conjecture_R1.copsWin_copNumber H)
  have hwin := key h1 N M s hsN hcore (Fintype.card V) V G rfl hG hcard hdeg
  have hcop : copNumber G ≤ M + Fintype.card V / (s + 1) := Nat.sInf_le hwin
  have hdivN : Fintype.card V / (s + 1) ≤ s := by
    have h1' : Fintype.card V / (s + 1) ≤ N / (s + 1) := Nat.div_le_div_right hcard
    have h2' : N / (s + 1) < s + 1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos s)]
      rw [sq] at hNs
      exact hNs
    omega
  have hcop' : copNumber G ≤ M + s := by omega
  calc copNumber G ^ 2 ≤ (M + s) ^ 2 := Nat.pow_le_pow_left hcop' 2
    _ ≤ 2 * M ^ 2 + 2 * s ^ 2 := by
      have hz : ((M + s : ℕ) : ℤ) ^ 2 ≤ 2 * (M : ℤ) ^ 2 + 2 * (s : ℤ) ^ 2 := by
        push_cast; nlinarith [sq_nonneg ((M : ℤ) - s)]
      exact_mod_cast hz
    _ ≤ (2 * K + 2) * N := by nlinarith

end OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1
