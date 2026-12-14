import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1
import Mathlib

/-!
It suffices to construct cycle-free graphs on powers of two. To pass to an
arbitrary vertex count, use the largest power of two below it, add isolated
vertices, and absorb the resulting factor of at most `2^(k+1)`.
-/

namespace OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1

open SimpleGraph

/-- Construct octagon-free graphs at the dyadic sizes. -/
def H1 : Prop :=
  ∃ C J : ℕ, 1 ≤ C ∧ ∀ j ≥ J,
    ∃ G : SimpleGraph (Fin (2 ^ j)), ∃ _ : DecidableRel G.Adj,
      (cycleGraph 8).Free G ∧ (2 ^ j) ^ 5 ≤ C * G.edgeFinset.card ^ 4

/-- Construct graphs avoiding the prescribed longer even cycle at the dyadic sizes. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C J : ℕ, 1 ≤ C ∧ ∀ j ≥ J,
    ∃ G : SimpleGraph (Fin (2 ^ j)), ∃ _ : DecidableRel G.Adj,
      (cycleGraph (2 * k)).Free G ∧ (2 ^ j) ^ (k + 1) ≤ C * G.edgeFinset.card ^ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/Erdos713.erdos_713.parts.i.R3.H3.R1.lean#L106-L135 (via LTS Wiki)
open Classical in
theorem extremalNumber_le_of_le_of_forall_adj {β : Type*} (B : SimpleGraph β)
    (hB : ∀ b, ∃ b', B.Adj b b') {m n : ℕ} (hmn : m ≤ n) :
    extremalNumber m B ≤ extremalNumber n B := by
  let i : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hfree
  have hmap : B.Free (G.map i) := by
    rintro ⟨g⟩
    have hrange (b : β) : ∃ x, i x = g b := by
      obtain ⟨b', hb'⟩ := hB b
      obtain ⟨x, _, _, hx, _⟩ := (map_adj i G _ _).mp (g.toHom.map_adj hb')
      exact ⟨x, hx⟩
    choose f hf using hrange
    apply hfree
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro b b' h
      obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj i G _ _).mp (g.toHom.map_adj h)
      have hx' : x = f b := i.injective (hx.trans (hf b).symm)
      have hy' : y = f b' := i.injective (hy.trans (hf b').symm)
      simpa [hx', hy'] using hxy
    · intro b b' h
      exact g.injective ((hf b).symm.trans ((congrArg i h).trans (hf b')))
  have hcount := card_edgeFinset_le_extremalNumber hmap
  rw [Fintype.card_fin] at hcount
  have hcard : (G.map i).edgeFinset.card = G.edgeFinset.card := by
    convert card_edgeFinset_map i G using 2
    congr!
  rw [← hcard]
  exact hcount

private theorem interpolate (k : ℕ) (hk : 1 ≤ k)
    (hdyadic : ∃ C J : ℕ, 1 ≤ C ∧ ∀ j ≥ J,
      ∃ G : SimpleGraph (Fin (2 ^ j)), ∃ _ : DecidableRel G.Adj,
        (cycleGraph (2 * k)).Free G ∧
          (2 ^ j) ^ (k + 1) ≤ C * G.edgeFinset.card ^ k) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N,
      n ^ (k + 1) ≤ C * (extremalNumber n (cycleGraph (2 * k))) ^ k := by
  obtain ⟨C, J, hC, hdyadic⟩ := hdyadic
  let : Nontrivial (Fin (2 * k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hneighbor : ∀ v, ∃ u, (cycleGraph (2 * k)).Adj v u :=
    cycleGraph_preconnected.exists_adj_of_nontrivial
  have hconst : 0 < 2 ^ (k + 1) * C := Nat.mul_pos (by positivity) (by omega)
  refine ⟨2 ^ (k + 1) * C, 2 ^ J, hconst, ?_⟩
  intro n hn
  let j := Nat.log 2 n
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 ^ J) hn).ne'
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hlow : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hhigh : n ≤ 2 * 2 ^ j := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    simpa [j, pow_succ'] using h
  obtain ⟨G, inst, hfree, hG⟩ := hdyadic j hj
  let := inst
  have hGle : G.edgeFinset.card ≤ extremalNumber (2 ^ j) (cycleGraph (2 * k)) := by
    simpa using card_edgeFinset_le_extremalNumber hfree
  have he := hGle.trans (extremalNumber_le_of_le_of_forall_adj _ hneighbor hlow)
  calc
    n ^ (k + 1) ≤ (2 * 2 ^ j) ^ (k + 1) := Nat.pow_le_pow_left hhigh _
    _ = 2 ^ (k + 1) * (2 ^ j) ^ (k + 1) := mul_pow _ _ _
    _ ≤ 2 ^ (k + 1) * (C * G.edgeFinset.card ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 2 ^ (k + 1) * (C * (extremalNumber n (cycleGraph (2 * k))) ^ k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he k))
    _ = 2 ^ (k + 1) * C * (extremalNumber n (cycleGraph (2 * k))) ^ k :=
      (Nat.mul_assoc _ _ _).symm

theorem main : H1 → H2 → OMA.R_Erdos572_erdos_572_R1_H3_R1.H2 := by
  intro h8 hlong k hk
  rcases hk with rfl | hk
  · exact interpolate 4 (by decide) h8
  · exact interpolate k (by omega) (hlong k hk)

end OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1
