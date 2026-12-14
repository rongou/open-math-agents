import OMAReductions.R_Green14_W_3_15_R1
import Mathlib

-- Credit: @kasugan0-haruka

/-! A red transversal meets every fifteen-term progression after the blue endpoint is
adjoined. Shrinking a counterexample to a minimum-cardinality transversal preserves
red-triple avoidance and gives every red point a private progression. There are two
different enumeration tasks. Prefix-minimal transversals have an internal private
progression at every red point. Otherwise a red point can be deleted while preserving
all internal hits; a private progression for that point must end at 217. The second
task only asks for a red pair completing that particular point to a triple. -/

namespace OMA.R_Green14_W_3_15_R1_H2_R2

/-- Prefix-minimal transversals that also hit every endpoint progression contain a red triple. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.range 217 →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S

/-- If deletion preserves prefix coverage, complete the distinguished red point to a triple
using two of the remaining points, assuming they are triple-free. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (x : ℕ), S ⊆ Finset.range 217 → x ∈ S →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ y ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d ≤ 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = y) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 217 → ∃ t : Fin 15, a + t.val * d ∈ S.erase x) →
    (∃ a d : ℕ, 0 < d ∧ a + 14 * d = 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    (¬ ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ (S.erase x) ∧ a + d ∈ (S.erase x) ∧ a + 2 * d ∈ (S.erase x)) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧
      (a = x ∨ a + d = x ∨ a + 2 * d = x)

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1.H2 := by
  classical
  intro internal boundary r noRed noBlue
  by_contra failure
  let reds := (Finset.range 217).filter (fun i => r (Fin.ofNat 217 i) = true)
  let hits (S : Finset ℕ) := (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S)
  have initially : hits reds := by
    intro a d hd hb
    by_contra noHit
    have blue (t : Fin 15) (ht : a + t.val * d < 217) :
        r (Fin.ofNat 217 (a + t.val * d)) = false := by
      cases h : r (Fin.ofNat 217 (a + t.val * d)) with
      | false => rfl
      | true => exact False.elim (noHit ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h⟩⟩)
    by_cases inside : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd inside
      intro t
      have ht : t.val ≤ 14 := by omega
      exact blue t ((Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside)
    · have last : a + 14 * d = 217 := by omega
      apply failure
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have hsmall := Nat.mul_le_mul_right d ht
      have heq : 217 - (14 - t.val) * d = a + t.val * d := by
        rw [Nat.sub_mul]
        omega
      change r (Fin.ofNat 217 (217 - (14 - t.val) * d)) = false
      rw [heq]
      exact blue ⟨t.val, by omega⟩ (by change a + t.val * d < 217; omega)
  have noTriple {T : Finset ℕ} (hT : T ⊆ reds) :
      ¬ ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ T ∧ a + d ∈ T ∧ a + 2 * d ∈ T := by
    rintro ⟨a, d, hd, hb, p, q, s⟩
    have col {i : ℕ} (hi : i ∈ T) : r (Fin.ofNat 217 i) = true :=
      (Finset.mem_filter.mp (hT hi)).2
    apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hb
    intro t
    fin_cases t <;> first | simpa using col p | simpa using col q | simpa using col s
  let candidates := reds.powerset.filter hits
  have mem (T : Finset ℕ) : T ∈ candidates ↔ T ⊆ reds ∧ hits T := by
    simp [candidates]
  obtain ⟨S, hS, least⟩ := candidates.exists_min_image Finset.card ⟨reds, (mem reds).2 ⟨by rfl, initially⟩⟩
  obtain ⟨sub, covers⟩ := (mem S).1 hS
  have bound : S ⊆ Finset.range 217 := sub.trans (Finset.filter_subset _ _)
  have privateAt (x : ℕ) (hx : x ∈ S) : ∃ a d : ℕ, 0 < d ∧ a + 14 * d ≤ 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x := by
    have missing : ¬ hits (S.erase x) := by
      intro still
      have lower := least (S.erase x) ((mem _).2 ⟨(Finset.erase_subset _ _).trans sub, still⟩)
      exact (Nat.not_le_of_gt (Finset.card_erase_lt_of_mem hx)) lower
    change ¬ (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S.erase x) at missing
    push Not at missing
    obtain ⟨a, d, hd, hb, empty⟩ := missing
    refine ⟨a, d, hd, hb, fun t ht => ?_⟩
    by_contra ne
    exact empty t (Finset.mem_erase.mpr ⟨ne, ht⟩)
  by_cases allInternal : ∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x
  · exact noTriple sub (internal S bound covers allInternal)
  · push Not at allInternal
    obtain ⟨x, hx, noPrivate⟩ := allInternal
    have prefixHits : ∀ a d : ℕ, 0 < d → a + 14 * d < 217 → ∃ t : Fin 15, a + t.val * d ∈ S.erase x := by
      intro a d hd hb
      obtain ⟨t, ht, ne⟩ := noPrivate a d hd hb
      exact ⟨t, Finset.mem_erase.mpr ⟨ne, ht⟩⟩
    obtain ⟨a, d, hd, hb, unique⟩ := privateAt x hx
    have last : a + 14 * d = 217 := by
      by_contra ne
      obtain ⟨t, ht, diff⟩ := noPrivate a d hd (by omega)
      exact diff (unique t ht)
    have erased := noTriple ((Finset.erase_subset x S).trans sub)
    obtain ⟨b, e, he, heBound, p, q, s, _⟩ :=
      boundary S x bound hx covers privateAt prefixHits ⟨a, d, hd, last, unique⟩ erased
    exact noTriple sub ⟨b, e, he, heBound, p, q, s⟩

end OMA.R_Green14_W_3_15_R1_H2_R2
