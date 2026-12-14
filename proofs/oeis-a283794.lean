import OMAStatements.S_oeis_a283794
import Mathlib

namespace OMA.S_oeis_a283794
open Filter Topology

theorem places_append (b : Bool) (P r : List Bool) (s : ℕ) :
    places b s (P ++ r) = places b s P ++ places b (s + P.length) r := by
  induction P generalizing s with
  | nil => simp [places]
  | cons c cs ih =>
    simp only [places, List.cons_append, List.length_cons]
    split_ifs <;> rw [ih] <;> simp [Nat.add_assoc, Nat.add_comm 1]

def P : List Bool := [true]
def T : ℕ := 1

theorem hP (r : List Bool) : ∃ r', step (P ++ r) = P ++ r' := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, by simp [P, step]⟩

theorem stable (t : ℕ) (ht : T ≤ t) : ∃ r, word t = P ++ r := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨(word T).drop 1, by decide +kernel⟩
  | succ t _ ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', h'⟩ := hP r
    exact ⟨r', by show step (word t) = _; rw [hr, h']⟩

end OMA.S_oeis_a283794

open Filter Topology OMA.S_oeis_a283794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283794.main) := by
  rintro ⟨a, h1, h2, h3⟩
  have hn := h1 1 (by norm_num)
  have hs : ∀ᶠ t : ℕ in atTop,
      (places true 1 (word t))[1 - 1]? = some 1 := by
    filter_upwards [eventually_ge_atTop T] with t ht
    obtain ⟨r, hr⟩ := stable t ht
    rw [hr, places_append, List.getElem?_append_left (by decide)]
    decide +kernel
  obtain ⟨t, h, h'⟩ := (hn.and hs).exists
  rw [h] at h'
  have hap : a 1 = 1 := Option.some.inj h'
  have := h3 1 (by norm_num)
  rw [hap] at this
  norm_num at this

