import OMAStatements.S_mo_492660
import Mathlib

-- Proof. The order is a strict total order (`lt_trans'`, `lt_total'`; irreflexive since 0 ≠ 1).
-- A down-set D of a finite T satisfies IS(|D|, T) = D (`ds_IS`). For J ⊆ I the coset x + H_J
-- lies in x + H_I, and IS(a, T) is a down-set of T; so A ∩ (x + H_J) is a down-set of x + H_J.

open Set

namespace MO492660Aux

open OMA.S_mo_492660

variable {n : ℕ}

theorem lt_trans' {x y z : Fin n → ZMod 2} (hxy : LexLt x y) (hyz : LexLt y z) : LexLt x z := by
  obtain ⟨i, a, b, c⟩ := hxy
  obtain ⟨j, d, e, f⟩ := hyz
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨j, by rw [c j h, d], e, fun k hk => (c k (h.trans hk)).trans (f k hk)⟩
  · simp [b] at d
  · exact ⟨i, a, by rw [← f i h, b], fun k hk => (c k hk).trans (f k (h.trans hk))⟩

theorem lt_total' {x y : Fin n → ZMod 2} (h : x ≠ y) : LexLt x y ∨ LexLt y x := by
  obtain ⟨i, e, m⟩ := (Finset.univ.filter fun k => x k ≠ y k).exists_max_image id
    (by simpa [Finset.filter_nonempty_iff, funext_iff] using h)
  have v : ∀ k, i < k → x k = y k := fun k hk =>
    by_contra fun h => not_lt.mpr (m k (by simp [h])) hk
  have : ∀ a b : ZMod 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases this _ _ (Finset.mem_filter.mp e).2 with ⟨p, q⟩ | ⟨q, p⟩
  · exact .inl ⟨i, p, q, v⟩
  · exact .inr ⟨i, p, q, fun k hk => (v k hk).symm⟩

theorem ds_IS (T D : Set (Fin n → ZMod 2)) (s : D ⊆ T)
    (g : ∀ x ∈ D, ∀ y ∈ T, LexLt y x → y ∈ D) : IS D.ncard T = D := by
  ext x
  constructor
  · intro u
    by_contra d
    refine u.2.not_ge (ncard_le_ncard (fun y hy => ⟨s hy, ?_⟩) (toFinite _))
    exact (lt_total' fun h : y = x => d (h ▸ hy)).resolve_right fun h => d (g y hy x u.1 h)
  · intro u
    refine ⟨s u, ncard_lt_ncard ((ssubset_iff_of_subset fun y hy =>
      g x u y hy.1 hy.2).mpr ⟨x, u, ?_⟩) (toFinite _)⟩
    rintro ⟨-, i, p, q, -⟩
    simp [p] at q

end MO492660Aux

open MO492660Aux OMA.S_mo_492660 in
theorem OMA.solution : type_of% @OMA.S_mo_492660.main := by
  intro n I J A s c x
  have t : coset J x ⊆ coset I x := fun y hy i hi => hy i (fun hj => hi (s hj))
  refine ds_IS _ _ inter_subset_right fun z b y d r => ⟨?_, d⟩
  have w := (Set.ext_iff.mp (c x) z).mpr ⟨b.1, t b.2⟩
  exact ((Set.ext_iff.mp (c x) y).mp ⟨t d, w.2.trans_le' (ncard_le_ncard (fun w hw =>
    ⟨hw.1, lt_trans' hw.2 r⟩) (toFinite _))⟩).1
