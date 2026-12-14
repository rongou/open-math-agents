import OMAStatements.S_mo_315529
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open OMA.S_mo_315529

namespace OMA.P_mo_315529

theorem fixed_mem {Y : Type*} (g : Equiv.Perm Y) (p : Y)
    (hp : g p = p) (a : Set Y) : p ∈ g '' a ↔ p ∈ a := by
  constructor
  · rintro ⟨q, hq, eq⟩
    have h : q = p := g.injective (eq.trans hp.symm)
    simpa [h] using hq
  · intro h
    exact ⟨p, h, hp⟩

theorem transport_mem {Y : Type*} (g : Equiv.Perm Y) (p : Y)
    (a : Set Y) : g p ∈ g '' a ↔ p ∈ a := by
  constructor
  · rintro ⟨q, hq, eq⟩
    simpa [g.injective eq] using hq
  · intro h
    exact ⟨p, h, rfl⟩

theorem orbit_family {X : Type*} [Infinite X] (k : ℕ) :
    ∃ f : ℕ → IterPow X (k + 1),
      ∀ m n : ℕ, m ≠ n → ¬ SameG0Orbit k (f m) (f n) := by
  classical
  induction k with
  | zero =>
    let e := Infinite.natEmbedding X
    let f : ℕ → Set X := fun n => e '' (Finset.range n : Set ℕ)
    have hf (n : ℕ) : (f n).ncard = n := by
      change ((e : ℕ → X) '' (Finset.range n : Set ℕ)).ncard = n
      rw [Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset, Finset.card_range]
    refine ⟨f, ?_⟩
    intro m n hmn
    rintro ⟨g, hg⟩
    change g '' f m = f n at hg
    have hc := Set.ncard_image_of_injective (f m) g.injective
    rw [hg, hf, hf] at hc
    exact hmn hc.symm
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨fun n => {f n}, ?_⟩
    intro m n hmn
    rintro ⟨g, hg⟩
    change (actIter X k (permEmbed X g)) '' ({f m} : Set _) = {f n} at hg
    rw [Set.image_singleton] at hg
    exact hf m n hmn ⟨g, Set.singleton_injective hg⟩

end OMA.P_mo_315529

open OMA.P_mo_315529

theorem OMA.solution : type_of% @OMA.S_mo_315529.main := by
  classical
  intro X hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, orbit_family⟩
  · intro g h eq
    ext x
    have he := congrArg (fun p : Equiv.Perm (Set X) => p ({x} : Set X)) eq
    change g '' ({x} : Set X) = h '' ({x} : Set X) at he
    rw [Set.image_singleton, Set.image_singleton] at he
    exact Set.singleton_injective he
  · intro k a b h
    obtain ⟨g, hg⟩ := h
    exact ⟨permEmbed X g, hg⟩
  · intro a b
    exact ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩
  · intro a b hab
    let σ := Equiv.swap a (∅ : Set X)
    refine ⟨σ, ?_⟩
    rintro ⟨g, hg⟩
    change g '' (σ a) = σ b at hg
    have ha : σ a = ∅ := Equiv.swap_apply_left _ _
    rw [ha, Set.image_empty] at hg
    exact hab (σ.injective (ha.trans hg))
  · intro a b hab
    by_contra! h
    apply hab
    ext p
    let σ := Equiv.swap p (∅ : Set X)
    obtain ⟨g, hg⟩ := h σ
    change (permEmbed X g) '' (σ '' a) = σ '' b at hg
    have hp : σ p = ∅ := Equiv.swap_apply_left _ _
    have hgfix : permEmbed X g (σ p) = σ p := by
      rw [hp]
      change g '' (∅ : Set X) = ∅
      exact Set.image_empty _
    have hm := fixed_mem (permEmbed X g) (σ p) hgfix (σ '' a)
    rw [hg, transport_mem, transport_mem] at hm
    exact hm.symm
  · intro k a b p hp ha hb
    rintro ⟨g, hg⟩
    change (actIter X k (permEmbed X g)) '' a = b at hg
    have hm := fixed_mem (actIter X k (permEmbed X g)) p (hp g) a
    rw [hg] at hm
    exact hb (hm.mpr ha)
