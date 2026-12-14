import FormalConjectures.Wikipedia.SteinerSystem

-- Reduction SteinerSystems.large_steiner_systems.R1 of Steiner Systems
-- Credit: @green-notes
-- Separates the Johnson packing equality criterion for Steiner systems (H1, provable), the constant-weight Hamming distance separation bound (H2, provable), and the existence of an optimal constant-weight binary code in Fin n -> Bool (H3).

namespace OMA.R_SteinerSystems_large_steiner_systems_R1

def H1 : Prop :=
  ∀ (t k n : ℕ) (blocks : Finset (Finset (Fin n))),
    t ≤ k → k ≤ n →
    (∀ B ∈ blocks, B.card = k) →
    (∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card ≤ 1) →
    blocks.card * k.choose t = n.choose t →
    Nonempty (SteinerSystems.SteinerSystem t k n)

def H2 : Prop :=
  ∀ (t k n : ℕ) (C : Finset (Fin n → Bool)),
    t ≤ k → k ≤ n →
    (∀ u ∈ C, (Finset.univ.filter (fun i => u i = true)).card = k) →
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      2 * (k - t + 1) ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card) →
    ∀ R : Finset (Fin n), R.card = t →
      ((C.image (fun u => Finset.univ.filter (fun i => u i = true))).filter (R ⊆ ·)).card ≤ 1

def H3 : Prop :=
  ∃ (n k t : ℕ) (C : Finset (Fin n → Bool)),
    n > k ∧ k > t ∧ t > 5 ∧ t < 10 ∧ n < 200 ∧
    (∀ u ∈ C, (Finset.univ.filter (fun i => u i = true)).card = k) ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      2 * (k - t + 1) ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card) ∧
    C.card * k.choose t = n.choose t

theorem main : H1 → H2 → H3 → type_of% @SteinerSystems.large_steiner_systems := by
  intro h1 h2 h3
  obtain ⟨n, k, t, C, hnk, hkt, ht5, ht10, hn200, hwt, hdist, heq⟩ := h3
  let supp : (Fin n → Bool) → Finset (Fin n) :=
    fun u => Finset.univ.filter (fun i => u i = true)
  have hsupp_inj : Function.Injective supp := by
    intro u v huv
    funext i
    have hi : i ∈ supp u ↔ i ∈ supp v := by rw [huv]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  let blocks := C.image supp
  have hcard : ∀ B ∈ blocks, B.card = k := by
    intro B hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
    exact hwt u hu
  have hpack : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card ≤ 1 :=
    h2 t k n C (le_of_lt hkt) (le_of_lt hnk) hwt hdist
  have hblocks_card : blocks.card * k.choose t = n.choose t := by
    rw [Finset.card_image_of_injective C hsupp_inj]
    exact heq
  obtain ⟨sys⟩ := h1 t k n blocks (le_of_lt hkt) (le_of_lt hnk) hcard hpack hblocks_card
  exact ⟨⟨n, k, t, hnk, hkt, ht5, ht10, hn200, sys⟩⟩

end OMA.R_SteinerSystems_large_steiner_systems_R1
