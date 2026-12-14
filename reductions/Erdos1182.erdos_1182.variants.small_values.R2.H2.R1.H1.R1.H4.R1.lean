import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-! The order-8 template with mask 70781333153792, split by levels of its vertex-extension certificate: the
classification of maximal triangle-free graphs avoiding the template at 11, 12 and 13 vertices. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H4_R1
open SimpleGraph

def H1 : Prop :=
  (∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 28).map (fun t => (0xfc7e7efff00003f9fdfff8000007e3f3f7d000008f87c7cf8108931f8fcfbf4000023f1f9f8f821000fc7e7e02084258f87c7cf8084950ff8678f3c00001f8fdf3e0600001f71f19c738001d8ecec0618fc01d8ecf3e4000660f99b5151310003b6387b8e088007c5d7cf8104010ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021f00344ca55804207ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55), ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H2 : Prop :=
  (∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 28).map (fun t => (0xfc7e7efff00003f9fdfff8000007e3f3f7d000008f87c7cf8108931f8fcfbf4000023f1f9f8f821000fc7e7e02084258f87c7cf8084950ff8678f3c00001f8fdf3e0600001f71f19c738001d8ecec0618fc01d8ecf3e4000660f99b5151310003b6387b8e088007c5d7cf8104010ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021f00344ca55804207ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55), ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 12), Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 26).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe000000fc3f1f9fbe8000047e1f8fcfc041088b1f87e3f3f0104212c3e8fa7e7efc000010f7c39e1e3c084480f1bc61f1c38e70000f63d9edf3e0000181d876c7c771c112026d272c724360880e7083de21d38e700107663ce719c704480f43d1e81224a506d6699a30b09c7011cc3b0ec7979e6000327c1f0048303229c4c174a48cd8452404b0cd290b351511012c0fa998a11699240003e1b13aca62290007c0785a690e2084007d89290b0d72000de87c0060a0a4da610e63b1e5f3e000049d47505454061c4b2 >>> (66 * t)) % 2 ^ 66), ∃ e : Fin 12 ≃ Fin 12, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H3 : Prop :=
  (∀ H : SimpleGraph (Fin 12), Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 26).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe000000fc3f1f9fbe8000047e1f8fcfc041088b1f87e3f3f0104212c3e8fa7e7efc000010f7c39e1e3c084480f1bc61f1c38e70000f63d9edf3e0000181d876c7c771c112026d272c724360880e7083de21d38e700107663ce719c704480f43d1e81224a506d6699a30b09c7011cc3b0ec7979e6000327c1f0048303229c4c174a48cd8452404b0cd290b351511012c0fa998a11699240003e1b13aca62290007c0785a690e2084007d89290b0d72000de87c0060a0a4da610e63b1e5f3e000049d47505454061c4b2 >>> (66 * t)) % 2 ^ 66), ∃ e : Fin 12 ≃ Fin 12, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 13), Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 6).map (fun t => (0x7f0fe3f9fdfff8000003f07e1f8fcfc04108930fc1f87e3f3f008222541f83f0fc7d7dfa000011f83f0fc7e01830c612c9321c20c92c8498084b >>> (78 * t)) % 2 ^ 78), ∃ e : Fin 13 ≃ Fin 13, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H4 : Prop :=
  (∀ H : SimpleGraph (Fin 13), Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 6).map (fun t => (0x7f0fe3f9fdfff8000003f07e1f8fcfc04108930fc1f87e3f3f008222541f83f0fc7d7dfa000011f83f0fc7e01830c612c9321c20c92c8498084b >>> (78 * t)) % 2 ^ 78), ∃ e : Fin 13 ≃ Fin 13, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 15), Maximal (fun D : SimpleGraph (Fin 15) => D.CliqueFree 3) H → (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 C hC
  intro G
  have hG : G = (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (70781333153792 : ℕ).testBit (i.val*8+j.val) = false) := by
    ext i j
    simp only [G, SimpleGraph.fromRel_adj]
    revert i j
    decide
  have hmax := h4 (h3 (h2 h1))
  let fam : Set (SimpleGraph (Fin 15)) := {D | D.CliqueFree 3}
  obtain ⟨P, leP, hm⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from hC)
  rw [hG]
  exact (hmax P hm).mono_right (compl_le_compl leP)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H4_R1
