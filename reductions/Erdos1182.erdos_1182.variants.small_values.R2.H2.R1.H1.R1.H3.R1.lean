import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-! The order-8 template with mask 36169948434793600, split by levels of its vertex-extension certificate: the
classification of maximal triangle-free graphs avoiding the template at 11, 12 and 13 vertices. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H3_R1
open SimpleGraph

def H1 : Prop :=
  (∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 35).map (fun t => (0x1f8fcfdffe00007f3fbfff000000fc7e7efa000011f0f8f9f0211263f1f9f7e8000047e3f3f1f042001f8fcfc041084b1f0f8f9f01092a1ff0cf1e7800003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000cc1f6e5e038820007e7cb21a1800007ccda8a898800278f7311e002003b6387b8e088007c5d7cf8104010fcf1682c700001799aa4b3300003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55), ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H2 : Prop :=
  (∀ H : SimpleGraph (Fin 11), Maximal (fun D : SimpleGraph (Fin 11) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 35).map (fun t => (0x1f8fcfdffe00007f3fbfff000000fc7e7efa000011f0f8f9f0211263f1f9f7e8000047e3f3f1f042001f8fcfc041084b1f0f8f9f01092a1ff0cf1e7800003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000cc1f6e5e038820007e7cb21a1800007ccda8a898800278f7311e002003b6387b8e088007c5d7cf8104010fcf1682c700001799aa4b3300003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55), ∃ e : Fin 11 ≃ Fin 11, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 12), Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 39).map (fun t => (0x3f0fc7e7efc0844b0fe3f9fdfff8000003f0fc7e7efa000011f87e3f3f0104222c7e1f8fcfc041084b0fa3e9f9fbf0000043df0e7878f0211203c6f187c70e39c0003d8f67b7cf8000060761db1f1dc7044809b49cb1c90d822039c20f78874e39c0041d98f39c671c11203d0f47a04892941b59a668c2c271c04730ba1f372f01c41001e87c00a0a0a2da610ec3b1e5e798000c81fa793c03e4680007c1f0048303229c4c6e1b8b93a05110037c1f006430625244c174a48cd8452404b0cd290b351511012c33937a152884612003ea662845a6490000f86c4eb2988a40033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c0007c3d1e729a08000c1f624a42c35c80036c9cc00c0e313a581e87c0060a0a4da610e63b1e5f3e0000498985e6c6ce210300745d107070cf4400dd47505454061c4b2 >>> (66 * t)) % 2 ^ 66), ∃ e : Fin 12 ≃ Fin 12, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H3 : Prop :=
  (∀ H : SimpleGraph (Fin 12), Maximal (fun D : SimpleGraph (Fin 12) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 39).map (fun t => (0x3f0fc7e7efc0844b0fe3f9fdfff8000003f0fc7e7efa000011f87e3f3f0104222c7e1f8fcfc041084b0fa3e9f9fbf0000043df0e7878f0211203c6f187c70e39c0003d8f67b7cf8000060761db1f1dc7044809b49cb1c90d822039c20f78874e39c0041d98f39c671c11203d0f47a04892941b59a668c2c271c04730ba1f372f01c41001e87c00a0a0a2da610ec3b1e5e798000c81fa793c03e4680007c1f0048303229c4c6e1b8b93a05110037c1f006430625244c174a48cd8452404b0cd290b351511012c33937a152884612003ea662845a6490000f86c4eb2988a40033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c0007c3d1e729a08000c1f624a42c35c80036c9cc00c0e313a581e87c0060a0a4da610e63b1e5f3e0000498985e6c6ce210300745d107070cf4400dd47505454061c4b2 >>> (66 * t)) % 2 ^ 66), ∃ e : Fin 12 ≃ Fin 12, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 13), Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 21).map (fun t => (0x1fc3f8fe7f7ffe000000fc1f87e3f3f0104224c3f07e1f8fcfc020889507e0fc3f1f5f7e8000047e0fc3f1f8060c3184b0f21d8733c7a40000c4c9321c20c92c8498084b03f0f0952d05458e00000fc3c1690e3116380001a958b898a1109314051b2398006058c25a284c750f40030240e942cc48fc1f87e00c0c14514cc3f07e1f80182850a5985e63cc0c46261c2211a9cc466194308148923c509e2ca4d18462c4084f2a70b100381d53102ca22c627000e254332649102b4a586952a40448212df03e001c3114444b283 >>> (78 * t)) % 2 ^ 78), ∃ e : Fin 13 ≃ Fin 13, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true))

def H4 : Prop :=
  (∀ H : SimpleGraph (Fin 13), Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) H → ¬ (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ → ∃ b ∈ (List.range 21).map (fun t => (0x1fc3f8fe7f7ffe000000fc1f87e3f3f0104224c3f07e1f8fcfc020889507e0fc3f1f5f7e8000047e0fc3f1f8060c3184b0f21d8733c7a40000c4c9321c20c92c8498084b03f0f0952d05458e00000fc3c1690e3116380001a958b898a1109314051b2398006058c25a284c750f40030240e942cc48fc1f87e00c0c14514cc3f07e1f80182850a5985e63cc0c46261c2211a9cc466194308148923c509e2ca4d18462c4084f2a70b100381d53102ca22c627000e254332649102b4a586952a40448212df03e001c3114444b283 >>> (78 * t)) % 2 ^ 78), ∃ e : Fin 13 ≃ Fin 13, ∀ x y, H.Adj x y ↔ (↑(e x) ≠ (↑(e y) : ℕ) ∧ b.testBit (max ↑(e x) ↑(e y) * (max ↑(e x) ↑(e y) - 1) / 2 + min ↑(e x) ↑(e y)) = true)) → (∀ H : SimpleGraph (Fin 15), Maximal (fun D : SimpleGraph (Fin 15) => D.CliqueFree 3) H → (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) ⊑ Hᶜ)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 C hC
  intro G
  have hG : G = (SimpleGraph.fromRel fun i j : Fin 8 => i < j ∧ (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false) := by
    ext i j
    simp only [G, SimpleGraph.fromRel_adj]
    revert i j
    decide
  have hmax := h4 (h3 (h2 h1))
  let fam : Set (SimpleGraph (Fin 15)) := {D | D.CliqueFree 3}
  obtain ⟨P, leP, hm⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from hC)
  rw [hG]
  exact (hmax P hm).mono_right (compl_le_compl leP)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1_H3_R1
