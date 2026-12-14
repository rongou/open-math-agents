import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1

open scoped Classical

/-- Order each four-point block with a marked point first. Linearity makes
every projection to two coordinates injective on the resulting packing. -/
def H1 : Prop :=
  ∀ {α β : Type} (V W : Finset α) (A : Finset β) (r : α → β → Prop),
    (∀ b ∈ A, (V.filter (fun x => r x b)).card = 4 ∧ ∃ x ∈ W, x ∈ V ∧ r x b) →
    (∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      r x b → r y b → r x c → r y c → b = c) →
    ∃ P : Finset (Fin 4 → α), A.card ≤ P.card ∧
      (∀ p ∈ P, Function.Injective p ∧ (∀ i, p i ∈ V) ∧ p 0 ∈ W ∧
        ∃ b ∈ A, ∀ i, r (p i) b) ∧
      ∀ p ∈ P, ∀ q ∈ P, ∀ i j, i < j → p i = q i → p j = q j → p = q

/-- Four-partite clique removal in packing form. Each coordinate is a
separate vertex class and a projected pair is an edge between classes. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ {α : Type} (V : Finset α) (P : Finset (Fin 4 → α)),
      N ≤ V.card → ρ * (V.card : ℝ) ^ 2 ≤ P.card →
      (∀ p ∈ P, ∀ i, p i ∈ V) →
      (∀ p ∈ P, ∀ q ∈ P, ∀ i j, i < j → p i = q i → p j = q j → p = q) →
      ∃ F : Finset (Fin 4 → α), δ * (V.card : ℝ) ^ 4 ≤ F.card ∧
        ∀ f ∈ F, ∀ i j, i < j → ∃ p ∈ P, f i = p i ∧ f j = p j

/-- A block contributes at most 96 ordered triples with a specified
remaining coordinate, counting all positions. Linearity bounds the
number of blocks by the number of vertex pairs. -/
def H3 : Prop :=
  ∀ {α β : Type} (V : Finset α) (A : Finset β) (r : α → β → Prop)
    (F : Finset (Fin 4 → α)),
    (∀ b ∈ A, (V.filter (fun x => r x b)).card = 4) →
    (∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      r x b → r y b → r x c → r y c → b = c) →
    (∀ f ∈ F, Function.Injective f ∧ ∀ i, f i ∈ V) →
    (F.filter (fun f => ∃ b ∈ A, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      r (f i) b ∧ r (f j) b ∧ r (f k) b)).card ≤ 96 * V.card ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3.H1 := by
  classical
  intro pack removal bound ρ hρ
  obtain ⟨δ, hδ, N, hN⟩ := removal ρ hρ
  obtain ⟨M, hM⟩ := exists_nat_ge (192 / δ)
  refine ⟨δ / 2, by positivity, max N M, ?_⟩
  intro α β V W A r hn hd blocks lin
  obtain ⟨P, hp, valid, unique⟩ := pack V W A r blocks lin
  obtain ⟨F, hF, edges⟩ := hN V P ((le_max_left ..).trans hn)
    (hd.trans (by exact_mod_cast hp)) (fun p h => (valid p h).2.1) unique
  have pair (f) (hf : f ∈ F) (i j : Fin 4) (hij : i ≠ j) :
      ∃ p ∈ P, f i = p i ∧ f j = p j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact edges f hf i j h
    · obtain ⟨p, hP, hj, hi⟩ := edges f hf j i h
      exact ⟨p, hP, hi, hj⟩
  have props (f) (hf : f ∈ F) : Function.Injective f ∧ ∀ i, f i ∈ V := by
    constructor
    · intro i j he
      by_contra hnij
      obtain ⟨p, hP, hi, hj⟩ := pair f hf i j hnij
      exact hnij ((valid p hP).1 (hi.symm.trans (he.trans hj)))
    · intro i
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨p, hP, hi, _⟩ := pair f hf i j hj.symm
      exact hi ▸ (valid p hP).2.1 i
  let bad (f : Fin 4 → α) := ∃ b ∈ A, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    r (f i) b ∧ r (f j) b ∧ r (f k) b
  have hb : (F.filter bad).card ≤ 96 * V.card ^ 3 :=
    bound V A r F (fun b h => (blocks b h).1) lin props
  refine ⟨F.filter (fun f => ¬ bad f), ?_, ?_⟩
  · have hsplit := F.card_filter_add_card_filter_not bad
    have hn' : 192 / δ ≤ (V.card : ℝ) :=
      hM.trans (by exact_mod_cast (le_max_right N M).trans hn)
    have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hn')
      (show 0 ≤ (V.card : ℝ) ^ 3 by positivity)
    have hb' : ((F.filter bad).card : ℝ) ≤ 96 * (V.card : ℝ) ^ 3 := by exact_mod_cast hb
    have hs : ((F.filter bad).card : ℝ) + (F.filter (fun f => ¬ bad f)).card = F.card := by
      exact_mod_cast hsplit
    linarith
  · intro f hf
    obtain ⟨hf, hgood⟩ := Finset.mem_filter.mp hf
    obtain ⟨p, hP, hz, _⟩ := edges f hf 0 1 (by decide)
    refine ⟨(props f hf).1, (props f hf).2, hz ▸ (valid p hP).2.2.1, ?_⟩
    intro i j hij
    obtain ⟨q, hq, hi, hj⟩ := edges f hf i j hij
    obtain ⟨b, hA, inc⟩ := (valid q hq).2.2.2
    have hx := hi ▸ inc i
    have hy := hj ▸ inc j
    exact ⟨b, hA, hx, hy, fun k hki hkj hk =>
      hgood ⟨b, hA, i, j, k, hij.ne, hki.symm, hkj.symm, hx, hy, hk⟩⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
