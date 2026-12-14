import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2

-- Reduction Erdos723.erdos_723.variants.eq_12.R2.H1.R1 of step Erdos723.erdos_723.variants.eq_12.R2.H1
-- Credit: @istamenkovic

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1

/-- Open search: ten old coordinates, one transversal, and a second transversal
at each of seven of its points. No parallelism of the seven spokes is assumed.
In a completed plane take ten directions, and take the central line and its
spokes from two other directions. -/
def H1 : Prop :=
  ∃ f : Fin 10 → Fin 12 × Fin 12 → Fin 12,
    (∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x))) ∧
    let tr := fun L : Finset (Fin 12 × Fin 12) => L.card = 12 ∧ ∀ i, Set.InjOn (f i) L
    ∃ L S, tr L ∧ S ⊆ L ∧ S.card = 7 ∧ ∀ x ∈ S, ∃ M, tr M ∧ M ≠ L ∧ x ∈ M

/-- Deficiency-three completion lemma. The seven crossings force a whole
new coordinate orthogonal to the original ten. The argument counts regular
points (points on two distinct transversals) and their flags: a transversal
with t regular points sees t² regular points globally, and if t > 0 there
are 3t transversals. Hence 3t(12-t) ≤ 144-t². -/
def H2 : Prop :=
  ∀ f : Fin 10 → Fin 12 × Fin 12 → Fin 12,
    (∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x))) →
    let tr := fun L : Finset (Fin 12 × Fin 12) => L.card = 12 ∧ ∀ i, Set.InjOn (f i) L
    ∀ L S, tr L → S ⊆ L → S.card = 7 → (∀ x ∈ S, ∃ M, tr M ∧ M ≠ L ∧ x ∈ M) →
      ∃ r : Fin 12 × Fin 12 → Fin 12, ∀ i, Function.Injective (fun x => (f i x, r x))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R2.H1 := by
  rintro ⟨f, hf, L, S, hL, sub, size, rays⟩ h
  obtain ⟨r, hr⟩ := h f hf L S hL sub size rays
  use Fin.snoc f r
  intro i j ne
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (ne rfl).elim
  · rename_i j; simp only [Fin.snoc_last, Fin.snoc_castSucc]
    intro x y e; exact hr j (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  · rename_i i; simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hr i
  · rename_i i j; simp only [Fin.snoc_castSucc]; exact hf i j (fun e => ne (congrArg _ e))

end OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1
