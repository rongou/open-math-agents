import OMAReductions.R_Erdos639_erdos_639_variants_exact_R1

-- Step Erdos639.erdos_639.variants.exact.R1.H1: hypothesis H1 of reduction Erdos639.erdos_639.variants.exact.R1
-- Credit: @scipher888

namespace Erdos639ExactH1

open Erdos639

/-- C_5-induced 2-coloring on `Fin n` (`n ≤ 5`): triangle-free in both colors. -/
private def c5Color (n : ℕ) (e : Sym2 (Fin n)) : Fin 2 :=
  e.lift ⟨fun x y => if (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val then 0 else 1,
    fun x y => by simp [or_comm]⟩

private lemma c5_attains (n : ℕ) (hn : n ≤ 5) :
    (uncoveredEdges (c5Color n)).ncard = n.choose 2 := by
  have hcheck : ∀ m : ℕ, m ≤ 5 →
      ((Finset.univ : Finset (Sym2 (Fin m))).filter fun e =>
        ¬e.IsDiag ∧ ∀ x y : Fin m, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ c5Color m s(x, z) = c5Color m e ∧ c5Color m s(y, z) = c5Color m e).card =
      m.choose 2 := by
    intro m hm
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide +kernel
  have hset : uncoveredEdges (c5Color n) =
      (((Finset.univ : Finset (Sym2 (Fin n))).filter fun e =>
        ¬e.IsDiag ∧ ∀ x y : Fin n, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ c5Color n s(x, z) = c5Color n e ∧ c5Color n s(y, z) = c5Color n e) :
        Set (Sym2 (Fin n))) := by
    ext e
    simp [uncoveredEdges]
  rw [hset, Set.ncard_coe_finset]
  exact hcheck n hn

/-- Balanced bipartite coloring on `Fin n` (`n ≥ 7`): cross edges have color 1 (bipartite, hence
triangle-free), internal edges have color 0 (each part has size ≥ 3, so every internal edge lies
in a monochromatic triangle). -/
private def bipColor (n : ℕ) (e : Sym2 (Fin n)) : Fin 2 :=
  e.lift ⟨fun x y => if (x.val < n / 2) = (y.val < n / 2) then 0 else 1,
    fun x y => by simp [eq_comm]⟩

private lemma bipColor_mk (n : ℕ) (x y : Fin n) :
    bipColor n s(x, y) = if (x.val < n / 2) = (y.val < n / 2) then 0 else 1 := rfl

private lemma bip_attains (n : ℕ) (hn : 7 ≤ n) :
    (uncoveredEdges (bipColor n)).ncard = n ^ 2 / 4 := by
  let A : Finset (Fin n) := Finset.univ.filter fun x => x.val < n / 2
  let B : Finset (Fin n) := Finset.univ.filter fun x => ¬ (x.val < n / 2)
  let cross : Finset (Sym2 (Fin n)) := (A ×ˢ B).image fun p => s(p.1, p.2)
  have hset : uncoveredEdges (bipColor n) = (cross : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [uncoveredEdges, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Finset.mem_coe, cross,
        Finset.mem_image, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxy, hno⟩
        by_cases hsame : (x.val < n / 2) = (y.val < n / 2)
        · -- Same side: since both sides have size ≥ 3, there is a third vertex on the same side
          exfalso
          have hex : ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ (z.val < n / 2) = (x.val < n / 2) := by
            by_cases hx : x.val < n / 2
            · have hy : y.val < n / 2 := hsame ▸ hx
              have hcardA : 3 ≤ A.card := by
                have hsub : (Finset.univ : Finset (Fin 3)).image (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin n)) ⊆ A := by
                  intro w hw
                  rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                have hinj : Function.Injective (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin n)) :=
                  fun a b h => Fin.ext (Fin.mk.inj h)
                calc 3 = ((Finset.univ : Finset (Fin 3)).image (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin n))).card := by
                      rw [Finset.card_image_of_injective _ hinj]; simp
                  _ ≤ A.card := Finset.card_le_card hsub
              have hne : (A \ {x, y}).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hle : A.card ≤ ({x, y} : Finset (Fin n)).card :=
                  Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
                have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
                omega
              obtain ⟨z, hz⟩ := hne
              simp only [Finset.mem_sdiff, A, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              exact ⟨z, hz.2.1, hz.2.2, by simp [hx, hz.1]⟩
            · have hy : ¬ (y.val < n / 2) := by rw [← hsame]; exact hx
              have hcardB : 3 ≤ B.card := by
                have hsub : (Finset.univ : Finset (Fin 3)).image
                    (fun i : Fin 3 => (⟨n / 2 + i.val, by omega⟩ : Fin n)) ⊆ B := by
                  intro w hw
                  rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
                  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                have hinj : Function.Injective (fun i : Fin 3 => (⟨n / 2 + i.val, by omega⟩ : Fin n)) :=
                  fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)
                calc 3 = ((Finset.univ : Finset (Fin 3)).image
                      (fun i : Fin 3 => (⟨n / 2 + i.val, by omega⟩ : Fin n))).card := by
                      rw [Finset.card_image_of_injective _ hinj]; simp
                  _ ≤ B.card := Finset.card_le_card hsub
              have hne : (B \ {x, y}).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hle : B.card ≤ ({x, y} : Finset (Fin n)).card :=
                  Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
                have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
                omega
              obtain ⟨z, hz⟩ := hne
              simp only [Finset.mem_sdiff, B, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              exact ⟨z, hz.2.1, hz.2.2, by simp [hx, hz.1]⟩
          obtain ⟨z, hzx, hzy, hzs⟩ := hex
          apply hno x y rfl
          refine ⟨z, hzx, hzy, ?_, ?_⟩
          · simp [bipColor_mk, hsame, hzs]
          · simp [bipColor_mk, hsame, hzs.trans hsame]
        · by_cases hx : x.val < n / 2
          · have hy : ¬ (y.val < n / 2) := by intro hy; exact hsame (by simp [hx, hy])
            exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
          · have hy : y.val < n / 2 := by by_contra hy; exact hsame (by simp [hx, hy])
            exact ⟨(y, x), ⟨hy, hx⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
        have hne : a ≠ b := by intro h; subst h; exact hb ha
        refine ⟨?_, ?_⟩
        · intro heq; subst heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
          rcases hab with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact hne h2.symm
          · exact hne h2.symm
        · intro u v huv ⟨z, hzu, hzv, h1, h2⟩
          rw [← hab] at huv h1 h2
          have hcol : bipColor n s(a, b) = 1 := by simp [bipColor_mk, ha, hb]
          rw [hcol] at h1 h2
          rw [Sym2.eq, Sym2.rel_iff'] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [bipColor_mk] at h1 h2
            by_cases hz : z.val < n / 2
            · simp [ha, hz] at h1
            · simp [hb, hz] at h2
          · simp only [bipColor_mk] at h1 h2
            by_cases hz : z.val < n / 2
            · simp [ha, hz] at h2
            · simp [hb, hz] at h1
  rw [hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) ↑(A ×ˢ B) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.1 h2.2
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  have hAcard : A.card = n / 2 := by
    rw [← Fintype.card_fin (n / 2), ← Finset.card_univ]
    refine Finset.card_bij (fun (x : Fin n) hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin (n / 2))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i _
      exact ⟨⟨i.val, by omega⟩, by simp [A, i.isLt], Fin.ext rfl⟩
  have hBcard : B.card = n - n / 2 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (x.val < n / 2)
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hAcard, hBcard]
  set q := n / 2 with hq_def
  have hmod : n = 2 * q + n % 2 := (Nat.div_add_mod n 2).symm
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hrem with h0 | h1
  · have hn_eq : n = 2 * q := by omega
    have hsub : n - q = q := by omega
    rw [hsub, show n ^ 2 = 4 * (q * q) by rw [hn_eq]; ring,
        Nat.mul_div_cancel_left _ (by omega)]
  · have hn_eq : n = 2 * q + 1 := by omega
    have hsub : n - q = q + 1 := by omega
    rw [hsub, show n ^ 2 = 4 * (q * (q + 1)) + 1 by rw [hn_eq]; ring]
    omega

end Erdos639ExactH1

theorem OMA.solution : OMA.R_Erdos639_erdos_639_variants_exact_R1.H1 := by
  intro n
  by_cases h5 : n ≤ 5
  · simp only [h5, ↓reduceIte]
    exact ⟨Erdos639ExactH1.c5Color n, Erdos639ExactH1.c5_attains n h5⟩
  · by_cases h6 : n = 6
    · subst h6
      simp only [show ¬(6 ≤ 5) by omega, ↓reduceIte]
      obtain ⟨C, hC, -⟩ := Erdos639.erdos_639.variants.six_vertices
      exact ⟨C, hC⟩
    · simp only [h5, h6, ↓reduceIte]
      exact ⟨Erdos639ExactH1.bipColor n, Erdos639ExactH1.bip_attains n (by omega)⟩
