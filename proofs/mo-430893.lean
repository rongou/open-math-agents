import OMAStatements.S_mo_430893
import Mathlib
open OMA.S_mo_430893
private def pt (t : ℝ) : Fin 1 → ℝ := fun _ => t
private theorem dich {A : Set (Fin 1 → ℝ)} (h : Construct A) :
    (pt ⁻¹' A).Finite ∨ (pt ⁻¹' Aᶜ).Finite := by
  classical
  induction h with
  | closed G =>
    by_cases h : ∀ t, pt t ∈ locus G
    · right
      convert Set.finite_empty using 1
      ext t
      simp [h]
    · push Not at h
      obtain ⟨t, ht⟩ := h
      change ¬ ∀ g ∈ G, MvPolynomial.eval (pt t) g = 0 at ht
      push Not at ht
      obtain ⟨g,hg,hv⟩ := ht
      let B := MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))
      let p := B g
      have ev (u : ℝ) : p.eval u = MvPolynomial.eval (pt u) g := by
        have e : (Polynomial.aeval (R := ℝ) u).comp B = MvPolynomial.aeval (pt u) := by
          ext i
          simp [pt,B]
        change ((Polynomial.aeval (R := ℝ) u).comp B) g = _
        rw [e]; rfl
      have hp : p ≠ 0 := fun e => hv (by rw [← ev,e]; simp)
      exact .inl (p.roots.toFinset.finite_toSet.subset fun u hu => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot, ev]
        exact hu g hg)
  | compl h ih => simpa using ih.symm
  | union h j ih ij =>
    rcases ih with a|a <;> rcases ij with b|b
    exacts [.inl (a.union b), .inr (b.subset fun _ v w => v (.inr w)), .inr (a.subset fun _ v w => v (.inl w)),
      .inr (a.subset fun _ v w => v (.inl w))]

private noncomputable def polys : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := fun _ =>
  MvPolynomial.X (.inl 0) ^ 2 - MvPolynomial.X (.inr 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430893.main) := by
  intro H
  obtain ⟨k,A,hA,hcover,hhome⟩ := H 1 1 1 (by decide) (by decide) (by decide) polys
  have exi : ∃ i, (pt ⁻¹' (A i)ᶜ).Finite := by
    by_contra! hn
    have hf := Set.finite_iUnion (fun i => (dich (hA i)).resolve_right (hn i))
    exact Set.infinite_univ (hf.subset fun t _ => Set.mem_iUnion.2 ((hcover (pt t)).imp fun _ h => h.1))
  obtain ⟨i,hi⟩ := exi
  obtain ⟨a,ha⟩ := hi.bddAbove
  obtain ⟨b,hb⟩ := hi.bddBelow
  let u := max a 0 + 1
  let v := min b 0 - 1
  have hu : pt u ∈ A i := by by_contra e; have he := ha (show u ∈ pt ⁻¹' (A i)ᶜ from e); dsimp [u] at he; linarith [le_max_left a 0]
  have hv : pt v ∈ A i := by by_contra e; have he := hb (show v ∈ pt ⁻¹' (A i)ᶜ from e); dsimp [v] at he; linarith [min_le_left b 0]
  obtain ⟨f⟩ := hhome i _ hu _ hv
  have pos : 0 ≤ u := by dsimp [u]; linarith [le_max_right a 0]
  let x : fiber polys (pt u) := ⟨fun _ => Real.sqrt u, by intro j; simp [polys,pt,Real.sq_sqrt pos]⟩
  have hy := (f x).property 0
  simp [polys,pt,v] at hy
  nlinarith [sq_nonneg ((f x).val 0), min_le_right b (0:ℝ)]
