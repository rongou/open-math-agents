import OMAReductions.R_Green68_green_68_variants_voloch_R1
import Mathlib

open MvPolynomial Module Submodule Finset

theorem OMA.solution : OMA.R_Green68_green_68_variants_voloch_R1.H2 := by
  classical
  intro p _ A hlocal
  let U := restrictTotalDegree (Fin 2) (ZMod p) 2
  let ev (a : Fin 2 → ZMod p) : Dual (ZMod p) U := (aeval a).toLinearMap.comp U.subtype
  obtain ⟨t, ht, hcard, hspan, _⟩ := exists_finset_span_eq_linearIndepOn (ZMod p) (ev '' A)
  choose x hx he using fun f : t => ht f.2
  let E := {s : Fin 2 →₀ ℕ // s.sum (fun _ e ↦ e) ≤ 2}
  have b (s : E) : s.1 0 + s.1 1 ≤ 2 := by simpa [Finsupp.sum_fintype] using s.2
  let f (s : E) : {v : Fin 3 × Fin 3 // v.1.val + v.2.val ≤ 2} := ⟨(⟨s.1 0, by have := b s; omega⟩, ⟨s.1 1, by have := b s; omega⟩), b s⟩
  have inj : Function.Injective f := fun x y h => Subtype.ext (Finsupp.ext fun i => by fin_cases i <;> simp_all [f, Fin.ext_iff])
  have := Finite.of_injective f inj
  have := Fintype.ofFinite E
  let B : Basis E (ZMod p) U := basisRestrictSupport _ _
  obtain ⟨F, hn, hd, hv⟩ := hlocal (t.attach.image x) (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact hx i) (card_image_le.trans (by
    rw [card_attach, hcard]
    exact (finrank_le _).trans (Subspace.dual_finrank_eq.trans_le (by rw [finrank_eq_card_basis B]; exact (Fintype.card_le_of_injective f inj).trans (by decide)))))
  refine ⟨F, hn, hd, fun a ha => (span_le.2 (fun g hg => ?_) (hspan ▸ subset_span ⟨a, ha, rfl⟩ : ev a ∈ span (ZMod p) (t : Set _)) : ev a ∈ LinearMap.ker (Dual.eval (ZMod p) U ⟨F, (mem_restrictTotalDegree _ _ _).2 hd⟩))⟩
  have h := he ⟨g, hg⟩
  simp only at h
  rw [← h]
  exact hv _ (mem_image_of_mem x (mem_attach t ⟨g, hg⟩))
