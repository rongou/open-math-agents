import OMAStatements.S_mo_467929
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Subtype

open Finset OMA.S_mo_467929

private abbrev GraphDeck (n : ℕ) := Vertex n → Vertex n → Vertex n → Bool

private abbrev Matching {n : ℕ} (A : GraphDeck n) (i : Vertex n) (t : EdgePos n → Mask n) :=
  {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)}

private abbrev Automorphism {n : ℕ} (A : GraphDeck n) (i : Vertex n) :=
  {p : Lab n // ∀ x y, A i (p x) (p y) = A i x y}

private theorem columns_eq {n : ℕ} (A : GraphDeck n) (t : EdgePos n → Mask n)
    (u : ∀ i, Matching A i t) (e : EdgePos n) :
    column A (fun i => (u i).val) e = (t e).val := by
  ext i
  simpa [column] using ((u i).property e).symm

private def coherentEquiv {n : ℕ} (A : GraphDeck n) : Coherent A ≃ Fiberwise A where
  toFun u :=
    ⟨fun e => ⟨column A u.val e, u.property e⟩,
     fun i => ⟨u.val i, fun e => by simp [column]⟩⟩
  invFun t := ⟨fun i => (t.2 i).val, fun e => by
    rw [columns_eq A t.1 t.2 e]
    exact (t.1 e).property⟩
  left_inv u := Subtype.ext rfl
  right_inv := by
    rintro ⟨t, u⟩
    apply Sigma.ext
    · funext e
      exact Subtype.ext (columns_eq A t u e)
    · apply Function.hfunext
      · rfl
      · intro i j h
        cases h
        dsimp only
        refine (Subtype.heq_iff_coe_eq (fun p => ?_)).mpr rfl
        simp only [columns_eq A t u]

private theorem same_entry {n : ℕ} {A : GraphDeck n} {i : Vertex n} {t : EdgePos n → Mask n}
    (p q : Matching A i t) (e : EdgePos n) : entry A i p.val e = entry A i q.val e :=
  Bool.eq_iff_iff.mpr ((p.property e).symm.trans (q.property e))

private def matchingEquiv {n : ℕ} {A : GraphDeck n} {i : Vertex n} {t : EdgePos n → Mask n}
    (q : Matching A i t) : Automorphism A i ≃ Matching A i t where
  toFun g := ⟨q.val.trans g.val, fun e => by
    rw [q.property e]
    change (A i (q.val e.1) (q.val e.2) = true) ↔
      A i (g.val (q.val e.1)) (g.val (q.val e.2)) = true
    rw [g.property]⟩
  invFun p := ⟨q.val.symm.trans p.val, fun x y => by
    simpa [entry] using same_entry p q (q.val.symm x, q.val.symm y)⟩
  left_inv g := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv p := Subtype.ext (Equiv.ext fun x => by simp)

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  classical
  have hCard (t : EdgePos n → Mask n) (i : Vertex n) :
      Fintype.card (Matching A i t) = matchCard A i t := Fintype.card_subtype _
  have hAuto (i : Vertex n) : Fintype.card (Automorphism A i) = automs A i :=
    Fintype.card_subtype _
  have count_eq : countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    rw [← show Fintype.card (Coherent A) = countCoherent A from Fintype.card_subtype _,
      Fintype.card_congr (coherentEquiv A), Fintype.card_sigma]
    simp only [Fintype.card_pi, hCard]
  refine ⟨⟨coherentEquiv A⟩, count_eq, ?_⟩
  rw [count_eq]
  apply Finset.dvd_sum
  intro t _
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases h : Nonempty (Matching A i t)
  · rw [← hAuto i, ← hCard t i, Fintype.card_congr (matchingEquiv h.some)]
  · let _ : IsEmpty (Matching A i t) := not_nonempty_iff.mp h
    rw [← hCard t i, Fintype.card_eq_zero_iff.mpr (inferInstance : IsEmpty (Matching A i t))]
    exact dvd_zero _
