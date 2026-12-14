import OMAStatements.S_arxiv_2104_11006

open OMA.S_arxiv_2104_11006
open Equiv

abbrev W := Word 4 2
def fl (w : W) (i : Fin 4) : W := fun j => if j = i then w j + 1 else w j
def cyc : Perm W :=
  swap ![0, 0, 0, 0] ![1, 1, 0, 0] * swap ![1, 1, 0, 0] ![1, 0, 1, 0] *
  swap ![1, 0, 1, 0] ![1, 0, 0, 1] * swap ![1, 0, 0, 1] ![0, 1, 1, 0]

lemma fixF (x : W → ℚ) (hx : feasible 3 1 x) : x ∘ cyc = x := by
  have hp : ∀ i w, fiber (Finset.univ.erase i) w = {w, fl w i} ∧ w ≠ fl w i := by decide +kernel
  have ed (w : W) (i : Fin 4) : x w + x (fl w i) = 1 := by
    simpa [(hp i w).1, (hp i w).2] using hx.2 (Finset.univ.erase i) (by simp) w
  funext w
  obtain ⟨a, b, c, d, hd⟩ := (by decide +kernel : ∀ w : W, ∃ a b c d : Fin 4, fl (fl (fl (fl w a) b) c) d = cyc w) w
  change x (cyc w) = x w; rw [← hd]
  linarith [ed w a, ed (fl w a) b, ed (fl (fl w a) b) c, ed (fl (fl (fl w a) b) c) d]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_11006.main) := by
  intro h
  obtain ⟨e⟩ := h.1 4 2 3 1 (by decide) (by decide) (by decide) (by decide) (.inr ⟨1, rfl⟩)
  let g : lpGroup 4 2 3 1 := ⟨cyc, fun x => ⟨fun hx => by rwa [fixF x hx], fun hx => by
    have he : x ∘ cyc = x := funext fun w => by simpa using congrFun (fixF (x ∘ cyc) hx) (cyc.symm w)
    rwa [he] at hx⟩⟩
  have hc : Nat.card (Wreath 4 2) = 384 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm]; rfl
  have hg : g ^ 384 = 1 := e.injective (by simpa using (hc ▸ pow_card_eq_one' : (e g) ^ 384 = 1))
  have ce : cyc ^ 384 = 1 := by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hg
  have p5 : cyc ^ 5 = 1 := Equiv.ext (by decide +kernel : ∀ v : W, (cyc ^ 5) v = v)
  rw [show 384 = 5 * 76 + 4 from rfl, pow_add, pow_mul, p5, one_pow, one_mul] at ce
  exact (by decide +kernel : (cyc ^ 4) (0 : W) 1 ≠ 0) (congrFun (Equiv.congr_fun ce 0) 1)
