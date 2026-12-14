import OMAStatements.S_arxiv_2608_17438
import Mathlib

-- Lemma 3.2 of arXiv:2608.17438. Join-semidistributivity makes a minimal label least. With
-- j = lambda(u, p) and j' = lambda(q, v): q ⊔ j = q ⊔ p = v gives j' ≤ j ≤ p, so u ⊔ j' is u or p
-- by covering; u is impossible since then q ⊔ j' = q, hence u ⊔ j' = p and j ≤ j'.

namespace OMA.Proof_arxiv_2608_17438

open OMA.S_arxiv_2608_17438

theorem least {L : Type*} [Lattice L] (h : JoinSemidistributive L) {x y j z : L}
    (hj : IsJoinLabel x y j) (hz : x ⊔ z = y) : j ≤ z := by
  have h1 : x ⊔ (j ⊓ z) = x ⊔ j := h x j z (hj.1.trans hz.symm)
  exact (hj.2 (h1.trans hj.1) inf_le_left).trans inf_le_right

theorem half {L : Type*} [Lattice L] (h : JoinSemidistributive L) {u p q v : L}
    (hup : u ⋖ p) (huq : u ⋖ q) (hpv : p ⋖ v) (hqv : q ⋖ v) (hne : p ≠ q) {a b : L}
    (ha : IsJoinLabel u p a) (hb : IsJoinLabel q v b) : a = b := by
  have hba : b ≤ a := by
    apply least h hb
    calc q ⊔ a = q ⊔ (u ⊔ a) := by rw [← sup_assoc, sup_eq_left.2 huq.le]
      _ = q ⊔ p := by rw [ha.1]
      _ = v := by rw [sup_comm, hpv.wcovBy.sup_eq hqv.wcovBy hne]
  have hap : a ≤ p := ha.1 ▸ le_sup_right
  rcases hup.eq_or_eq (le_sup_left : u ≤ u ⊔ b) (sup_le hup.le (hba.trans hap)) with h1 | h1
  · exfalso
    have hbq : b ≤ q := ((h1 ▸ le_sup_right : b ≤ u)).trans huq.le
    have : q = v := (sup_eq_left.2 hbq).symm.trans hb.1
    exact hqv.ne this
  · exact le_antisymm (least h ha h1) hba

end OMA.Proof_arxiv_2608_17438

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_17438.main := by
  intro L _ h u p q v hup huq hpv hqv hne a b c d ha hb hc hd
  exact ⟨OMA.Proof_arxiv_2608_17438.half h hup huq hpv hqv hne ha hb,
    OMA.Proof_arxiv_2608_17438.half h huq hup hqv hpv (Ne.symm hne) hc hd⟩

