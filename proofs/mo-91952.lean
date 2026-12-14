import OMAStatements.S_mo_91952
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_91952.main := by
  intro A B X G H tA tB gG gH mG mH a b p q ha hb hn hc hf hp hq hx e i he heq hei
  have eqp (u : A) : q (e u) = p u := congrFun heq u
  have eb : e a = b := by
    obtain ⟨h, hh⟩ := (hq b (e a)).1 (hx.symm.trans (eqp a).symm)
    exact hh.symm.trans (hb h)
  have hs : Function.Surjective i := by
    intro h
    let S : Set B := Set.range e
    have hS : IsOpen S := he.isOpen_range
    have bs : b ∈ S := ⟨a, eb⟩
    have hw : S ∩ (h • ·) ⁻¹' S ∈ 𝓝 b :=
      (hS.inter (hS.preimage (hc h))).mem_nhds ⟨bs, by simpa [hb h] using bs⟩
    have hn' : ({b}ᶜ : Set B) ∈ 𝓝[≠] b := self_mem_nhdsWithin
    obtain ⟨y, hy, hyb⟩ := (Filter.Eventually.and (nhdsWithin_le_nhds hw) hn').exists
    obtain ⟨u, hu⟩ := hy.1
    obtain ⟨v, hv⟩ := hy.2
    have huv : p u = p v := by
      rw [← eqp u, ← eqp v, hu, hv]
      exact (hq _ _).2 ⟨h, rfl⟩
    obtain ⟨g, hg⟩ := (hp u v).1 huv
    have heq' : i g • y = h • y := by
      rw [← hu, ← hei, hg, hv, hu]
    have fix : (h⁻¹ * i g) • y = y := by
      rw [mul_smul, heq', inv_smul_smul]
    have one := hf y _ (by simpa using hyb) fix
    exact ⟨g, by simpa [← mul_assoc] using congrArg (h * ·) one⟩
  exact ⟨hs, fun hi => Nat.card_congr (Equiv.ofBijective i ⟨hi, hs⟩)⟩

