import OMAStatements.S_arxiv_2111_13398

namespace OMA.S_arxiv_2111_13398

lemma periodicHomologyIs_two_zero : periodicHomologyIs 2 0 2 := by
  let cycles := (AddMonoidHom.mulLeft (0 : ℤ)).ker
  let reduction : cycles →+ ZMod 2 :=
    (Int.castRingHom (ZMod 2)).toAddMonoidHom.comp cycles.subtype
  have hsurj : Function.Surjective reduction := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective a
    exact ⟨⟨z, zero_mul z⟩, hz⟩
  have hker :
      (AddMonoidHom.mulLeft (2 : ℤ)).range.comap cycles.subtype = reduction.ker := by
    ext x
    change (∃ k : ℤ, 2 * k = (x : ℤ)) ↔ ((x : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective reduction hsurj)⟩

lemma periodicHomologyIs_zero_two : periodicHomologyIs 0 2 1 := by
  let cycles := (AddMonoidHom.mulLeft (2 : ℤ)).ker
  have cycle_eq_zero (x : cycles) : x = 0 := by
    apply Subtype.ext
    have hx : (2 : ℤ) * (x : ℤ) = 0 := x.property
    exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have : Subsingleton cycles :=
    ⟨fun x y => (cycle_eq_zero x).trans (cycle_eq_zero y).symm⟩
  have : Subsingleton (periodicHomology 0 2) :=
    (QuotientAddGroup.mk'_surjective
      ((AddMonoidHom.mulLeft (0 : ℤ)).range.comap cycles.subtype)).subsingleton
  let : Unique (periodicHomology 0 2) := uniqueOfSubsingleton 0
  exact ⟨AddEquiv.ofUnique⟩

end OMA.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hneg : ¬ Even (-1 : ℤ) := by decide +kernel
  by_cases hn : Even n
  · simpa [tateRealPlaceIs, conjugationSign, hn, hneg] using
      And.intro periodicHomologyIs_two_zero periodicHomologyIs_zero_two
  · simpa [tateRealPlaceIs, conjugationSign, hn, hneg] using
      And.intro periodicHomologyIs_zero_two periodicHomologyIs_two_zero
