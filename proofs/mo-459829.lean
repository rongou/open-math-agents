import OMAStatements.S_mo_459829


open OMA.S_mo_459829

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_459829.main := by
  classical
  intro R J ι _ _ F s hs x hcomp
  let v (i : ι) : ModuleCat.sectionsSubmodule (F i) :=
    ⟨fun j => x j i, fun {j k} f => hcomp j k f i⟩
  let S := s.biUnion (fun j => (x j).support)
  have vanish (i : ι) (hi : i ∉ S) : v i = 0 := by
    ext j
    obtain ⟨k, hk, ⟨f⟩⟩ := hs j
    simp [v, ← hcomp k j f i, (by_contra (fun hn => hi (Finset.mem_biUnion.2 ⟨k, hk, DFinsupp.mem_support_iff.2 hn⟩)) : x k i = 0)]
  let y : Π₀ i, ModuleCat.sectionsSubmodule (F i) :=
    ⟨v, Trunc.mk ⟨S.val, fun i => (Classical.em _).elim Or.inl (fun h => Or.inr (vanish i h))⟩⟩
  refine ⟨y, fun _ _ => rfl, ?_⟩
  intro z hz
  ext i j
  exact hz j i

