import OMAStatements.S_mo_463703
import Mathlib
open OMA.S_mo_463703
private def swaps (i : Fin (4-1)) : Equiv.Perm (Fin 3) :=
  if i = 1 then Equiv.swap 1 2 else Equiv.swap 0 1
private def C := Subgroup.closure (Set.range swaps)
private def s (i : Fin (4-1)) : C := ⟨swaps i, Subgroup.subset_closure ⟨i,rfl⟩⟩
private def ij (a c : Fin 4) (h : a < c) : PairIdx 4 := ⟨(a,c),h⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463703.main) := by
  intro H
  have hs : ArtinOnto (n := 4) s := by
    refine ⟨?_, ?_, ?_⟩
    · apply top_unique
      intro x _
      have hh : C ≤ (Subgroup.closure (Set.range s)).map C.subtype := by
        change Subgroup.closure (Set.range swaps) ≤ (Subgroup.closure (Set.range s)).map C.subtype
        apply (Subgroup.closure_le _).2
        rintro _ ⟨i,rfl⟩
        exact ⟨s i, Subgroup.subset_closure ⟨i,rfl⟩, rfl⟩
      obtain ⟨y,hy,he⟩ := hh x.property
      exact (Subtype.ext he : y = x) ▸ hy
    · intro i j h
      apply Subtype.ext
      change swaps i * swaps j * swaps i = swaps j * swaps i * swaps j
      revert i j; decide
    · intro i j h
      apply Subtype.ext
      change swaps i * swaps j = swaps j * swaps i
      revert i j; decide
  obtain ⟨p,hp,q,h⟩ := H 4 (by decide) (by decide) C s hs
  letI : Fact p.Prime := ⟨hp⟩
  rcases h with ⟨f,_,hf⟩ | ⟨f,_,hf⟩ | ⟨t,f,_,hf⟩
  · have he := (hf 0).symm.trans (hf 2)
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod p) => M 0 1) he
    simpa [bur,b] using hh
  · have he := (hf 0).symm.trans (hf 2)
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod p) => M 0 1) he
    simpa [red,b] using hh
  · have he := (hf 0).symm.trans (hf 2)
    have hh := congrArg (fun M : Matrix (PairIdx 4) (PairIdx 4) (ZMod p) => M (ij 1 3 (by decide)) (ij 0 3 (by decide))) he
    simpa [lk,ij,b] using hh
