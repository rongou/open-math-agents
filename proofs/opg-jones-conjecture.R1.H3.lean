import OMAReductions.R_opg_jones_conjecture_R1

-- First solver @IgorReszczynski (PR #77344), with previous proof by LD (PR #76648).
-- Both restrictions pull a planar drawing
-- back along an injective map of vertices that preserves edges.
open SimpleGraph OMA.S_opg_jones_conjecture

private theorem pullPlanar {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (adj : ∀ ⦃a b⦄, H.Adj a b → G.Adj (f a) (f b))
    (planar : IsPlanar G) : IsPlanar H := by
  obtain ⟨pos, arc, pinj, ainj, ends, avoids, disj⟩ := planar
  let e (d : H.edgeSet) : G.edgeSet := ⟨Sym2.map f d.1, by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.ind with
    | h a b => simpa only [Sym2.map_mk, mem_edgeSet] using adj (show H.Adj a b from hd)⟩
  have ei : Function.Injective e := fun _ _ h =>
    Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))
  refine ⟨pos ∘ f, arc ∘ e, pinj.comp f.injective, fun d => ainj (e d), ?_,
    fun d t ht v => avoids (e d) t ht (f v), fun d d' h => disj (e d) (e d') (ei.ne h)⟩
  intro d
  simpa [e, Sym2.map_map] using ends (e d)

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H3 := by
  intro V G h
  exact ⟨fun H hHG => pullPlanar (Function.Embedding.refl V) (fun _ _ ha => hHG ha) h,
    fun S => pullPlanar (Function.Embedding.subtype (· ∈ S)) (fun _ _ ha => ha) h⟩
