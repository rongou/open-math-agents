import OMAStatements.S_mo_304746

open OMA.S_mo_304746

namespace OMA.P_mo_304746

def swap12 (K : Type) [Field K] : (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.2.1, x.1, x.2.2)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def swap23 (K : Type) [Field K] : (K × K × K) →ₗ[K] (K × K × K) where
  toFun x := (x.1, x.2.2, x.2.1)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def BB (K : Type) [Field K] : Subalgebra K (K × K × K) :=
  AlgHom.equalizer (AlgHom.fst K K (K × K)) ((AlgHom.fst K K K).comp (AlgHom.snd K K (K × K)))

lemma memBB {K : Type} [Field K] (b : BB K) : (b : K × K × K).1 = (b : K × K × K).2.1 := by
  have h := b.2
  simp only [BB, AlgHom.mem_equalizer] at h
  simpa using h

end OMA.P_mo_304746

open OMA.P_mo_304746 in
theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro f b x
      simp
    · intro b x
      rfl
    · intro f g hf hg b x
      simp [hf b x, hg b (f x)]
  · intro K _
    refine ⟨BB K, ⟨swap12 K, ?_, ?_⟩, ⟨swap23 K, ?_⟩⟩
    · intro b x
      have h := memBB b
      obtain ⟨⟨p, q, r⟩, hb⟩ := b
      simp only at h
      subst h
      ext <;> simp [swap12]
    · intro h
      have := congrArg (fun z => z.1) (h ((1, 0, 0) : K × K × K) ((0, 1, 0) : K × K × K))
      simp [swap12] at this
    · intro h
      have hm : ((1, 1, 0) : K × K × K) ∈ BB K := by
        simp [BB, AlgHom.mem_equalizer]
      have := congrArg (fun z => z.2.1) (h ⟨(1, 1, 0), hm⟩ ((0, 0, 1) : K × K × K))
      simp [swap23] at this
