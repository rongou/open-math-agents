import OMAStatements.S_mo_508591
import Mathlib
open OMA.S_mo_508591 Nat.Partrec.Code
open Encodable
 theorem OMA.solution : type_of% @OMA.S_mo_508591.main := by
  intro h hh he
  have hv : Partrec evalZero := eval_part.comp (Computable.ofNat _) (Computable.const 0)
  have hs : Partrec (fun n => (h n).map Nat.succ) := hh.map (Computable.succ.comp Computable.snd)
  obtain ⟨k,hk,H⟩ := (hv.comp Computable.fst).merge' (hs.comp Computable.snd)
  let F := fun (c : Nat.Partrec.Code) (n : ℕ) => k (n.unpair.1, encode (c.curry n.unpair.1))
  have hf : Partrec₂ F := by
    apply hk.comp
    exact (Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair (Computable.encode.comp (primrec₂_curry.to_comp.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
  obtain ⟨c,hc⟩ := fixed_point₂ hf
  let s := fun e => encode (c.curry e)
  refine ⟨s, Computable.encode.comp (primrec₂_curry.to_comp.comp (Computable.const c) Computable.id), ?_⟩
  intro e
  have eqn : evalZero (s e) = k (e,s e) := by
    simp [evalZero,s,eval_curry,hc,F]
  obtain ⟨A,B⟩ := H (e,s e)
  have good : ∀ v ∈ k (e,s e), v ∈ evalZero e := by
    intro v hvv
    rcases A v hvv with t|t
    · exact t
    · obtain ⟨w,hw,rfl⟩ := (Part.mem_map_iff _).mp t
      have := Part.mem_unique hw (he _ _ (eqn.symm ▸ hvv))
      omega
  apply Part.ext
  intro v
  have aux : (k (e,s e)).Dom → (v ∈ h (s e) ↔ v ∈ evalZero e) := by
    intro hd
    let w := (k (e,s e)).get hd
    have hw : w ∈ k (e,s e) := Part.get_mem _
    have hh' := he _ _ (eqn.symm ▸ hw)
    have he' := good w hw
    constructor <;> intro t
    · rwa [Part.mem_unique t hh']
    · rwa [Part.mem_unique t he']
  constructor
  · intro t
    exact (aux (B.mpr (Or.inr t.choose))).mp t
  · intro t
    exact (aux (B.mpr (Or.inl t.choose))).mpr t
