import OMAStatements.S_mo_429172
import Mathlib
open OMA.S_mo_429172 Set Topology
private def shift {n : ℕ} (t : ℝ) (p : Pos n × Screen n) : Pos n × Screen n :=
  (fun i => p.1 i + t, p.2)
private theorem stays {n : ℕ} (t : ℝ) (p : Pos n × Screen n) (hp : p ∈ fm n) : shift t p ∈ fm n := by
  have hc : Continuous (shift (n := n) t) := by
    unfold shift
    fun_prop
  change p ∈ shift t ⁻¹' fm n
  refine closure_minimal ?_ (isClosed_closure.preimage hc) hp
  rintro _ ⟨x, hx, rfl⟩
  apply subset_closure
  refine ⟨fun i => x i + t, ?_, ?_⟩
  · intro i j h
    exact hx (add_right_cancel h)
  · simp [shift, screen]
theorem OMA.solution : type_of% @OMA.S_mo_429172.main := by
  intro n hn
  constructor
  · refine ⟨fun i => (i.val : ℝ), ?_⟩
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  intro p hp ho
  let f : ℝ → stratum p := fun t => ⟨shift t p, stays t p hp, by simp [shift], rfl, by simp [shift]⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    dsimp [shift]
    fun_prop
  have he : f ⁻¹' { (⟨p, hp, by simp, rfl, by simp⟩ : stratum p) } = ({0} : Set ℝ) := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro h
      have h' := congrArg (fun q : Pos n × Screen n => q.1 ⟨0, hn⟩) h
      change p.1 _ + t = p.1 _ at h'
      linarith
    · rintro rfl
      simp [f, shift]
  exact not_isOpen_singleton 0 (he ▸ ho.preimage hc)
