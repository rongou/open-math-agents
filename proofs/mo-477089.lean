import OMAStatements.S_mo_477089
import Mathlib

namespace OMA.P_mo_477089

theorem tile (n : ℕ) (c : ℤ) (T : Finset (ℤ × ℤ))
    (hsurj : ∀ r : ZMod n, ∃ t ∈ T, (((t.1 + c * t.2 : ℤ)) : ZMod n) = r)
    (hinj : ∀ t ∈ T, ∀ t' ∈ T, (((t.1 + c * t.2 : ℤ)) : ZMod n) = (((t'.1 + c * t'.2 : ℤ)) : ZMod n) → t = t') :
    ∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ T ∧ q.1 + q.2 = z := by
  let f : ℤ × ℤ →+ ZMod n := AddMonoidHom.mk' (fun t => (((t.1 + c * t.2 : ℤ)) : ZMod n))
    (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
  have hf : ∀ t, f t = (((t.1 + c * t.2 : ℤ)) : ZMod n) := fun t => rfl
  refine ⟨f.ker, fun z => ?_⟩
  obtain ⟨t, ht, hzt⟩ := hsurj (f z)
  rw [← hf] at hzt
  refine ⟨(z - t, t), ⟨?_, ht, by simp⟩, ?_⟩
  · simp [AddMonoidHom.mem_ker, hzt]
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    simp only [AddMonoidHom.mem_ker] at ha hb hab ⊢
    have h1 : f b = f t := by rw [hzt, ← hab, map_add, ha, zero_add]
    have := hinj b hb t ht (by rw [← hf, ← hf, h1])
    subst this
    simp [← hab]

end OMA.P_mo_477089

open OMA.S_mo_477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨OMA.P_mo_477089.tile 5 2 plus (by decide +kernel) (by decide +kernel),
    OMA.P_mo_477089.tile 7 2 rosette (by decide +kernel) (by decide +kernel)⟩
