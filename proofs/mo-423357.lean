import OMAStatements.S_mo_423357
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_423357.main := by
  intro δ hδ
  refine ⟨1 + δ / 2, by positivity, ?_, ?_⟩
  · grind
  · intro F heq v hv hclose hex
    obtain ⟨t, n, ht, hreturn, hL⟩ := hex
    have hshift : (fun s : ℝ => F s (n : ℝ)) = (fun s : ℝ => F s 0 + (n : ℝ)) := by
      funext s
      simpa using heq s 0 n
    have hvn : HasDerivAt (fun s => F s (n : ℝ)) v 0 := by
      rw [hshift]
      exact hv.add_const _
    have hz : F 0 (0 : ℝ) = 0 := congrFun F.map_zero 0
    have hl' : HasDerivAt (fun x => F t x) (1 + δ / 2) (F 0 0) := by rwa [hz]
    have hc : HasDerivAt (fun s => F t (F s 0)) ((1 + δ / 2) * v) 0 :=
      hl'.comp (h := fun s : ℝ => F s 0) 0 hv
    have hcomm : (fun s : ℝ => F t (F s 0)) = (fun s : ℝ => F s (n : ℝ)) := by
      funext s
      rw [← F.map_add, add_comm, F.map_add, hreturn]
    rw [hcomm] at hc
    have he := hc.unique hvn
    have hvpos : 0 < v := by
      have := (abs_lt.mp hclose).1
      linarith
    have hprod : 0 < δ * v := mul_pos hδ hvpos
    nlinarith
