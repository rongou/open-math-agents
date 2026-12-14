import OMAStatements.S_mo_238997
import Mathlib
open OMA.S_mo_238997 Set
theorem OMA.solution : type_of% @OMA.S_mo_238997.main := fun f g a b c d =>
  ⟨⟨fun H x y u v hx hy hu hv hxy _ e => H (u - x) (g u - f x) x y hxy hx hy (by simpa using hu) (by convert hv using 1; linarith) (by simp) (by rw [show y + (u - x) = v by linarith]; linarith),
    fun H h k x y hxy hx hy hxh hyh e n => H x y _ _ hx hy hxh hyh hxy (by ring) (by linarith)⟩,
   fun hfc hgc hfd hgd hd h k x y hxy hx hy hxh hyh e n => by
    obtain ⟨ξ, hξ, hf⟩ := exists_deriv_eq_slope f hxy (hfc.mono (Icc_subset_Icc hx.1 hy.2)) (hfd.mono (Ioo_subset_Ioo hx.1 hy.2))
    obtain ⟨η, hη, hg⟩ := exists_deriv_eq_slope g (by linarith : x + h < y + h) (hgc.mono (Icc_subset_Icc hxh.1 hyh.2)) (hgd.mono (Ioo_subset_Ioo hxh.1 hyh.2))
    exact disjoint_left.1 hd ⟨ξ, Ioo_subset_Ioo hx.1 hy.2 hξ, rfl⟩ ⟨η, Ioo_subset_Ioo hxh.1 hyh.2 hη, by rw [hg, hf, show y + h - (x + h) = y - x by ring, show g (y + h) - g (x + h) = f y - f x by linarith]⟩⟩
