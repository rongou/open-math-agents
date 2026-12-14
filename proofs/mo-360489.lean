import OMAStatements.S_mo_360489

-- Problem: invariant linear forms of O(q) over F_2 (MathOverflow 360489, comment by abx)
-- Upstream: statements/mo-360489.lean (declaration OMA.S_mo_360489.main)
-- Counterexample with g = 1: q(x, y) = x y (the hyperbolic plane, polar form x y' + x' y is
-- nondegenerate). Its nonzero isotropic vectors are e0, e1, so every isometry permutes them,
-- and the nonzero linear form l(x, y) = x + y (equal to 1 on both) is invariant.

namespace OMA.P360489

abbrev V := Fin 2 → ZMod 2

def Q0 : QuadraticForm (ZMod 2) V := QuadraticMap.proj 0 1

def l0 : Module.Dual (ZMod 2) V :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) (0 : Fin 2) +
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) (1 : Fin 2)

lemma Q0_apply (v : V) : Q0 v = v 0 * v 1 := QuadraticMap.proj_apply _ _ _

lemma l0_apply (v : V) : l0 v = v 0 + v 1 := by
  simp [l0]

lemma polar_Q0 (v w : V) : QuadraticMap.polarBilin Q0 v w = v 0 * w 1 + v 1 * w 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Q0_apply, Q0_apply, Q0_apply]
  simp only [Pi.add_apply]
  ring

lemma sep : ∀ v : V, (∀ w : V, v 0 * w 1 + v 1 * w 0 = 0) → v = 0 := by
  decide

lemma nondeg : (QuadraticMap.polarBilin Q0).Nondegenerate := by
  refine ⟨fun v hv => sep v fun w => by rw [← polar_Q0]; exact hv w, fun w hw => ?_⟩
  refine sep w fun v => ?_
  have := hw v
  rw [polar_Q0] at this
  rw [← this]
  ring

lemma iso_vec : ∀ w : V, w ≠ 0 → w 0 * w 1 = 0 → w 0 + w 1 = 1 := by
  decide

lemma l0_ne : l0 ≠ 0 := by
  intro h
  have := congrArg (fun φ : Module.Dual (ZMod 2) V => φ ![1, 0]) h
  simp [l0_apply] at this

lemma invariant (f : Q0.IsometryEquiv Q0) (v : V) : l0 (f v) = l0 v := by
  have he : ∀ w : V, w ≠ 0 → Q0 w = 0 → l0 (f w) = 1 := by
    intro w hw hq
    have h1 : f w ≠ 0 := by
      rw [Ne, map_eq_zero_iff f (EquivLike.injective f)]
      exact hw
    rw [l0_apply]
    apply iso_vec _ h1
    rw [← Q0_apply, f.map_app, hq]
  have hv : v = v 0 • (![1, 0] : V) + v 1 • (![0, 1] : V) := by
    funext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    he ![1, 0] (by decide) (by rw [Q0_apply]; decide),
    he ![0, 1] (by decide) (by rw [Q0_apply]; decide)]
  simp [l0_apply]

end OMA.P360489

open OMA.P360489 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360489.main) := by
  intro h
  exact l0_ne (h 1 one_pos Q0 nondeg l0 invariant)
