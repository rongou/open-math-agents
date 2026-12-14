import OMAStatements.S_mo_394958
import Mathlib

namespace OMA.Sol394958

open OMA.S_mo_394958

theorem key {X : Type*} [Group X] (Bg Bh Bgh vg vh vgh ug uh ugh tg th tgh : X)
    (hBh : ∀ x, Bh * x = x * Bh) (hBgh : ∀ x, Bgh * x = x * Bgh)
    (hc : ∀ x, (ug * uh * ugh⁻¹) * x = x * (ug * uh * ugh⁻¹))
    (htg : tg = Bg * vg * ug) (hth : th = Bh * vh * uh) (htgh : tgh = Bgh * vgh * ugh) :
    tg * th * tgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹ =
      Bg * Bh * Bgh⁻¹ * (vg * (ug * vh * ug⁻¹) * vgh⁻¹) := by
  subst htg hth htgh
  have cB : ∀ w, w * Bh * w⁻¹ = Bh := fun w => by rw [← hBh w, mul_inv_cancel_right]
  have cG0 : ∀ w, w * Bgh * w⁻¹ = Bgh := fun w => by rw [← hBgh w, mul_inv_cancel_right]
  have cC : ∀ w, w * (ug * uh * ugh⁻¹) * w⁻¹ = ug * uh * ugh⁻¹ := fun w => by
    rw [← hc w, mul_inv_cancel_right]
  have cG : ∀ w, w * Bgh⁻¹ * w⁻¹ = Bgh⁻¹ := fun w => by
    calc w * Bgh⁻¹ * w⁻¹ = (w * Bgh * w⁻¹)⁻¹ := by group
      _ = Bgh⁻¹ := by rw [cG0]
  have cC' : ∀ w, w * (ug * uh * ugh⁻¹)⁻¹ * w⁻¹ = (ug * uh * ugh⁻¹)⁻¹ := fun w => by
    calc w * (ug * uh * ugh⁻¹)⁻¹ * w⁻¹ = (w * (ug * uh * ugh⁻¹) * w⁻¹)⁻¹ := by group
      _ = (ug * uh * ugh⁻¹)⁻¹ := by rw [cC]
  calc Bg * vg * ug * (Bh * vh * uh) * (Bgh * vgh * ugh)⁻¹ * (ug * uh * ugh⁻¹)⁻¹
      = Bg * ((vg * ug) * Bh * (vg * ug)⁻¹) *
          ((vg * ug * vh * ug⁻¹) * (ug * uh * ugh⁻¹) * (vg * ug * vh * ug⁻¹)⁻¹) *
          ((vg * ug * vh * ug⁻¹ * vgh⁻¹) * Bgh⁻¹ * (vg * ug * vh * ug⁻¹ * vgh⁻¹)⁻¹) *
          ((vg * ug * vh * ug⁻¹ * vgh⁻¹) * (ug * uh * ugh⁻¹)⁻¹ *
            (vg * ug * vh * ug⁻¹ * vgh⁻¹)⁻¹) *
          (vg * ug * vh * ug⁻¹ * vgh⁻¹) := by group
    _ = Bg * Bh * (ug * uh * ugh⁻¹) * Bgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹ *
          (vg * ug * vh * ug⁻¹ * vgh⁻¹) := by rw [cB, cC, cG, cC']
    _ = Bg * Bh * ((ug * uh * ugh⁻¹) * Bgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹) *
          (vg * ug * vh * ug⁻¹ * vgh⁻¹) := by group
    _ = Bg * Bh * Bgh⁻¹ * (vg * ug * vh * ug⁻¹ * vgh⁻¹) := by rw [cG]
    _ = Bg * Bh * Bgh⁻¹ * (vg * (ug * vh * ug⁻¹) * vgh⁻¹) := by group

theorem sol {G E X : Type*} [Group G] [Group E] [Group X]
    (q : E →* G) (s : G →* E) (_hqs : ∀ g, q (s g) = g)
    (_hab : ∀ a b : q.ker, a * b = b * a)
    (a : G → q.ker) (_ha : ∀ g h, (a (g * h) : E) = a g * s g * a h * (s g)⁻¹)
    (p : X →* E) (_hp : Function.Surjective p) (hcen : ∀ k : p.ker, ∀ x : X, (k : X) * x = x * k)
    (u v t : G → X) (hu : ∀ g, p (u g) = s g) (hv : ∀ g, p (v g) = a g)
    (ht : ∀ g, p (t g) = a g * s g) :
    ∃ b : G → p.ker, ∀ g h,
      fac t g h * (fac u g h)⁻¹ =
      (fac (fun i => (b i : X)) g h) * (v g * (u g * v h * (u g)⁻¹) * (v (g * h))⁻¹) := by
  have hb : ∀ g, t g * (v g * u g)⁻¹ ∈ p.ker := by
    intro g
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, ht, hv, hu, mul_inv_cancel]
  refine ⟨fun g => ⟨t g * (v g * u g)⁻¹, hb g⟩, fun g h => ?_⟩
  have hcmem : u g * u h * (u (g * h))⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hu, hu, hu, map_mul, mul_inv_cancel]
  exact key (t g * (v g * u g)⁻¹) (t h * (v h * u h)⁻¹) (t (g * h) * (v (g * h) * u (g * h))⁻¹)
    (v g) (v h) (v (g * h)) (u g) (u h) (u (g * h)) (t g) (t h) (t (g * h))
    (fun x => hcen ⟨_, hb h⟩ x) (fun x => hcen ⟨_, hb (g * h)⟩ x)
    (fun x => hcen ⟨_, hcmem⟩ x) (by group) (by group) (by group)

end OMA.Sol394958

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := OMA.Sol394958.sol
