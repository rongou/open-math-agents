import OMAStatements.S_mo_319440
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_319440.main := by
  intro A V _ _ _ _ g sym d b da ds dp dm ba sk bs
  have ba' : ∀ x y z, b x (y+z) = b x y + b x z := by
    intro x y z; rw [sk, ba, neg_add, ← sk x y, ← sk x z]
  have bs' : ∀ (f : A) x y, b x (f • y) = f • b x y + d x f • y := by
    intro f x y; rw [sk, bs, neg_sub, sk y x, smul_neg, sub_neg_eq_add, add_comm]
  let t : A := algebraMap ℂ A (2⁻¹)
  have ht : t+t=1 := by unfold t; rw [← map_add]; norm_num
  let K := fun x y z : V => t * (d x (g y z) + d y (g z x) - d z (g x y) + g (b x y) z - g (b y z) x + g (b z x) y)
  have K3 : ∀ x y z w, K x y (z+w) = K x y z + K x y w := by
    intros; simp [K, ba, ba', da, dp]; ring
  have S3 : ∀ (f : A) x y z, K x y (f • z) = f * K x y z := by
    intros; simp [K, bs, bs', ds, smul_eq_mul, dm, sym]; ring
  let L (x y : V) : Module.Dual A V := { toFun := K x y, map_add' := K3 x y, map_smul' := fun f z => S3 f x y z }
  let C := fun x y => g.symm (L x y)
  have ev : ∀ x y z, g (C x y) z = K x y z := by intros; simp [C,L]
  have extg {x y : V} (h : ∀ z, g x z = g y z) : x=y := g.injective (LinearMap.ext h)
  have tor : ∀ x y, C x y - C y x = b x y := by
    intro x y; apply extg; intro z; simp [ev,K,sk y x,sk z y,sk x z,sym]; linear_combination (g z (b x y)) * ht
  have met : ∀ x y z, d x (g y z) = g (C x y) z + g y (C x z) := by
    intro x y z; rw [sym y (C x z),ev,ev]; simp [K,sk y x,sk z y,sk x z,sym]; linear_combination -(d x (g y z)) * ht
  refine ⟨C, ⟨?_, ?_, ?_, ?_, tor, met⟩, ?_⟩
  · intros; apply extg; intro w; simp [ev,K,ba,ba',da,dp]; ring
  · intro f x y; apply extg; intro w; simp [ev,K,bs,bs',ds,smul_eq_mul,dm,sym]; ring
  · intros; apply extg; intro w; simp [ev,K,ba,ba',da,dp]; ring
  · intro f x y; apply extg; intro w; simp [ev,K,bs,bs',ds,smul_eq_mul,dm,sym]; linear_combination (d x f * g y w) * ht
  · intro D h; obtain ⟨_,_,_,_,T,M⟩ := h; funext x y; apply extg; intro z; rw [ev]; unfold K
    have H (u v w : V) : g (b u v) w = g (D u v) w - g (D v u) w := by rw [← T]; simp
    rw [M,M,M,H,H,H,sym y (D x z), sym z (D y x), sym x (D z y)]; linear_combination -(g (D x y) z) * ht
