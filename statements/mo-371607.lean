import Mathlib

/-! # Amitsur cohomology and limits
https://mathoverflow.net/questions/371607

In the Galois formulation, a sufficient condition for surjectivity is a tower
with surjective transition maps on geometric points. -/
namespace OMA.S_mo_371607

abbrev Act (Γ G : Type*) [Group Γ] [Group G] := Γ →* MulAut G

abbrev Z {Γ G : Type*} [Group Γ] [Group G] (a : Act Γ G) :=
  {z : Γ → G // ∀ s t, z (s*t) = z s * a s (z t)}

def rel {Γ G : Type*} [Group Γ] [Group G] (a : Act Γ G) : Setoid (Z a) where
  r x y := ∃ b : G, ∀ s, y.1 s = b⁻¹ * x.1 s * a s b
  iseqv := by
    constructor
    · intro x; exact ⟨1, by simp⟩
    · rintro x y ⟨b,h⟩; refine ⟨b⁻¹, fun s => ?_⟩; rw [h, map_inv]; group
    · rintro x y z ⟨b,h⟩ ⟨c,k⟩; refine ⟨b*c, fun s => ?_⟩; rw [k,h,map_mul]; group

abbrev H {Γ G : Type*} [Group Γ] [Group G] (a : Act Γ G) := Quotient (rel a)

variable {Γ : Type*} [Group Γ] {G : ℕ → Type*} [∀ i, Group (G i)]
variable (a : ∀ i, Act Γ (G i)) (f : ∀ i, G (i+1) →* G i)
variable (e : ∀ i s x, f i (a (i+1) s x) = a i s (f i x))

def downZ (i : ℕ) (x : Z (a (i+1))) : Z (a i) :=
  ⟨fun s => f i (x.1 s), by intro s t; dsimp; rw [x.2 s t, map_mul, e]⟩

def downH (i : ℕ) : H (a (i+1)) → H (a i) :=
  Quotient.lift (fun x => Quotient.mk _ (downZ a f e i x)) (by
    rintro x y ⟨b,h⟩; apply Quotient.sound; refine ⟨f i b, fun s => ?_⟩
    change f i (y.1 s) = (f i b)⁻¹ * f i (x.1 s) * a i s (f i b)
    rw [h,map_mul,map_mul,map_inv,e])

def limG : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i, f i (x (i+1)) = x i}
  one_mem' := by intro i; exact map_one _
  mul_mem' := by intro x y h k i; exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (h i) (k i))
  inv_mem' := by intro x h i; exact (map_inv _ _).trans (congrArg Inv.inv (h i))

/-- Every compatible family of classes lifts to a crossed homomorphism into
 the inverse limit, expressed by its coordinate cocycle identities. -/
theorem main : ∀ {Γ : Type*} [Group Γ] {G : ℕ → Type*} [∀ i, Group (G i)]
    (a : ∀ i, Act Γ (G i)) (f : ∀ i, G (i+1) →* G i)
    (e : ∀ i s x, f i (a (i+1) s x) = a i s (f i x)),
    (∀ i, Function.Surjective (f i)) → ∀ q : ∀ i, H (a i),
    (∀ i, downH a f e i (q (i+1)) = q i) →
    ∃ z : Γ → limG f, ∃ h : ∀ i s t, (z (s*t)).1 i = (z s).1 i * a i s ((z t).1 i),
      ∀ i, Quotient.mk (rel (a i)) ⟨fun s => (z s).1 i, h i⟩ = q i := by sorry

end OMA.S_mo_371607
