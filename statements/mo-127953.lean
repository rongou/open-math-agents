import Mathlib

/-!
# Integral conjugacy inside a rational class
https://mathoverflow.net/questions/127953

Take H = G(F) and K = G(O) as a subgroup of H. No further property
of these groups is needed. Use discrete infinite cyclic cohomology,
with n acting by conjugation by g^n on both coefficient groups.
H¹ is a pointed set in general. The transporter between two integral
representatives of one integral class is a right torsor under the
integral centralizer of the first representative.
-/

namespace OMA.S_mo_127953

variable {A : Type*} [Group A]

/-- Simultaneous conjugacy of indexed families, in intertwiner form. -/
def orbit {X : Type*} (f : X → ℤ → A) : Setoid X where
  r x y := ∃ k : A, ∀ n, k * f x n = f y n * k
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp⟩
    · rintro x y ⟨k,h⟩
      refine ⟨k⁻¹, fun n => ?_⟩
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    · rintro x y z ⟨k,h⟩ ⟨l,j⟩
      exact ⟨l*k, fun n => by rw [mul_assoc, h, ← mul_assoc, j, mul_assoc]⟩

/-- Crossed homomorphisms for the inner action. -/
def Coc (g : A) := {a : ℤ → A // ∀ m n,
  a (m+n) = a m * (g^m * a n * (g^m)⁻¹)}

/-- The orbit equation is k a(n) = b(n) (g^n k g^(-n)),
i.e. change of cocycle by a zero-cochain. -/
abbrev cohom (g : A) := orbit (fun (a : Coc g) n => a.val n * g^n)

abbrev HOne (g : A) := Quotient (cohom g)

def neutral (g : A) : HOne g :=
  Quotient.mk _ (⟨fun _ => 1, by simp⟩ : Coc g)

variable {H : Type*} [Group H] (K : Subgroup H) (g : K)

def extendCoc (a : Coc g) : Coc (g : H) :=
  ⟨fun n => (a.val n : H), fun m n => by
    simpa using congrArg K.subtype (a.property m n)⟩

def comparison : HOne g → HOne (g : H) :=
  Quotient.map (extendCoc K g) (by
    rintro a b ⟨k,h⟩
    refine ⟨(k : H), fun n => ?_⟩
    change (k : H) * ((a.val n : H) * (g : H)^n) =
      (b.val n : H) * (g : H)^n * k
    simpa using congrArg K.subtype (h n))

abbrev KernelSet := {c : HOne g // comparison K g c = neutral (g : H)}

abbrev Integral := {x : K // ∃ t : H, t * (x : H) = (g : H) * t}

abbrev integralRel := orbit (fun (x : Integral K g) (_ : ℤ) => x.val)

abbrev Classes := Quotient (integralRel K g)

theorem main :
    ∀ {H : Type*} [Group H] (K : Subgroup H) (g : K),
    (∃ e : Classes K g ≃ KernelSet K g,
      ∀ x : Integral K g, ∃ a : Coc g,
        (∀ n : ℤ, a.val n = x.val^n * (g^n)⁻¹) ∧
        (e (Quotient.mk _ x)).val = Quotient.mk _ a) ∧
    (∀ x y : Integral K g, (Quotient.mk (integralRel K g) x = Quotient.mk _ y) ↔
      (∃ k : K, k * x.val = y.val * k) ∧
      ∀ k l : K, k * x.val = y.val * k → l * x.val = y.val * l →
        ∃! c : K, c * x.val = x.val * c ∧ k * c = l) := by sorry

end OMA.S_mo_127953
