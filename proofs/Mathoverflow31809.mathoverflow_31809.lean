import FormalConjectures.Mathoverflow.«31809»
import Mathlib

/-!
# Proof of Mathoverflow 31809
-/

namespace OMA.MO31809
noncomputable section

open CategoryTheory Limits

abbrev Õ := ZMod 2
abbrev ë := AddCommGroup
abbrev Ö := Module
abbrev ī := IsScalarTower
abbrev 𝓖 := Module.Projective
abbrev ϰ := Fintype
abbrev 𝓲 := FiniteDimensional
abbrev 𝔚 := Submodule
abbrev 𝓱 := DecidableEq
abbrev Ἷ {α β : Sort*} (f : α → β) := Function.Injective f
abbrev ὁ {α β : Sort*} (f : α → β) := Function.Surjective f
abbrev ἐ {C : Type*} [CategoryStruct C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z := CategoryStruct.comp f g
abbrev 𝒢 {α : Type*} := @ULift.up α
abbrev 𝔷 {α : Type*} {p : α → Prop} (x : Subtype p) : α := x.1
abbrev Ϥ := List.finRange
lemma Ũ {n : ℕ} (i : Fin n) : i ∈ Ϥ n := List.mem_finRange i
lemma 𝔴 {R M : Type*} [Semiring R] [AddCommMonoid M] [Ö R M] [Finite M] : Module.Finite R M := Module.Finite.of_finite
lemma Ă {α β : Sort*} (f : α → β) {a b : α} (h : a = b) : f a = f b := congrArg f h
lemma Ϡ {α β : Type*} {a b : α × β} (c : a.1 = b.1) (d : a.2 = b.2) : a = b := Prod.ext c d
lemma ῗ {α : Type*} {p : α → Prop} {a b : Subtype p} (h : a.1 = b.1) : a = b := Subtype.ext h
lemma ἀ {α : Type*} {l : List α} {p : α → Bool} (h : l.all p = true) (x : α) (a : x ∈ l) : p x = true := List.all_eq_true.mp h x a
lemma ᾧ {α : Type*} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b := beq_iff_eq.mp h

section
variable {R S M M₁ M₂ M₃ M₄ N P ι γ β : Type*}
  [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄]
  [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid β]
  [Ö R M] [Ö R M₁] [Ö R M₂] [Ö R M₃] [Ö R M₄] [Ö R N] [Ö R P] [Ö R β] [Ö S M₂] [SMulCommClass R S M₂]
abbrev Ť : M →ₗ[R] M := LinearMap.id
abbrev ź (e : M ≃ₗ[R] N) : M →ₗ[R] N := e.toLinearMap
lemma á {f g : M₁ →ₗ[R] M₂} (h : f = g) (x : M₁) : f x = g x := LinearMap.congr_fun h x
lemma Ô {f g : M₁ →ₗ[R] M₂} (h : ∀ x, f x = g x) : f = g := LinearMap.ext h
lemma ı {s₁ s₂ : Finset ι} {f g : ι → β} (h : s₁ = s₂) (a : ∀ x ∈ s₂, f x = g x) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, g x := Finset.sum_congr h a
lemma ŭ {s : Finset ι} {f : ι → β} (a : ι) (h₀ : ∀ b ∈ s, b ≠ a → f b = 0) (h₁ : a ∉ s → f a = 0) : ∑ x ∈ s, f x = f a := Finset.sum_eq_single a h₀ h₁
lemma Ὦ {s : Finset ι} {f : ι → β} (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero h
lemma Ἢ {s : Finset ι} {f g : ι → β} : ∑ x ∈ s, (f x + g x) = (∑ x ∈ s, f x) + ∑ x ∈ s, g x := Finset.sum_add_distrib
lemma ᾴ {s : Finset ι} {t : Finset γ} {f : ι → γ → β} : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := Finset.sum_comm
lemma ῠ {s : Finset ι} {f : ι → β} {r : R} : r • ∑ x ∈ s, f x = ∑ x ∈ s, r • f x := Finset.smul_sum
lemma 𝔧 {s : Finset ι} {f : ι → R} {b : β} : (∑ x ∈ s, f x) • b = ∑ x ∈ s, f x • b := Finset.sum_smul
lemma Ň (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) (x : M₁) : (f ∘ₗ g) x = f (g x) := rfl
lemma ĥ (h : M₃ →ₗ[R] M₄) (g : M₂ →ₗ[R] M₃) (f : M₁ →ₗ[R] M₂) : (h ∘ₗ g) ∘ₗ f = h ∘ₗ g ∘ₗ f := rfl
lemma Ŧ (f g : M₁ →ₗ[R] M₂) (x : M₁) : (f + g) x = f x + g x := rfl
lemma Γ (c : S) (f : M₁ →ₗ[R] M₂) (x : M₁) : (c • f) x = c • f x := rfl
lemma ἲ (x : M₁) : (0 : M₁ →ₗ[R] M₂) x = 0 := rfl
lemma Ἆ (x : M) : (Ť : M →ₗ[R] M) x = x := rfl
lemma Ὂ (s : Finset ι) (f : ι → M₁ →ₗ[R] M₂) (x : M₁) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := LinearMap.sum_apply ..
lemma ň {f : M₁ →ₗ[R] M₂} {x : M₁} : x ∈ f.ker ↔ f x = 0 := LinearMap.mem_ker
lemma ώ {f : M₁ →ₗ[R] M₂} {y : M₂} : y ∈ f.range ↔ ∃ x, f x = y := LinearMap.mem_range
lemma ὥ (f : M₁ →ₗ[R] M₂) (x : M₁) : f x ∈ f.range := ⟨x, rfl⟩
lemma 𝔭 (f : M₂ →ₗ[R] M₃) (g h : M₁ →ₗ[R] M₂) : f ∘ₗ (g + h) = f ∘ₗ g + f ∘ₗ h := LinearMap.comp_add ..
lemma 𝔽 (f g : M₂ →ₗ[R] M₃) (h : M₁ →ₗ[R] M₂) : (f + g) ∘ₗ h = f ∘ₗ h + g ∘ₗ h := LinearMap.add_comp ..
lemma 𝕍 (f : M₂ →ₗ[R] M₃) : f ∘ₗ (0 : M₁ →ₗ[R] M₂) = 0 := LinearMap.comp_zero f
lemma 𝕁 (f : M₁ →ₗ[R] M₂) : (0 : M₂ →ₗ[R] M₃) ∘ₗ f = 0 := LinearMap.zero_comp f
lemma 𝕨 (f : M₁ →ₗ[R] M₂) : f ∘ₗ Ť = f := rfl
lemma 𝔾 (f : M₁ →ₗ[R] M₂) : Ť ∘ₗ f = f := rfl
lemma 𝔎 [𝓖 R P] (f : M →ₗ[R] N) (g : P →ₗ[R] N) (a : ὁ f) : ∃ h : P →ₗ[R] M, f ∘ₗ h = g := Module.projective_lifting_property f g a
lemma 𝓯 (f : M →ₗ[R] N) : ὁ f.rangeRestrict := LinearMap.surjective_rangeRestrict f
lemma 𝕠 (f : M →ₗ[R] N) : f.rangeRestrict.ker = f.ker := LinearMap.ker_rangeRestrict f
lemma ῥ (e : M ≃ₗ[R] N) (x : M) : ź e x = e x := rfl
lemma 𝓂 (e : M ≃ₗ[R] N) (x : M) : e.symm (e x) = x := e.symm_apply_apply x
lemma 𝕣 (S : 𝔚 R M) : Ἷ S.subtype := Submodule.injective_subtype S
lemma Ό (f : Fin 7 → β) : ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := Fin.sum_univ_seven f
lemma 𝔐 {f : M₂ →ₗ[R] M₃} {g : M₁ →ₗ[R] M₂} {h : M₁ →ₗ[R] M₃} (e : f ∘ₗ g = h) (x : M₁) : f (g x) = h x := á e x
lemma ύ {f : M₂ →ₗ[R] M₃} {g : M₁ →ₗ[R] M₂} (e : f ∘ₗ g = 0) (x : M₁) : f (g x) = 0 := á e x
lemma Ἠ {f : M₂ →ₗ[R] M₃} {g : M₁ →ₗ[R] M₂} {a : M₄ →ₗ[R] M₃} {b : M₁ →ₗ[R] M₄} (e : f ∘ₗ g = a ∘ₗ b) (x : M₁) : f (g x) = a (b x) := á e x
lemma ἵ {x : M} : x + 0 = x := add_zero x
lemma ὖ {x : M} : 0 + x = x := zero_add x
lemma 𝓢 {x y z : M} : x + y + z = x + (y + z) := add_assoc x y z
lemma ᾲ {r : R} : r • (0 : M) = 0 := smul_zero r
lemma 𝓰 {x : M} : (0 : R) • x = 0 := zero_smul R x
lemma 𝔟 {x : M} : (1 : R) • x = x := one_smul R x
lemma 𝔲 {r : R} {x y : M} : r • (x + y) = r • x + r • y := smul_add r x y
lemma 𝔸 {r s : R} {x : M} : (r + s) • x = r • x + s • x := add_smul r s x
lemma 𝒹 {r s : R} {x : M} : (r * s) • x = r • s • x := mul_smul r s x
end

section
variable {R M M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁] [ë M₂] [ë M₃] [Ö R M₁] [Ö R M₂] [Ö R M₃]
lemma Ź (f g : M₁ →ₗ[R] M₂) (x : M₁) : (f - g) x = f x - g x := rfl
lemma 𝓁 (f : M₂ →ₗ[R] M₃) (g h : M₁ →ₗ[R] M₂) : f ∘ₗ (g - h) = f ∘ₗ g - f ∘ₗ h := LinearMap.comp_sub ..
lemma 𝔀 (f g : M₂ →ₗ[R] M₃) (h : M₁ →ₗ[R] M₂) : (f - g) ∘ₗ h = f ∘ₗ h - g ∘ₗ h := LinearMap.sub_comp ..
lemma 𝓍 {x : M₂} : x - x = 0 := sub_self x
lemma 𝔨 {ι : Type*} {s : Finset ι} {f g : ι → M₂} : ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by rw [Finset.sum_sub_distrib]
end

section
variable {R M : Type*} [Ring R] [ë M] [Ö R M]
lemma 𝕗 (S : 𝔚 R M) : ὁ S.mkQ := Submodule.mkQ_surjective S
lemma 𝕓 (S : 𝔚 R M) {x : M} : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
end

lemma Ÿ {F A B : Type*} [Add A] [Add B] [FunLike F A B] [AddHomClass F A B] (f : F) (a b : A) : f (a + b) = f a + f b := map_add f a b
lemma ū {F A B : Type*} [Zero A] [Zero B] [FunLike F A B] [ZeroHomClass F A B] (f : F) : f 0 = 0 := map_zero f
lemma Ε {F M A B : Type*} [SMul M A] [SMul M B] [FunLike F A B] [MulActionHomClass F M A B] (f : F) (c : M) (x : A) : f (c • x) = c • f x := map_smul f c x
lemma Ἴ {F A B : Type*} [AddGroup A] [AddGroup B] [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (a b : A) : f (a - b) = f a - f b := map_sub f a b
lemma ᾦ {F A B ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (g : ι → A) (s : Finset ι) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s
lemma 𝔵 {F A B : Type*} [Mul A] [Mul B] [FunLike F A B] [MulHomClass F A B] (f : F) (a b : A) : f (a * b) = f a * f b := map_mul f a b
lemma Ω {α : Sort*} {β : α → Sort*} {f g : ∀ x, β x} (h : ∀ x, f x = g x) : f = g := funext h
lemma 𝕔 {M N α : Type*} [SMul M α] [SMul N α] [SMulCommClass M N α] (m : M) (n : N) (a : α) : m • n • a = n • m • a := smul_comm m n a
lemma 𝓋 {M N α : Type*} [SMul M N] [SMul N α] [SMul M α] [ī M N α] (m : M) (n : N) (a : α) : (m • n) • a = m • n • a := smul_assoc m n a
lemma 𝓌 {G : Type*} [AddGroup G] {a b : G} : a - b = 0 ↔ a = b := sub_eq_zero
lemma 𝔗 {G : Type*} [SubNegMonoid G] (a b : G) : a - b = a + -b := sub_eq_add_neg a b
lemma 𝕞 {α : Sort*} {β : α → Sort*} {f g : ∀ x, β x} (h : f = g) (a : α) : f a = g a := congrFun h a
lemma 𝕧 {α : Type*} [NonAssocSemiring α] (x : α) : RingHom.id α x = x := rfl
lemma 𝕌 {F G H : Type*} [AddGroup G] [AddGroup H] [FunLike F G H] [AddMonoidHomClass F G H] (f : F) : Ἷ f ↔ ∀ a, f a = 0 → a = 0 := injective_iff_map_eq_zero f
abbrev 𝔩 {α : Type*} [ϰ α] : Finset α := Finset.univ
abbrev ξ := Type
abbrev Ὰ := AddCommMonoid
abbrev 𝔘 := Subsingleton
lemma 𝕊 {n : ℕ} {a b : Fin n} (h : a.1 = b.1) : a = b := Fin.ext h
lemma 𝓎 {G : Type*} [AddGroup G] {a : G} : a - 0 = a := sub_zero a
lemma 𝔙 {G : Type*} [AddGroup G] {a : G} : 0 - a = -a := zero_sub a
lemma 𝕎 {M : Type*} [MulOneClass M] {a : M} : a * 1 = a := mul_one a
lemma 𝕙 {M : Type*} [MulOneClass M] {a : M} : 1 * a = a := one_mul a
lemma 𝓛 {M : Type*} [MulZeroClass M] {a : M} : a * 0 = 0 := mul_zero a
lemma 𝓡 {M : Type*} [MulZeroClass M] {a : M} : 0 * a = 0 := zero_mul a
lemma 𝕦 {M : Type*} [CommMagma M] {a b : M} : a * b = b * a := mul_comm a b
lemma 𝕬 {M : Type*} [AddCommMagma M] {a b : M} : a + b = b + a := add_comm a b
lemma 𝒶 {M : Type*} [Semigroup M] {a b c : M} : a * b * c = a * (b * c) := mul_assoc a b c
lemma ᾱ {M : Type*} [Mul M] {a b : M} : a • b = a * b := smul_eq_mul a b
lemma 𝕫 {a b : Õ} : a + b = 0 ↔ a = b := CharTwo.add_eq_zero
lemma 𝕡 {R M₁ M₂ : Type*} [Semiring R] [Ὰ M₁] [Ὰ M₂] [Ö R M₁] [Ö R M₂] {f g : M₁ →ₗ[R] M₂} : f = g ↔ ∀ x, f x = g x := LinearMap.ext_iff
lemma 𝒳 {α β : Type*} [Ὰ β] {a : α} {s : Finset α} {f : α → β} (h : a ∉ s) : ∑ x ∈ s.cons a h, f x = f a + ∑ x ∈ s, f x := Finset.sum_cons h
lemma 𝕪 {R M : Type*} [Ring R] [ë M] [Ö R M] {r s : R} {x : M} : (r - s) • x = r • x - s • x := sub_smul r s x
lemma 𝕭 {G : Type*} [AddGroup G] {a : G} : -a + a = 0 := neg_add_cancel a
lemma 𝕤 {R M : Type*} [Monoid R] [ë M] [DistribMulAction R M] {r : R} {x : M} : r • (-x) = -(r • x) := smul_neg r x
lemma 𝕥 {R M : Type*} [Monoid R] [ë M] [DistribMulAction R M] {r : R} {x y : M} : r • (x - y) = r • x - r • y := smul_sub r x y
lemma 𝕩 {G : Type*} [InvolutiveNeg G] {a : G} : -(-a) = a := neg_neg a
lemma 𝓼 {ι R : Type*} [NonUnitalNonAssocSemiring R] {s : Finset ι} {f : ι → R} {a : R} : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := Finset.mul_sum s f a
lemma 𝕋 {ι R : Type*} [NonUnitalNonAssocSemiring R] {s : Finset ι} {f : ι → R} {a : R} : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := Finset.sum_mul s f a
lemma 𝔓 {R P M : Type*} [Semiring R] [Ὰ P] [Ὰ M] [Ö R P] [Ö R M] [𝓖 R M] (i : P →ₗ[R] M) (s : M →ₗ[R] P) (h : s ∘ₗ i = Ť) : 𝓖 R P := Module.Projective.of_split i s h
lemma 𝔹 {K V W : Type*} [DivisionRing K] [ë V] [Ö K V] [ë W] [Ö K W] [𝓲 K V] (f : V →ₗ[K] W) : Module.finrank K f.range + Module.finrank K f.ker = Module.finrank K V := LinearMap.finrank_range_add_finrank_ker f
abbrev 𝕀 (R M₁ M₂ : Type*) [Semiring R] [Ὰ M₁] [Ὰ M₂] [Ö R M₁] [Ö R M₂] := LinearMap.inl R M₁ M₂
abbrev 𝕢 (R M₁ M₂ : Type*) [Semiring R] [Ὰ M₁] [Ὰ M₂] [Ö R M₁] [Ö R M₂] := LinearMap.inr R M₁ M₂
abbrev 𝕒 (R M₁ M₂ : Type*) [Semiring R] [Ὰ M₁] [Ὰ M₂] [Ö R M₁] [Ö R M₂] := LinearMap.fst R M₁ M₂
abbrev 𝔁 (R M₁ M₂ : Type*) [Semiring R] [Ὰ M₁] [Ὰ M₂] [Ö R M₁] [Ö R M₂] := LinearMap.snd R M₁ M₂
def ᾓ {R M N : Type*} [Semiring R] [Ὰ M] [Ὰ N] [Ö R M] [Ö R N] (f : M → N) (a : ∀ x y, f (x + y) = f x + f y) (s : ∀ (r : R) x, f (r • x) = r • f x) : M →ₗ[R] N := ⟨⟨f, a⟩, s⟩

section

def Ĭ (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let i := t.1.1
  let j := t.2.1.1
  let s := t.2.2.1
  (j ≤ i + s) && (s < j + 1) && (s + i < 5)

abbrev B := { t : Fin 5 × Fin 5 × Fin 5 // Ĭ t = true }

lemma ϔ (t : Fin 5 × Fin 5 × Fin 5) :
    Ĭ t = true ↔
      t.2.1.1 ≤ t.1.1 + t.2.2.1 ∧ t.2.2.1 < t.2.1.1 + 1 ∧ t.2.2.1 + t.1.1 < 5 := by
  simp [Ĭ, Bool.and_eq_true, and_assoc]

lemma Ż (u : B) :
    u.1.2.1.1 ≤ u.1.1.1 + u.1.2.2.1 ∧
    u.1.2.2.1 < u.1.2.1.1 + 1 ∧
    u.1.2.2.1 + u.1.1.1 < 5 :=
  (ϔ u.1).mp u.property

def ß (u v : B) : Option B :=
  if v.1.2.1 = u.1.1 then
    let s := u.1.2.2.1 + v.1.2.2.1
    if hs : s < 5 then
      let t : Fin 5 × Fin 5 × Fin 5 := (v.1.1, u.1.2.1, ⟨s, hs⟩)
      if hv : Ĭ t = true then some ⟨t, hv⟩ else none
    else none
  else none

def Û (i : Fin 5) : B :=
  ⟨(i, i, ⟨0, by omega⟩), by rw [ϔ]; dsimp; omega⟩

def ķ (u : B) : B :=
  ⟨(⟨4 - u.1.1.1, by omega⟩, ⟨4 - u.1.2.1.1, by omega⟩,
    ⟨u.1.2.2.1 + u.1.1.1 - u.1.2.1.1, by have := Ż u; omega⟩), by
    rw [ϔ]; dsimp; have := Ż u; omega⟩

def ĉ (u : B) : B :=
  ⟨(⟨4 - u.1.2.1.1, by omega⟩, u.1.1,
    ⟨u.1.2.1.1 - u.1.2.2.1, by have := Ż u; omega⟩), by
    rw [ϔ]; dsimp; have := Ż u; omega⟩

def Ϙ (u : B) : Bool :=
  (u.1.1.1 + u.1.2.1.1 == 4) && (u.1.2.2.1 == u.1.2.1.1)

def Ϛ : Option B → Bool
  | some u => Ϙ u
  | none => false

lemma ħ (u v w : B) :
    ß u v = some w ↔
      v.1.2.1 = u.1.1 ∧ w.1.1 = v.1.1 ∧ w.1.2.1 = u.1.2.1 ∧
      w.1.2.2.1 = u.1.2.2.1 + v.1.2.2.1 := by
  unfold ß
  constructor
  · intro h
    by_cases c : v.1.2.1 = u.1.1
    · rw [if_pos c] at h
      by_cases a : u.1.2.2.1 + v.1.2.2.1 < 5
      · rw [dif_pos a] at h
        by_cases d : Ĭ (v.1.1, u.1.2.1, ⟨u.1.2.2.1 + v.1.2.2.1, a⟩) = true
        · rw [dif_pos d] at h
          have b := Option.some.inj h
          refine ⟨c, ?_, ?_, ?_⟩
          · exact (Ă (λ z : B => z.1.1) b).symm
          · exact (Ă (λ z : B => z.1.2.1) b).symm
          · exact (Ă (λ z : B => z.1.2.2.1) b).symm
        · rw [dif_neg d] at h; cases h
      · rw [dif_neg a] at h; cases h
    · rw [if_neg c] at h; cases h
  · rintro ⟨c, e, i, j⟩
    have a : u.1.2.2.1 + v.1.2.2.1 < 5 := by omega
    have d : Ĭ (v.1.1, u.1.2.1, ⟨u.1.2.2.1 + v.1.2.2.1, a⟩) = true := by
      have b := Ż w
      rw [ϔ]; dsimp
      simp only [e, i, j] at b
      exact b
    rw [if_pos c, dif_pos a, dif_pos d]
    congr 1; apply ῗ; ext <;> simp [e, i, j]

def ă : List B :=
  (Ϥ 5).flatMap λ i => (Ϥ 5).flatMap λ j => (Ϥ 5).filterMap λ s =>
    if h : Ĭ (i, j, s) = true then some ⟨(i, j, s), h⟩ else none

lemma å (u : B) : u ∈ ă := by
  unfold ă; simp only [List.mem_flatMap, List.mem_filterMap, Ũ, true_and]
  exact ⟨u.1.1, u.1.2.1, u.1.2.2, by simp [u.property]⟩

lemma 𝒽 (p : B → Bool) (h : ă.all p = true) (u : B) : p u = true := ἀ h u (å u)
lemma 𝔏 (p : B → B → Bool) (h : ă.all (λ u => ă.all (p u)) = true) (u v : B) : p u v = true :=
  ἀ (ἀ h u (å u)) v (å v)
lemma 𝕖 (p : B → B → B → Bool) (h : ă.all (λ u => ă.all (λ v => ă.all (p u v))) = true) (u v w : B) : p u v w = true :=
  ἀ (ἀ (ἀ h u (å u)) v (å v)) w (å w)

lemma 𝔂 (a b c : B) : (ß a b).bind (λ d => ß d c) = (ß b c).bind (λ e => ß a e) :=
  ᾧ (𝕖 (λ a b c => (ß a b).bind (λ d => ß d c) == (ß b c).bind (λ e => ß a e)) (by decide) a b c)
lemma ē (u : B) : ķ (ķ u) = u := ᾧ (𝒽 (λ u => ķ (ķ u) == u) (by decide) u)
lemma 𝔮 (u v : B) : (ß u v).map ķ = ß (ķ u) (ķ v) :=
  ᾧ (𝔏 (λ u v => (ß u v).map ķ == ß (ķ u) (ķ v)) (by decide) u v)
lemma ᾷ (u v : B) : Ϛ (ß u v) = true ↔ v = ĉ u := by
  rw [ᾧ (𝔏 (λ u v => Ϛ (ß u v) == (v == ĉ u)) (by decide) u v), beq_iff_eq]
lemma 𝓞 (u v : B) : Ϛ (ß u v) = Ϛ (ß v (ķ u)) :=
  ᾧ (𝔏 (λ u v => Ϛ (ß u v) == Ϛ (ß v (ķ u))) (by decide) u v)
lemma ģ (u : B) : ß (Û u.1.2.1) u = some u :=
  ᾧ (𝒽 (λ u => ß (Û u.1.2.1) u == some u) (by decide) u)
lemma ŵ (u : B) : ß u (Û u.1.1) = some u :=
  ᾧ (𝒽 (λ u => ß u (Û u.1.1) == some u) (by decide) u)
lemma Ἰ (i : Fin 5) (u : B) (h : i ≠ u.1.2.1) : ß (Û i) u = none := by
  have a := ἀ (𝒽 (λ u => (Ϥ 5).all λ i => if i == u.1.2.1 then true else ß (Û i) u == none) (by decide) u) i (Ũ i)
  simp [beq_false_of_ne h] at a; exact a
lemma ϋ (i : Fin 5) (u : B) (h : i ≠ u.1.1) : ß u (Û i) = none := by
  have a := ἀ (𝒽 (λ u => (Ϥ 5).all λ i => if i == u.1.1 then true else ß u (Û i) == none) (by decide) u) i (Ũ i)
  simp [beq_false_of_ne h] at a; exact a

structure Λ where
  É : B → Õ
  deriving DecidableEq

lemma Λ.ext {a b : Λ} (h : a.É = b.É) : a = b := by cases a; cases b; congr
lemma Ἣ {a b : Λ} (h : a.É = b.É) : a = b := Λ.ext h

instance : Zero Λ := ⟨⟨0⟩⟩
instance : Add Λ := ⟨λ a b => ⟨a.É + b.É⟩⟩
instance : Neg Λ := ⟨λ a => ⟨-a.É⟩⟩
instance : Sub Λ := ⟨λ a b => ⟨a.É - b.É⟩⟩
instance : SMul Õ Λ := ⟨λ c a => ⟨c • a.É⟩⟩

@[simp] lemma 𝕕 (w : B) : (0 : Λ).É w = 0 := rfl
@[simp] lemma Κ (a b : Λ) (w : B) : (a + b).É w = a.É w + b.É w := rfl
@[simp] lemma 𝕘 (a : Λ) (w : B) : (-a).É w = -a.É w := rfl
@[simp] lemma 𝕛 (a b : Λ) (w : B) : (a - b).É w = a.É w - b.É w := rfl
@[simp] lemma ᾠ (c : Õ) (a : Λ) (w : B) : (c • a).É w = c * a.É w := rfl

instance : ë Λ where
  add_assoc a b c := by apply Ἣ; funext w; simp [𝓢]
  zero_add a := by apply Ἣ; funext w; simp
  add_zero a := by apply Ἣ; funext w; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Ἣ; funext w; exact neg_add_cancel (a.É w)
  add_comm a b := by apply Ἣ; funext w; simp [𝕬]
  sub_eq_add_neg a b := by apply Ἣ; funext w; simp [𝔗]

@[simp] lemma 𝓏 {ι : Type*} (s : Finset ι) (f : ι → Λ) (w : B) :
    (∑ i ∈ s, f i).É w = ∑ i ∈ s, (f i).É w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Κ, ih]

instance : Ö Õ Λ where
  one_smul a := by apply Ἣ; funext w; simp
  mul_smul r s a := by apply Ἣ; funext w; simp [𝒶]
  smul_zero r := by apply Ἣ; funext w; simp
  smul_add r a b := by apply Ἣ; funext w; simp [mul_add]
  add_smul r s a := by apply Ἣ; funext w; simp [add_mul]
  zero_smul a := by apply Ἣ; funext w; simp

def Ã (u : B) : Λ := ⟨λ x => if x = u then 1 else 0⟩

def ό (a b : Λ) : Λ :=
  ⟨λ w => ∑ u : B, ∑ v : B, if ß u v = some w then a.É u * b.É v else 0⟩

def ὦ : Λ := ⟨λ w => if ∃ i : Fin 5, w = Û i then 1 else 0⟩

def ᾆ {N : Type*} [ë N] [Ö Õ N] (a : Λ) (f : B → N) (w : B) : N :=
  ∑ u : B, ∑ v : B, if ß u v = some w then a.É u • f v else 0

lemma ῳ {N : Type*} [ë N] [Ö Õ N] (f : B → N) (w : B) : ᾆ ὦ f w = f w := by
  unfold ᾆ; rw [ŭ (Û w.1.2.1)]
  · rw [ŭ w]
    · simp [ὦ, ģ]
    · intro v _ a
      by_cases d : v.1.2.1 = w.1.2.1
      · rw [← d, ģ]; simp [a]
      · rw [Ἰ _ _ (Ne.symm d)]; simp
    · simp
  · intro u _ e; refine Ὦ λ v _ => ?_
    by_cases b : ∃ i : Fin 5, u = Û i
    · obtain ⟨i, rfl⟩ := b
      by_cases c : i = v.1.2.1
      · subst c; rw [ģ]; have : v ≠ w := λ h => e (by subst h; rfl); simp [this]
      · rw [Ἰ _ _ c]; simp
    · simp [ὦ, b]
  · simp

lemma ῲ {N : Type*} [ë N] [Ö Õ N] (a b : Λ) (f : B → N) (w : B) :
    ᾆ (ό a b) f w = ᾆ a (ᾆ b f) w := by
  unfold ᾆ ό
  trans (∑ u : B, ∑ v : B, ∑ z : B,
      if (ß u v).bind (λ c => ß c z) = some w then (a.É u * b.É v) • f z else 0)
  · trans (∑ x : B, ∑ z : B, ∑ u : B, ∑ v : B,
        if ß x z = some w ∧ ß u v = some x then (a.É u * b.É v) • f z else 0)
    · refine ı rfl λ x _ => ı rfl λ z _ => ?_
      split_ifs with hxz
      · simp_rw [𝔧, ite_smul, 𝓰, hxz, true_and]
      · simp [hxz]
    · rw [ᾴ]
      trans (∑ z : B, ∑ u : B, ∑ v : B, ∑ x : B,
          if ß x z = some w ∧ ß u v = some x then (a.É u * b.É v) • f z else 0)
      · refine ı rfl λ z _ => ?_; rw [ᾴ]; refine ı rfl λ u _ => ᾴ
      · rw [ᾴ]; refine ı rfl λ u _ => ?_; rw [ᾴ]
        refine ı rfl λ v _ => ı rfl λ z _ => ?_
        cases h : ß u v with
        | none => simp
        | some c => exact (ŭ c (λ x _ d => by simp [d.symm]) (by simp)).trans (by simp)
  · symm
    trans (∑ u : B, ∑ y : B, ∑ v : B, ∑ z : B,
        if ß u y = some w ∧ ß v z = some y then (a.É u * b.É v) • f z else 0)
    · refine ı rfl λ u _ => ı rfl λ y _ => ?_
      split_ifs with huy
      · simp_rw [ῠ, smul_ite, ᾲ, ← 𝒹, huy, true_and]
      · simp [huy]
    · refine ı rfl λ u _ => ?_; rw [ᾴ]; refine ı rfl λ v _ => ?_; rw [ᾴ]
      refine ı rfl λ z _ => ?_; rw [𝔂]
      cases h : ß v z with
      | none => simp
      | some vz => exact (ŭ vz (λ y _ e => by simp [e.symm]) (by simp)).trans (by simp)

lemma 𝔃 (a b c : Λ) : ό (ό a b) c = ό a (ό b c) :=
  Ἣ (Ω λ w => ῲ a b c.É w)

lemma 𝔖 (a : Λ) : ό ὦ a = a :=
  Ἣ (Ω λ w => ῳ a.É w)

lemma 𝔔 (a : Λ) : ό a ὦ = a := by
  apply Ἣ; funext w
  simp only [ό, ὦ]
  rw [ŭ w]
  · rw [ŭ (Û w.1.1)]
    · simp [ŵ]
    · intro v _ e
      by_cases b : ∃ i : Fin 5, v = Û i
      · obtain ⟨i, rfl⟩ := b
        have c : i ≠ w.1.1 := λ h => e (by subst h; rfl)
        rw [ϋ _ _ c]; simp
      · simp [b]
    · simp
  · intro u _ d
    refine Ὦ λ v _ => ?_
    by_cases b : ∃ i : Fin 5, v = Û i
    · obtain ⟨i, rfl⟩ := b
      by_cases c : i = u.1.1
      · subst c
        rw [ŵ]; simp [d]
      · rw [ϋ _ _ c]; simp
    · simp [b]
  · simp

instance : Ring Λ where
  mul := ό
  one := ὦ
  mul_assoc := 𝔃
  one_mul := 𝔖
  mul_one := 𝔔
  left_distrib a b c := by
    apply Ἣ; funext w
    change (ό a (b + c)).É w = (ό a b).É w + (ό a c).É w
    simp only [ό, Κ, mul_add, ite_add_zero, Ἢ]
  right_distrib a b c := by
    apply Ἣ; funext w
    change (ό (a + b) c).É w = (ό a c).É w + (ό b c).É w
    simp only [ό, Κ, add_mul, ite_add_zero, Ἢ]
  zero_mul a := by apply Ἣ; funext w; change (ό 0 a).É w = 0; simp [ό]
  mul_zero a := by apply Ἣ; funext w; change (ό a 0).É w = 0; simp [ό]

@[simp] lemma Ŋ (a b : Λ) (w : B) :
    (a * b).É w = ∑ u : B, ∑ v : B, if ß u v = some w then a.É u * b.É v else 0 := rfl

instance : Algebra Õ Λ :=
  Algebra.ofModule
    (λ r a b => by apply Ἣ; funext w; simp [Ŋ, 𝓼, mul_ite, 𝒶])
    (λ r a b => by
      apply Ἣ; funext w; simp only [Ŋ, ᾠ, 𝓼, mul_ite, 𝓛]
      refine ı rfl λ u _ => ı rfl λ v _ => ?_
      split_ifs <;> ring)

lemma š (a : Λ) : a = ∑ u : B, a.É u • Ã u := by
  apply Ἣ; funext w
  rw [𝓏, ŭ w]
  · simp [Ã]
  · intro x _ b; simp [Ã, b.symm]
  · simp

def ý : Λ →ₗ[Õ] Õ where
  toFun a := ∑ w : B, if Ϙ w then a.É w else 0
  map_add' a b := by simp [ite_add_zero, Ἢ]
  map_smul' c a := by simp [𝓼, mul_ite]

lemma ώ (a : Λ) (u : B) : ý (a * Ã (ĉ u)) = a.É u := by
  simp only [ý, LinearMap.coe_mk, AddHom.coe_mk, Ŋ, Ã]
  trans (∑ w : B, ∑ x : B, if Ϙ w ∧ ß x (ĉ u) = some w then a.É x else 0)
  · refine ı rfl λ w _ => ?_
    split_ifs with hs
    · refine ı rfl λ x _ => ?_
      rw [ŭ (ĉ u)]
      · simp [hs]
      · intro y _ r; simp [r]
      · simp
    · simp [hs]
  · rw [ᾴ, ŭ u]
    · have d : Ϛ (ß u (ĉ u)) = true := (ᾷ u (ĉ u)).mpr rfl
      rcases hm : ß u (ĉ u) with _ | w0
      · simp [hm, Ϛ] at d
      · simp only [hm, Ϛ] at d
        rw [ŭ w0]
        · simp [d]
        · intro w _ c; simp [Ne.symm c]
        · simp
    · intro x _ i
      refine Ὦ λ w _ => ?_
      split_ifs with h
      · exfalso
        have o : Ϛ (ß x (ĉ u)) = true := by rw [h.2]; exact h.1
        have e := (ᾷ x (ĉ u)).mp o
        have hd : Ἷ ĉ := by
          intro p q b
          have s := Ż p; have t := Ż q
          have j := Ă (λ z : B => z.1.1.1) b
          have l := Ă (λ z : B => z.1.2.1.1) b
          have m := Ă (λ z : B => z.1.2.2.1) b
          simp [ĉ] at j l m
          apply ῗ; ext <;> omega
        exact i (hd e.symm)
      · rfl
    · simp

def ą : Λ ≃+* Λ where
  toFun a := ⟨λ w => a.É (ķ w)⟩
  invFun a := ⟨λ w => a.É (ķ w)⟩
  left_inv a := by apply Ἣ; funext w; simp [ē]
  right_inv a := by apply Ἣ; funext w; simp [ē]
  map_add' a b := by apply Ἣ; funext w; rfl
  map_mul' a b := by
    apply Ἣ; funext w
    simp only [Ŋ]
    refine Equiv.sum_comp (Equiv.mk ķ ķ ē ē) _ |>.symm.trans ?_
    refine ı rfl λ u _ => ?_
    refine Equiv.sum_comp (Equiv.mk ķ ķ ē ē) _ |>.symm.trans ?_
    refine ı rfl λ v _ => ?_
    simp only [Equiv.coe_fn_mk]
    have c : ß (ķ u) (ķ v) = some (ķ w) ↔ ß u v = some w := by
      rw [← 𝔮]
      cases ß u v with
      | none => simp
      | some z =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨λ h => by simpa [ē] using Ă ķ h, λ h => by rw [h]⟩
    simp [c]

lemma ĵ (u : B) : ą (Ã u) = Ã (ķ u) := by
  apply Ἣ; funext w; simp only [ą, RingEquiv.coe_mk, Equiv.coe_fn_mk, Ã]
  exact if_congr ⟨λ h => by simpa [ē] using Ă ķ h, λ h => by rw [h, ē]⟩ rfl rfl

@[simp] lemma ü (a : Λ) : ą (ą a) = a := Ἣ (Ω λ _ => by simp [ą, ē])
@[simp] lemma 𝔯 (c : Õ) (a : Λ) : ą (c • a) = c • ą a := Ἣ (Ω λ _ => rfl)

@[simp] lemma ó {X Y : Type*} [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X]
    [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y] (f : X →ₗ[Λ] Y) (c : Õ) (x : X) :
    f (c • x) = c • f x := by
  rw [← algebraMap_smul Λ, Ε, algebraMap_smul]

def 𝓭 {X Y : Type*} [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X] [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y]
    (f : X →ₗ[Õ] Y) (b : ∀ (u : B) (x : X), f (Ã u • x) = Ã u • f x) : X →ₗ[Λ] Y :=
  ⟨⟨f, f.map_add'⟩, λ a x => by
    change f (a • x) = a • f x
    rw [š a, 𝔧, 𝔧, ᾦ]
    exact ı rfl λ u _ => by rw [𝓋, 𝓋, Ε, b]⟩

lemma ř (a b : Λ) : ý (a * b) = ý (b * ą a) := by
  have d : ∀ p q : Λ, ý (p * q) =
      ∑ u : B, ∑ v : B, if Ϛ (ß u v) then p.É u * q.É v else 0 := by
    intro p q
    simp only [ý, LinearMap.coe_mk, AddHom.coe_mk, Ŋ]
    trans (∑ w : B, ∑ u : B, ∑ v : B, if Ϙ w ∧ ß u v = some w then p.É u * q.É v else 0)
    · refine ı rfl λ w _ => ?_
      split_ifs with hs <;> simp [hs]
    · rw [ᾴ]
      refine ı rfl λ u _ => ?_
      rw [ᾴ]
      refine ı rfl λ v _ => ?_
      rcases hm : ß u v with _ | w0
      · simp [Ϛ]
      · rw [ŭ w0]
        · simp [Ϛ]; rfl
        · intro w _ c; simp [Ne.symm c]
        · simp
  rw [d a b, d b (ą a), ᾴ]
  refine ı rfl λ v _ => ?_
  refine Equiv.sum_comp (Equiv.mk ķ ķ ē ē) _ |>.symm.trans ?_
  refine ı rfl λ u _ => ?_
  simp only [Equiv.coe_fn_mk, ą, RingEquiv.coe_mk]
  rw [𝓞 (ķ u) v, ē, 𝕦]

lemma έ (c : Õ) (a b : Λ) : (c • a) * b = c • (a * b) := by
  apply Ἣ; funext w; simp [Ŋ, 𝓼, mul_ite]

lemma 𝓣 {Y : Type*} [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y] (d : Y →ₗ[Õ] Õ) :
    ∃ g : Y →ₗ[Λ] Λ, ∀ (b : Λ) (y : Y), ý (b * g y) = d (b • y) := by
  let c : Y → Λ := λ y => ⟨λ u => d (Ã (ķ (ĉ u)) • y)⟩
  have h : ∀ (b : Λ) (y : Y), ý (b * c y) = d (b • y) := by
    intro b y; conv_lhs => rw [š b]
    conv_rhs => rw [š b]
    rw [𝕋, ᾦ, 𝔧, ᾦ]
    refine ı rfl λ v _ => ?_
    rw [έ, 𝓋, Ε, Ε]
    refine Ă (b.É v • ·) ?_
    rw [ř, ĵ]
    have o := Ż v
    let j : B := ⟨(⟨4 - v.1.2.1.1, by omega⟩, v.1.1, ⟨v.1.2.1.1 - v.1.2.2.1, by omega⟩), by
      rw [ϔ]; dsimp; omega⟩
    have i : ĉ j = ķ v := by
      apply ῗ; refine Ϡ ?_ (Ϡ ?_ ?_) <;> (apply 𝕊; simp [ĉ, ķ, j]; try omega)
    rw [← i, ώ]; show d (Ã (ķ (ĉ j)) • y) = d (Ã v • y)
    rw [i, ē]
  refine ⟨⟨⟨c, λ l m => Ἣ (Ω λ u => by change d (_ • (l + m)) = _; rw [𝔲, Ÿ]; rfl)⟩,
    λ a y => Ἣ (Ω λ u => by
      have e : (a * c y).É u = ý (Ã (ķ (ĉ u)) * (a * c y)) := by
        rw [← ώ (a * c y) u, ř (Ã (ķ (ĉ u))) (a * c y), ĵ, ē]
      change (c (a • y)).É u = (a * c y).É u
      rw [e, ← 𝒶, h (Ã (ķ (ĉ u)) * a) y, 𝒹])⟩, h⟩

lemma 𝒷 {X Y : Type*} [ë X] [Ö Λ X] [ë Y] [Ö Λ Y]
    [Ö Õ X] [ī Õ Λ X] [Ö Õ Y] [ī Õ Λ Y]
    (i : X →ₗ[Λ] Y) (e : Ἷ i) (f : X →ₗ[Λ] Λ) : ∃ g : Y →ₗ[Λ] Λ, g ∘ₗ i = f := by
  classical
  obtain ⟨r, hr⟩ := (i.restrictScalars Õ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e)
  obtain ⟨g, a⟩ := 𝓣 ((ý ∘ₗ (f.restrictScalars Õ)) ∘ₗ r)
  refine ⟨g, Ô λ x => Ἣ (Ω λ u => ?_)⟩
  have b : ∀ z : X, r (i z) = z := λ z => á hr z
  have d : r (Ã (ķ (ĉ u)) • i x) = Ã (ķ (ĉ u)) • x := by rw [← Ε i, b]
  have c := a (Ã (ķ (ĉ u))) (i x)
  rw [ř (Ã (ķ (ĉ u))) (g (i x)), ĵ, ē, ώ] at c
  change (g (i x)).É u = (f x).É u
  rw [c, Ň, Ň, LinearMap.coe_restrictScalars, d, Ε f, ᾱ, ř, ĵ, ē, ώ]

def Í (i : Fin 5) : Λ := Ã (Û i)

lemma Ï (u v : B) :
    Ã u * Ã v = match ß u v with | some w => Ã w | none => 0 := by
  apply Ἣ; funext w
  simp only [Ŋ, Ã]
  rw [ŭ u]
  · rw [ŭ v]
    · cases hm : ß u v with
      | none => simp
      | some z =>
        simp only [if_true, 𝕎]
        by_cases a : z = w
        · subst a; simp
        · simp [a, Ne.symm a]
    · intro b _ hv'; simp [hv']
    · simp
  · intro u' _ hu'; exact Ὦ λ b _ => by simp [hu']
  · simp

lemma 𝔉 : (∑ i : Fin 5, Í i) = 1 := by
  apply Ἣ; funext w
  rw [𝓏]
  change (∑ i : Fin 5, (Ã (Û i)).É w) = ὦ.É w
  simp only [Ã, ὦ]
  by_cases h : ∃ i : Fin 5, w = Û i
  · obtain ⟨d, a⟩ := h
    rw [if_pos ⟨d, a⟩, ŭ d]
    · simp [a]
    · intro i _ e
      have c : w ≠ Û i := by
        rw [a]; intro b
        exact e (Ă (λ z : B => z.1.1) b).symm
      simp [c]
    · simp
  · rw [if_neg h]
    exact Ὦ λ i _ => if_neg (λ j => h ⟨i, j⟩)

instance : ϰ Λ :=
  Fintype.ofEquiv (B → Õ)
    { toFun := λ f => ⟨f⟩
      invFun := λ a => a.É
      left_inv := λ _ => rfl
      right_inv := λ _ => rfl }

lemma Ď {N : Type*} [ë N] [Ö Õ N] (x : N) : x + x = 0 := by
  have h : ((1 : Õ) + (1 : Õ)) • x = 0 := by
    have a : (1 : Õ) + (1 : Õ) = 0 := by decide
    rw [a, 𝓰]
  simpa [𝔸, 𝔟] using h

lemma ĸ {N : Type*} [ë N] [Ö Õ N] (x : N) : -x = x := by
  have h := Ď x
  exact neg_eq_of_add_eq_zero_right h

end

section

def ì (i j s : Fin 5) (h : Ĭ (i, j, s) = true) : B := ⟨(i, j, s), h⟩

def ÿ (k : Fin 8) : Fin 5 :=
  if h : k.1 < 4 then ⟨k.1 + 1, by omega⟩ else ⟨k.1 - 4, by omega⟩

def Ģ (k : Fin 8) : Fin 5 :=
  if h : k.1 < 4 then ⟨k.1, by omega⟩ else ⟨k.1 - 3, by omega⟩

def ἂ (k : Fin 8) : B :=
  if h : k.1 < 4 then
    ⟨(⟨k.1 + 1, by omega⟩, ⟨k.1, by omega⟩, ⟨0, by omega⟩), by
      rw [ϔ]; dsimp; omega⟩
  else
    ⟨(⟨k.1 - 4, by omega⟩, ⟨k.1 - 3, by omega⟩, ⟨1, by omega⟩), by
      rw [ϔ]; dsimp; omega⟩

abbrev θ := { p : Fin 8 × B // p.2.1.1 = Ģ p.1 }

def 𝔰 (l : Fin 5) : List (Fin 8 × Fin 8) :=
  match l.1 with
  | 0 => [(0, 4)]
  | 1 => [(4, 0), (1, 5)]
  | 2 => [(5, 1), (2, 6)]
  | 3 => [(6, 2), (3, 7)]
  | 4 => [(7, 3)]
  | _ => []

def Ἅ (u : B) : List (Unit × B) := [((), u)]

def ń (p : θ) : List (B × B) :=
  (match ß p.1.2 (ἂ p.1.1) with
   | some w => [(w, Û (ÿ p.1.1))]
   | none => []) ++ [(p.1.2, ἂ p.1.1)]

def Ľ (u : B) : List (θ × B) :=
  (𝔰 u.1.1).flatMap λ (k1, k2) =>
    let a : List (θ × B) :=
      match ß u (ἂ k1) with
      | some w =>
        if h : w.1.1 = Ģ k2 then [(⟨(k2, w), h⟩, Û u.1.1)] else []
      | none => []
    let b : List (θ × B) :=
      if h : u.1.1 = Ģ k1 then [(⟨(k1, u), h⟩, ἂ k2)] else []
    a ++ b

def ζ (_ : Unit) : List (B × B) :=
  [0, 1, 2, 3, 4].map λ i : Fin 5 => (Û i, Û i)

def Φ (k : Fin 8) (i j s a b c : Fin 5) (d : Ĭ (i, j, s) = true := by rfl)
    (h2 : i = Ģ k := by rfl) (h3 : Ĭ (a, b, c) = true := by rfl) : θ × B :=
  (⟨(k, ⟨(i, j, s), d⟩), h2⟩, ⟨(a, b, c), h3⟩)
def ϖ (i j s a b c : Fin 5) (d : Ĭ (i, j, s) = true := by rfl)
    (h2 : Ĭ (a, b, c) = true := by rfl) : B × B :=
  (⟨(i, j, s), d⟩, ⟨(a, b, c), h2⟩)
def Ἀ (u : B) : List (θ × B) :=
  match u.1.1.1, u.1.2.1.1, u.1.2.2.1 with
  | 0, 1, 1 => [Φ 4 1 1 0 0 0 0]
  | 0, 2, 2 => [Φ 4 1 2 1 0 0 0, Φ 5 2 2 0 0 1 1]
  | 0, 3, 3 => [Φ 4 1 3 2 0 0 0, Φ 5 2 3 1 0 1 1, Φ 6 3 3 0 0 2 2]
  | 0, 4, 4 => [Φ 4 1 4 3 0 0 0, Φ 5 2 4 2 0 1 1, Φ 6 3 4 1 0 2 2, Φ 7 4 4 0 0 3 3]
  | 1, 0, 0 => [Φ 0 0 0 0 1 1 0]
  | 1, 1, 1 => [Φ 0 0 1 1 1 1 0, Φ 4 1 1 0 1 0 0]
  | 1, 2, 1 => [Φ 5 2 2 0 1 1 0]
  | 1, 2, 2 => [Φ 0 0 2 2 1 1 0, Φ 4 1 2 1 1 0 0, Φ 5 2 2 0 1 1 1]
  | 1, 3, 2 => [Φ 5 2 3 1 1 1 0, Φ 6 3 3 0 1 2 1]
  | 1, 3, 3 => [Φ 0 0 3 3 1 1 0, Φ 4 1 3 2 1 0 0, Φ 5 2 3 1 1 1 1, Φ 6 3 3 0 1 2 2]
  | 1, 4, 3 => [Φ 5 2 4 2 1 1 0, Φ 6 3 4 1 1 2 1, Φ 7 4 4 0 1 3 2]
  | 2, 0, 0 => [Φ 0 0 0 0 2 1 0, Φ 1 1 0 0 2 2 0]
  | 2, 1, 0 => [Φ 1 1 1 0 2 2 0]
  | 2, 1, 1 => [Φ 0 0 1 1 2 1 0, Φ 1 1 1 1 2 2 0, Φ 4 1 1 0 2 0 0]
  | 2, 2, 1 => [Φ 1 1 2 1 2 2 0, Φ 5 2 2 0 2 1 0]
  | 2, 2, 2 => [Φ 0 0 2 2 2 1 0, Φ 1 1 2 2 2 2 0, Φ 4 1 2 1 2 0 0, Φ 5 2 2 0 2 1 1]
  | 2, 3, 1 => [Φ 6 3 3 0 2 2 0]
  | 2, 3, 2 => [Φ 1 1 3 2 2 2 0, Φ 5 2 3 1 2 1 0, Φ 6 3 3 0 2 2 1]
  | 2, 4, 2 => [Φ 6 3 4 1 2 2 0, Φ 7 4 4 0 2 3 1]
  | 3, 0, 0 => [Φ 0 0 0 0 3 1 0, Φ 1 1 0 0 3 2 0, Φ 2 2 0 0 3 3 0]
  | 3, 1, 0 => [Φ 1 1 1 0 3 2 0, Φ 2 2 1 0 3 3 0]
  | 3, 1, 1 => [Φ 0 0 1 1 3 1 0, Φ 1 1 1 1 3 2 0, Φ 2 2 1 1 3 3 0, Φ 4 1 1 0 3 0 0]
  | 3, 2, 0 => [Φ 2 2 2 0 3 3 0]
  | 3, 2, 1 => [Φ 1 1 2 1 3 2 0, Φ 2 2 2 1 3 3 0, Φ 5 2 2 0 3 1 0]
  | 3, 3, 1 => [Φ 2 2 3 1 3 3 0, Φ 6 3 3 0 3 2 0]
  | 3, 4, 1 => [Φ 7 4 4 0 3 3 0]
  | 4, 0, 0 => [Φ 0 0 0 0 4 1 0, Φ 1 1 0 0 4 2 0, Φ 2 2 0 0 4 3 0, Φ 3 3 0 0 4 4 0]
  | 4, 1, 0 => [Φ 1 1 1 0 4 2 0, Φ 2 2 1 0 4 3 0, Φ 3 3 1 0 4 4 0]
  | 4, 2, 0 => [Φ 2 2 2 0 4 3 0, Φ 3 3 2 0 4 4 0]
  | 4, 3, 0 => [Φ 3 3 3 0 4 4 0]
  | _, _, _ => []

def ϯ (p : θ) : List (B × B) :=
  match p.1.1.1, p.1.2.1.1.1, p.1.2.1.2.1.1, p.1.2.1.2.2.1 with
  | 0, 0, 4, 4 => [ϖ 1 4 3 1 1 0, ϖ 2 4 2 1 2 1, ϖ 3 4 1 1 3 2, ϖ 4 4 0 1 4 3]
  | 1, 1, 3, 3 => [ϖ 1 3 2 2 1 0, ϖ 2 3 1 2 2 1, ϖ 2 3 2 2 2 0, ϖ 3 3 0 2 3 2, ϖ 3 3 1 2 3 1, ϖ 4 3 0 2 4 2]
  | 1, 1, 4, 3 => [ϖ 2 4 2 2 2 0, ϖ 3 4 1 2 3 1, ϖ 4 4 0 2 4 2]
  | 2, 2, 2, 2 => [ϖ 1 2 1 3 1 0, ϖ 2 2 0 3 2 1, ϖ 2 2 1 3 2 0, ϖ 3 2 0 3 3 1, ϖ 3 2 1 3 3 0, ϖ 4 2 0 3 4 1]
  | 2, 2, 3, 2 => [ϖ 2 3 1 3 2 0, ϖ 3 3 0 3 3 1, ϖ 3 3 1 3 3 0, ϖ 4 3 0 3 4 1]
  | 2, 2, 4, 2 => [ϖ 3 4 1 3 3 0, ϖ 4 4 0 3 4 1]
  | 3, 3, 1, 1 => [ϖ 1 1 0 4 1 0, ϖ 2 1 0 4 2 0, ϖ 3 1 0 4 3 0, ϖ 4 1 0 4 4 0]
  | 3, 3, 2, 1 => [ϖ 2 2 0 4 2 0, ϖ 3 2 0 4 3 0, ϖ 4 2 0 4 4 0]
  | 3, 3, 3, 1 => [ϖ 3 3 0 4 3 0, ϖ 4 3 0 4 4 0]
  | 3, 3, 4, 1 => [ϖ 4 4 0 4 4 0]
  | 4, 1, 0, 0 => [ϖ 0 0 0 0 0 0]
  | 4, 1, 1, 1 => [ϖ 0 1 1 0 0 0]
  | 4, 1, 2, 2 => [ϖ 0 2 2 0 0 0]
  | 4, 1, 3, 3 => [ϖ 0 3 3 0 0 0]
  | 5, 2, 0, 0 => [ϖ 0 0 0 1 0 0, ϖ 1 0 0 1 1 0]
  | 5, 2, 1, 0 => [ϖ 1 1 0 1 1 0]
  | 5, 2, 1, 1 => [ϖ 0 1 1 1 0 0, ϖ 1 1 1 1 1 0]
  | 5, 2, 2, 1 => [ϖ 1 2 1 1 1 0]
  | 5, 2, 2, 2 => [ϖ 0 2 2 1 0 0, ϖ 1 2 2 1 1 0]
  | 5, 2, 3, 2 => [ϖ 1 3 2 1 1 0]
  | 6, 3, 0, 0 => [ϖ 0 0 0 2 0 0, ϖ 1 0 0 2 1 0, ϖ 2 0 0 2 2 0]
  | 6, 3, 1, 0 => [ϖ 1 1 0 2 1 0, ϖ 2 1 0 2 2 0]
  | 6, 3, 1, 1 => [ϖ 0 1 1 2 0 0, ϖ 1 1 1 2 1 0, ϖ 2 1 1 2 2 0]
  | 6, 3, 2, 0 => [ϖ 2 2 0 2 2 0]
  | 6, 3, 2, 1 => [ϖ 1 2 1 2 1 0, ϖ 2 2 1 2 2 0]
  | 6, 3, 3, 1 => [ϖ 2 3 1 2 2 0]
  | 7, 4, 0, 0 => [ϖ 0 0 0 3 0 0, ϖ 1 0 0 3 1 0, ϖ 2 0 0 3 2 0, ϖ 3 0 0 3 3 0]
  | 7, 4, 1, 0 => [ϖ 1 1 0 3 1 0, ϖ 2 1 0 3 2 0, ϖ 3 1 0 3 3 0]
  | 7, 4, 2, 0 => [ϖ 2 2 0 3 2 0, ϖ 3 2 0 3 3 0]
  | 7, 4, 3, 0 => [ϖ 3 3 0 3 3 0]
  | _, _, _, _ => []

def ὕ (u : B) : List (Unit × B) :=
  if Ϙ u then [((), Û u.1.1)] else []

def î {β : Type*} [𝓱 β] (L : List (β × B)) (y : β) (v : B) : Bool :=
  L.foldr (λ p a => if p.1 = y ∧ p.2 = v then !a else a) false

def Đ {β : Type*} [𝓱 β] (a b : List (β × B)) : Bool :=
  (a ++ b).all λ p => î a p.1 p.2 == î b p.1 p.2

lemma ἅ {β : Type*} [𝓱 β] {L : List (β × B)} {y : β} {v : B}
    (h : (y, v) ∉ L) : î L y v = false := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at h
    have b : ¬ (a.1 = y ∧ a.2 = v) := λ ⟨h1, h2⟩ => h.1 (Ϡ h1.symm h2.symm)
    simp only [î, List.foldr_cons, if_neg b]
    exact ih h.2

lemma ᾒ {β : Type*} [𝓱 β] (b c : List (β × B)) :
    Đ b c = true → ∀ y v, î b y v = î c y v := by
  intro h y v
  by_cases a : (y, v) ∈ b ++ c
  · have d := ἀ h (y, v) a
    exact ᾧ d
  · simp only [List.mem_append, not_or] at a
    rw [ἅ a.1, ἅ a.2]

def Ė {α β γ : Type*} (d : β → List (γ × B)) (c : α → List (β × B)) (x : α) :
    List (γ × B) :=
  (c x).flatMap λ a =>
    (d a.1).filterMap λ b =>
      (ß b.2 a.2).map λ w => (b.1, w)

def Ἑ : List θ :=
  (Ϥ 8).flatMap λ k =>
    ă.filterMap λ u =>
      if h : u.1.1 = Ģ k then some ⟨(k, u), h⟩ else none

lemma ἆ (p : θ) : p ∈ Ἑ := by
  unfold Ἑ
  simp only [List.mem_flatMap, List.mem_filterMap, Ũ, true_and]
  refine ⟨p.1.1, p.1.2, å p.1.2, ?_⟩
  simp [p.property]

def ŗ (_ : Unit) : List (B × B) :=
  ă.map λ u => (u, ĉ u)

lemma 𝓺 : Ἑ.all (λ p => Đ (Ė Ἅ ń p) []) = true := by
  decide

lemma 𝓨 : ă.all (λ u => Đ (Ė ń Ľ u) []) = true := by
  decide

lemma 𝓸 : Đ (Ė Ľ ŗ ()) [] = true := by
  decide

lemma 𝓻 : Đ (Ė Ἅ ζ ()) ((ζ ()).map λ p => ((), p.2)) = true := by
  decide

lemma 𝔤 :
    ă.all (λ u =>
      Đ (Ė ζ Ἅ u ++ Ė ń Ἀ u) [(u, Û u.1.1)]) = true := by
  decide

lemma 𝔥 :
    Ἑ.all (λ p =>
      Đ (Ė Ἀ ń p ++ Ė Ľ ϯ p)
        [(p, Û (ÿ p.1.1))]) = true := by
  decide

lemma 𝔦 :
    ă.all (λ u =>
      Đ (Ė ϯ Ľ u ++ Ė ŗ ὕ u)
        [(u, Û u.1.1)]) = true := by
  decide

lemma 𝓹 :
    Đ (Ė ὕ ŗ ()) ((ζ ()).map λ p => ((), p.2)) = true := by
  decide

def Ð {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    (L : List (β × B)) (y : β) (n : N) : N :=
  match L with
  | [] => 0
  | a :: tl => (if a.1 = y then Ã a.2 • n else 0) + Ð tl y n

lemma Ž {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N]
    (L : List (β × B)) (y : β) (n : N) :
    Ð L y n = ∑ v : B, if î L y v = true then Ã v • n else 0 := by
  induction L with
  | nil => simp [Ð, î]
  | cons a tl ih =>
    simp only [Ð]
    by_cases h : a.1 = y
    · rw [if_pos h, ih]
      have c : (∑ v : B, if î (a :: tl) y v = true then Ã v • n else 0) =
          (if î (a :: tl) y a.2 = true then Ã a.2 • n else 0) +
          ∑ v ∈ 𝔩.erase a.2, if î (a :: tl) y v = true then Ã v • n else 0 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a.2)).symm
      have b : (∑ v : B, if î tl y v = true then Ã v • n else 0) =
          (if î tl y a.2 = true then Ã a.2 • n else 0) +
          ∑ v ∈ 𝔩.erase a.2, if î tl y v = true then Ã v • n else 0 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a.2)).symm
      rw [c, b]
      have d : ∑ v ∈ 𝔩.erase a.2,
            (if î (a :: tl) y v = true then Ã v • n else 0) =
          ∑ v ∈ 𝔩.erase a.2,
            (if î tl y v = true then Ã v • n else 0) := by
        refine ı rfl λ v j => ?_
        have i : a.2 ≠ v := (Finset.ne_of_mem_erase j).symm
        have e : î (a :: tl) y v = î tl y v := by
          simp [î, i]
        rw [e]
      rw [d, ← 𝓢]
      refine Ă (· + _) ?_
      have e : î (a :: tl) y a.2 = !(î tl y a.2) := by
        simp [î, h]
      rw [e]
      cases î tl y a.2 with
      | false => simp
      | true => simp [Ď]
    · rw [if_neg h, ὖ, ih]
      refine ı rfl λ v _ => ?_
      have e : î (a :: tl) y v = î tl y v := by
        simp [î, h]
      rw [e]

lemma í {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N]
    {a b : List (β × B)} (h : Đ a b = true) (y : β) (n : N) :
    Ð a y n = Ð b y n := by
  rw [Ž, Ž]
  refine ı rfl λ v _ => ?_
  rw [ᾒ a b h y v]

lemma ż {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    (b c : List (β × B)) (y : β) (n : N) :
    Ð (b ++ c) y n = Ð b y n + Ð c y n := by
  induction b with
  | nil => simp [Ð]
  | cons a tl ih => simp [Ð, ih, 𝓢]

lemma ž {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    (L : List (β × B)) (y : β) : Ð L y (0 : N) = 0 := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp [Ð, ih]

lemma ϧ {β N : Type*} [𝓱 β] [ë N] [Ö Λ N]
    (L : List (β × B)) (y : β) (b c : N) :
    Ð L y (b + c) = Ð L y b + Ð L y c := by
  induction L with
  | nil => simp [Ð]
  | cons a tl ih =>
    simp only [Ð, ih]
    split_ifs
    · rw [𝔲]; abel
    · simp

lemma 𝒿 {β γ N : Type*} [ϰ β] [𝓱 β] [𝓱 γ]
    [ë N] [Ö Λ N]
    (e : β → List (γ × B)) (h : List (β × B)) (z : γ) (n : N) :
    (∑ y : β, Ð (e y) z (Ð h y n)) =
      Ð (h.flatMap λ i =>
        (e i.1).filterMap λ j => (ß j.2 i.2).map λ w => (j.1, w)) z n := by
  induction h with
  | nil =>
    simp only [Ð, List.flatMap_nil]
    exact Ὦ λ y _ => ž _ _
  | cons a tl ih =>
    simp only [List.flatMap_cons, ż, ← ih]
    have d : ∀ y : β, Ð (e y) z (Ð (a :: tl) y n) =
        (if a.1 = y then Ð (e y) z (Ã a.2 • n) else 0) +
          Ð (e y) z (Ð tl y n) := by
      intro y
      simp only [Ð]
      rw [ϧ]
      split_ifs <;> simp [ž]
    simp_rw [d, Ἢ]
    refine Ă (· + _) ?_
    rw [ŭ a.1]
    · simp only [if_true]
      clear ih d
      induction e a.1 with
      | nil => rfl
      | cons b tl2 ih2 =>
        simp only [List.filterMap_cons, Ð]
        cases hm : ß b.2 a.2 with
        | none =>
          simp only [Option.map_none]
          by_cases c : b.1 = z
          · rw [if_pos c, ← 𝒹, Ï, hm, 𝓰, ὖ]
            exact ih2
          · rw [if_neg c, ὖ]; exact ih2
        | some w =>
          simp only [Option.map_some, Ð]
          by_cases c : b.1 = z
          · rw [if_pos c, if_pos c, ← 𝒹, Ï, hm, ih2]
          · rw [if_neg c, if_neg c, ὖ, ὖ]; exact ih2
    · intro y _ l; simp [Ne.symm l]
    · simp

def Ä {α β N : Type*} [ϰ α] [𝓱 β] [ë N] [Ö Λ N]
    (K : α → List (β × B)) (f : α → N) (y : β) : N :=
  ∑ x : α, Ð (K x) y (f x)

lemma ò {α β γ N : Type*} [ϰ α] [ϰ β] [𝓱 β] [𝓱 γ]
    [ë N] [Ö Λ N]
    (c : β → List (γ × B)) (b : α → List (β × B)) (f : α → N) (z : γ) :
    Ä c (Ä b f) z = Ä (Ė c b) f z := by
  unfold Ä Ė
  have d : ∀ y : β, Ð (c y) z (∑ x : α, Ð (b x) y (f x)) =
      ∑ x : α, Ð (c y) z (Ð (b x) y (f x)) := by
    intro y
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => simp [ž]
    | cons a s ha ih => simp [ϧ, ih]
  simp_rw [d]
  rw [ᾴ]
  exact ı rfl λ x _ => 𝒿 c (b x) z (f x)

structure À (N : Type*) where
  val : N

lemma À.ext {N : Type*} {a b : À N} (h : a.1 = b.1) : a = b := by cases a; cases b; congr

namespace À

variable {N : Type*}

instance [Zero N] : Zero (À N) := ⟨⟨0⟩⟩
instance [Add N] : Add (À N) := ⟨λ x y => ⟨x.1 + y.1⟩⟩
instance [Neg N] : Neg (À N) := ⟨λ x => ⟨-x.1⟩⟩
instance [Sub N] : Sub (À N) := ⟨λ x y => ⟨x.1 - y.1⟩⟩

instance [ë N] : ë (À N) where
  add_assoc a b c := by apply À.ext; exact 𝓢
  zero_add a := by apply À.ext; exact ὖ
  add_zero a := by apply À.ext; exact ἵ
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply À.ext; exact neg_add_cancel _
  add_comm a b := by apply À.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply À.ext; exact sub_eq_add_neg _ _

instance [ë N] [Ö Õ N] : Ö Õ (À N) where
  smul c x := ⟨c • x.1⟩
  one_smul x := by apply À.ext; exact 𝔟
  mul_smul r s x := by apply À.ext; exact mul_smul _ _ _
  smul_zero r := by apply À.ext; exact ᾲ
  smul_add r x y := by apply À.ext; exact smul_add _ _ _
  add_smul r s x := by apply À.ext; exact add_smul _ _ _
  zero_smul x := by apply À.ext; exact 𝓰

instance [ë N] [Ö Λ N] : Ö Λ (À N) where
  smul a x := ⟨ą a • x.1⟩
  one_smul x := by apply À.ext; change ą 1 • x.1 = x.1; rw [map_one, 𝔟]
  mul_smul a b x := by apply À.ext; change ą (a * b) • x.1 = ą a • (ą b • x.1); rw [𝔵, 𝒹]
  smul_zero a := by apply À.ext; change ą a • (0 : N) = 0; rw [ᾲ]
  smul_add a x y := by apply À.ext; change ą a • (x.1 + y.1) = ą a • x.1 + ą a • y.1; rw [𝔲]
  add_smul a b x := by apply À.ext; change ą (a + b) • x.1 = ą a • x.1 + ą b • x.1; rw [Ÿ, 𝔸]
  zero_smul x := by apply À.ext; change ą 0 • x.1 = 0; rw [ū, 𝓰]

instance [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] :
    ī Õ Λ (À N) where
  smul_assoc c a x := by
    apply À.ext
    change ą (c • a) • x.1 = c • (ą a • x.1)
    have b : ą (c • a) = c • ą a := by apply Ἣ; funext w; simp [ą]
    rw [b, 𝓋]

instance [ϰ N] : ϰ (À N) :=
  Fintype.ofEquiv N ⟨À.mk, À.val, λ _ => rfl, λ _ => rfl⟩

def Θ [ë N] [Ö Λ N] : À (À N) ≃ₗ[Λ] N where
  toFun x := x.1.1
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change (ą (ą a) • x.1.1) = a • x.1.1
    have h : ą (ą a) = a := by apply Ἣ; funext w; simp [ą, ē]
    rw [h]

def map [ë N] [Ö Λ N] {M : Type*} [ë M] [Ö Λ M]
    (f : N →ₗ[Λ] M) : À N →ₗ[Λ] À M where
  toFun x := ⟨f x.1⟩
  map_add' x y := by apply À.ext; exact Ÿ f _ _
  map_smul' a x := by apply À.ext; exact Ε f (ą a) x.1

instance [ë N] [Ö Λ N] [𝓖 Λ N] :
    𝓖 Λ (À N) := by
  classical
  have a : ∀ {X Y : Type _} [ë X] [Ö Λ X] [ë Y] [Ö Λ Y]
      (f : X →ₗ[Λ] Y) (g : À N →ₗ[Λ] Y), ὁ f →
      ∃ h : À N →ₗ[Λ] X, f ∘ₗ h = g := by
    intro X Y _ _ _ _ f g c
    let f' : À X →ₗ[Λ] À Y := À.map f
    let g' : N →ₗ[Λ] À Y := (À.map g) ∘ₗ ź Θ.symm
    have hf' : ὁ f' := λ y =>
      let ⟨x, hx⟩ := c y.1
      ⟨⟨x⟩, by apply À.ext; exact hx⟩
    obtain ⟨h', hh'⟩ := 𝔎 f' g' hf'
    refine ⟨(Θ (N := X)).toLinearMap.comp (À.map h'), ?_⟩
    ext x
    have b := á hh' x.1
    simpa [f', g', Θ, À.map] using Ă À.val b
  exact Module.Projective.of_lifting_property a

end À
lemma Υ {M : Type*} {a b : À M} (h : a.1 = b.1) : a = b := À.ext h
abbrev Ñ {M N : Type*} [ë M] [Ö Λ M] [ë N] [Ö Λ N] (f : M →ₗ[Λ] N) : À M →ₗ[Λ] À N := À.map f
abbrev ὅ (X : Type*) [ë X] [Ö Λ X] : À (À X) →ₗ[Λ] X := ź (À.Θ (N := X))
abbrev ũ (X : Type*) [ë X] [Ö Λ X] : X →ₗ[Λ] À (À X) := ź (À.Θ (N := X)).symm

def Ἥ {X Y : Type*} [ë X] [Ö Λ X] [ë Y] [Ö Λ Y] (f : À X →ₗ[Λ] À Y) : X →ₗ[Λ] Y :=
  (ὅ (Y)).comp ((Ñ f) ∘ₗ (ũ (X)))

lemma Ἄ {ι X : Type*} [ë X] (s : Finset ι) (f : ι → À X) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => rw [𝒳, 𝒳]; exact Ă (_ + ·) ih

lemma ὶ {A B C : Type*} [ë A] [Ö Λ A] [ë B] [Ö Λ B] [ë C] [Ö Λ C]
    {ι : A →ₗ[Λ] B} {π : B →ₗ[Λ] C} (e : Ἷ ι) (hπ : ὁ π) (hex : π.ker = ι.range) :
    Ἷ (Ñ ι) ∧ ὁ (Ñ π) ∧ (Ñ π).ker = (Ñ ι).range :=
  ⟨λ _ _ h => Υ (e (Ă À.val h)),
   λ c => let ⟨b, hb⟩ := hπ c.1; ⟨⟨b⟩, Υ hb⟩,
   by ext p; simp only [ň, ώ]
      exact ⟨λ d => let ⟨a, ha⟩ := (hex ▸ Ă À.val d : p.1 ∈ ι.range); ⟨⟨a⟩, Υ ha⟩,
        λ ⟨a, ha⟩ => by rw [← ha]; exact Υ (ň.mp (hex.symm ▸ ὥ ι a.1))⟩⟩

structure Š (N : Type*) [ë N] [Ö Λ N] where
  Ę : B → N
  ě : ∀ u : B, Í u.1.1 • Ę u = Ę u

lemma Š.ext {N : Type*} [ë N] [Ö Λ N] {a b : Š N} (h : a.Ę = b.Ę) : a = b := by
  cases a; cases b; congr

structure P1 (N : Type*) [ë N] [Ö Λ N] where
  Ę : θ → N
  ě : ∀ p : θ, Í (ÿ p.1.1) • Ę p = Ę p

lemma P1.ext {N : Type*} [ë N] [Ö Λ N] {a b : P1 N} (h : a.Ę = b.Ę) : a = b := by
  cases a; cases b; congr

namespace Š

variable {N : Type*} [ë N] [Ö Λ N]

instance : Zero (Š N) := ⟨⟨λ _ => 0, λ _ => ᾲ⟩⟩
instance : Add (Š N) := ⟨λ f g => ⟨λ u => f.Ę u + g.Ę u, λ u => by rw [𝔲, f.ě, g.ě]⟩⟩
instance : Neg (Š N) := ⟨λ f => ⟨λ u => -f.Ę u, λ u => by rw [𝕤, f.ě]⟩⟩
instance : Sub (Š N) := ⟨λ f g => ⟨λ u => f.Ę u - g.Ę u, λ u => by rw [𝕥, f.ě, g.ě]⟩⟩

instance : ë (Š N) where
  add_assoc a b c := by apply Š.ext; funext u; exact 𝓢
  zero_add a := by apply Š.ext; funext u; exact ὖ
  add_zero a := by apply Š.ext; funext u; exact ἵ
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Š.ext; funext u; exact neg_add_cancel _
  add_comm a b := by apply Š.ext; funext u; exact add_comm _ _
  sub_eq_add_neg a b := by apply Š.ext; funext u; exact sub_eq_add_neg _ _

instance [Ö Õ N] [ī Õ Λ N] : Ö Õ (Š N) where
  smul c f := ⟨λ u => c • f.Ę u, λ u => by rw [𝕔, f.ě]⟩
  one_smul f := by apply Š.ext; funext u; exact 𝔟
  mul_smul r s f := by apply Š.ext; funext u; exact mul_smul _ _ _
  smul_zero r := by apply Š.ext; funext u; exact ᾲ
  smul_add r f g := by apply Š.ext; funext u; exact smul_add _ _ _
  add_smul r s f := by apply Š.ext; funext u; exact add_smul _ _ _
  zero_smul f := by apply Š.ext; funext u; exact 𝓰

def ç [Ö Õ N] (a : Λ) (f : Š N) (w : B) : N :=
  ∑ u : B, ∑ v : B, if ß u v = some w then a.É u • f.Ę v else 0

lemma Ἁ [Ö Õ N] [ī Õ Λ N] (a : Λ) (f : Š N) (w : B) :
    Í w.1.1 • ç a f w = ç a f w := by
  unfold ç; rw [ῠ]; refine ı rfl λ u _ => ?_; rw [ῠ]; refine ı rfl λ v _ => ?_
  split_ifs with h
  · rw [((ħ u v w).mp h).2.1, 𝕔, f.ě]
  · exact ᾲ

instance [Ö Õ N] [ī Õ Λ N] : Ö Λ (Š N) where
  smul a f := ⟨ç a f, Ἁ a f⟩
  one_smul f := Š.ext (Ω λ w => ῳ f.Ę w)
  mul_smul a b f := Š.ext (Ω λ w => ῲ a b f.Ę w)
  smul_zero a := Š.ext (Ω λ w => by
    change ç a 0 w = 0
    exact Ὦ λ u _ => Ὦ λ v _ => by change (if ß u v = some w then a.É u • (0 : N) else 0) = 0; simp)
  smul_add a f g := Š.ext (Ω λ w => by
    change ç a (f + g) w = ç a f w + ç a g w
    simp only [ç, ← Ἢ]; refine ı rfl λ u _ => ı rfl λ v _ => ?_
    change (if ß u v = some w then a.É u • (f.Ę v + g.Ę v) else 0) = _; split_ifs <;> simp)
  add_smul a b f := Š.ext (Ω λ w => by
    change ç (a + b) f w = ç a f w + ç b f w
    simp only [ç, ← Ἢ]; refine ı rfl λ u _ => ı rfl λ v _ => ?_; split_ifs <;> simp [𝔸])
  zero_smul f := Š.ext (Ω λ w => by
    change ç 0 f w = 0; exact Ὦ λ u _ => Ὦ λ v _ => by simp)

instance [Ö Õ N] [ī Õ Λ N] : ī Õ Λ (Š N) where
  smul_assoc c a f := Š.ext (Ω λ w => by
    change ç (c • a) f w = c • ç a f w
    simp only [ç, ᾠ, ῠ]; refine ı rfl λ u _ => ı rfl λ v _ => ?_; split_ifs <;> simp [𝒹])

instance [ϰ N] : ϰ (Š N) := by
  classical
  exact Fintype.ofEquiv { f : B → N // ∀ u : B, Í u.1.1 • f u = f u }
    { toFun := λ x => ⟨x.1, x.property⟩
      invFun := λ x => ⟨x.Ę, x.ě⟩
      left_inv := λ _ => rfl
      right_inv := λ _ => rfl }

instance [Ö Õ N] [ī Õ Λ N] [ϰ N] :
    𝓖 Λ (Š N) := by
  classical
  have : Module.Finite Õ N := 𝔴
  let b := Module.finBasis Õ N
  let d : Š N →ₗ[Λ] (Fin (Module.finrank Õ N) → Λ) :=
    (ᾓ (λ f k => ⟨λ u => (b.repr (f.Ę u)) k⟩) (λ f g => by
        funext k; apply Ἣ; funext u; change (b.repr (f.Ę u + g.Ę u)) k = (b.repr (f.Ę u)) k + (b.repr (g.Ę u)) k
        simp) (λ a f => by
        funext k; apply Ἣ; funext w
        change (b.repr (ç a f w)) k = (a * ⟨λ v => (b.repr (f.Ę v)) k⟩).É w
        simp only [ç, Ŋ, ᾦ, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine ı rfl λ u _ => ı rfl λ v _ => ?_
        split_ifs <;> simp))
  let c : (Fin (Module.finrank Õ N) → Λ) →ₗ[Λ] Š N :=
    (ᾓ (λ g =>
        ⟨λ w => ∑ k, (g k).É w • (Í w.1.1 • b k), λ w => by
          rw [ῠ]
          refine ı rfl λ k _ => ?_
          have j : ß (Û w.1.1) (Û w.1.1) = some (Û w.1.1) :=
            ģ (Û w.1.1)
          rw [𝕔, ← 𝒹, Í, Ï, j]⟩) (λ l m => by
        apply Š.ext; funext w
        change (∑ k, ((l k).É w + (m k).É w) • (Í w.1.1 • b k)) =
          (∑ k, (l k).É w • (Í w.1.1 • b k)) + (∑ k, (m k).É w • (Í w.1.1 • b k))
        rw [← Ἢ]
        refine ı rfl λ k _ => by rw [𝔸]) (λ a g => by
        apply Š.ext; funext w
        change (∑ k, (a * g k).É w • (Í w.1.1 • b k)) =
          ∑ u : B, ∑ v : B, if ß u v = some w then a.É u • (∑ k, (g k).É v • (Í v.1.1 • b k)) else 0
        simp only [Ŋ, 𝔧, ite_smul, 𝓰]
        rw [ᾴ]
        refine ı rfl λ u _ => ?_
        rw [ᾴ]
        refine ı rfl λ v _ => ?_
        split_ifs with h
        · have o : w.1.1 = v.1.1 := ((ħ u v w).mp h).2.1
          rw [o, ῠ]
          refine ı rfl λ k _ => by rw [𝒹]
        · simp))
  have e : c ∘ₗ d = Ť := by
    apply Ô; intro f; apply Š.ext; funext w
    change (∑ k, (b.repr (f.Ę w)) k • (Í w.1.1 • b k)) = f.Ę w
    have i : ∀ k, (b.repr (f.Ę w)) k • (Í w.1.1 • b k) =
        Í w.1.1 • ((b.repr (f.Ę w)) k • b k) := λ k => smul_comm _ _ _
    simp_rw [i, ← ῠ, b.sum_repr, f.ě]
  exact 𝔓 d c e

def map {M : Type*} [ë M] [Ö Λ M] [Ö Õ N] [ī Õ Λ N]
    [Ö Õ M] [ī Õ Λ M] (φ : N →ₗ[Λ] M) : Š N →ₗ[Λ] Š M where
  toFun f := ⟨λ u => φ (f.Ę u), λ u => by rw [← Ε, f.ě]⟩
  map_add' f g := by apply Š.ext; funext u; exact Ÿ φ _ _
  map_smul' a f := by
    apply Š.ext; funext w
    change φ (ç a f w) = ç a ⟨λ u => φ (f.Ę u), _⟩ w
    simp only [ç, ᾦ]
    refine ı rfl λ u _ => ı rfl λ v _ => ?_
    split_ifs with h
    · have b : φ (a.É u • f.Ę v) = a.É u • φ (f.Ę v) := by
        have _h := Ε φ (algebraMap Õ Λ (a.É u)) (f.Ę v); simp only [algebraMap_smul] at _h; exact _h
      exact b
    · exact ū φ

end Š
lemma ᾕ {M : Type*} [ë M] [Ö Λ M] {a b : Š M} (h : a.Ę = b.Ę) : a = b := Š.ext h
abbrev ś {M N : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M] [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] (f : M →ₗ[Λ] N) : Š M →ₗ[Λ] Š N := Š.map f

namespace P1

variable {N : Type*} [ë N] [Ö Λ N]

instance : Zero (P1 N) := ⟨⟨λ _ => 0, λ _ => ᾲ⟩⟩
instance : Add (P1 N) := ⟨λ f g => ⟨λ p => f.Ę p + g.Ę p, λ p => by rw [𝔲, f.ě, g.ě]⟩⟩
instance : Neg (P1 N) := ⟨λ f => ⟨λ p => -f.Ę p, λ p => by rw [𝕤, f.ě]⟩⟩
instance : Sub (P1 N) := ⟨λ f g => ⟨λ p => f.Ę p - g.Ę p, λ p => by rw [𝕥, f.ě, g.ě]⟩⟩

instance : ë (P1 N) where
  add_assoc a b c := by apply P1.ext; funext p; exact 𝓢
  zero_add a := by apply P1.ext; funext p; exact ὖ
  add_zero a := by apply P1.ext; funext p; exact ἵ
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply P1.ext; funext p; exact neg_add_cancel _
  add_comm a b := by apply P1.ext; funext p; exact add_comm _ _
  sub_eq_add_neg a b := by apply P1.ext; funext p; exact sub_eq_add_neg _ _

instance [Ö Õ N] [ī Õ Λ N] : Ö Õ (P1 N) where
  smul c f := ⟨λ p => c • f.Ę p, λ p => by rw [𝕔, f.ě]⟩
  one_smul f := by apply P1.ext; funext p; exact 𝔟
  mul_smul r s f := by apply P1.ext; funext p; exact mul_smul _ _ _
  smul_zero r := by apply P1.ext; funext p; exact ᾲ
  smul_add r f g := by apply P1.ext; funext p; exact smul_add _ _ _
  add_smul r s f := by apply P1.ext; funext p; exact add_smul _ _ _
  zero_smul f := by apply P1.ext; funext p; exact 𝓰

def ç [Ö Õ N] (a : Λ) (f : P1 N) (q : θ) : N :=
  ∑ u : B, ∑ p : θ, if p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2 then a.É u • f.Ę p else 0

lemma Ű [Ö Õ N] (a : Λ) (f : P1 N) (q : θ) :
    ç a f q = ᾆ a (λ v => if h : v.1.1 = Ģ q.1.1 then f.Ę ⟨(q.1.1, v), h⟩ else 0) q.1.2 := by
  unfold ç ᾆ; refine ı rfl λ u _ => ?_
  trans (∑ p : θ, ∑ v : B, if p.1.2 = v ∧ p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2 then a.É u • f.Ę p else 0)
  · refine ı rfl λ p _ => by
      rw [ŭ p.1.2]
      · simp
      · intro v _ b; simp [b.symm]
      · simp
  · rw [ᾴ]; refine ı rfl λ v _ => ?_
    dsimp only; by_cases b : v.1.1 = Ģ q.1.1
    · rw [dif_pos b]
      exact (ŭ (⟨(q.1.1, v), b⟩ : θ) (λ p _ e => by
        have : ¬ (p.1.2 = v ∧ p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2) :=
          λ ⟨h2, h1, _⟩ => e (ῗ (Ϡ h1 h2))
        simp [this]) (by simp)).trans (by simp)
    · rw [dif_neg b]
      have c : ß u v ≠ some q.1.2 := λ d => b (((ħ u v q.1.2).mp d).2.1.symm.trans q.property)
      rw [if_neg c]; refine Ὦ λ p _ => ?_
      have : ¬ (p.1.2 = v ∧ p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2) :=
        λ ⟨h2, h1, _⟩ => b (by rw [← h2, ← h1]; exact p.property)
      simp [this]

lemma Ἁ [Ö Õ N] [ī Õ Λ N] (a : Λ) (f : P1 N) (q : θ) :
    Í (ÿ q.1.1) • ç a f q = ç a f q := by
  unfold ç; rw [ῠ]; refine ı rfl λ u _ => ?_; rw [ῠ]; refine ı rfl λ p _ => ?_
  split_ifs with h
  · rw [← h.1, 𝕔, f.ě]
  · exact ᾲ

instance [Ö Õ N] [ī Õ Λ N] : Ö Λ (P1 N) where
  smul a f := ⟨ç a f, Ἁ a f⟩
  one_smul f := P1.ext (Ω λ q => by
    change ç ὦ f q = f.Ę q; rw [Ű, ῳ, dif_pos q.property])
  mul_smul a b f := P1.ext (Ω λ q => by
    change ç (ό a b) f q = ç a ⟨ç b f, Ἁ b f⟩ q
    rw [Ű, ῲ, Ű]
    unfold ᾆ; refine ı rfl λ u _ => ı rfl λ v _ => ?_
    by_cases c : ß u v = some q.1.2
    · have d : v.1.1 = Ģ q.1.1 := ((ħ u v q.1.2).mp c).2.1.symm.trans q.property
      simp only [c, ↓reduceIte, dif_pos d, Ű]; rfl
    · simp [c])
  smul_zero a := P1.ext (Ω λ q => by
    change ç a 0 q = 0
    exact Ὦ λ u _ => Ὦ λ p _ => by change (if p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2 then a.É u • (0 : N) else 0) = 0; simp)
  smul_add a f g := P1.ext (Ω λ q => by
    change ç a (f + g) q = ç a f q + ç a g q
    simp only [ç, ← Ἢ]; refine ı rfl λ u _ => ı rfl λ p _ => ?_
    change (if p.1.1 = q.1.1 ∧ ß u p.1.2 = some q.1.2 then a.É u • (f.Ę p + g.Ę p) else 0) = _
    split_ifs <;> simp)
  add_smul a b f := P1.ext (Ω λ q => by
    change ç (a + b) f q = ç a f q + ç b f q
    simp only [ç, ← Ἢ]; refine ı rfl λ u _ => ı rfl λ p _ => ?_; split_ifs <;> simp [𝔸])
  zero_smul f := P1.ext (Ω λ q => by
    change ç 0 f q = 0; exact Ὦ λ u _ => Ὦ λ p _ => by simp)

instance [Ö Õ N] [ī Õ Λ N] : ī Õ Λ (P1 N) where
  smul_assoc c a f := P1.ext (Ω λ q => by
    change ç (c • a) f q = c • ç a f q
    simp only [ç, ᾠ, ῠ]; refine ı rfl λ u _ => ı rfl λ p _ => ?_; split_ifs <;> simp [𝒹])

instance [ϰ N] : ϰ (P1 N) := by
  classical
  exact Fintype.ofEquiv { f : θ → N // ∀ p : θ, Í (ÿ p.1.1) • f p = f p }
    ⟨λ x => ⟨x.1, x.2⟩, λ x => ⟨x.Ę, x.ě⟩, λ _ => rfl, λ _ => rfl⟩

instance [Ö Õ N] [ī Õ Λ N] [ϰ N] : 𝓖 Λ (P1 N) := by
  classical
  have : Module.Finite Õ N := 𝔴
  let b := Module.finBasis Õ N
  let e : P1 N →ₗ[Λ] (Fin 8 × Fin (Module.finrank Õ N) → Λ) :=
    (ᾓ (λ f c => ⟨λ u => if h : u.1.1 = Ģ c.1 then (b.repr (f.Ę ⟨(c.1, u), h⟩)) c.2 else 0⟩) (λ f g => Ω λ c => Ἣ (Ω λ u => by
        change (if h : u.1.1 = Ģ c.1 then (b.repr (f.Ę ⟨(c.1, u), h⟩ + g.Ę ⟨(c.1, u), h⟩)) c.2 else 0) =
          (if h : u.1.1 = Ģ c.1 then (b.repr (f.Ę ⟨(c.1, u), h⟩)) c.2 else 0) +
          (if h : u.1.1 = Ģ c.1 then (b.repr (g.Ę ⟨(c.1, u), h⟩)) c.2 else 0)
        split_ifs <;> simp)) (λ a f => Ω λ c => Ἣ (Ω λ w => by
        change (if h : w.1.1 = Ģ c.1 then (b.repr (ç a f ⟨(c.1, w), h⟩)) c.2 else 0) =
          (a * ⟨λ v => if j : v.1.1 = Ģ c.1 then (b.repr (f.Ę ⟨(c.1, v), j⟩)) c.2 else 0⟩).É w
        simp only [Ŋ]
        by_cases m : w.1.1 = Ģ c.1
        · rw [dif_pos m, Ű]; unfold ᾆ
          simp only [ᾦ, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine ı rfl λ u _ => ı rfl λ v _ => ?_; split_ifs <;> simp
        · rw [dif_neg m]; symm; refine Ὦ λ u _ => Ὦ λ v _ => ?_
          split_ifs with i j
          · exact absurd (((ħ u v w).mp i).2.1.trans j) m
          · simp
          · rfl)))
  let d : (Fin 8 × Fin (Module.finrank Õ N) → Λ) →ₗ[Λ] P1 N :=
    (ᾓ (λ g => ⟨λ q => ∑ k, (g (q.1.1, k)).É q.1.2 • (Í (ÿ q.1.1) • b k), λ q => by
        rw [ῠ]; refine ı rfl λ k _ => ?_
        have l : ß (Û (ÿ q.1.1)) (Û (ÿ q.1.1)) = some (Û (ÿ q.1.1)) := ģ _
        rw [𝕔, ← 𝒹, Í, Ï, l]⟩) (λ o r => P1.ext (Ω λ q => by
        change (∑ k, ((o (q.1.1, k)).É q.1.2 + (r (q.1.1, k)).É q.1.2) • _) = _
        simp_rw [𝔸, Ἢ]; rfl)) (λ a g => P1.ext (Ω λ q => by
        change (∑ k, (a * g (q.1.1, k)).É q.1.2 • (Í (ÿ q.1.1) • b k)) =
          ç a ⟨λ p => ∑ k, (g (p.1.1, k)).É p.1.2 • (Í (ÿ p.1.1) • b k), _⟩ q
        rw [Ű]; unfold ᾆ
        simp only [Ŋ, 𝔧, ite_smul, 𝓰]
        rw [ᾴ]; refine ı rfl λ u _ => ?_; rw [ᾴ]; refine ı rfl λ v _ => ?_
        by_cases i : ß u v = some q.1.2
        · have j : v.1.1 = Ģ q.1.1 := ((ħ u v q.1.2).mp i).2.1.symm.trans q.property
          simp only [i, ↓reduceIte, dif_pos j, ῠ]; refine ı rfl λ k _ => mul_smul ..
        · simp [i])))
  exact 𝔓 e d (Ô λ f => P1.ext (Ω λ q => by
    change (∑ k, (if h : q.1.2.1.1 = Ģ q.1.1 then (b.repr (f.Ę ⟨(q.1.1, q.1.2), h⟩)) k else 0) •
      (Í (ÿ q.1.1) • b k)) = f.Ę q
    simp_rw [dif_pos q.property, smul_comm _ (Í (ÿ q.1.1)), ← ῠ, b.sum_repr, f.ě]))

def map {M : Type*} [ë M] [Ö Λ M] [Ö Õ N] [ī Õ Λ N]
    [Ö Õ M] [ī Õ Λ M] (φ : N →ₗ[Λ] M) : P1 N →ₗ[Λ] P1 M where
  toFun f := ⟨λ p => φ (f.Ę p), λ p => by rw [← Ε, f.ě]⟩
  map_add' f g := by apply P1.ext; funext p; exact Ÿ φ _ _
  map_smul' a f := by
    apply P1.ext; funext q
    change φ (ç a f q) = ç a ⟨λ p => φ (f.Ę p), _⟩ q
    simp only [ç, ᾦ]
    refine ı rfl λ u _ => ı rfl λ p _ => ?_
    split_ifs with h
    · have b := Ε φ (algebraMap Õ Λ (a.É u)) (f.Ę p)
      simp only [algebraMap_smul] at b
      exact b
    · exact ū φ

end P1
lemma 𝓆 {M : Type*} [ë M] [Ö Λ M] {a b : P1 M} (h : a.Ę = b.Ę) : a = b := P1.ext h
abbrev ὠ {M N : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M] [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] (f : M →ₗ[Λ] N) : P1 M →ₗ[Λ] P1 N := P1.map f

section

variable {N : Type*} [ë N] [Ö Λ N]

lemma ῆ (p : θ) (w : B) (n : N) (_hn : Í (ÿ p.1.1) • n = n) :
    Í w.1.1 • Ð (ń p) w n = Ð (ń p) w n := by
  unfold ń
  rw [ż, 𝔲]
  congr 1
  · cases hm : ß p.1.2 (ἂ p.1.1) with
    | none => simp [Ð]
    | some z =>
      simp only [Ð, ἵ]
      split_ifs with hzw
      · subst hzw
        have b : z.1.1 = ÿ p.1.1 := by
          have := ((ħ p.1.2 (ἂ p.1.1) z).mp hm).2.1
          rw [this]; unfold ἂ ÿ; split_ifs <;> rfl
        have a : ß (Û (ÿ p.1.1)) (Û (ÿ p.1.1)) = some (Û (ÿ p.1.1)) :=
          ģ (Û (ÿ p.1.1))
        rw [b, ← 𝒹, Í, Ï, a]
      · simp
  · simp only [Ð, ἵ]
    split_ifs with hpw
    · subst hpw
      have c : ß (Û p.1.2.1.1) (ἂ p.1.1) = some (ἂ p.1.1) := by
        rw [p.property]
        have d : (ἂ p.1.1).1.2.1 = Ģ p.1.1 := by
          unfold ἂ Ģ; split_ifs <;> rfl
        rw [← d]; exact ģ _
      rw [← 𝒹, Í, Ï, c]
    · simp

lemma Ş {β : Type*} [𝓱 β] (f : β → Fin 5) (L : List (β × B)) (y : β) (n : N)
    (b : L.all (λ p => p.2.1.2.1 == f p.1) = true) :
    Í (f y) • Ð L y n = Ð L y n := by
  induction L with
  | nil => simp [Ð]
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at b
    simp only [Ð, 𝔲]; congr 1
    · split_ifs with h
      · rw [← h, ← b.1, ← 𝒹, Í, Ï, ģ]
      · exact ᾲ
    · exact ih b.2

lemma ῇ (u : B) (q : θ) (n : N) (_hn : Í u.1.1 • n = n) :
    Í (ÿ q.1.1) • Ð (Ľ u) q n = Ð (Ľ u) q n :=
  Ş (λ p : θ => ÿ p.1.1) (Ľ u) q n
    (ἀ (by decide : ă.all (λ u => (Ľ u).all λ p => p.2.1.2.1 == ÿ p.1.1.1) = true) u (å u))

section
variable [Ö Õ N] [ī Õ Λ N]
def ð (N : Type*) [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] :
    Š N →ₗ[Λ] N where
  toFun f := Ä Ἅ f.Ę ()
  map_add' f g := by
    unfold Ä
    rw [← Ἢ]
    exact ı rfl λ u _ => ϧ _ _ _ _
  map_smul' a f := by
    change (∑ w : B, Ð (Ἅ w) () (Š.ç a f w)) = a • (∑ v : B, Ð (Ἅ v) () (f.Ę v))
    have b : ∀ (x : B) (n : N), Ð (Ἅ x) () n = Ã x • n := λ x n => by
      simp [Ἅ, Ð]
    simp_rw [b]
    conv_rhs => rw [š a, 𝔧]
    simp_rw [ῠ]
    trans (∑ u : B, ∑ v : B, (a.É u • Ã u) • (Ã v • f.Ę v))
    · simp only [Š.ç]
      have c : ∀ w : B, Ã w • (∑ u : B, ∑ v : B, if ß u v = some w then a.É u • f.Ę v else 0) =
          ∑ u : B, ∑ v : B, if ß u v = some w then (a.É u • Ã w) • f.Ę v else 0 := by
        intro w
        rw [ῠ]
        refine ı rfl λ u _ => ?_
        rw [ῠ]
        refine ı rfl λ v _ => ?_
        split_ifs
        · rw [𝓋, smul_comm (Ã w)]
        · exact ᾲ
      simp_rw [c]
      rw [ᾴ]
      refine ı rfl λ u _ => ?_
      rw [ᾴ]
      refine ı rfl λ v _ => ?_
      rw [← 𝒹, έ, Ï]
      cases hm : ß u v with
      | none => simp
      | some w0 =>
        rw [ŭ w0]
        · simp
        · intro w _ d; simp [Ne.symm d]
        · simp
    · rfl

def ὀ (a : B) (u : B) : List (B × B) :=
  match ß a u with | some w => [(w, Û u.1.1)] | none => []

def Ἕ (a : B) (p : θ) : List (θ × B) :=
  match ß a p.1.2 with
  | some w =>
    if h : w.1.1 = Ģ p.1.1 then [(⟨(p.1.1, w), h⟩, Û (ÿ p.1.1))] else []
  | none => []

lemma 𝓙 :
    ă.all (λ a =>
      Ἑ.all (λ p =>
        Đ (Ė (ὀ a) ń p) (Ė ń (Ἕ a) p))) = true := by
  decide

lemma 𝓚 :
    ă.all (λ a =>
      ă.all (λ u =>
        Đ (Ė (Ἕ a) Ľ u) (Ė Ľ (ὀ a) u))) = true := by
  decide

lemma Ἇ (a : B) (f : Š N) (w : B) :
    Ä (ὀ a) f.Ę w = (Ã a • f).Ę w := by
  symm
  change Š.ç (Ã a) f w = ∑ v : B, Ð (ὀ a v) w (f.Ę v)
  unfold Š.ç
  rw [ŭ a]
  · refine ı rfl λ v _ => ?_
    unfold ὀ
    cases hm : ß a v with
    | none => simp [Ð]
    | some z =>
      simp only [Ð, ἵ, Ã, if_true, 𝔟]
      by_cases b : z = w
      · subst b; simp only [if_true]; exact (f.ě v).symm
      · simp [b]
  · intro u _ c; exact Ὦ λ v _ => by simp [Ã, c]
  · simp

lemma ἁ (a : B) (f : P1 N) (q : θ) :
    Ä (Ἕ a) f.Ę q = (Ã a • f).Ę q := by
  symm
  change P1.ç (Ã a) f q = ∑ p : θ, Ð (Ἕ a p) q (f.Ę p)
  unfold P1.ç
  rw [ŭ a]
  · refine ı rfl λ p _ => ?_
    unfold Ἕ
    cases hm : ß a p.1.2 with
    | none => simp [Ð]
    | some z =>
      have d : z.1.1 = Ģ p.1.1 := by
        rw [((ħ a p.1.2 z).mp hm).2.1]; exact p.property
      simp only [dif_pos d, Ð, ἵ, Ã, if_true, 𝔟]
      by_cases b : (⟨(p.1.1, z), d⟩ : θ) = q
      · subst b
        simp only [if_true, and_self]
        exact (f.ě p).symm
      · have c : ¬ (p.1.1 = q.1.1 ∧ some z = some q.1.2) := by
          rintro ⟨e, h⟩
          apply b; apply ῗ; exact Ϡ e (Option.some.inj h)
        rw [if_neg b, if_neg c]
  · intro u _ i; exact Ὦ λ p _ => by simp [Ã, i]
  · simp

lemma ᾇ {β : Type*} [𝓱 β] (L : List (β × B)) (y : β) (c : Õ) (n : N) :
    Ð L y (c • n) = c • Ð L y n := by
  induction L with
  | nil => simp [Ð]
  | cons hd tl ih =>
    simp only [Ð, 𝔲, ih]; congr 1
    split_ifs
    · exact (smul_comm _ _ _).symm
    · simp

def Ċ (N : Type*) [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] : P1 N →ₗ[Λ] Š N :=
  let D : P1 N → Š N := λ f => ⟨Ä ń f.Ę, λ w => by unfold Ä; rw [ῠ]; exact ı rfl λ p _ => ῆ p w (f.Ę p) (f.ě p)⟩
  𝓭
    ⟨⟨D, λ f g => ᾕ (Ω λ w => by change Ä ń (λ p => f.Ę p + g.Ę p) w = Ä ń f.Ę w + Ä ń g.Ę w; unfold Ä; rw [← Ἢ]; exact ı rfl λ p _ => ϧ _ _ _ _)⟩,
     λ c f => ᾕ (Ω λ w => by change Ä ń (λ p => c • f.Ę p) w = c • Ä ń f.Ę w; unfold Ä; rw [ῠ]; exact ı rfl λ p _ => ᾇ _ _ _ _)⟩
    λ u f => ᾕ (Ω λ w => by
      change Ä ń (Ã u • f).Ę w = (Ã u • D f).Ę w
      rw [← Ἇ u, show (Ã u • f).Ę = Ä (Ἕ u) f.Ę from Ω λ q => (ἁ u f q).symm,
        ò, ò]
      exact ı rfl λ p _ => (í (ἀ (ἀ 𝓙 u (å u)) p (ἆ p)) w (f.Ę p)).symm)

def č (N : Type*) [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] : Š N →ₗ[Λ] P1 N :=
  let D : Š N → P1 N := λ f => ⟨Ä Ľ f.Ę, λ q => by unfold Ä; rw [ῠ]; exact ı rfl λ u _ => ῇ u q (f.Ę u) (f.ě u)⟩
  𝓭
    ⟨⟨D, λ f g => 𝓆 (Ω λ q => by change Ä Ľ (λ u => f.Ę u + g.Ę u) q = Ä Ľ f.Ę q + Ä Ľ g.Ę q; unfold Ä; rw [← Ἢ]; exact ı rfl λ u _ => ϧ _ _ _ _)⟩,
     λ c f => 𝓆 (Ω λ q => by change Ä Ľ (λ u => c • f.Ę u) q = c • Ä Ľ f.Ę q; unfold Ä; rw [ῠ]; exact ı rfl λ u _ => ᾇ _ _ _ _)⟩
    λ u f => 𝓆 (Ω λ q => by
      change Ä Ľ (Ã u • f).Ę q = (Ã u • D f).Ę q
      rw [← ἁ u, show (Ã u • f).Ę = Ä (ὀ u) f.Ę from Ω λ w => (Ἇ u f w).symm,
        ò, ò]
      exact ı rfl λ v _ => (í (ἀ (ἀ 𝓚 u (å u)) v (å v)) q (f.Ę v)).symm)

lemma 𝓝 : ă.all (λ u => ă.all (λ w => ă.all (λ v =>
    decide (ß u v = some w) == decide (ß (ĉ w) (ķ u) = some (ĉ v))))) = true := by decide

def ὺ (N : Type*) [ë N] [Ö Λ N] [Ö Õ N] [ī Õ Λ N] : À N →ₗ[Λ] Š N :=
  𝓭
    ⟨⟨λ x => ⟨λ u => Ã (ĉ u) • x.1, λ u => by
        have q : (ĉ u).1.2.1 = u.1.1 := rfl
        rw [← 𝒹, Í, Ï, ← q, ģ]⟩,
      λ _ _ => ᾕ (Ω λ _ => smul_add _ _ _)⟩,
     λ _ _ => ᾕ (Ω λ _ => (smul_comm _ _ _).symm)⟩
    λ u x => ᾕ (Ω λ w => by
      change Ã (ĉ w) • (ą (Ã u) • x.1) =
        ∑ j : B, ∑ v : B, if ß j v = some w then (Ã u).É j • (Ã (ĉ v) • x.1) else 0
      rw [ĵ, ← 𝒹, ŭ u (λ j _ r => Ὦ λ v _ => by simp [Ã, r]) (by simp)]
      have a : ∀ v : B, ß u v = some w ↔ ß (ĉ w) (ķ u) = some (ĉ v) := λ v =>
        decide_eq_decide.mp (ᾧ (ἀ (ἀ (ἀ 𝓝 u (å u)) w (å w)) v (å v)))
      rw [Ï]
      cases hm : ß (ĉ w) (ķ u) with
      | none =>
        rw [𝓰]; symm; refine Ὦ λ v _ => if_neg λ i => by rw [(a v).mp i] at hm; cases hm
      | some z =>
        let c : B := ķ (ĉ z)
        have e : ĉ c = z := by
          have E := Ż z; have A := z.1.1.isLt; have C := z.1.2.1.isLt; have D := z.1.2.2.isLt
          exact ῗ (Ϡ (𝕊 (by dsimp [ĉ, ķ, c]; omega)) (Ϡ (𝕊 (by dsimp [ĉ, ķ, c]; omega)) (𝕊 (by dsimp [ĉ, ķ, c]; omega))))
        symm; rw [ŭ c _ (by simp)]
        · rw [if_pos ((a c).mpr (by rw [e, hm]))]; simp [Ã, e]
        · intro v _ i; exact if_neg λ h => i (by
            have d : ĉ v = ĉ c := Option.some.inj (((a v).mp h).symm.trans (hm.trans (Ă some e.symm)))
            have o := Ă (λ b : B => b.1.1.1) d; have l := Ă (λ b : B => b.1.2.1.1) d; have p := Ă (λ b : B => b.1.2.2.1) d
            have s := v.1.2.1.isLt; have t := c.1.2.1.isLt; have y := Ż v; have m := Ż c
            dsimp [ĉ] at o l p; exact ῗ (Ϡ (𝕊 l) (Ϡ (𝕊 (by omega)) (𝕊 (by omega))))))

end
lemma ἷ (n : N) :
    Ð ((ζ ()).map λ p => ((), p.2)) () n = n := by
  have h : Ð ((ζ ()).map λ p => ((), p.2)) () n =
      (∑ i : Fin 5, Í i) • n := by
    simp [ζ, Ð, Í, Fin.sum_univ_five, 𝔸, 𝓢]
  rw [h, 𝔉, 𝔟]

section
variable [Ö Õ N] [ī Õ Λ N]
lemma ŋ (f : P1 N) : ð N (Ċ N f) = 0 := by
  change Ä Ἅ (Ä ń f.Ę) () = 0
  rw [ò]
  exact Ὦ λ p _ =>
    í (ἀ 𝓺 p (ἆ p)) () (f.Ę p)

lemma Ŕ (f : Š N) : Ċ N (č N f) = 0 := by
  apply ᾕ; funext w
  change Ä ń (Ä Ľ f.Ę) w = 0
  rw [ò]
  exact Ὦ λ u _ =>
    í (ἀ 𝓨 u (å u)) w (f.Ę u)

lemma ᾖ (x : À N) (w : B) :
    (ὺ N x).Ę w = Ä ŗ (λ _ : Unit => x.1) w := by
  simp only [Ä, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  change Ã (ĉ w) • x.1 = Ð (ŗ ()) w x.1
  rw [Ž]
  have a : ∀ v : B, î (ŗ ()) w v = decide (v = ĉ w) := by
    have h : ă.all (λ w => ă.all (λ v => î (ŗ ()) w v == decide (v = ĉ w))) = true := by
      decide
    intro v
    exact ᾧ (ἀ (ἀ h w (å w)) v (å v))
  simp_rw [a]
  rw [ŭ (ĉ w)]
  · simp
  · intro v _ b; simp [b]
  · simp

lemma Ὢ (x : À N) : č N (ὺ N x) = 0 := by
  apply 𝓆; funext q
  have a : (ὺ N x).Ę = Ä ŗ (λ _ : Unit => x.1) := funext (ᾖ x)
  change Ä Ľ (ὺ N x).Ę q = 0
  rw [a, ò]
  simp only [Ä, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  exact í 𝓸 q x.1

end
lemma Ὲ (u : B) (q : θ) (n : N) :
    Í (ÿ q.1.1) • Ð (Ἀ u) q n = Ð (Ἀ u) q n :=
  Ş (λ p : θ => ÿ p.1.1) (Ἀ u) q n
    (ἀ (by decide : ă.all (λ u => (Ἀ u).all λ p => p.2.1.2.1 == ÿ p.1.1.1) = true) u (å u))

lemma Έ (p : θ) (w : B) (n : N) :
    Í w.1.1 • Ð (ϯ p) w n = Ð (ϯ p) w n :=
  Ş (λ x : B => x.1.1) (ϯ p) w n
    (ἀ (by decide : Ἑ.all (λ p => (ϯ p).all λ a => a.2.1.2.1 == a.1.1.1) = true) p (ἆ p))

section
variable [Ö Õ N] [ī Õ Λ N]
lemma ϳ : ὁ (ð N) := λ n =>
  ⟨⟨Ä ζ (λ _ : Unit => n), λ w => by
    simp only [Ä, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact Ş (λ x : B => x.1.1) (ζ ()) w n (by decide)⟩, by
  change Ä Ἅ (Ä ζ (λ _ : Unit => n)) () = n
  rw [ò]; simp only [Ä, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [í 𝓻 () n, ἷ]⟩

lemma 𝔱 : Ἷ (ὺ N) := by
  have a : ∀ x : À N, Ä ὕ (ὺ N x).Ę () = x.1 := by
    intro x
    have b : (ὺ N x).Ę = Ä ŗ (λ _ : Unit => x.1) := funext (ᾖ x)
    rw [b, ò]
    simp only [Ä, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [í 𝓹 () x.1, ἷ]
  intro x y c
  apply Υ
  rw [← a x, ← a y, c]

lemma Ŏ : (ð N).ker = (Ċ N).range := by
  ext f
  simp only [ň, ώ]
  constructor
  · intro d
    refine ⟨⟨Ä Ἀ f.Ę, λ q => by
      unfold Ä; rw [ῠ]
      exact ı rfl λ u _ => Ὲ u q (f.Ę u)⟩, ?_⟩
    apply ᾕ; funext w
    have a : Ä ζ (λ _ : Unit => ð N f) w +
        Ä ń (Ä Ἀ f.Ę) w = f.Ę w := by
      have c : Ä ζ (λ _ : Unit => ð N f) w =
          Ä (Ė ζ Ἅ) f.Ę w := by
        have b : (λ _ : Unit => ð N f) = Ä Ἅ f.Ę := Ω λ _ => rfl
        rw [b, ò]
      rw [c, ò]
      unfold Ä
      rw [← Ἢ]
      trans (∑ u : B, Ð [(u, Û u.1.1)] w (f.Ę u))
      · refine ı rfl λ u _ => ?_
        rw [← ż]
        exact í (ἀ 𝔤 u (å u)) w (f.Ę u)
      · rw [ŭ w]
        · simp only [Ð, if_true, ἵ]; exact f.ě w
        · intro u _ e; simp [Ð, e]
        · simp
    rw [d] at a
    have h : Ä ζ (λ _ : Unit => (0 : N)) w = 0 := by
      simp [Ä, ž]
    rw [h, ὖ] at a
    exact a
  · rintro ⟨g, rfl⟩
    exact ŋ g

lemma Ū : (Ċ N).ker = (č N).range := by
  ext f
  simp only [ň, ώ]
  constructor
  · intro b
    refine ⟨⟨Ä ϯ f.Ę, λ w => by
      unfold Ä; rw [ῠ]
      exact ı rfl λ p _ => Έ p w (f.Ę p)⟩, ?_⟩
    apply 𝓆; funext q
    have a : Ä Ἀ (Ċ N f).Ę q +
        Ä Ľ (Ä ϯ f.Ę) q = f.Ę q := by
      change Ä Ἀ (Ä ń f.Ę) q +
          Ä Ľ (Ä ϯ f.Ę) q = f.Ę q
      rw [ò, ò]
      unfold Ä
      rw [← Ἢ]
      trans (∑ p : θ, Ð [(p, Û (ÿ p.1.1))] q (f.Ę p))
      · refine ı rfl λ p _ => ?_
        rw [← ż]
        exact í (ἀ 𝔥 p (ἆ p)) q (f.Ę p)
      · rw [ŭ q]
        · simp only [Ð, if_true, ἵ]; exact f.ě q
        · intro p _ c; simp [Ð, c]
        · simp
    rw [b] at a
    have d : Ä Ἀ (0 : Š N).Ę q = 0 :=
      Ὦ λ u _ => ž _ _
    rw [d, ὖ] at a
    exact a
  · rintro ⟨g, rfl⟩
    exact Ŕ g

lemma Ὗ : (č N).ker = (ὺ N).range := by
  ext f
  simp only [ň, ώ]
  constructor
  · intro c
    refine ⟨⟨Ä ὕ f.Ę ()⟩, ?_⟩
    apply ᾕ; funext w
    have b : (ὺ N ⟨Ä ὕ f.Ę ()⟩).Ę w =
        Ä ŗ (Ä ὕ f.Ę) w := by
      rw [ᾖ]
    have a : Ä ϯ (č N f).Ę w +
        Ä ŗ (Ä ὕ f.Ę) w = f.Ę w := by
      change Ä ϯ (Ä Ľ f.Ę) w +
          Ä ŗ (Ä ὕ f.Ę) w = f.Ę w
      rw [ò, ò]
      unfold Ä
      rw [← Ἢ]
      trans (∑ u : B, Ð [(u, Û u.1.1)] w (f.Ę u))
      · refine ı rfl λ u _ => ?_
        rw [← ż]
        exact í (ἀ 𝔦 u (å u)) w (f.Ę u)
      · rw [ŭ w]
        · simp only [Ð, if_true, ἵ]; exact f.ě w
        · intro u _ d; simp [Ð, d]
        · simp
    rw [c] at a
    have e : Ä ϯ (0 : P1 N).Ę w = 0 :=
      Ὦ λ p _ => ž _ _
    rw [e, ὖ] at a
    rw [b]; exact a
  · rintro ⟨x, rfl⟩
    exact Ὢ x

end
lemma Ὓ {β M : Type*} [𝓱 β] [ë M] [Ö Λ M]
    (φ : N →ₗ[Λ] M) (L : List (β × B)) (y : β) (n : N) :
    φ (Ð L y n) = Ð L y (φ n) := by
  induction L with
  | nil => exact ū φ
  | cons a tl ih =>
    simp only [Ð, Ÿ, ih]
    congr 1; split_ifs
    · exact Ε φ _ _
    · exact ū φ

section
variable [Ö Õ N] [ī Õ Λ N]
lemma ϛ {M : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M]
    (φ : N →ₗ[Λ] M) : φ ∘ₗ (ð N) = (ð M) ∘ₗ (ś φ) := by
  ext f; change φ (Ä Ἅ f.Ę ()) = Ä Ἅ (λ u => φ (f.Ę u)) ()
  unfold Ä; rw [ᾦ]
  exact ı rfl λ u _ => Ὓ φ _ _ _

lemma Ϗ {M : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M]
    (φ : N →ₗ[Λ] M) : (ś φ) ∘ₗ (Ċ N) = (Ċ M) ∘ₗ (ὠ φ) := by
  apply Ô; intro f; apply ᾕ; funext w; change φ (Ä ń f.Ę w) = Ä ń (λ p => φ (f.Ę p)) w
  unfold Ä; rw [ᾦ]
  exact ı rfl λ p _ => Ὓ φ _ _ _

lemma ϐ {M : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M]
    (φ : N →ₗ[Λ] M) : (ὠ φ) ∘ₗ (č N) = (č M) ∘ₗ (ś φ) := by
  apply Ô; intro f; apply 𝓆; funext q; change φ (Ä Ľ f.Ę q) = Ä Ľ (λ u => φ (f.Ę u)) q
  unfold Ä; rw [ᾦ]
  exact ı rfl λ u _ => Ὓ φ _ _ _

lemma 𝓦 {M : Type*} [ë M] [Ö Λ M] [Ö Õ M] [ī Õ Λ M]
    (φ : N →ₗ[Λ] M) : (ś φ) ∘ₗ (ὺ N) = (ὺ M) ∘ₗ (Ñ φ) := by
  apply Ô; intro x; apply ᾕ; funext u; change φ (Ã (ĉ u) • x.1) = Ã (ĉ u) • φ x.1
  exact Ε φ _ _

end
end

end

section

structure Ì where
  Â : ξ
  [addCommGroup : ë Â]
  [ϊ : Ö Λ Â]
  [ϸ : Ö Õ Â]
  [𝓑 : ī Õ Λ Â]
  [𝓽 : ϰ Â]
  [proj : 𝓖 Λ Â]

instance (P : Ì) : ë P.Â := P.addCommGroup
instance (P : Ì) : Ö Λ P.Â := P.ϊ
instance (P : Ì) : Ö Õ P.Â := P.ϸ
instance (P : Ì) : ī Õ Λ P.Â := P.𝓑
instance (P : Ì) : ϰ P.Â := P.𝓽
instance (P : Ì) : 𝓖 Λ P.Â := P.proj

namespace Ì

instance : Category.{0} Ì where
  Hom P Q := P.Â →ₗ[Λ] Q.Â
  id _ := Ť
  comp f g := g ∘ₗ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def toLin {P Q : Ì} (f : P ⟶ Q) : P.Â →ₗ[Λ] Q.Â := f

lemma ᾑ {P Q : Ì} {f g : P ⟶ Q} (h : ∀ x : P.Â, toLin f x = toLin g x) : f = g :=
  Ô h

instance : Preadditive Ì where
  homGroup P Q := inferInstanceAs (ë (P.Â →ₗ[Λ] Q.Â))
  add_comp _ _ _ f f' g := ᾑ λ x => Ÿ (toLin g) (toLin f x) (toLin f' x)
  comp_add _ _ _ _ _ _ := ᾑ λ _ => rfl

def zeroObj : Ì where
  Â := PUnit
  addCommGroup := inferInstance
  ϊ := inferInstance
  ϸ := inferInstance
  𝓑 := ⟨λ _ _ _ => rfl⟩
  𝓽 := inferInstance
  proj := Module.Projective.of_lifting_property λ f g _ => ⟨0,
    Ô λ x => by
      cases x
      change f (0 : _) = g (0 : PUnit)
      rw [ū, ū]⟩

instance : HasZeroObject Ì := by
  refine ⟨⟨zeroObj, ?_, ?_⟩⟩
  · intro Q; exact ⟨⟨⟨0⟩, λ f => ᾑ λ x => by cases x; exact ū (toLin f)⟩⟩
  · intro Q; exact ⟨⟨⟨0⟩, λ f => ᾑ λ _ => rfl⟩⟩

lemma injective (P : Ì) {X Y : Type*} [ë X] [Ö Λ X] [ë Y] [Ö Λ Y]
    [Ö Õ X] [ī Õ Λ X]
    [Ö Õ Y] [ī Õ Λ Y]
    (i : X →ₗ[Λ] Y) (j : Ἷ i) (f : X →ₗ[Λ] P.Â) :
    ∃ g : Y →ₗ[Λ] P.Â, g ∘ₗ i = f := by
  classical
  let π : (P.Â → Λ) →ₗ[Λ] P.Â :=
    (ᾓ (λ c => ∑ p : P.Â, c p • p) (λ o r => by
        simp only [Pi.add_apply, 𝔸, Ἢ]) (λ a c => by
        simp only [Pi.smul_apply, ᾱ, 𝒹, ῠ]))
  have d : ὁ π := λ p =>
    ⟨λ q => if q = p then 1 else 0, by
      change (∑ q : P.Â, (if q = p then (1 : Λ) else 0) • q) = p
      rw [ŭ p]
      · simp
      · intro q _ l; simp [l]
      · simp⟩
  obtain ⟨s, m⟩ := 𝔎 π Ť d
  have hcomp : ∀ p : P.Â, ∃ gp : Y →ₗ[Λ] Λ,
      gp ∘ₗ i = (LinearMap.proj p) ∘ₗ s ∘ₗ f := λ p =>
    𝒷 i j ((LinearMap.proj p) ∘ₗ s ∘ₗ f)
  choose e b using hcomp
  let G : Y →ₗ[Λ] (P.Â → Λ) := LinearMap.pi e
  refine ⟨π ∘ₗ G, ?_⟩
  ext x
  have h : G (i x) = s (f x) := by
    funext p
    exact á (b p) x
  change π (G (i x)) = f x
  rw [h]
  exact á m (f x)

def 𝓅 (P : Ì) : Ì where
  Â := À P.Â

def Ŷ : Ì ⥤ Ì where
  obj P := 𝓅 P
  map f := Ñ f
  map_id _ := Ô λ _ => rfl
  map_comp _ _ := Ô λ _ => rfl

def 𝓃 : Ŷ ⋙ Ŷ ≅ 𝟭 Ì :=
  NatIso.ofComponents (λ P =>
    { hom := (ὅ (P.Â))
      inv := (ũ (P.Â))
      hom_inv_id := Ô λ _ => rfl
      inv_hom_id := Ô λ _ => rfl })
    (λ _ => Ô λ _ => rfl)

def ê (n : ℤ) : Bool := decide (n % 2 ≠ 0)

lemma Β : ê 0 = false := rfl

lemma Ĝ (m n : ℤ) : ê (m + n) = xor (ê m) (ê n) := by
  unfold ê
  by_cases a : m % 2 = 0 <;> by_cases b : n % 2 = 0
  · have : (m + n) % 2 = 0 := by omega
    simp [a, b, this]
  · have : (m + n) % 2 ≠ 0 := by omega
    simp [a, b, this]
  · have : (m + n) % 2 ≠ 0 := by omega
    simp [a, b, this]
  · have : (m + n) % 2 = 0 := by omega
    simp [a, b, this]

def Ø : Bool → (Ì ⥤ Ì)
  | false => 𝟭 Ì
  | true => Ŷ

def Ĕ : ∀ (a b : Bool), Ø (xor a b) ≅ Ø a ⋙ Ø b
  | false, false => (Functor.leftUnitor (𝟭 Ì)).symm
  | false, true => (Functor.leftUnitor Ŷ).symm
  | true, false => (Functor.rightUnitor Ŷ).symm
  | true, true => 𝓃.symm

def Ἵ (n : ℤ) : Ì ⥤ Ì := Ø (ê n)

def ά (m n : ℤ) : Ἵ (m + n) ≅ Ἵ m ⋙ Ἵ n :=
  eqToIso (Ă Ø (Ĝ m n)) ≪≫ Ĕ (ê m) (ê n)

lemma Μ (a b c l m e h : Bool)
    (i : l = xor a b) (j : m = xor b c) (p : e = xor l c) (q : h = xor a m)
    (o : e = h) (X : Ì) :
    ἐ
      ((eqToIso (Ă Ø p) ≪≫ Ĕ l c).hom.app X)
      ((Ø c).map ((eqToIso (Ă Ø i) ≪≫ Ĕ a b).hom.app X)) =
    ἐ
      (eqToHom (Ă (λ d => (Ø d).obj X) o))
      (ἐ
        ((eqToIso (Ă Ø q) ≪≫ Ĕ a m).hom.app X)
        ((eqToIso (Ă Ø j) ≪≫ Ĕ b c).hom.app ((Ø a).obj X))) := by
  subst i; subst j; subst p; subst q
  cases a <;> cases b <;> cases c <;> exact Ô λ _ => rfl

lemma ů (a b z : Bool) (e : z = false)
    (c : a = b) (h : a = xor z b) (X : Ì) :
    (eqToIso (Ă Ø h) ≪≫ Ĕ z b).hom.app X =
      ἐ
        (eqToHom (Ă (λ d => (Ø d).obj X) c))
        ((Ø b).map ((eqToIso (Ă Ø e)).inv.app X)) := by
  subst e; subst c
  cases a <;> exact Ô λ _ => rfl

lemma Ů (a b z : Bool) (e : z = false)
    (c : a = b) (h : a = xor b z) (X : Ì) :
    (eqToIso (Ă Ø h) ≪≫ Ĕ b z).hom.app X =
      ἐ
        (eqToHom (Ă (λ d => (Ø d).obj X) c))
        ((eqToIso (Ă Ø e)).inv.app ((Ø b).obj X)) := by
  subst e; subst c
  cases a <;> exact Ô λ _ => rfl

def ὲ : ShiftMkCore Ì ℤ where
  F := Ἵ
  zero := eqToIso (Ă Ø Β)
  add := ά
  assoc_hom_app m₁ m₂ m₃ X :=
    Μ (ê m₁) (ê m₂) (ê m₃)
      (ê (m₁ + m₂)) (ê (m₂ + m₃)) (ê (m₁ + m₂ + m₃)) (ê (m₁ + (m₂ + m₃)))
      (Ĝ m₁ m₂) (Ĝ m₂ m₃) (Ĝ (m₁ + m₂) m₃) (Ĝ m₁ (m₂ + m₃))
      (Ă ê (add_assoc m₁ m₂ m₃)) X
  zero_add_hom_app n X :=
    ů (ê (0 + n)) (ê n) (ê 0) Β
      (Ă ê (zero_add n)) (Ĝ 0 n) X
  add_zero_hom_app n X :=
    Ů (ê (n + 0)) (ê n) (ê 0) Β
      (Ă ê (add_zero n)) (Ĝ n 0) X

instance : HasShift Ì ℤ := hasShiftMk Ì ℤ ὲ

instance (n : ℤ) : (shiftFunctor Ì n).Additive where
  map_add {P Q} f g := by
    change (Ø (ê n)).map (f + g) =
      (Ø (ê n)).map f + (Ø (ê n)).map g
    cases ê n <;> exact Ô λ _ => rfl

end Ì
abbrev Þ {P Q : Ì} (f : P ⟶ Q) : P.Â →ₗ[Λ] Q.Â := f
lemma ņ {P Q : Ì} {f g : P ⟶ Q} (h : ∀ x, Þ f x = Þ g x) : f = g := Ì.ᾑ h

end

section

lemma ŉ (l : Fin 5) : ß (Û l) (Û l) = some (Û l) :=
  ģ (Û l)

structure Î (l : Fin 5) where
  val : Λ
  þ : val * Í l = val

namespace Î

variable {l : Fin 5}

lemma ext {x y : Î l} (h : x.1 = y.1) : x = y := by
  cases x; cases y; congr

instance : Zero (Î l) := ⟨⟨0, 𝓡⟩⟩
instance : Add (Î l) := ⟨λ x y => ⟨x.1 + y.1, by rw [add_mul, x.þ, y.þ]⟩⟩
instance : Neg (Î l) := ⟨λ x => ⟨-x.1, by rw [neg_mul, x.þ]⟩⟩
instance : Sub (Î l) := ⟨λ x y => ⟨x.1 - y.1, by rw [sub_mul, x.þ, y.þ]⟩⟩

@[simp] lemma Ὤ : (0 : Î l).1 = 0 := rfl
@[simp] lemma Ὣ (x y : Î l) : (x + y).1 = x.1 + y.1 := rfl

instance : ë (Î l) where
  add_assoc a b c := Î.ext (𝓢)
  zero_add a := Î.ext (ὖ)
  add_zero a := Î.ext (ἵ)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Î.ext (neg_add_cancel _)
  add_comm a b := Î.ext (add_comm _ _)
  sub_eq_add_neg a b := Î.ext (sub_eq_add_neg _ _)

instance : Ö Õ (Î l) where
  smul c x := ⟨c • x.1, by rw [έ, x.þ]⟩
  one_smul x := Î.ext (𝔟)
  mul_smul r s x := Î.ext (mul_smul _ _ _)
  smul_zero r := Î.ext (ᾲ)
  smul_add r x y := Î.ext (smul_add _ _ _)
  add_smul r s x := Î.ext (add_smul _ _ _)
  zero_smul x := Î.ext (𝓰)

instance : Ö Λ (Î l) where
  smul a x := ⟨a * x.1, by rw [𝒶, x.þ]⟩
  one_smul x := Î.ext (𝕙)
  mul_smul a b x := Î.ext (𝒶)
  smul_zero a := Î.ext (𝓛)
  smul_add a x y := Î.ext (mul_add _ _ _)
  add_smul a b x := Î.ext (add_mul _ _ _)
  zero_smul x := Î.ext (𝓡)

instance : ī Õ Λ (Î l) where
  smul_assoc c a x := Î.ext (έ c a x.1)

instance : ϰ (Î l) := by
  classical
  exact Fintype.ofEquiv { a : Λ // a * Í l = a }
    ⟨λ x => ⟨x.1, x.2⟩, λ x => ⟨x.1, x.þ⟩, λ _ => rfl, λ _ => rfl⟩

instance : 𝓖 Λ (Î l) := by
  let i : Î l →ₗ[Λ] Λ :=
    (ᾓ Î.val (λ _ _ => rfl) (λ _ _ => rfl))
  let r : Λ →ₗ[Λ] Î l :=
    (ᾓ (λ a => ⟨a * Í l, by
        rw [𝒶, Í, Ï, ŉ l]⟩) (λ a b => Î.ext (add_mul a b _)) (λ a b => Î.ext (mul_assoc a b _)))
  exact 𝔓 i r (Ô λ x => Î.ext x.þ)

def ţ (l : Fin 5) : Î l :=
  ⟨Í l, by rw [Í, Ï, ŉ l]⟩

def Ě (u : B) (h : u.1.1 = l) : Î l :=
  ⟨Ã u, by
    rw [Í, Ï]
    have a : ß u (Û l) = some u := by rw [← h]; exact ŵ u
    rw [a]⟩

end Î
lemma ĳ {k : Fin 5} {a b : Î k} (h : a.1 = b.1) : a = b := Î.ext h

abbrev Ĉ := Î 0 × Î 2
abbrev Ĩ := Î 4 × Î 2

abbrev Ō : Ì := ⟨Ĉ⟩
abbrev ἤ : Ì := ⟨Ĩ⟩

lemma Ĺ (l : Fin 5) : ą (Í l) = Í ⟨4 - l.1, by omega⟩ := by
  rw [Í, ĵ, Í]
  congr 1; apply ῗ; refine Ϡ ?_ (Ϡ ?_ ?_) <;> (apply 𝕊; simp [ķ, Û])

def ό (l : Fin 5) : À (Î l) ≃ₗ[Λ] Î ⟨4 - l.1, by omega⟩ where
  toFun x := ⟨ą x.1.1, by have h := Ă ą x.1.þ; rwa [𝔵, Ĺ] at h⟩
  invFun y := ⟨⟨ą y.1, by
    have h := Ă ą y.þ; rw [𝔵, Ĺ] at h
    have b : (⟨4 - (4 - l.1), by omega⟩ : Fin 5) = l := 𝕊 (by dsimp; omega); rwa [b] at h⟩⟩
  left_inv x := Υ (ĳ (ü _))
  right_inv y := ĳ (ü _)
  map_add' _ _ := ĳ (Ÿ ą _ _)
  map_smul' a x := ĳ (by change ą (ą a * x.1.1) = a * ą x.1.1; rw [𝔵, ü])

def Ą : À Ĉ ≃ₗ[Λ] Ĩ where
  toFun x := (ό 0 ⟨x.1.1⟩, ό 2 ⟨x.1.2⟩)
  invFun y := ⟨((ό 0).symm y.1 |>.1, (ό 2).symm y.2 |>.1)⟩
  left_inv x := Υ (Ϡ (ĳ (ü _)) (ĳ (ü _)))
  right_inv y := Ϡ (ĳ (ü _)) (ĳ (ü _))
  map_add' _ _ := Ϡ (ĳ (Ÿ ą _ _)) (ĳ (Ÿ ą _ _))
  map_smul' a x := Ϡ (ĳ (by change ą (ą a * x.1.1.1) = a * ą x.1.1.1; rw [𝔵, ü]))
    (ĳ (by change ą (ą a * x.1.2.1) = a * ą x.1.2.1; rw [𝔵, ü]))

def Ĵ : À Ĩ ≃ₗ[Λ] Ĉ where
  toFun y := (ό 4 ⟨y.1.1⟩, ό 2 ⟨y.1.2⟩)
  invFun x := ⟨((ό 4).symm x.1 |>.1, (ό 2).symm x.2 |>.1)⟩
  left_inv y := Υ (Ϡ (ĳ (ü _)) (ĳ (ü _)))
  right_inv x := Ϡ (ĳ (ü _)) (ĳ (ü _))
  map_add' _ _ := Ϡ (ĳ (Ÿ ą _ _)) (ĳ (Ÿ ą _ _))
  map_smul' a x := Ϡ (ĳ (by change ą (ą a * x.1.1.1) = a * ą x.1.1.1; rw [𝔵, ü]))
    (ĳ (by change ą (ą a * x.1.2.1) = a * ą x.1.2.1; rw [𝔵, ü]))

def æ (T : Ĉ →ₗ[Λ] Ĩ) : Õ :=
  ý (T (Î.ţ 0, 0)).1.1 + ý (T (0, Î.ţ 2)).2.1

def Ĥ (T : Ĩ →ₗ[Λ] Ĉ) : Õ :=
  ý (T (Î.ţ 4, 0)).1.1 + ý (T (0, Î.ţ 2)).2.1

lemma ŏ (a b : Ĉ →ₗ[Λ] Ĩ) : æ (a + b) = æ a + æ b := by
  unfold æ; simp only [Ŧ, Prod.fst_add, Prod.snd_add, Î.Ὣ, Ÿ]; ring

lemma Ᾰ (a b : Ĩ →ₗ[Λ] Ĉ) : Ĥ (a + b) = Ĥ a + Ĥ b := by
  unfold Ĥ; simp only [Ŧ, Prod.fst_add, Prod.snd_add, Î.Ὣ, Ÿ]; ring

lemma 𝓓 : Ĥ 0 = 0 := by
  unfold Ĥ; simp only [ἲ, Prod.fst_zero, Prod.snd_zero, Î.Ὤ, ū, ἵ]

lemma 𝒪 (x : Ĩ) :
    x = x.1.1 • (Î.ţ 4, (0 : Î 2)) + x.2.1 • ((0 : Î 4), Î.ţ 2) := by
  refine Ϡ ?_ ?_
  · apply ĳ
    change x.1.1 = x.1.1 * Í 4 + x.2.1 * 0
    rw [𝓛, ἵ, x.1.þ]
  · apply ĳ
    change x.2.1 = x.1.1 * 0 + x.2.1 * Í 2
    rw [𝓛, ὖ, x.2.þ]

lemma 𝒩 (x : Ĉ) :
    x = x.1.1 • (Î.ţ 0, (0 : Î 2)) + x.2.1 • ((0 : Î 0), Î.ţ 2) := by
  refine Ϡ ?_ ?_
  · apply ĳ
    change x.1.1 = x.1.1 * Í 0 + x.2.1 * 0
    rw [𝓛, ἵ, x.1.þ]
  · apply ĳ
    change x.2.1 = x.1.1 * 0 + x.2.1 * Í 2
    rw [𝓛, ὖ, x.2.þ]

lemma Ᾱ {Y : Type*} [ë Y] [Ö Λ Y] (α : Ĉ →ₗ[Λ] Ĩ) (u : Ĩ →ₗ[Λ] Y) (g : Y →ₗ[Λ] Ĩ) :
    let β : Ĩ →ₗ[Λ] Ĉ := ź Ĵ ∘ₗ (Ñ α) ∘ₗ ź Ą.symm
    æ ((g ∘ₗ u) ∘ₗ α) = Ĥ (β ∘ₗ g ∘ₗ u) := by
  intro β
  let T := g ∘ₗ u
  let c : Ĉ := (Î.ţ 0, 0); let d : Ĉ := (0, Î.ţ 2)
  let b : Ĩ := (Î.ţ 4, 0); let a : Ĩ := (0, Î.ţ 2)
  have j : β b = (⟨ą (α c).1.1, by have h := Ă ą (α c).1.þ; rwa [𝔵, Ĺ] at h⟩,
      ⟨ą (α c).2.1, by have h := Ă ą (α c).2.þ; rwa [𝔵, Ĺ] at h⟩) := by
    have e : Ą.symm b = ⟨c⟩ := Υ (Ϡ (ĳ (Ĺ 4)) (ĳ (ū ą)))
    simp only [β, Ň, ῥ, e, À.map, Ĵ, ό]; rfl
  have i : β a = (⟨ą (α d).1.1, by have h := Ă ą (α d).1.þ; rwa [𝔵, Ĺ] at h⟩,
      ⟨ą (α d).2.1, by have h := Ă ą (α d).2.þ; rwa [𝔵, Ĺ] at h⟩) := by
    have e : Ą.symm a = ⟨d⟩ := Υ (Ϡ (ĳ (ū ą)) (ĳ (Ĺ 2)))
    simp only [β, Ň, ῥ, e, À.map, Ĵ, ό]; rfl
  have l : ∀ p : Ĩ, T p = p.1.1 • T b + p.2.1 • T a := λ p => by
    conv_lhs => rw [𝒪 p]; rw [Ÿ, Ε, Ε]
  have m : ∀ p : Ĩ, β p = p.1.1 • β b + p.2.1 • β a := λ p => by
    conv_lhs => rw [𝒪 p]; rw [Ÿ, Ε, Ε]
  change ý (T (α c)).1.1 + ý (T (α d)).2.1 = ý (β (T b)).1.1 + ý (β (T a)).2.1
  rw [l (α c), l (α d), m (T b), m (T a)]
  change ý ((α c).1.1 * (T b).1.1 + (α c).2.1 * (T a).1.1) +
      ý ((α d).1.1 * (T b).2.1 + (α d).2.1 * (T a).2.1) =
    ý ((T b).1.1 * (β b).1.1 + (T b).2.1 * (β a).1.1) +
      ý ((T a).1.1 * (β b).2.1 + (T a).2.1 * (β a).2.1)
  rw [j, i, Ÿ, Ÿ, Ÿ, Ÿ]
  change (ý ((α c).1.1 * (T b).1.1) + ý ((α c).2.1 * (T a).1.1)) +
      (ý ((α d).1.1 * (T b).2.1) + ý ((α d).2.1 * (T a).2.1)) =
    (ý ((T b).1.1 * ą (α c).1.1) + ý ((T b).2.1 * ą (α d).1.1)) +
      (ý ((T a).1.1 * ą (α c).2.1) + ý ((T a).2.1 * ą (α d).2.1))
  rw [ř (α c).1.1, ř (α c).2.1, ř (α d).1.1, ř (α d).2.1]; ring

lemma Χ {Y : Type*} [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y]
    (u : Ĉ →ₗ[Λ] Y) (C : ∀ v : Y →ₗ[Λ] Ĩ, æ (v ∘ₗ u) = 0) : u = 0 := by
  classical
  have i : ∀ (y : Y) (l : Fin 5), Í l • y = y →
      (∀ f : Y →ₗ[Λ] Î ⟨4 - l.1, by omega⟩, ý (f y).1 = 0) → y = 0 := by
    intro y l A H; by_contra hne
    let d : Õ →ₗ[Õ] Y := ⟨⟨(· • y), λ a b => add_smul a b y⟩, λ a b => mul_smul a b y⟩
    have o : Ἷ d := λ a b t => by
      have j : (a - b) • y = 0 := by simpa [d, 𝕪] using 𝓌.mpr t
      by_contra hneab; have s : a - b = 1 := by have := sub_ne_zero.mpr hneab; fin_cases a <;> fin_cases b <;> simp_all
      rw [s, 𝔟] at j; exact hne j
    obtain ⟨r, p⟩ := d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr o)
    have m : r y = 1 := by simpa [d] using á p 1
    obtain ⟨c, w⟩ := 𝓣 r
    let e : Y →ₗ[Λ] Î ⟨4 - l.1, by omega⟩ :=
      ⟨⟨λ z => ⟨c z * Í ⟨4 - l.1, by omega⟩, by rw [𝒶, Í, Ï, ŉ]⟩,
        λ D E => ĳ (by change c (D + E) * Í _ = c D * Í _ + c E * Í _; rw [Ÿ, add_mul])⟩,
       λ a z => ĳ (by change c (a • z) * Í _ = a * (c z * Í _); rw [Ε, ᾱ, 𝒶])⟩
    have B := H e
    have q : ý (e y).1 = 1 := by
      change ý (c y * Í ⟨4 - l.1, by omega⟩) = 1
      rw [← Ĺ l, ← ř (Í l) (c y), w (Í l) y, A, m]
    rw [q] at B; exact one_ne_zero B
  have s : u (Î.ţ 0, 0) = 0 := i _ 0 (by
    have x : Í 0 • (Î.ţ 0, (0 : Î 2)) = (Î.ţ 0, 0) := by
      rw [Prod.smul_mk, ᾲ]; exact Ϡ (ĳ (by change Í 0 * Í 0 = Í 0; rw [Í, Ï, ŉ])) rfl
    rw [← Ε, x]) λ f => by
      have h := C ⟨⟨λ z => (f z, 0), λ _ _ => Ϡ (Ÿ f _ _) (add_zero 0).symm⟩,
        λ _ _ => Ϡ (Ε f _ _) (ᾲ).symm⟩
      change ý (f (u (Î.ţ 0, 0))).1 + ý (0 : Î 2).1 = 0 at h
      rwa [Î.Ὤ, ū, ἵ] at h
  have G : u (0, Î.ţ 2) = 0 := i _ 2 (by
    have x : Í 2 • ((0 : Î 0), Î.ţ 2) = (0, Î.ţ 2) := by
      rw [Prod.smul_mk, ᾲ]; exact Ϡ rfl (ĳ (by change Í 2 * Í 2 = Í 2; rw [Í, Ï, ŉ]))
    rw [← Ε, x]) λ f => by
      have h := C ⟨⟨λ z => (0, f z), λ _ _ => Ϡ (add_zero 0).symm (Ÿ f _ _)⟩,
        λ _ _ => Ϡ (ᾲ).symm (Ε f _ _)⟩
      change ý (0 : Î 4).1 + ý (f (u (0, Î.ţ 2))).1 = 0 at h
      rwa [Î.Ὤ, ū, ὖ] at h
  exact Ô λ ⟨a, b⟩ => by rw [𝒩 (a, b), Ÿ, Ε, Ε, s, G, ᾲ, ᾲ, ἵ]; rfl

structure Ç where
  Ë : Fin 7 → Õ
  deriving DecidableEq

lemma Ç.ext {a b : Ç} (h : a.Ë = b.Ë) : a = b := by cases a; cases b; congr
lemma ϥ {a b : Ç} (h : a.Ë = b.Ë) : a = b := Ç.ext h

namespace Ç

instance : Zero Ç := ⟨⟨0⟩⟩
instance : Add Ç := ⟨λ x y => ⟨x.Ë + y.Ë⟩⟩
instance : Neg Ç := ⟨λ x => ⟨-x.Ë⟩⟩
instance : Sub Ç := ⟨λ x y => ⟨x.Ë - y.Ë⟩⟩
instance : SMul Õ Ç := ⟨λ c x => ⟨c • x.Ë⟩⟩

@[simp] lemma 𝔳 (i : Fin 7) : (0 : Ç).Ë i = 0 := rfl
@[simp] lemma 𝔍 (x y : Ç) (i : Fin 7) : (x + y).Ë i = x.Ë i + y.Ë i := rfl
@[simp] lemma 𝓕 (x y : Ç) (i : Fin 7) : (x - y).Ë i = x.Ë i - y.Ë i := rfl
@[simp] lemma 𝓧 (c : Õ) (x : Ç) (i : Fin 7) : (c • x).Ë i = c * x.Ë i := rfl

instance : ë Ç where
  add_assoc a b c := by apply ϥ; funext i; exact 𝓢
  zero_add a := by apply ϥ; funext i; exact ὖ
  add_zero a := by apply ϥ; funext i; exact ἵ
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ϥ; funext i; exact neg_add_cancel (a.Ë i)
  add_comm a b := by apply ϥ; funext i; exact add_comm _ _
  sub_eq_add_neg a b := by apply ϥ; funext i; exact sub_eq_add_neg _ _

instance : Ö Õ Ç where
  one_smul x := by apply ϥ; funext i; exact one_mul (x.Ë i)
  mul_smul r s x := by apply ϥ; funext i; exact mul_assoc r s (x.Ë i)
  smul_zero r := by apply ϥ; funext i; exact mul_zero r
  smul_add r x y := by apply ϥ; funext i; exact mul_add r (x.Ë i) (y.Ë i)
  add_smul r s x := by apply ϥ; funext i; exact add_mul r s (x.Ë i)
  zero_smul x := by apply ϥ; funext i; exact zero_mul (x.Ë i)

instance : ϰ Ç :=
  Fintype.ofEquiv (Fin 7 → Õ) ⟨Ç.mk, Ç.Ë, λ _ => rfl, λ _ => rfl⟩

def ς (u : B) : List (Fin 7 × Fin 7) :=
  match u.1.1.1, u.1.2.1.1, u.1.2.2.1 with
  | 0, 0, 0 => [(0, 0), (1, 1)]
  | 0, 1, 1 => [(2, 0), (3, 0)]
  | 0, 2, 2 => [(5, 0)]
  | 1, 0, 0 => [(1, 2), (1, 3)]
  | 1, 1, 0 => [(2, 2), (3, 3)]
  | 1, 2, 1 => [(5, 2)]
  | 2, 0, 0 => [(1, 4)]
  | 2, 1, 0 => [(2, 4)]
  | 2, 2, 0 => [(4, 4), (5, 5)]
  | 2, 2, 1 => [(5, 4)]
  | 2, 3, 1 => [(6, 4)]
  | 3, 2, 0 => [(5, 6)]
  | 3, 3, 0 => [(6, 6)]
  | _, _, _ => []

def ø (L : List (Fin 7 × Fin 7)) (r c : Fin 7) : Bool :=
  L.foldr (λ p a => if p.1 = r ∧ p.2 = c then !a else a) false

def ἧ (u : B) (r c : Fin 7) : Bool := ø (ς u) r c

def õ (u : B) (r c : Fin 7) : Õ := if ἧ u r c then 1 else 0

def Ğ (u : B) (v : Fin 7 → Õ) (r : Fin 7) : Õ :=
  ∑ c : Fin 7, õ u r c * v c

lemma Ē (u : B) (v : Fin 7 → Õ) (r : Fin 7) :
    Ğ u v r = ∑ c : Fin 7, õ u r c * v c := rfl

def ἃ (c d : List (Fin 7 × Fin 7)) : List (Fin 7 × Fin 7) :=
  c.flatMap λ a => d.filterMap λ b => if a.2 = b.1 then some (a.1, b.2) else none

def ᾗ (a b : List (Fin 7 × Fin 7)) : Bool :=
  (a ++ b).all λ p => ø a p.1 p.2 == ø b p.1 p.2

lemma Ά :
    ă.all (λ u => ă.all (λ v =>
      ᾗ (ἃ (ς u) (ς v))
        (match ß u v with | some w => ς w | none => []))) = true := by
  decide

lemma ἓ {L : List (Fin 7 × Fin 7)} {r c : Fin 7} (h : (r, c) ∉ L) :
    ø L r c = false := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at h
    have b : ¬ (a.1 = r ∧ a.2 = c) := λ ⟨h1, h2⟩ => h.1 (Ϡ h1.symm h2.symm)
    simp only [ø, List.foldr_cons, if_neg b]
    exact ih h.2

lemma ῑ (b d : List (Fin 7 × Fin 7)) :
    ᾗ b d = true → ∀ r c, ø b r c = ø d r c := by
  intro h r c
  by_cases a : (r, c) ∈ b ++ d
  · exact ᾧ (ἀ h (r, c) a)
  · simp only [List.mem_append, not_or] at a
    rw [ἓ a.1, ἓ a.2]

lemma Ϻ (L : List (Fin 7 × Fin 7)) (r c : Fin 7) :
    (if ø L r c then (1 : Õ) else 0) =
      (L.map λ p => if p.1 = r ∧ p.2 = c then (1 : Õ) else 0).sum := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    by_cases h : a.1 = r ∧ a.2 = c
    · have b : ø (a :: tl) r c = !(ø tl r c) := by simp [ø, h]
      rw [b, if_pos h]
      cases ø tl r c <;> decide
    · have b : ø (a :: tl) r c = ø tl r c := by simp [ø, h]
      rw [b, if_neg h, ὖ]

lemma ᾀ (j i : List (Fin 7 × Fin 7)) (r c : Fin 7) :
    ((ἃ j i).map λ p => if p.1 = r ∧ p.2 = c then (1 : Õ) else 0).sum =
      ∑ k : Fin 7, (if ø j r k then (1 : Õ) else 0) *
        (if ø i k c then (1 : Õ) else 0) := by
  simp_rw [Ϻ]
  induction j with
  | nil => simp [ἃ]
  | cons a tl ih =>
    simp only [ἃ, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, add_mul, Ἢ]
    change ((i.filterMap λ m => if a.2 = m.1 then some (a.1, m.2) else none).map
      λ p => if p.1 = r ∧ p.2 = c then (1 : Õ) else 0).sum +
      ((ἃ tl i).map λ p => if p.1 = r ∧ p.2 = c then (1 : Õ) else 0).sum = _
    rw [ih]
    refine Ă (· + _) ?_
    rw [ŭ a.2]
    · by_cases e : a.1 = r
      · subst e; simp only [true_and, if_true, 𝕙]
        clear ih
        induction i with
        | nil => rfl
        | cons b tl2 ih2 =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases d : a.2 = b.1
          · rw [if_pos d, List.map_cons, List.sum_cons, ih2]
            simp [d.symm]
          · rw [if_neg d, ih2]
            have l : ¬ (b.1 = a.2 ∧ b.2 = c) := λ h => d h.1.symm
            simp [l]
      · simp only [e, false_and, if_false, 𝓡]
        clear ih
        induction i with
        | nil => rfl
        | cons b tl2 ih2 =>
          simp only [List.filterMap_cons]
          by_cases d : a.2 = b.1
          · rw [if_pos d, List.map_cons, List.sum_cons, ih2]; simp [e]
          · rw [if_neg d, ih2]
    · intro k _ o; simp [Ne.symm o]
    · simp

lemma 𝓶 (u v : B) (r c : Fin 7) :
    (∑ k : Fin 7, õ u r k * õ v k c) =
      match ß u v with | some w => õ w r c | none => 0 := by
  unfold õ ἧ
  rw [← ᾀ, ← Ϻ]
  have a := ῑ _ _ (ἀ (ἀ Ά u (å u)) v (å v)) r c
  rw [a]
  cases ß u v with
  | none => rfl
  | some w => rfl

lemma 𝓷 :
    (Ϥ 7).all (λ r => (Ϥ 7).all (λ c =>
      (∑ i : Fin 5, õ (Û i) r c) == (if r = c then (1 : Õ) else 0))) = true := by
  decide

def 𝕚 (a : Λ) (x : Ç) : Ç :=
  ⟨λ r => ∑ u : B, a.É u * Ğ u x.Ë r⟩

instance : Ö Λ Ç where
  smul := 𝕚
  one_smul x := ϥ (Ω λ r => by
    change (∑ u : B, ὦ.É u * Ğ u x.Ë r) = x.Ë r
    have l : ∀ u : B, ὦ.É u * Ğ u x.Ë r = ∑ i : Fin 5, if u = Û i then Ğ (Û i) x.Ë r else 0 := λ u => by
      simp only [ὦ]; by_cases h : ∃ i : Fin 5, u = Û i
      · obtain ⟨j, d⟩ := h
        rw [if_pos ⟨j, d⟩, 𝕙, ŭ j (λ i _ q => if_neg λ e => q (Ă (λ z : B => z.1.1) (d.symm.trans e)).symm) (by simp), if_pos d, d]
      · rw [if_neg h, 𝓡]; exact (Ὦ λ i _ => if_neg λ e => h ⟨i, e⟩).symm
    simp_rw [l]; rw [ᾴ]
    rw [ı rfl λ i _ => by rw [ŭ (Û i) (λ u _ s => if_neg s) (by simp), if_pos rfl]]
    simp_rw [Ē]; rw [ᾴ]
    trans (∑ c : Fin 7, (∑ i : Fin 5, õ (Û i) r c) * x.Ë c)
    · exact ı rfl λ c _ => (Finset.sum_mul ..).symm
    · simp_rw [λ c : Fin 7 => ᾧ (ἀ (ἀ 𝓷 r (Ũ r)) c (Ũ c))]
      rw [ŭ r (λ c _ p => by simp [Ne.symm p]) (by simp)]; simp)
  mul_smul a b x := ϥ (Ω λ r => by
    change (∑ w : B, (a * b).É w * Ğ w x.Ë r) = ∑ u : B, a.É u * Ğ u (λ k => ∑ v : B, b.É v * Ğ v x.Ë k) r
    have m : (∑ w : B, (a * b).É w * Ğ w x.Ë r) =
        ∑ u : B, ∑ v : B, ∑ c : Fin 7, a.É u * b.É v * ((match ß u v with | some w => õ w r c | none => 0) * x.Ë c) := by
      trans (∑ w : B, ∑ c : Fin 7, ∑ u : B, ∑ v : B, if ß u v = some w then a.É u * b.É v * (õ w r c * x.Ë c) else 0)
      · exact ı rfl λ w _ => by rw [Ē, 𝓼]; exact ı rfl λ c _ => by rw [Ŋ, 𝕋]; exact ı rfl λ u _ => by rw [𝕋]; exact ı rfl λ v _ => by split_ifs <;> simp
      · rw [ᾴ]; trans (∑ c : Fin 7, ∑ u : B, ∑ v : B, ∑ w : B, if ß u v = some w then a.É u * b.É v * (õ w r c * x.Ë c) else 0)
        · exact ı rfl λ c _ => by rw [ᾴ]; exact ı rfl λ u _ => ᾴ
        · rw [ᾴ]; exact ı rfl λ u _ => by rw [ᾴ]; exact ı rfl λ v _ => ı rfl λ c _ => by cases hm : ß u v with | none => simp | some w0 => rw [ŭ w0 (λ w _ t => by simp [Ne.symm t]) (by simp)]; simp
    have o : (∑ u : B, a.É u * Ğ u (λ k => ∑ v : B, b.É v * Ğ v x.Ë k) r) =
        ∑ u : B, ∑ v : B, ∑ c : Fin 7, a.É u * b.É v * ((∑ k : Fin 7, õ u r k * õ v k c) * x.Ë c) :=
      ı rfl λ u _ => by simp_rw [Ē, 𝓼]; rw [ᾴ]; exact ı rfl λ v _ => by rw [ᾴ]; exact ı rfl λ c _ => by rw [𝕋, 𝓼]; exact ı rfl λ k _ => by ring
    rw [m, o]; exact ı rfl λ u _ => ı rfl λ v _ => ı rfl λ c _ => by rw [𝓶])
  smul_zero a := ϥ (Ω λ r => by change (∑ u : B, a.É u * Ğ u 0 r) = 0; exact Ὦ λ u _ => by rw [Ē]; simp)
  smul_add a x y := ϥ (Ω λ r => by
    change (∑ u : B, a.É u * Ğ u (x.Ë + y.Ë) r) = (∑ u : B, a.É u * Ğ u x.Ë r) + ∑ u : B, a.É u * Ğ u y.Ë r
    rw [← Ἢ]; exact ı rfl λ u _ => by simp_rw [Ē, Pi.add_apply, mul_add, Ἢ, mul_add])
  add_smul a b x := ϥ (Ω λ r => by
    change (∑ u : B, (a.É u + b.É u) * Ğ u x.Ë r) = (∑ u : B, a.É u * Ğ u x.Ë r) + ∑ u : B, b.É u * Ğ u x.Ë r
    rw [← Ἢ]; exact ı rfl λ u _ => add_mul _ _ _)
  zero_smul x := ϥ (Ω λ r => by change (∑ u : B, (0 : Õ) * Ğ u x.Ë r) = 0; simp)

instance : ī Õ Λ Ç where
  smul_assoc c a x := by
    apply ϥ; funext r
    change (∑ u : B, c * a.É u * Ğ u x.Ë r) = c * ∑ u : B, a.É u * Ğ u x.Ë r
    rw [𝓼]
    exact ı rfl λ u _ => 𝒶

def Å (j : Fin 7) : Ç := ⟨λ i => if i = j then 1 else 0⟩

lemma ď (u : B) (x : Ç) : Ã u • x = ⟨Ğ u x.Ë⟩ := by
  apply ϥ; funext r; change (∑ v : B, (Ã u).É v * Ğ v x.Ë r) = Ğ u x.Ë r
  rw [ŭ u]
  · simp [Ã]
  · intro v _ a; simp [Ã, a]
  · simp

lemma 𝓩 (x : Ç) : x = ∑ j : Fin 7, x.Ë j • Å j := by
  apply ϥ; funext i
  have b : (∑ j : Fin 7, x.Ë j • Å j).Ë i = ∑ j : Fin 7, x.Ë j * (Å j).Ë i := by
    induction (Finset.univ : Finset (Fin 7)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [𝒳, 𝒳]
      change (x.Ë a • Å a).Ë i + (∑ j ∈ s, x.Ë j • Å j).Ë i = _
      rw [ih]; rfl
  rw [b, ŭ i]
  · simp [Å]
  · intro j _ c; simp [Å, Ne.symm c]
  · simp

def Č : Ĉ →ₗ[Λ] Ç where
  toFun p := p.1.1 • Å 0 + p.2.1 • Å 4
  map_add' p q := by
    change (p.1.1 + q.1.1) • Å 0 + (p.2.1 + q.2.1) • Å 4 =
      (p.1.1 • Å 0 + p.2.1 • Å 4) + (q.1.1 • Å 0 + q.2.1 • Å 4)
    rw [𝔸, 𝔸]; abel
  map_smul' a p := by
    change (a * p.1.1) • Å 0 + (a * p.2.1) • Å 4 =
      a • (p.1.1 • Å 0 + p.2.1 • Å 4)
    rw [𝔲, 𝒹, 𝒹]

def Ī (j : Fin 7) : Ĉ :=
  match j.1 with
  | 0 => (0, Î.Ě (ì 2 4 2 rfl) rfl)
  | 1 => (Î.Ě (ì 0 4 4 rfl) rfl, 0)
  | 2 => (Î.Ě (ì 0 3 3 rfl) rfl, Î.Ě (ì 2 3 2 rfl) rfl)
  | 3 => (Î.Ě (ì 0 3 3 rfl) rfl, 0)
  | 4 => (Î.Ě (ì 0 2 2 rfl) rfl, Î.Ě (ì 2 2 1 rfl) rfl)
  | 5 => (0, Î.Ě (ì 2 2 2 rfl) rfl)
  | 6 => (0, Î.Ě (ì 2 1 1 rfl) rfl)
  | _ => 0

def ὣ (x : À Ç) : Ĉ :=
  ∑ j : Fin 7, x.1.Ë j • Ī j

def ϵ (j : Fin 7) : List (Bool × B) :=
  match j.1 with
  | 0 => [(true, ì 2 4 2 rfl)]
  | 1 => [(false, ì 0 4 4 rfl)]
  | 2 => [(false, ì 0 3 3 rfl), (true, ì 2 3 2 rfl)]
  | 3 => [(false, ì 0 3 3 rfl)]
  | 4 => [(false, ì 0 2 2 rfl), (true, ì 2 2 1 rfl)]
  | 5 => [(true, ì 2 2 2 rfl)]
  | 6 => [(true, ì 2 1 1 rfl)]
  | _ => []

def Ó (l : List (Bool × B)) (p : Bool × B) : Õ :=
  l.foldl (λ a x => if x == p then a + 1 else a) 0

lemma Ĳ (p : Bool × B) : Ó [] p = 0 := rfl

lemma ğ (x : Bool × B) (l : List (Bool × B)) (p : Bool × B) :
    Ó (x :: l) p = (if x = p then 1 else 0) + Ó l p := by
  have d : ∀ (l : List (Bool × B)) (a : Õ),
      l.foldl (λ c y => if y == p then c + 1 else c) a = a + Ó l p := by
    intro l; induction l with
    | nil => intro a; simp [Ó]
    | cons y ys ih =>
      intro a
      simp only [Ó, List.foldl_cons]
      rw [ih, ih (if y == p then 0 + 1 else 0)]
      by_cases e : y = p
      · subst e; simp only [beq_self_eq_true, ↓reduceIte, ὖ, 𝓢]
      · have b : (y == p) = false := beq_false_of_ne e
        simp only [b, Bool.false_eq_true, ↓reduceIte, ὖ]
  unfold Ó
  rw [List.foldl_cons, d]
  by_cases h : x = p
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, ὖ]; rfl
  · have b : (x == p) = false := beq_false_of_ne h
    simp only [h, b, Bool.false_eq_true, ↓reduceIte]; rfl

lemma ὰ (a b : List (Bool × B)) (p : Bool × B) :
    Ó (a ++ b) p = Ó a p + Ó b p := by
  induction a with
  | nil => simp [Ĳ]
  | cons x xs ih => simp [ğ, ih, 𝓢]

lemma Ł {l : List (Bool × B)} {p : Bool × B} (h : p ∉ l) :
    Ó l p = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [ğ, ih (λ c => h (List.mem_cons_of_mem x c))]
    have b : x ≠ p := λ a => h (a ▸ List.mem_cons_self ..)
    simp [b]

def ῒ (u : B) (j : Fin 7) : List (Bool × B) :=
  (ς (ķ u)).flatMap λ a => if a.2 == j then ϵ a.1 else []

def ΐ (u : B) (j : Fin 7) : List (Bool × B) :=
  (ϵ j).filterMap λ a => (ß u a.2).map λ w => (a.1, w)

lemma ᾃ :
    ă.all (λ u => (Ϥ 7).all (λ j =>
      let a := ῒ u j
      let b := ΐ u j
      (a ++ b).all λ p => Ó a p == Ó b p)) = true := by
  decide

lemma Ὴ (b : Fin 7 × Fin 7) (a : List (Fin 7 × Fin 7)) (r : Fin 7) :
    (if ø (b :: a) r b.2 then (1 : Õ) else 0) =
    (if r = b.1 then 1 else 0) + (if ø a r b.2 then (1 : Õ) else 0) := by
  unfold ø
  simp only [List.foldr_cons]
  by_cases hr : r = b.1
  · subst hr
    simp only [and_self, ↓reduceIte]
    cases List.foldr (λ p c => if p.1 = b.1 ∧ p.2 = b.2 then !c else c) false a <;> decide
  · simp [hr, Ne.symm hr]

lemma 𝒥 (j : Fin 7) (w : B) :
    (Ī j).1.1.É w = Ó (ϵ j) (false, w) := by
  fin_cases j <;>
    (simp [Ī, ϵ, ğ, Ĳ, Î.Ě, Ã, ì, eq_comm]; try rfl)

lemma 𝒦 (j : Fin 7) (w : B) :
    (Ī j).2.1.É w = Ó (ϵ j) (true, w) := by
  fin_cases j <;>
    (simp [Ī, ϵ, ğ, Ĳ, Î.Ě, Ã, ì, eq_comm]; try rfl)

lemma Ρ (u : B) (L : List (Bool × B)) (b : Bool) (w : B) :
    (Ã u * ⟨λ v => Ó L (b, v)⟩).É w =
    Ó (L.filterMap λ l => (ß u l.2).map λ o => (l.1, o)) (b, w) := by
  induction L with
  | nil =>
    have m : (⟨λ v => Ó [] (b, v)⟩ : Λ) = 0 := Ἣ (Ω λ _ => rfl)
    rw [m, 𝓛]; rfl
  | cons a tl ih =>
    have e : (⟨λ v => Ó (a :: tl) (b, v)⟩ : Λ) =
        (if a.1 = b then Ã a.2 else 0) + ⟨λ v => Ó tl (b, v)⟩ :=
      Ἣ (Ω λ v => by
        simp only [Κ, ğ]
        by_cases d : a.1 = b
        · simp only [d, ↓reduceIte, Ã]
          by_cases j : v = a.2
          · subst j; have p : a = (a.1, a.2) := rfl; rw [← d]; simp
          · have c : a ≠ (b, v) := λ h => j (Ă Prod.snd h).symm
            simp [j, c]
        · have c : a ≠ (b, v) := λ h => d (Ă Prod.fst h)
          simp [d, c])
    rw [e, mul_add, Κ, ih, List.filterMap_cons]
    cases hm : ß u a.2 with
    | none =>
      simp only [Option.map_none]
      split_ifs with d
      · rw [Ï, hm]; simp
      · simp
    | some z =>
      simp only [Option.map_some, ğ]
      by_cases d : a.1 = b
      · rw [if_pos d, Ï, hm]
        by_cases i : z = w
        · subst i; simp [Ã, d]
        · simp [Ã, i, Ne.symm i]
      · have c : (a.1, z) ≠ (b, w) := λ h => d (Ă Prod.fst h)
        simp [d, c]

lemma ὤ (c : Fin 7 → Ĉ) (b : Fin 7 → List (Bool × B)) (f : B → B)
    (m : ∀ j w, (c j).1.1.É w = Ó (b j) (false, w))
    (o : ∀ j w, (c j).2.1.É w = Ó (b j) (true, w))
    (e : ∀ u j p, Ó ((ς (f u)).flatMap λ d => if d.2 == j then b d.1 else []) p =
      Ó ((b j).filterMap λ z => (ß u z.2).map λ w => (z.1, w)) p)
    (u : B) (j : Fin 7) : (∑ r : Fin 7, õ (f u) r j • c r) = Ã u • c j := by
  have i : ∀ (p : Bool × B),
      Ó ((ς (f u)).flatMap λ d => if d.2 == j then b d.1 else []) p =
      ∑ r : Fin 7, õ (f u) r j * Ó (b r) p := by
    intro p
    suffices ∀ l : List (Fin 7 × Fin 7),
        Ó (l.flatMap λ d => if d.2 == j then b d.1 else []) p =
        ∑ r : Fin 7, (if ø l r j then (1 : Õ) else 0) * Ó (b r) p from this _
    intro l; induction l with
    | nil => simp [Ĳ, ø]
    | cons d rest ih =>
      simp only [List.flatMap_cons, ὰ, ih]
      by_cases x : d.2 = j
      · subst x; simp only [beq_self_eq_true, ↓reduceIte]
        simp_rw [Ὴ, add_mul, Ἢ]; congr 1
        rw [ŭ d.1]; · simp
        · intro r _ hr; simp [hr]
        · simp
      · have y : (d.2 == j) = false := beq_false_of_ne x
        simp only [y, Bool.false_eq_true, ↓reduceIte, Ĳ, ὖ]
        refine ı rfl λ r _ => ?_
        have : ø (d :: rest) r j = ø rest r j := by
          unfold ø; simp only [List.foldr_cons]; simp [show ¬(d.1 = r ∧ d.2 = j) from λ h => x h.2]
        rw [this]
  have q : ∀ (s : Finset (Fin 7)) w, (∑ r ∈ s, õ (f u) r j • c r).1.1.É w = ∑ r ∈ s, õ (f u) r j * (c r).1.1.É w := by
    intro s w; induction s using Finset.cons_induction with | empty => rfl | cons a s _ ih => rw [𝒳, 𝒳, Prod.fst_add, Î.Ὣ, Κ, ih]; rfl
  have t : ∀ (s : Finset (Fin 7)) w, (∑ r ∈ s, õ (f u) r j • c r).2.1.É w = ∑ r ∈ s, õ (f u) r j * (c r).2.1.É w := by
    intro s w; induction s using Finset.cons_induction with | empty => rfl | cons a s _ ih => rw [𝒳, 𝒳, Prod.snd_add, Î.Ὣ, Κ, ih]; rfl
  refine Ϡ (ĳ (Ἣ (Ω λ w => ?_))) (ĳ (Ἣ (Ω λ w => ?_)))
  · rw [q]; simp_rw [m]; rw [← i, e]
    change _ = (Ã u * (c j).1.1).É w
    rw [show (c j).1.1 = ⟨λ v => Ó (b j) (false, v)⟩ from Ἣ (funext (m j)), Ρ]
  · rw [t]; simp_rw [o]; rw [← i, e]
    change _ = (Ã u * (c j).2.1).É w
    rw [show (c j).2.1 = ⟨λ v => Ó (b j) (true, v)⟩ from Ἣ (funext (o j)), Ρ]

lemma Ύ (u : B) (x : À Ç) : ὣ (Ã u • x) = Ã u • ὣ x := by
  have c : ∀ j : Fin 7, (∑ r : Fin 7, õ (ķ u) r j • Ī r) = Ã u • Ī j :=
    ὤ Ī ϵ ķ 𝒥 𝒦 (λ u j p => by
      have a := ἀ (ἀ ᾃ u (å u)) j (Ũ j)
      change Ó (ῒ u j) p = Ó (ΐ u j) p
      by_cases b : p ∈ ῒ u j ++ ΐ u j
      · exact ᾧ (ἀ a p b)
      · rw [Ł (λ h => b (List.mem_append_left _ h)),
            Ł (λ h => b (List.mem_append_right _ h))]) u
  unfold ὣ
  rw [show (Ã u • x : À Ç).1 = ⟨Ğ (ķ u) x.1.Ë⟩ by change ą (Ã u) • x.1 = _; rw [ĵ, ď]]
  simp only [Ē]
  trans (∑ j : Fin 7, x.1.Ë j • (∑ r : Fin 7, õ (ķ u) r j • Ī r))
  · trans (∑ r : Fin 7, ∑ j : Fin 7, (õ (ķ u) r j * x.1.Ë j) • Ī r)
    · refine ı rfl λ r _ => 𝔧
    · rw [ᾴ]; refine ı rfl λ j _ => ?_; rw [ῠ]; refine ı rfl λ r _ => by rw [𝕦, 𝒹]
  · simp_rw [c, ῠ]; exact ı rfl λ j _ => smul_comm _ _ _

def ť : À Ç →ₗ[Λ] Ĉ where
  toFun := ὣ
  map_add' x y := by
    unfold ὣ; rw [← Ἢ]
    exact ı rfl λ j _ => add_smul _ _ _
  map_smul' a x := by
    have b : ∀ (c : Õ) (y : À Ç), ὣ (c • y) = c • ὣ y := by
      intro c y; unfold ὣ; rw [ῠ]
      exact ı rfl λ j _ => mul_smul _ _ _
    let d : À Ç →ₗ[Õ] Ĉ :=
      (ᾓ ὣ (λ e h => by
          unfold ὣ; rw [← Ἢ]
          exact ı rfl λ j _ => add_smul _ _ _) b)
    change d (a • x) = a • d x
    rw [š a, 𝔧, 𝔧, ᾦ]
    refine ı rfl λ u _ => ?_
    rw [𝓋, 𝓋, Ε]
    exact Ă (a.É u • ·) (Ύ u x)

lemma Ļ : Č ∘ₗ ť = 0 := by
  have a : ∀ j : Fin 7, Č (Ī j) = 0 := by
    have h : (Ϥ 7).all (λ j => (Ϥ 7).all λ r => (Č (Ī j)).Ë r == 0) = true := by
      decide
    intro j; apply ϥ; funext r
    exact ᾧ (ἀ (ἀ h j (Ũ j)) r (Ũ r))
  apply Ô; intro x; apply ϥ; funext r
  change (Č (∑ j : Fin 7, x.1.Ë j • Ī j)).Ë r = 0
  rw [ᾦ]
  have b : (∑ j : Fin 7, Č (x.1.Ë j • Ī j)) = 0 :=
    Ὦ λ j _ => by
      have c : Č (x.1.Ë j • Ī j) = x.1.Ë j • Č (Ī j) := by
        have := Ε Č (algebraMap Õ Λ (x.1.Ë j)) (Ī j)
        have _h := this; simp only [algebraMap_smul] at _h; exact _h
      rw [c, a j, ᾲ]
  rw [b]; rfl

lemma ϝ : Ἷ ť := (𝕌 ť).mpr λ z x => by
  have e : ∀ w, ∑ j : Fin 7, z.1.Ë j * (Ī j).1.1.É w = 0 := λ w => by
    have b : ∀ s : Finset (Fin 7), (∑ j ∈ s, z.1.Ë j • Ī j).1.1.É w = ∑ j ∈ s, z.1.Ë j * (Ī j).1.1.É w := λ s => by
      induction s using Finset.cons_induction with | empty => rfl | cons a s _ ih => rw [𝒳, 𝒳, Prod.fst_add, Î.Ὣ, Κ, ih]; rfl
    exact (b 𝔩).symm.trans (Ă (λ p : Ĉ => p.1.1.É w) x)
  have d : ∀ w, ∑ j : Fin 7, z.1.Ë j * (Ī j).2.1.É w = 0 := λ w => by
    have c : ∀ s : Finset (Fin 7), (∑ j ∈ s, z.1.Ë j • Ī j).2.1.É w = ∑ j ∈ s, z.1.Ë j * (Ī j).2.1.É w := λ s => by
      induction s using Finset.cons_induction with | empty => rfl | cons a s _ ih => rw [𝒳, 𝒳, Prod.snd_add, Î.Ὣ, Κ, ih]; rfl
    exact (c 𝔩).symm.trans (Ă (λ p : Ĉ => p.2.1.É w) x)
  have l : ∀ j : Fin 7, (Ī j).1.1.É (ì 0 4 4 rfl) = if j = 1 then 1 else 0 := by decide
  have m : ∀ j : Fin 7, (Ī j).1.1.É (ì 0 3 3 rfl) = if j = 2 ∨ j = 3 then 1 else 0 := by decide
  have o : ∀ j : Fin 7, (Ī j).1.1.É (ì 0 2 2 rfl) = if j = 4 then 1 else 0 := by decide
  have q : ∀ j : Fin 7, (Ī j).2.1.É (ì 2 4 2 rfl) = if j = 0 then 1 else 0 := by decide
  have r : ∀ j : Fin 7, (Ī j).2.1.É (ì 2 3 2 rfl) = if j = 2 then 1 else 0 := by decide
  have t : ∀ j : Fin 7, (Ī j).2.1.É (ì 2 2 2 rfl) = if j = 5 then 1 else 0 := by decide
  have u : ∀ j : Fin 7, (Ī j).2.1.É (ì 2 1 1 rfl) = if j = 6 then 1 else 0 := by decide
  have B : z.1.Ë 1 = 0 := by have h := e (ì 0 4 4 rfl); simp_rw [l] at h; rw [Ό] at h; simpa using h
  have v : z.1.Ë 2 + z.1.Ë 3 = 0 := by have h := e (ì 0 3 3 rfl); simp_rw [m] at h; rw [Ό] at h; simpa using h
  have D : z.1.Ë 4 = 0 := by have h := e (ì 0 2 2 rfl); simp_rw [o] at h; rw [Ό] at h; simpa using h
  have A : z.1.Ë 0 = 0 := by have h := d (ì 2 4 2 rfl); simp_rw [q] at h; rw [Ό] at h; simpa using h
  have y : z.1.Ë 2 = 0 := by have h := d (ì 2 3 2 rfl); simp_rw [r] at h; rw [Ό] at h; simpa using h
  have C : z.1.Ë 3 = 0 := by rwa [y, ὖ] at v
  have E : z.1.Ë 5 = 0 := by have h := d (ì 2 2 2 rfl); simp_rw [t] at h; rw [Ό] at h; simpa using h
  have G : z.1.Ë 6 = 0 := by have h := d (ì 2 1 1 rfl); simp_rw [u] at h; rw [Ό] at h; simpa using h
  exact Υ (ϥ (Ω λ i => by fin_cases i <;> simp [A, B, y, C, D, E, G]; all_goals rfl))

lemma Ŝ : ὁ Č := by
  intro y
  let a : Fin 7 → Ĉ := λ j =>
    match j.1 with
    | 0 => (Î.Ě (ì 0 0 0 rfl) rfl, 0)
    | 1 => (0, Î.Ě (ì 2 0 0 rfl) rfl)
    | 2 => (0, Î.Ě (ì 2 1 0 rfl) rfl)
    | 3 => (Î.Ě (ì 0 1 1 rfl) rfl, Î.Ě (ì 2 1 0 rfl) rfl)
    | 4 => (0, Î.Ě (ì 2 2 0 rfl) rfl)
    | 5 => (0, Î.Ě (ì 2 2 1 rfl) rfl)
    | 6 => (0, Î.Ě (ì 2 3 1 rfl) rfl)
    | _ => 0
  have b : ∀ j : Fin 7, Č (a j) = Å j := by
    have h : (Ϥ 7).all (λ j => (Ϥ 7).all λ r => (Č (a j)).Ë r == (Å j).Ë r) = true := by
      decide
    intro j; apply ϥ; funext r
    exact ᾧ (ἀ (ἀ h j (Ũ j)) r (Ũ r))
  refine ⟨∑ j : Fin 7, y.Ë j • a j, ?_⟩
  rw [ᾦ]
  trans (∑ j : Fin 7, y.Ë j • Å j)
  · refine ı rfl λ j _ => ?_
    have c : Č (y.Ë j • a j) = y.Ë j • Č (a j) := by
      have := Ε Č (algebraMap Õ Λ (y.Ë j)) (a j)
      have _h := this; simp only [algebraMap_smul] at _h; exact _h
    rw [c, b j]
  · exact (𝓩 y).symm

lemma ô : Č.ker = ť.range := by
  classical
  have C : ∀ l : Fin 5, Module.finrank Õ (Î l) = Fintype.card { w : B // w.1.1 = l } := by
    intro l
    have b : ∀ (a : Λ) (w : B), (a * Í l).É w = if w.1.1 = l then a.É w else 0 := by
      intro a w; simp only [Ŋ, Í, Ã]
      by_cases c : w.1.1 = l
      · rw [if_pos c, ŭ w]
        · exact (ŭ (Û l) (λ v _ j => by simp [j]) (by simp)).trans (by simp [← c, ŵ])
        · intro u _ E; exact Ὦ λ v _ => by
            by_cases j : v = Û l
            · subst j; by_cases i : u.1.1 = l
              · rw [← i, ŵ]; simp [E]
              · rw [ϋ _ _ (Ne.symm i)]; simp
            · simp [j]
        · simp
      · rw [if_neg c]
        exact Ὦ λ u _ => Ὦ λ v _ => by
          by_cases s : ß u v = some w
          · have t : v ≠ Û l := λ h => c (((ħ u v w).mp s).2.1.trans (by rw [h]; rfl))
            simp [s, t]
          · simp [s]
    let e : Î l ≃ₗ[Õ] ({ w : B // w.1.1 = l } → Õ) :=
      { toFun := λ x w => x.1.É w.1
        invFun := λ f => ⟨⟨λ w => if h : w.1.1 = l then f ⟨w, h⟩ else 0⟩, by
          apply Ἣ; funext w; rw [b]; dsimp; split_ifs <;> rfl⟩
        left_inv := λ x => ĳ (Ἣ (Ω λ w => by
          have h := Ă (λ a : Λ => a.É w) x.þ
          rw [b] at h; dsimp; split_ifs with c
          · rfl
          · rw [← h, if_neg c]))
        right_inv := λ f => Ω λ ⟨w, c⟩ => by simp [c]
        map_add' := λ _ _ => rfl, map_smul' := λ _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi]
  have D : Module.finrank Õ Ç = 7 := by
    let e : Ç ≃ₗ[Õ] (Fin 7 → Õ) := ⟨⟨⟨Ç.Ë, λ _ _ => rfl⟩, λ _ _ => rfl⟩, Ç.mk, λ _ => rfl, λ _ => rfl⟩
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have o : Module.finrank Õ (À Ç) = 7 := by
    let e : À Ç ≃ₗ[Õ] Ç := ⟨⟨⟨À.val, λ _ _ => rfl⟩, λ _ _ => rfl⟩, À.mk, λ _ => rfl, λ _ => rfl⟩
    rw [e.finrank_eq, D]
  have d : Module.finrank Õ Ĉ = 14 := by
    rw [Module.finrank_prod, C 0, C 2]
    have G : Fintype.card { w : B // w.1.1 = 0 } = 5 := by decide
    have H : Fintype.card { w : B // w.1.1 = 2 } = 9 := by decide
    omega
  let m := Č.restrictScalars Õ
  let A := ť.restrictScalars Õ
  have r : A.range ≤ m.ker := by rintro _ ⟨x, rfl⟩; exact á Ļ x
  have y : Module.finrank Õ (A.range) = 7 := by rw [LinearMap.finrank_range_of_inj (f := A) ϝ, o]
  have z : Module.finrank Õ (m.ker) = 7 := by
    have h := 𝔹 m
    rw [(LinearMap.range_eq_top (f := m)).mpr Ŝ, finrank_top, D, d] at h; omega
  have q := Submodule.eq_of_le_of_finrank_eq r (y.trans z.symm)
  ext p; exact (SetLike.ext_iff.mp q p).symm

def ö : Ç →ₗ[Λ] Ĩ :=
  (ź Ą).comp ((Ñ ť) ∘ₗ (ũ (Ç)))

def Ś : Ĩ →ₗ[Λ] À Ç :=
  (Ñ Č) ∘ₗ ź Ą.symm

lemma ϫ : Ś ∘ₗ ö = 0 := Ô λ x => by
  simp only [Ň, Ś, ö, ῥ,
    𝓂, ἲ]
  have h := á Ļ ⟨x⟩
  exact Ă À.mk h

lemma Ὀ : Ἷ ö := by
  intro x y h
  have a : ť ⟨x⟩ = ť ⟨y⟩ := by
    have := Ă (À.val ∘ Ą.symm) h
    simpa [ö, À.map, À.Θ] using this
  exact Ă À.val (ϝ a)

lemma ű : ὁ Ś := by
  intro y
  obtain ⟨p, a⟩ := Ŝ y.1
  refine ⟨Ą ⟨p⟩, ?_⟩
  apply Υ; apply ϥ; funext r; simpa [Ś, À.map] using Ă (λ m : Ç => m.Ë r) a

lemma ė : Ś.ker = ö.range := by
  ext q
  simp only [ň, ώ]
  constructor
  · intro b
    have a : (Ą.symm q).1 ∈ Č.ker := by
      simp only [ň]
      exact Ă À.val b
    rw [ô] at a
    obtain ⟨x, c⟩ := a
    refine ⟨x.1, ?_⟩
    apply Ą.symm.injective
    apply Υ
    simpa [ö, À.map, À.Θ] using c
  · rintro ⟨x, rfl⟩
    exact á ϫ x

def ã : Ç →ₗ[Λ] Ç where
  toFun x := ⟨λ i => if i = 1 then x.Ë 0 else 0⟩
  map_add' x y := by
    apply ϥ; funext i; change (if i = 1 then x.Ë 0 + y.Ë 0 else 0) =
      (if i = 1 then x.Ë 0 else 0) + (if i = 1 then y.Ë 0 else 0)
    split_ifs <;> simp
  map_smul' a x := by
    have b : ă.all (λ u => (Ϥ 7).all (λ r => (Ϥ 7).all λ c =>
        (if r = 1 then õ u 0 c else (0 : Õ)) == (if c = 0 then õ u r 1 else 0))) = true := by
      decide
    apply ϥ; funext r
    change (if r = 1 then ∑ u : B, a.É u * Ğ u x.Ë 0 else 0) =
      ∑ u : B, a.É u * Ğ u (λ i => if i = 1 then x.Ë 0 else 0) r
    have e : (if r = 1 then ∑ u : B, a.É u * Ğ u x.Ë 0 else 0) =
        ∑ u : B, a.É u * ∑ c : Fin 7, (if r = 1 then õ u 0 c else 0) * x.Ë c := by
      split_ifs with hr
      · rfl
      · simp
    have j : (∑ u : B, a.É u * Ğ u (λ i => if i = 1 then x.Ë 0 else 0) r) =
        ∑ u : B, a.É u * ∑ c : Fin 7, (if c = 0 then õ u r 1 else 0) * x.Ë c := by
      refine ı rfl λ u _ => Ă (a.É u * ·) ?_
      rw [Ē, ŭ (1 : Fin 7), ŭ (0 : Fin 7)]
      · simp
      · intro c _ d; simp [d]
      · simp
      · intro c _ d; simp [d]
      · simp
    rw [e, j]
    refine ı rfl λ u _ => Ă (a.É u * ·) (ı rfl λ c _ => ?_)
    have h := ᾧ (ἀ (ἀ
      (ἀ b u (å u)) r (Ũ r)) c (Ũ c))
    rw [h]

lemma Œ : ã ∘ₗ ã = 0 := by
  apply Ô; intro x; apply ϥ; funext i
  change (if i = 1 then (if (0 : Fin 7) = 1 then x.Ë 0 else 0) else 0) = 0
  have a : (0 : Fin 7) ≠ 1 := by decide
  simp [a]

lemma ή : æ (ö ∘ₗ ã ∘ₗ Č) = 1 :=
  ᾧ (by decide : æ (ö ∘ₗ ã ∘ₗ Č) == 1)

lemma 𝓠 : æ (ö ∘ₗ Č) = 0 := by
  have h : æ (ö ∘ₗ Č) == 0 := by decide
  exact ᾧ h

end Ç

section

open Ç

abbrev Ì.prod (P Q : Ì) : Ì := ⟨P.Â × Q.Â⟩

def Á {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] (f : X →ₗ[Λ] Y) : Prop :=
  ∃ (P : Ì) (g : X →ₗ[Λ] P.Â) (h : P.Â →ₗ[Λ] Y), f = h ∘ₗ g

lemma đ {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] : Á (0 : X →ₗ[Λ] Y) :=
  ⟨Ō, 0, 0, by simp⟩

lemma ĺ {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] {f : X →ₗ[Λ] Y} (a : Á f) :
    Á (-f) := by
  rcases a with ⟨P, g, h, rfl⟩
  exact ⟨P, g, -h, by ext x; simp⟩

lemma Ò {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] {a b : X →ₗ[Λ] Y}
    (e : Á a) (h : Á b) :
    Á (a + b) := by
  rcases e with ⟨P1, c, i, rfl⟩
  rcases h with ⟨P2, d, j, rfl⟩
  exact ⟨Ì.prod P1 P2, c.prod d, i.coprod j, Ô λ _ => rfl⟩

lemma é {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] {a b : X →ₗ[Λ] Y}
    (c : Á a) (d : Á b) :
    Á (a - b) := by
  rw [𝔗]; exact Ò c (ĺ d)

lemma ę {ι : Type*} {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] (s : Finset ι) (f : ι → (X →ₗ[Λ] Y))
    (b : ∀ i ∈ s, Á (f i)) :
    Á (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [đ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Ò (b a (Finset.mem_insert_self a s))
      (ih λ i c => b i (Finset.mem_insert_of_mem c))

lemma Ć {X Y : ξ} [ë X] [Ö Λ X]
    [Ö Õ X] [ī Õ Λ X]
    [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y]
    (c : Õ) {f : X →ₗ[Λ] Y} (a : Á f) :
    Á (c • f) := by
  rcases a with ⟨P, g, h, rfl⟩
  refine ⟨P, g, c • h, ?_⟩
  ext x; rfl

lemma Æ {X Y Z : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] [ë Z] [Ö Λ Z]
    (u : Y →ₗ[Λ] Z) {f : X →ₗ[Λ] Y} (a : Á f) :
    Á (u ∘ₗ f) := by
  rcases a with ⟨P, g, h, rfl⟩
  exact ⟨P, g, u ∘ₗ h, rfl⟩

lemma Ê {X Y Z : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] [ë Z] [Ö Λ Z]
    {f : Y →ₗ[Λ] Z} (a : Á f) (v : X →ₗ[Λ] Y) :
    Á (f ∘ₗ v) := by
  rcases a with ⟨P, g, h, rfl⟩
  exact ⟨P, g ∘ₗ v, h, rfl⟩

lemma Ý {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] {f : X →ₗ[Λ] Y} (a : Á f) :
    Á (Ñ f) := by
  rcases a with ⟨P, g, h, rfl⟩
  exact ⟨Ì.Ŷ.obj P, Ñ g, Ñ h, by ext x; rfl⟩

lemma Ā {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] (f : X →ₗ[Λ] Y) :
    Á (Ñ f) ↔ Á f := by
  constructor
  · intro h
    have b := Ý h
    have a : f = (ὅ (Y)).comp
        ((Ñ (Ñ f)) ∘ₗ (ũ (X))) := by
      ext x; rfl
    rw [a]
    exact Æ _ (Ê b _)
  · exact Ý

lemma Ġ {X Y : ξ} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] (P : Ì) (π : P.Â →ₗ[Λ] Y)
    (hπ : ὁ π) (f : X →ₗ[Λ] Y) :
    Á f ↔ ∃ g : X →ₗ[Λ] P.Â, f = π ∘ₗ g := by
  constructor
  · rintro ⟨Q, g, h, rfl⟩
    have := Q.proj
    obtain ⟨h', hh'⟩ := 𝔎 π h hπ
    exact ⟨h' ∘ₗ g, by rw [← ĥ, hh']⟩
  · rintro ⟨g, rfl⟩
    exact ⟨P, g, π, rfl⟩

lemma Ϧ {X Y : ξ} [ë X] [Ö Λ X]
    [Ö Õ X] [ī Õ Λ X]
    [ë Y] [Ö Λ Y] [Ö Õ Y] [ī Õ Λ Y]
    (P : Ì) (κ : X →ₗ[Λ] P.Â)
    (hκ : Ἷ κ) (f : X →ₗ[Λ] Y) :
    Á f ↔ ∃ h : P.Â →ₗ[Λ] Y, f = h ∘ₗ κ := by
  constructor
  · rintro ⟨Q, g, h, rfl⟩
    obtain ⟨g', hg'⟩ := Ì.injective Q κ hκ g
    exact ⟨h ∘ₗ g', by rw [ĥ, hg']⟩
  · rintro ⟨h, rfl⟩
    exact ⟨P, κ, h, rfl⟩

lemma ļ {X : ξ} [ë X] [Ö Λ X] (f : X →ₗ[Λ] Ç) :
    Á f ↔ ∃ g : X →ₗ[Λ] Ĉ, f = Č ∘ₗ g :=
  Ġ Ō Č Ŝ f

lemma ἥ {Y : ξ} [ë Y] [Ö Λ Y]
    [Ö Õ Y] [ī Õ Λ Y] (f : Ç →ₗ[Λ] Y) :
    Á f ↔ ∃ h : Ĩ →ₗ[Λ] Y, f = h ∘ₗ ö :=
  Ϧ ἤ ö Ὀ f

lemma Ų {X : ξ} [ë X] [Ö Λ X]
    (f : X →ₗ[Λ] À Ç) :
    Á f ↔ ∃ g : X →ₗ[Λ] Ĩ, f = Ś ∘ₗ g :=
  Ġ ἤ Ś ű f

def Ţ (j : Fin 7) : Ĉ :=
  match j.1 with
  | 0 => (0, Î.Ě (ì 2 0 0 rfl) rfl)
  | 2 => (0, Î.Ě (ì 2 1 1 rfl) rfl)
  | 4 => (0, Î.Ě (ì 2 2 1 rfl) rfl)
  | 5 => (0, Î.Ě (ì 2 2 2 rfl) rfl)
  | 6 => (0, Î.Ě (ì 2 3 2 rfl) rfl)
  | _ => 0

def Ἓ (j : Fin 7) : List (Bool × B) :=
  match j.1 with
  | 0 => [(true, ì 2 0 0 rfl)]
  | 2 => [(true, ì 2 1 1 rfl)]
  | 4 => [(true, ì 2 2 1 rfl)]
  | 5 => [(true, ì 2 2 2 rfl)]
  | 6 => [(true, ì 2 3 2 rfl)]
  | _ => []

def ι (u : B) (j : Fin 7) : List (Bool × B) :=
  (ς u).flatMap λ a => if a.2 == j then Ἓ a.1 else []

def ῂ (u : B) (j : Fin 7) : List (Bool × B) :=
  (Ἓ j).filterMap λ a => (ß u a.2).map λ w => (a.1, w)

lemma ὼ :
    ă.all (λ u => (Ϥ 7).all (λ j =>
      let a := ι u j
      let b := ῂ u j
      (a ++ b).all λ p => Ó a p == Ó b p)) = true := by
  decide

def ᾐ (x : Ç) : Ĉ := ∑ j : Fin 7, x.Ë j • Ţ j

lemma 𝒴 (j : Fin 7) : (Ţ j).1 = 0 := by fin_cases j <;> rfl

lemma Ὼ (j : Fin 7) (w : B) :
    (Ţ j).2.1.É w = Ó (Ἓ j) (true, w) := by
  fin_cases j <;>
    (simp [Ţ, Ἓ, ğ, Ĳ, Î.Ě, Ã, ì, eq_comm]; try rfl)

lemma ῡ (u : B) (x : Ç) : ᾐ (Ã u • x) = Ã u • ᾐ x := by
  have c : ∀ j : Fin 7, (∑ r : Fin 7, õ u r j • Ţ r) = Ã u • Ţ j :=
    ὤ Ţ Ἓ id
      (λ j w => by rw [𝒴]; fin_cases j <;> simp [Ἓ, ğ, Ĳ])
      Ὼ (λ u j p => by
        have a := ἀ (ἀ ὼ u (å u)) j (Ũ j)
        change Ó (ι u j) p = Ó (ῂ u j) p
        by_cases b : p ∈ ι u j ++ ῂ u j
        · exact ᾧ (ἀ a p b)
        · rw [Ł (λ h => b (List.mem_append_left _ h)),
              Ł (λ h => b (List.mem_append_right _ h))]) u
  unfold ᾐ; rw [ď]; simp only [Ē]
  trans (∑ j : Fin 7, x.Ë j • (∑ r : Fin 7, õ u r j • Ţ r))
  · trans (∑ r : Fin 7, ∑ j : Fin 7, (õ u r j * x.Ë j) • Ţ r)
    · refine ı rfl λ r _ => 𝔧
    · rw [ᾴ]; refine ı rfl λ j _ => ?_; rw [ῠ]; refine ı rfl λ r _ => by rw [𝕦, 𝒹]
  · simp_rw [c, ῠ]; exact ı rfl λ j _ => smul_comm _ _ _

def 𝕏 : Ç →ₗ[Λ] Ĉ where
  toFun := ᾐ
  map_add' x y := by
    unfold ᾐ; rw [← Ἢ]
    exact ı rfl λ j _ => add_smul _ _ _
  map_smul' a x := by
    let b : Ç →ₗ[Õ] Ĉ :=
      (ᾓ ᾐ (λ d e => by
          unfold ᾐ; rw [← Ἢ]
          exact ı rfl λ j _ => add_smul _ _ _) (λ c y => by
          unfold ᾐ; rw [ῠ]
          exact ı rfl λ j _ => mul_smul _ _ _))
    change b (a • x) = a • b x
    rw [š a, 𝔧, 𝔧, ᾦ]
    refine ı rfl λ u _ => ?_
    rw [𝓋, 𝓋, Ε]
    exact Ă (a.É u • ·) (ῡ u x)

def ϕ : Ç →ₗ[Λ] Ç := Č ∘ₗ 𝕏

lemma ñ : Á ϕ := ⟨Ō, 𝕏, Č, rfl⟩

lemma Ϲ (x : Ç) :
    ϕ x = ⟨λ i => if i = 1 then x.Ë 0 else if i = 5 then x.Ë 4 else 0⟩ := by
  have b : ∀ j : Fin 7, Č (Ţ j) = (if j = 0 then Å 1 else if j = 4 then Å 5 else 0) := by
    have h : (Ϥ 7).all (λ j => (Ϥ 7).all λ r =>
      (Č (Ţ j)).Ë r == (if j = 0 then Å 1 else if j = 4 then Å 5 else (0 : Ç)).Ë r) = true := by
      decide
    intro j; apply ϥ; funext r
    exact ᾧ (ἀ (ἀ h j (Ũ j)) r (Ũ r))
  change Č (∑ j : Fin 7, x.Ë j • Ţ j) = _
  rw [ᾦ]
  have c : (∑ j : Fin 7, Č (x.Ë j • Ţ j)) = x.Ë 0 • Å 1 + x.Ë 4 • Å 5 := by
    have a : ∀ j : Fin 7, Č (x.Ë j • Ţ j) =
        x.Ë j • (if j = 0 then Å 1 else if j = 4 then Å 5 else 0) := by
      intro j
      have d : Č (x.Ë j • Ţ j) = x.Ë j • Č (Ţ j) := by
        have := Ε Č (algebraMap Õ Λ (x.Ë j)) (Ţ j)
        simp only [algebraMap_smul] at this; exact this
      rw [d, b j]
    simp_rw [a, Ό]
    simp
  rw [c]
  apply ϥ; funext i
  fin_cases i <;> simp [Å]

lemma Ἤ : ϕ ∘ₗ ã = 0 := by
  apply Ô; intro x; apply ϥ; funext i; rw [Ň, Ϲ]; simp [ã]

lemma Ἦ : ã ∘ₗ ϕ = 0 := by
  apply Ô; intro x; apply ϥ; funext i; rw [Ň]; change (if i = 1 then (ϕ x).Ë 0 else 0) = 0
  rw [Ϲ]; simp

lemma 𝔄 : ϕ ∘ₗ ϕ = 0 := by
  apply Ô; intro x; apply ϥ; funext i; rw [Ň, Ϲ, Ϲ]; simp

lemma ᾶ {Y : ξ} [ë Y] [Ö Λ Y] {f g : Ç →ₗ[Λ] Y}
    (a : f (Å 0) = g (Å 0)) (b : f (Å 4) = g (Å 4)) : f = g := Ô λ x => by
  obtain ⟨p, rfl⟩ := Ŝ x
  change f (p.1.1 • Å 0 + p.2.1 • Å 4) = g (p.1.1 • Å 0 + p.2.1 • Å 4)
  rw [Ÿ, Ÿ, Ε, Ε, Ε, Ε, a, b]

lemma Ķ (h : Ç →ₗ[Λ] Ç) :
    h = (h (Å 0)).Ë 0 • Ť + ((h (Å 0)).Ë 1 + (h (Å 4)).Ë 5) • ã + (h (Å 4)).Ë 5 • ϕ := by
  have d : Í 0 • Å 0 = Å 0 := ϥ (Ω λ r => ᾧ (ἀ (by decide : (Ϥ 7).all (λ r => (Í 0 • Å 0).Ë r == (Å 0).Ë r) = true) r (Ũ r)))
  have e : Í 2 • Å 4 = Å 4 := ϥ (Ω λ r => ᾧ (ἀ (by decide : (Ϥ 7).all (λ r => (Í 2 • Å 4).Ë r == (Å 4).Ë r) = true) r (Ũ r)))
  have t : Ã (ì 0 2 2 rfl) • Å 0 = Ã (ì 2 2 1 rfl) • Å 4 :=
    ϥ (Ω λ r => ᾧ (ἀ (by decide : (Ϥ 7).all (λ r => (Ã (ì 0 2 2 rfl) • Å 0).Ë r == (Ã (ì 2 2 1 rfl) • Å 4).Ë r) = true) r (Ũ r)))
  have v : ∀ (k : Fin 5) (p : Fin 7 → Bool),
      (Ϥ 7).all (λ i => (Ϥ 7).all λ j => õ (Û k) i j == if p i ∧ i = j then (1 : Õ) else 0) = true →
      ∀ x : Ç, Í k • x = ⟨λ i => if p i then x.Ë i else 0⟩ := λ k p o x => by
    rw [Í, ď]; refine ϥ (Ω λ i => ?_)
    change Ğ (Û k) x.Ë i = _; rw [Ē]
    have z : ∀ j : Fin 7, õ (Û k) i j = if p i ∧ i = j then 1 else 0 := λ j => ᾧ (ἀ (ἀ o i (Ũ i)) j (Ũ j))
    simp_rw [z]; rw [ŭ i (λ j _ y => by simp [Ne.symm y]) (by simp)]; cases p i <;> simp
  have q : h (Å 0) = (h (Å 0)).Ë 0 • Å 0 + (h (Å 0)).Ë 1 • Å 1 := by
    have l : Í 0 • h (Å 0) = h (Å 0) := by rw [← Ε, d]
    rw [← l, v 0 (λ i => i == 0 || i == 1) (by decide)]; refine ϥ (Ω λ i => by fin_cases i <;> simp [Å])
  have s : h (Å 4) = (h (Å 4)).Ë 4 • Å 4 + (h (Å 4)).Ë 5 • Å 5 := by
    have l : Í 2 • h (Å 4) = h (Å 4) := by rw [← Ε, e]
    rw [← l, v 2 (λ i => i == 4 || i == 5) (by decide)]; refine ϥ (Ω λ i => by fin_cases i <;> simp [Å])
  have a : (h (Å 0)).Ë 0 = (h (Å 4)).Ë 4 := by
    have w := Ă (λ m : Ç => (h m).Ë 5) t
    rw [Ε, Ε, q, s, 𝔲, 𝔲] at w
    have b : ∀ (u : B) (k : Fin 7) (c : Õ), (Ã u • (c • Å k)).Ë 5 = c * õ u 5 k := λ u k c => by
      rw [𝕔, ď]; change c * Ğ u (Å k).Ë 5 = _
      rw [Ē, ŭ k (λ j _ y => by simp [Å, y]) (by simp)]; simp [Å]
    change (Ã (ì 0 2 2 rfl) • ((h (Å 0)).Ë 0 • Å 0)).Ë 5 + (Ã (ì 0 2 2 rfl) • ((h (Å 0)).Ë 1 • Å 1)).Ë 5 =
      (Ã (ì 2 2 1 rfl) • ((h (Å 4)).Ë 4 • Å 4)).Ë 5 + (Ã (ì 2 2 1 rfl) • ((h (Å 4)).Ë 5 • Å 5)).Ë 5 at w
    rw [b, b, b, b, show õ (ì 0 2 2 rfl) 5 0 = 1 by decide, show õ (ì 0 2 2 rfl) 5 1 = 0 by decide,
      show õ (ì 2 2 1 rfl) 5 4 = 1 by decide, show õ (ì 2 2 1 rfl) 5 5 = 0 by decide] at w
    simpa using w
  refine ᾶ ?_ ?_
  · rw [q]; refine ϥ (Ω λ i => by simp only [Ŧ, Γ, Ἆ, Ϲ]; fin_cases i <;> simp [ã, Å, 𝓢, Ď])
  · rw [s, ← a]; refine ϥ (Ω λ i => by simp only [Ŧ, Γ, Ἆ, Ϲ]; fin_cases i <;> simp [ã, Å])

lemma ῃ : Í 0 • Å 0 = Å 0 := by
  apply ϥ; funext r
  have a : (Ϥ 7).all (λ r => (Í 0 • Å 0).Ë r == (Å 0).Ë r) = true := by decide
  exact ᾧ (ἀ a r (Ũ r))

lemma ῄ : Í 2 • Å 4 = Å 4 := by
  apply ϥ; funext r
  have a : (Ϥ 7).all (λ r => (Í 2 • Å 4).Ë r == (Å 4).Ë r) = true := by decide
  exact ᾧ (ἀ a r (Ũ r))

lemma 𝓜 : Ã (ì 0 2 2 rfl) • Å 0 = Ã (ì 2 2 1 rfl) • Å 4 := by
  apply ϥ; funext r
  have a : (Ϥ 7).all (λ r =>
    (Ã (ì 0 2 2 rfl) • Å 0).Ë r == (Ã (ì 2 2 1 rfl) • Å 4).Ë r) = true := by decide
  exact ᾧ (ἀ a r (Ũ r))

lemma ἄ (x : Ç) : Í 4 • x = 0 := by
  apply ϥ; funext r; rw [Í, ď]
  change Ğ (Û 4) x.Ë r = 0
  rw [Ē]
  exact Ὦ λ c _ => by
    have b : õ (Û 4) r c = 0 := by
      have a : (Ϥ 7).all (λ r => (Ϥ 7).all λ c =>
          õ (Û 4) r c == 0) = true := by decide
      exact ᾧ (ἀ (ἀ a r (Ũ r)) c (Ũ c))
    rw [b, 𝓡]

lemma δ (x : À Ç) : Í 0 • x = 0 := by
  apply Υ
  change ą (Í 0) • x.1 = 0
  rw [Ĺ]
  exact ἄ x.1

def 𝔢 : Ĉ →ₗ[Λ] À Ç where
  toFun p := p.2.1 • ⟨Å 4⟩
  map_add' p q := by change (p.2.1 + q.2.1) • _ = _; rw [𝔸]
  map_smul' a p := by
    simp only [𝕧]
    change (a * p.2.1) • (⟨Å 4⟩ : À Ç) = a • (p.2.1 • ⟨Å 4⟩)
    rw [𝒹]

lemma 𝔇 : 𝔢 (𝕏 (Å 0)) = 0 := by
  have b : 𝕏 (Å 0) = Ţ 0 := by
    change ∑ j : Fin 7, (Å 0).Ë j • Ţ j = Ţ 0
    rw [ŭ (0 : Fin 7)]
    · simp [Å]
    · intro j _ d; simp [Å, d]
    · simp
  rw [b]; apply Υ; apply ϥ; funext r
  have a : ķ (ì 2 0 0 rfl) = ì 2 4 2 rfl := by decide
  change (ą (Ã (ì 2 0 0 rfl)) • Å 4).Ë r = 0
  rw [ĵ, a, ď]
  change Ğ (ì 2 4 2 rfl) (Å 4).Ë r = 0
  have c : (Ϥ 7).all (λ r => Ğ (ì 2 4 2 rfl) (Å 4).Ë r == 0) = true := by decide
  exact ᾧ (ἀ c r (Ũ r))

lemma 𝔈 : 𝔢 (𝕏 (Å 4)) = ⟨Å 5⟩ := by
  have b : 𝕏 (Å 4) = Ţ 4 := by
    change ∑ j : Fin 7, (Å 4).Ë j • Ţ j = Ţ 4
    rw [ŭ (4 : Fin 7)]
    · simp [Å]
    · intro j _ d; simp [Å, d]
    · simp
  rw [b]; apply Υ; apply ϥ; funext r
  have a : ķ (ì 2 2 1 rfl) = ì 2 2 1 rfl := by decide
  change (ą (Ã (ì 2 2 1 rfl)) • Å 4).Ë r = (Å 5).Ë r
  rw [ĵ, a, ď]
  change Ğ (ì 2 2 1 rfl) (Å 4).Ë r = (Å 5).Ë r
  have c : (Ϥ 7).all (λ r => Ğ (ì 2 2 1 rfl) (Å 4).Ë r == (Å 5).Ë r) = true := by decide
  exact ᾧ (ἀ c r (Ũ r))

lemma Ϸ (h : Ç →ₗ[Λ] À Ç) : Á h := by
  have a : ∀ x : À Ç, Í 2 • x = ⟨⟨λ i => if i = 4 ∨ i = 5 then x.1.Ë i else 0⟩⟩ := by
    intro x; apply Υ; apply ϥ; funext i
    change (ą (Í 2) • x.1).Ë i = _
    rw [Ĺ, Í, ď]
    fin_cases i <;>
      (change Ğ (Û 2) x.1.Ë _ = _; rw [Ē, Ό];
       simp [õ, ἧ, ς, ø, Û])
  have o : h (Å 0) = 0 := by rw [← ῃ, Ε, δ]
  have p : h (Å 4) = (h (Å 4)).1.Ë 4 • ⟨Å 4⟩ + (h (Å 4)).1.Ë 5 • ⟨Å 5⟩ := by
    have q : Í 2 • h (Å 4) = h (Å 4) := by rw [← Ε, ῄ]
    rw [← q, a]
    apply Υ; apply ϥ; funext i
    change (if i = 4 ∨ i = 5 then (h (Å 4)).1.Ë i else 0) =
      (h (Å 4)).1.Ë 4 * (Å 4).Ë i + (h (Å 4)).1.Ë 5 * (Å 5).Ë i
    fin_cases i <;> simp [Å]
  have b : (h (Å 4)).1.Ë 4 = 0 := by
    have l := Ă (λ m : Ç => (h m).1.Ë 5) 𝓜
    rw [Ε, Ε, o, ᾲ, p, 𝔲] at l
    have r : ķ (ì 2 2 1 rfl) = ì 2 2 1 rfl := by decide
    have d : ∀ (k : Fin 7) (c : Õ),
        (Ã (ì 2 2 1 rfl) • (c • (⟨Å k⟩ : À Ç))).1.Ë 5 =
        c * õ (ì 2 2 1 rfl) 5 k := by
      intro k c
      change (ą (Ã (ì 2 2 1 rfl)) • (c • Å k)).Ë 5 = _
      rw [ĵ, r, 𝕔, ď]
      change c * Ğ (ì 2 2 1 rfl) (Å k).Ë 5 = _
      rw [Ē, ŭ k]
      · simp [Å]
      · intro j _ u; simp [Å, u]
      · simp
    change (0 : Õ) =
        (Ã (ì 2 2 1 rfl) • ((h (Å 4)).1.Ë 4 • (⟨Å 4⟩ : À Ç))).1.Ë 5 +
        (Ã (ì 2 2 1 rfl) • ((h (Å 4)).1.Ë 5 • (⟨Å 5⟩ : À Ç))).1.Ë 5 at l
    rw [d, d] at l
    have s : õ (ì 2 2 1 rfl) 5 4 = 1 := by decide
    have t : õ (ì 2 2 1 rfl) 5 5 = 0 := by decide
    rw [s, t, 𝕎, 𝓛, ἵ] at l
    exact l.symm
  have e : h = ((h (Å 4)).1.Ë 5 • 𝔢) ∘ₗ 𝕏 := by
    apply ᾶ
    · rw [o, Ň, Γ, 𝔇, ᾲ]
    · rw [Ň, Γ, 𝔈]
      conv_lhs => rw [p, b, 𝓰, ὖ]
  exact ⟨Ō, 𝕏, (h (Å 4)).1.Ë 5 • 𝔢, e⟩

lemma ſ (h : Ç →ₗ[Λ] À Ç) : h ∘ₗ ã = 0 := Ô λ x => by
  have a : Í 0 • ã x = ã x := by
    rw [Í, ď]; apply ϥ; funext i
    change Ğ (Û 0) (ã x).Ë i = (ã x).Ë i
    rw [Ē, Ό]
    fin_cases i <;> simp [ã, õ, ἧ, ς, ø, Û]
  change h (ã x) = 0
  rw [← a, Ε, δ]

lemma ἱ (h : À Ç →ₗ[Λ] Ç) : h ∘ₗ (Ñ ã) = 0 := Ô λ x => by
  have a : Í 4 • Ñ ã x = Ñ ã x := by
    apply Υ
    change ą (Í 4) • ã x.1 = ã x.1
    rw [Ĺ, Í, ď]; apply ϥ; funext i
    change Ğ (Û 0) (ã x.1).Ë i = (ã x.1).Ë i
    rw [Ē, Ό]
    fin_cases i <;> simp [ã, õ, ἧ, ς, ø, Û]
  change h (Ñ ã x) = 0
  rw [← a, Ε, ἄ]

lemma œ (h : À Ç →ₗ[Λ] Ç) : Á h := by
  have b : Á ((Ñ h) ∘ₗ (ũ (Ç))) :=
    Ϸ _
  have c : Á (Ñ h) := by
    have a : Ñ h =
        ((Ñ h) ∘ₗ (ũ (Ç))).comp
          (ὅ (Ç)) := by
      ext x; rfl
    rw [a]; exact Ê b _
  exact (Ā h).mp c

def ĝ : Ĉ →ₗ[Λ] Ĉ where
  toFun p := (0, ⟨p.1.1 * Ã (ì 2 0 0 rfl), by
    rw [𝒶, Í, Ï]
    have h : ß (ì 2 0 0 rfl) (Û 2) = some (ì 2 0 0 rfl) := by decide
    rw [h]⟩)
  map_add' p q := Ϡ (add_zero 0).symm (ĳ (add_mul p.1.1 q.1.1 _))
  map_smul' a p := Ϡ (smul_zero a).symm (ĳ (mul_assoc a p.1.1 _))

lemma Ń : Č ∘ₗ ĝ = ã ∘ₗ Č := by
  have b : Č (ĝ (Î.ţ 0, 0)) = ã (Č (Î.ţ 0, 0)) := by
    have hl : ĝ (Î.ţ 0, 0) = (0, Î.Ě (ì 2 0 0 rfl) rfl) := by
      refine Ϡ rfl (ĳ ?_)
      change Í 0 * Ã (ì 2 0 0 rfl) = Ã (ì 2 0 0 rfl)
      rw [Í, Ï]
      have d : ß (Û 0) (ì 2 0 0 rfl) = some (ì 2 0 0 rfl) := by decide
      rw [d]
    rw [hl]; apply ϥ; funext r
    have a : (Ϥ 7).all (λ r =>
      (Č (0, Î.Ě (ì 2 0 0 rfl) rfl)).Ë r == (ã (Č (Î.ţ 0, 0))).Ë r) = true := by decide
    exact ᾧ (ἀ a r (Ũ r))
  have c : Č (ĝ (0, Î.ţ 2)) = ã (Č (0, Î.ţ 2)) := by
    have hl : ĝ (0, Î.ţ 2) = 0 := Ϡ rfl (ĳ (𝓡))
    rw [hl, ū]; apply ϥ; funext r
    have a : (Ϥ 7).all (λ r =>
      (0 : Ç).Ë r == (ã (Č (0, Î.ţ 2))).Ë r) = true := by decide
    exact ᾧ (ἀ a r (Ũ r))
  apply Ô; intro p
  rw [𝒩 p]
  simp only [Ň, Ÿ, Ε]
  rw [show Č (ĝ (Î.ţ 0, 0)) = ã (Č (Î.ţ 0, 0)) from b,
      show Č (ĝ (0, Î.ţ 2)) = ã (Č (0, Î.ţ 2)) from c]

lemma Ř : ĝ ∘ₗ ť = ť ∘ₗ (Ñ (ã + ϕ)) := by
  have a : ∀ j : Fin 7, ĝ (Ī j) = if j = 4 then Ī 5 else 0 := λ j => by
    fin_cases j
    · exact Ϡ rfl (ĳ (𝓡))
    · refine Ϡ rfl (ĳ ?_); change Ã (ì 0 4 4 rfl) * Ã (ì 2 0 0 rfl) = 0
      rw [Ï, show ß (ì 0 4 4 rfl) (ì 2 0 0 rfl) = none by decide]
    · refine Ϡ rfl (ĳ ?_); change Ã (ì 0 3 3 rfl) * Ã (ì 2 0 0 rfl) = 0
      rw [Ï, show ß (ì 0 3 3 rfl) (ì 2 0 0 rfl) = none by decide]
    · refine Ϡ rfl (ĳ ?_); change Ã (ì 0 3 3 rfl) * Ã (ì 2 0 0 rfl) = 0
      rw [Ï, show ß (ì 0 3 3 rfl) (ì 2 0 0 rfl) = none by decide]
    · refine Ϡ rfl (ĳ ?_); change Ã (ì 0 2 2 rfl) * Ã (ì 2 0 0 rfl) = Ã (ì 2 2 2 rfl)
      rw [Ï, show ß (ì 0 2 2 rfl) (ì 2 0 0 rfl) = some (ì 2 2 2 rfl) by decide]
    · exact Ϡ rfl (ĳ (𝓡))
    · exact Ϡ rfl (ĳ (𝓡))
  refine Ô λ x => ?_
  have b : ĝ (ť x) = x.1.Ë 4 • Ī 5 := by
    change ĝ (∑ j : Fin 7, x.1.Ë j • Ī j) = _
    rw [ᾦ]; simp_rw [ó, a, Ό]; simp
  have c : ť (Ñ (ã + ϕ) x) = x.1.Ë 4 • Ī 5 := by
    have d : (Ñ (ã + ϕ) x).1 = x.1.Ë 4 • Å 5 := ϥ (Ω λ r => by
      change (ã x.1).Ë r + (ϕ x.1).Ë r = (x.1.Ë 4 • Å 5).Ë r
      rw [Ϲ]; fin_cases r <;> simp [ã, Å, Ď])
    change (∑ j : Fin 7, (Ñ (ã + ϕ) x).1.Ë j • Ī j) = _
    rw [d, Ό]; simp [Å]
  exact b.trans c.symm

lemma 𝓥 (a : Λ) : ý (ą a) = ý a := by
  change (∑ u : B, if Ϙ u then a.É (ķ u) else 0) =
    ∑ u : B, if Ϙ u then a.É u else 0
  let e : B ≃ B := ⟨ķ, ķ, ē, ē⟩
  refine Finset.sum_equiv e (λ _ => by simp) λ u _ => ?_
  have b : Ϙ (ķ u) = Ϙ u := by
    have c : ă.all (λ u => Ϙ (ķ u) == Ϙ u) = true := by decide
    exact ᾧ (ἀ c u (å u))
  change (if Ϙ u then a.É (ķ u) else 0) = if Ϙ (ķ u) then a.É (ķ u) else 0
  rw [b]

lemma Ő (T : Ĩ →ₗ[Λ] Ĉ) :
    Ĥ T = æ ((ź Ą).comp ((Ñ T) ∘ₗ ź Ĵ.symm)) := by
  unfold Ĥ æ
  have a : Ĵ.symm (Î.ţ 0, 0) = ⟨(Î.ţ 4, 0)⟩ :=
    Υ (Ϡ (ĳ (Ĺ 0)) (ĳ (ū ą)))
  have b : Ĵ.symm (0, Î.ţ 2) = ⟨(0, Î.ţ 2)⟩ :=
    Υ (Ϡ (ĳ (ū ą)) (ĳ (Ĺ 2)))
  simp only [Ň, ῥ, a, b, À.map, Ą]
  change ý (T (Î.ţ 4, 0)).1.1 + ý (T (0, Î.ţ 2)).2.1 =
    ý (ą (T (Î.ţ 4, 0)).1.1) + ý (ą (T (0, Î.ţ 2)).2.1)
  rw [𝓥, 𝓥]

lemma Ἲ {Y : Type*} [ë Y] [Ö Λ Y]
    (α : Ĉ →ₗ[Λ] Ĩ) (v : Ĉ →ₗ[Λ] Y) (g : Y →ₗ[Λ] Ĉ) :
    let β : Ĩ →ₗ[Λ] Ĉ := ź Ĵ ∘ₗ (Ñ α) ∘ₗ ź Ą.symm
    æ (α ∘ₗ g ∘ₗ v) = Ĥ (g ∘ₗ v ∘ₗ β) := by
  intro β
  let T : Ĩ →ₗ[Λ] Ĩ := ź Ą ∘ₗ (Ñ (g ∘ₗ v)) ∘ₗ ź Ą.symm
  have a := Ᾱ α Ť T
  dsimp only at a
  rw [Ő (g ∘ₗ v ∘ₗ β)]
  rw [Ő (β ∘ₗ T ∘ₗ Ť)] at a
  have b : ź Ą ∘ₗ (Ñ (β ∘ₗ T ∘ₗ Ť)) ∘ₗ ź Ĵ.symm = α ∘ₗ g ∘ₗ v := Ô λ p => by
    change Ą ⟨Ĵ ⟨α (Ą.symm (Ą ⟨g (v (Ą.symm (Ĵ.symm p).1).1)⟩)).1⟩⟩ = α (g (v p))
    rw [Ą.symm_apply_apply]
    refine (Ă (λ q => Ą ⟨Ĵ ⟨α q⟩⟩) (Ă (λ x => g (v x)) (Ϡ (ĳ (ü _)) (ĳ (ü _))))).trans ?_
    exact Ϡ (ĳ (ü _)) (ĳ (ü _))
  have c : ź Ą ∘ₗ (Ñ (g ∘ₗ v ∘ₗ β)) ∘ₗ ź Ĵ.symm = (T ∘ₗ Ť) ∘ₗ α := Ô λ p => by
    change Ą ⟨g (v (Ĵ ⟨α (Ą.symm (Ĵ.symm p).1).1⟩))⟩ = Ą ⟨g (v (Ą.symm (α p)).1)⟩
    refine Ă (λ q => Ą ⟨g (v q)⟩) ?_
    exact Ϡ (ĳ (Ă (λ r : Ĩ => ą r.1.1) (Ă α (Ϡ (ĳ (ü _)) (ĳ (ü _))))))
      (ĳ (Ă (λ r : Ĩ => ą r.2.1) (Ă α (Ϡ (ĳ (ü _)) (ĳ (ü _))))))
  rw [← b, ← a, c]

lemma ἳ :
    (ź Ĵ).comp ((Ñ (ö ∘ₗ Č)) ∘ₗ ź Ą.symm) =
    ť ∘ₗ Ś := Ô λ p => by
  refine Ϡ (ĳ ?_) (ĳ ?_)
  · change ą (ö (Č (Ą.symm p).1)).1.1 = (ť (Ś p)).1.1
    have a : ö (Č (Ą.symm p).1) = Ą ⟨ť (Ś p)⟩ := rfl
    rw [a]; apply Ἣ; funext w; simp [Ą, ό, ü]
  · change ą (ö (Č (Ą.symm p).1)).2.1 = (ť (Ś p)).2.1
    have a : ö (Č (Ą.symm p).1) = Ą ⟨ť (Ś p)⟩ := rfl
    rw [a]; apply Ἣ; funext w; simp [Ą, ό, ü]

lemma ù {h : Ç →ₗ[Λ] Ç} (d : Á h) :
    æ (ö ∘ₗ h ∘ₗ Č) = 0 := by
  obtain ⟨g, rfl⟩ := (ļ h).mp d
  have a := Ἲ (ö ∘ₗ Č) Č g
  dsimp only at a
  rw [ἳ] at a
  have c : ö ∘ₗ ((Č ∘ₗ g) ∘ₗ Č) = (ö ∘ₗ Č) ∘ₗ g ∘ₗ Č := rfl
  rw [c, a]
  have b : g ∘ₗ Č ∘ₗ ť ∘ₗ Ś = 0 := Ô λ p => by
    simp only [Ň, ἲ]
    have e : Č (ť (Ś p)) = 0 := á Ļ (Ś p)
    rw [e, ū]
  rw [b, 𝓓]

lemma Ϯ : ¬ Á ã := by
  intro h
  have a := ù h
  rw [ή] at a
  exact one_ne_zero a

lemma 𝓒 (h : Ç →ₗ[Λ] Ç) :
    æ (ö ∘ₗ h ∘ₗ Č) = (h (Å 0)).Ë 1 + (h (Å 4)).Ë 5 := by
  conv_lhs => rw [Ķ h]
  have e : ö ∘ₗ (((h (Å 0)).Ë 0 • Ť +
      ((h (Å 0)).Ë 1 + (h (Å 4)).Ë 5) • ã + (h (Å 4)).Ë 5 • ϕ) ∘ₗ Č) =
      (h (Å 0)).Ë 0 • (ö ∘ₗ Č) +
      ((h (Å 0)).Ë 1 + (h (Å 4)).Ë 5) • (ö ∘ₗ ã ∘ₗ Č) +
      (h (Å 4)).Ë 5 • (ö ∘ₗ ϕ ∘ₗ Č) := Ô λ p => by
    simp only [Ň, Ŧ, Γ, Ἆ]
    rw [Ÿ, Ÿ, ó, ó, ó]
  have b : ∀ (c : Õ) (T : Ĉ →ₗ[Λ] Ĩ), æ (c • T) = c * æ T := by
    intro c T; unfold æ
    have d : ∀ (a : Λ), ý (c • a) = c * ý a := by
      intro a; exact Ε ý c a
    change ý (c • (T (Î.ţ 0, 0)).1.1) + ý (c • (T (0, Î.ţ 2)).2.1) = _
    rw [d, d, mul_add]
  rw [e, ŏ, ŏ, b, b, b, 𝓠, ή,
    ù ñ]
  ring

lemma Ν {Y : Type*} [ë Y] [Ö Λ Y]
    (v : Y →ₗ[Λ] Ĩ) (o : ∀ u : Ĉ →ₗ[Λ] Y, æ (v ∘ₗ u) = 0) : v = 0 := by
  have e : ∀ x : Λ, x ≠ 0 → ∃ b : Λ, ý (b * x) = 1 := λ x r => by
    have hex : ∃ u : B, x.É u ≠ 0 := by by_contra hall; push Not at hall; exact r (Ἣ (funext hall))
    obtain ⟨u, m⟩ := hex
    refine ⟨Ã (ķ (ĉ u)), ?_⟩
    rw [ř, ĵ, ē, ώ]
    generalize hc : x.É u = c at m ⊢
    fin_cases c
    · exact absurd rfl m
    · rfl
  have h : ∀ (l : Fin 5) (a : Î ⟨4 - l.1, by omega⟩) (b : Λ), ý (Í l * (b * a.1)) = ý (b * a.1) := λ l a b => by
    rw [← 𝒶, ř (Í l * b) a.1, ą.map_mul, Ĺ l, ← 𝒶, a.þ, ← ř b a.1]
  refine Ô λ y => by
    by_contra hy
    by_cases i : (v y).1.1 ≠ 0
    · obtain ⟨b, j⟩ := e (v y).1.1 i
      have d := o ⟨⟨λ p => p.1.1 • (b • y), λ _ _ => add_smul ..⟩, λ _ _ => mul_smul ..⟩
      change ý (v (Í 0 • (b • y))).1.1 + ý (v ((0 : Λ) • (b • y))).2.1 = 0 at d
      rw [𝓰, ū, Prod.snd_zero, Î.Ὤ, ū, ἵ,
        show (v (Í 0 • (b • y))).1.1 = Í 0 * (b * (v y).1.1) by rw [Ε, Ε]; rfl,
        h 0 (v y).1 b, j] at d; exact one_ne_zero d
    · push Not at i
      obtain ⟨b, j⟩ := e (v y).2.1 (λ q => hy (Ϡ (ĳ i) (ĳ q)))
      have d := o ⟨⟨λ p => p.2.1 • (b • y), λ _ _ => add_smul ..⟩, λ _ _ => mul_smul ..⟩
      change ý (v ((0 : Λ) • (b • y))).1.1 + ý (v (Í 2 • (b • y))).2.1 = 0 at d
      rw [𝓰, ū, Prod.fst_zero, Î.Ὤ, ū, ὖ,
        show (v (Í 2 • (b • y))).2.1 = Í 2 * (b * (v y).2.1) by rw [Ε, Ε]; rfl,
        h 2 (v y).2 b, j] at d; exact one_ne_zero d

lemma ἕ {Y : Type*} [ë Y] [Ö Λ Y]
    [Ö Õ Y] [ī Õ Λ Y]
    (u : Ĩ →ₗ[Λ] Y) (i : ∀ v : Y →ₗ[Λ] Ĉ, Ĥ (v ∘ₗ u) = 0) : u = 0 := by
  let u' : Ĉ →ₗ[Λ] À Y := (Ñ u) ∘ₗ ź Ĵ.symm
  have hu' : u' = 0 := Χ u' λ d => by
    let v : Y →ₗ[Λ] Ĉ := (ὅ (Ĉ)).comp
      ((Ñ ((ź Ą.symm).comp d)) ∘ₗ (ũ (Y)))
    have a := i v
    rw [Ő] at a
    have c : (ź Ą).comp ((Ñ (v ∘ₗ u)) ∘ₗ ź Ĵ.symm) = d ∘ₗ u' := Ô λ p => by
      simp only [Ň, ῥ, u', v]
      exact Ą.apply_symm_apply _
    rw [c] at a; exact a
  apply Ô; intro p
  have e := á hu' (Ĵ ⟨p⟩)
  have b := Ă À.val e
  have h : Ĵ.symm (Ĵ ⟨p⟩) = ⟨p⟩ := Ĵ.symm_apply_apply ⟨p⟩
  change u (Ĵ.symm (Ĵ ⟨p⟩)).1 = 0 at b
  rw [h] at b; exact b

lemma Ἃ {Y : Type*} [ë Y] [Ö Λ Y]
    [Ö Õ Y] [ī Õ Λ Y]
    (v : Y →ₗ[Λ] Ĉ) (h : ∀ u : Ĩ →ₗ[Λ] Y, Ĥ (v ∘ₗ u) = 0) : v = 0 := by
  let v' : À Y →ₗ[Λ] Ĩ := (ź Ą).comp (Ñ v)
  have hv' : v' = 0 := Ν v' λ b => by
    let u : Ĩ →ₗ[Λ] Y := (ὅ (Y)).comp
      ((Ñ (b ∘ₗ ź Ĵ)) ∘ₗ (ũ (Ĩ)))
    have a := h u
    rw [Ő] at a
    have c : (ź Ą).comp ((Ñ (v ∘ₗ u)) ∘ₗ ź Ĵ.symm) = v' ∘ₗ b := Ô λ p => by
      simp only [Ň, ῥ, v', u]
      have e : Ĵ ⟨(Ĵ.symm p).1⟩ = p := Ĵ.apply_symm_apply p
      change Ą ⟨v (b (Ĵ ⟨(Ĵ.symm p).1⟩)).1⟩ = Ą ⟨v (b p).1⟩
      rw [e]
    rw [c] at a; exact a
  apply Ô; intro y
  have := á hv' ⟨y⟩
  have d := Ă Ą.symm this
  simp only [v', Ň, ῥ, 𝓂,
    ἲ, ū] at d
  exact Ă À.val d

lemma ἑ {V : Type*} [ë V] [Ö Õ V]
    (S : 𝔚 Õ V) : ὁ S.subtype.dualMap := by
  intro φ
  obtain ⟨Q, a⟩ := Submodule.exists_isCompl S
  refine ⟨φ ∘ₗ (Submodule.projectionOnto S Q a), ?_⟩
  ext ⟨x, hx⟩
  change φ (Submodule.projectionOnto S Q a x) = φ ⟨x, hx⟩
  rw [Submodule.projectionOnto_apply_left a ⟨x, hx⟩]

instance instFiniteLinearMap {X Y : Type*} [ë X] [Ö Λ X]
    [ë Y] [Ö Λ Y] [Finite X] [Finite Y] : Finite (X →ₗ[Λ] Y) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

lemma Ο {m e o p : ξ}
    [ë m] [Ö Õ m] [𝓲 Õ m] [ë e] [Ö Õ e] [𝓲 Õ e] [ë o] [Ö Õ o] [𝓲 Õ o] [ë p] [Ö Õ p] [𝓲 Õ p]
    (P1 : m →ₗ[Õ] (o →ₗ[Õ] Õ)) (P2 : e →ₗ[Õ] (p →ₗ[Õ] Õ))
    (q : Ἷ P1) (r : Ἷ P1.flip) (h : Ἷ P2) (t : Ἷ P2.flip)
    (A : m →ₗ[Õ] e) (a : p →ₗ[Õ] o) (d : ∀ u v, P2 (A u) v = P1 u (a v)) (u : e) :
    u ∈ A.range ↔ ∀ v ∈ a.ker, P2 u v = 0 := by
  have i : ∀ {U V : ξ} [ë U] [Ö Õ U] [𝓲 Õ U] [ë V] [Ö Õ V] [𝓲 Õ V]
      (P : U →ₗ[Õ] (V →ₗ[Õ] Õ)), Ἷ P → Ἷ P.flip → Module.finrank Õ U = Module.finrank Õ V ∧ ὁ P := λ P hL hR => by
    have hd := le_antisymm
      ((LinearMap.finrank_le_finrank_of_injective hL).trans Subspace.dual_finrank_eq.le)
      ((LinearMap.finrank_le_finrank_of_injective hR).trans Subspace.dual_finrank_eq.le)
    exact ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans Subspace.dual_finrank_eq.symm)).mp hL⟩
  obtain ⟨C, s⟩ := i P1 q r; obtain ⟨D, w⟩ := i P2 h t
  let W : 𝔚 Õ e := (a.ker.subtype.dualMap ∘ₗ P2).ker
  have c : ∀ x : e, x ∈ W ↔ ∀ v ∈ a.ker, P2 x v = 0 := λ x => by
    simp only [W, ň, Ň, LinearMap.dualMap_apply, 𝕡, ἲ, Submodule.coe_subtype, Subtype.forall]
  have E : A.range ≤ W := by rintro _ ⟨x, rfl⟩; rw [c]; intro v G; rw [d, ň.mp G, ū]
  have B : Module.finrank Õ W + Module.finrank Õ a.ker = Module.finrank Õ e := by
    have y := 𝔹 (a.ker.subtype.dualMap ∘ₗ P2)
    rw [LinearMap.range_eq_top.mpr (λ f => let ⟨g, hg⟩ := ἑ a.ker f; let ⟨u, hu⟩ := w g; ⟨u, by rw [Ň, hu, hg]⟩), finrank_top, Subspace.dual_finrank_eq] at y
    change Module.finrank Õ a.ker + Module.finrank Õ W = _ at y; omega
  let R : 𝔚 Õ o := a.range
  have j : A.ker = (R.subtype.dualMap ∘ₗ P1).ker := by
    ext x; simp only [ň, Ň, LinearMap.dualMap_apply, 𝕡, ἲ, Submodule.coe_subtype, Subtype.forall, R, ώ]
    exact ⟨λ H _ ⟨v, G⟩ => by rw [← G, ← d, H, ū, ἲ], λ H => h (Ô λ v => by rw [d, ū, ἲ]; exact H (a v) ⟨v, rfl⟩)⟩
  have l : Module.finrank Õ A.ker + Module.finrank Õ R = Module.finrank Õ m := by
    have y := 𝔹 (R.subtype.dualMap ∘ₗ P1)
    rw [LinearMap.range_eq_top.mpr (λ f => let ⟨g, hg⟩ := ἑ R f; let ⟨u, hu⟩ := s g; ⟨u, by rw [Ň, hu, hg]⟩), finrank_top, Subspace.dual_finrank_eq, ← j] at y; omega
  have z := 𝔹 A
  have b := 𝔹 a
  rw [Submodule.eq_of_le_of_finrank_eq E (by change Module.finrank Õ R + Module.finrank Õ a.ker = _ at b; omega), c]

lemma ϓ (c : Õ) (T : Ĉ →ₗ[Λ] Ĩ) : æ (c • T) = c * æ T := by
  unfold æ; change ý (c • _) + ý (c • _) = c * (_ + _)
  rw [Ε ý, Ε ý, ᾱ, ᾱ, mul_add]

lemma ᾡ (c : Õ) (T : Ĩ →ₗ[Λ] Ĉ) : Ĥ (c • T) = c * Ĥ T := by
  unfold Ĥ; change ý (c • _) + ý (c • _) = c * (_ + _)
  rw [Ε ý, Ε ý, ᾱ, ᾱ, mul_add]

def 𝔡 (X : ξ) [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X] :
    (Ĩ →ₗ[Λ] X) →ₗ[Õ] ((X →ₗ[Λ] Ĉ) →ₗ[Õ] Õ) where
  toFun u :=
    (ᾓ (λ v => Ĥ (v ∘ₗ u)) (λ _ _ => by rw [𝔽, Ᾰ]) (λ c v => ᾡ c (v ∘ₗ u)))
  map_add' u1 u2 := Ô λ v => by
    change Ĥ (v ∘ₗ (u1 + u2)) = Ĥ (v ∘ₗ u1) + Ĥ (v ∘ₗ u2)
    rw [𝔭, Ᾰ]
  map_smul' c u := Ô λ v => by
    change Ĥ (v ∘ₗ (c • u)) = c * Ĥ (v ∘ₗ u)
    rw [show v ∘ₗ (c • u) = c • (v ∘ₗ u) from Ô λ p => ó v c (u p), ᾡ]

def 𝔠 (X : ξ) [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X] :
    (Ĉ →ₗ[Λ] X) →ₗ[Õ] ((X →ₗ[Λ] Ĩ) →ₗ[Õ] Õ) where
  toFun u :=
    (ᾓ (λ v => æ (v ∘ₗ u)) (λ _ _ => by rw [𝔽, ŏ]) (λ c v => ϓ c (v ∘ₗ u)))
  map_add' u1 u2 := Ô λ v => by
    change æ (v ∘ₗ (u1 + u2)) = æ (v ∘ₗ u1) + æ (v ∘ₗ u2)
    rw [𝔭, ŏ]
  map_smul' c u := Ô λ v => by
    change æ (v ∘ₗ (c • u)) = c * æ (v ∘ₗ u)
    rw [show v ∘ₗ (c • u) = c • (v ∘ₗ u) from Ô λ p => ó v c (u p), ϓ]

lemma Ϩ {X : ξ} [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X] [ϰ X] (h : Ç →ₗ[Λ] X) :
    Á h ↔ ∀ f : X →ₗ[Λ] Ç, æ (ö ∘ₗ f ∘ₗ h ∘ₗ Č) = 0 := by
  refine ⟨λ q f => ?_, λ d => ?_⟩
  · rw [show ö ∘ₗ f ∘ₗ h ∘ₗ Č = ö ∘ₗ ((f ∘ₗ h) ∘ₗ Č) from Ô λ _ => rfl]
    exact ù (Æ f q)
  have : 𝓲 Õ (Ĩ →ₗ[Λ] X) := 𝔴
  have : 𝓲 Õ (Ĉ →ₗ[Λ] X) := 𝔴
  have : 𝓲 Õ (X →ₗ[Λ] Ĉ) := 𝔴
  have : 𝓲 Õ (X →ₗ[Λ] Ĩ) := 𝔴
  let P1 := 𝔡 X; let P2 := 𝔠 X
  let A : (Ĩ →ₗ[Λ] X) →ₗ[Õ] (Ĉ →ₗ[Λ] X) :=
    ⟨⟨λ u => u ∘ₗ ö ∘ₗ Č, λ _ _ => 𝔽 ..⟩, λ _ _ => Ô λ _ => rfl⟩
  let b : (X →ₗ[Λ] Ĩ) →ₗ[Õ] (X →ₗ[Λ] Ĉ) :=
    ⟨⟨λ v => (ť ∘ₗ Ś) ∘ₗ v, λ _ _ => 𝔭 ..⟩, λ c v => Ô λ x => ó (ť ∘ₗ Ś) c (v x)⟩
  have i : h ∘ₗ Č ∈ A.range := by
    rw [Ο P1 P2
      ((𝕌 P1).mpr λ u o => ἕ u λ v => á o v)
      ((𝕌 P1.flip).mpr λ v l => Ἃ v λ u => á l u)
      ((𝕌 P2).mpr λ u o => Χ u λ v => á o v)
      ((𝕌 P2.flip).mpr λ v l => Ν v λ u => á l u)
      A b (λ u v => by have := Ᾱ (ö ∘ₗ Č) u v; dsimp only at this; rwa [ἳ] at this)]
    intro v l
    have j : ∀ x : X, ∃ m : Ç, ö m = v x := λ x => by
      have r : v x ∈ Ś.ker := ϝ (by simpa [b] using á (ň.mp l) x)
      rwa [ė] at r
    choose e a using j
    let f : X →ₗ[Λ] Ç := ⟨⟨e, λ _ _ => Ὀ (by rw [Ÿ, a, a, a, Ÿ])⟩,
      λ _ _ => Ὀ (by simp only [𝕧, Ε, a])⟩
    rw [show v = ö ∘ₗ f from Ô λ x => (a x).symm]; exact d f
  obtain ⟨h', hh'⟩ := i
  exact (ἥ h).mpr ⟨h', Ô λ m => by obtain ⟨p, rfl⟩ := Ŝ m; exact (á hh' p).symm⟩

lemma Ϟ {X : ξ} [ë X] [Ö Λ X] [Ö Õ X] [ī Õ Λ X] [ϰ X] (f : X →ₗ[Λ] Ç) :
    Á f ↔ ∀ h : Ç →ₗ[Λ] X, æ (ö ∘ₗ f ∘ₗ h ∘ₗ Č) = 0 := by
  refine ⟨λ A h => ?_, λ e => ?_⟩
  · rw [show ö ∘ₗ f ∘ₗ h ∘ₗ Č = ö ∘ₗ ((f ∘ₗ h) ∘ₗ Č) from Ô λ _ => rfl]
    exact ù (Ê A h)
  have : 𝓲 Õ (X →ₗ[Λ] Ĉ) := 𝔴
  have : 𝓲 Õ (X →ₗ[Λ] Ĩ) := 𝔴
  have : 𝓲 Õ (Ĩ →ₗ[Λ] X) := 𝔴
  have : 𝓲 Õ (Ĉ →ₗ[Λ] X) := 𝔴
  let P1 := (𝔡 X).flip; let P2 := (𝔠 X).flip
  let i : (X →ₗ[Λ] Ĉ) →ₗ[Õ] (X →ₗ[Λ] Ĩ) :=
    ⟨⟨λ g => (ö ∘ₗ Č) ∘ₗ g, λ _ _ => 𝔭 ..⟩, λ c g => Ô λ x => ó (ö ∘ₗ Č) c (g x)⟩
  let j : (Ĉ →ₗ[Λ] X) →ₗ[Õ] (Ĩ →ₗ[Λ] X) :=
    ⟨⟨λ v => v ∘ₗ ť ∘ₗ Ś, λ _ _ => 𝔽 ..⟩, λ _ _ => Ô λ _ => rfl⟩
  have r : ö ∘ₗ f ∈ i.range := by
    rw [Ο P1 P2
      ((𝕌 P1).mpr λ g s => Ἃ g λ w => á s w)
      ((𝕌 P1.flip).mpr λ w C => ἕ w λ g => á C g)
      ((𝕌 P2).mpr λ u B => Ν u λ v => á B v)
      ((𝕌 P2.flip).mpr λ v t => Χ v λ u => á t u)
      i j (λ g v => by have := Ἲ (ö ∘ₗ Č) v g; dsimp only at this; rwa [ἳ] at this)]
    intro v t
    have y : v ∘ₗ ť = 0 := Ô λ z => by obtain ⟨q, rfl⟩ := ű z; exact á (ň.mp t) q
    choose d b using Ŝ
    have o : ∀ p : Ĉ, v (d (Č p)) = v p := λ p => by
      have l : d (Č p) - p ∈ ť.range := ô ▸ by simp [b]
      obtain ⟨z, D⟩ := l
      exact 𝓌.mp (by rw [← Ἴ, ← D]; exact á y z)
    let h : Ç →ₗ[Λ] X := ⟨⟨λ m => v (d m),
      λ E G => by have := o (d E + d G); rw [Ÿ, b, b] at this; rw [this, Ÿ]⟩,
      λ a m => by simp only [𝕧]; have := o (a • d m); rw [Ε, b] at this; rw [this, Ε]⟩
    rw [show v = h ∘ₗ Č from Ô λ p => (o p).symm]; exact e h
  obtain ⟨g, s⟩ := r
  exact (ļ f).mpr ⟨g, Ô λ x => Ὀ (á s x).symm⟩

def ĩ (W : ξ) [ë W] [Ö Λ W]
    [Ö Õ W] [ī Õ Λ W] :
    (W →ₗ[Λ] Ç) →ₗ[Õ] ((Ç →ₗ[Λ] W) →ₗ[Õ] Õ) where
  toFun f :=
    (ᾓ (λ g => æ (ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č)) (λ d e => by
        have h : ö ∘ₗ (f ∘ₗ ((d + e) ∘ₗ ã ∘ₗ Č)) =
            ö ∘ₗ f ∘ₗ d ∘ₗ ã ∘ₗ Č + ö ∘ₗ f ∘ₗ e ∘ₗ ã ∘ₗ Č := Ô λ p => by
          simp only [Ň, Ŧ, Ÿ]
        exact (Ă æ h).trans (ŏ _ _)) (λ c g => by
        have h : ö ∘ₗ (f ∘ₗ ((c • g) ∘ₗ ã ∘ₗ Č)) =
            c • ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č := Ô λ p => by
          have i : f (c • g (ã (Č p))) = c • f (g (ã (Č p))) := by
            have := Ε f (algebraMap Õ Λ c) (g (ã (Č p)))
            simp only [algebraMap_smul] at this; exact this
          have j : ö (c • f (g (ã (Č p)))) = c • ö (f (g (ã (Č p)))) := by
            have := Ε ö (algebraMap Õ Λ c) (f (g (ã (Č p))))
            simp only [algebraMap_smul] at this; exact this
          exact (Ă ö i).trans j
        rw [h]; unfold æ
        have b : ∀ a : Λ, ý (c • a) = c * ý a := Ε ý c
        simp only [ᾱ]
        change ý (c • _) + ý (c • _) = _
        rw [b, b, mul_add]))
  map_add' f1 f2 := by
    ext g
    have h : ö ∘ₗ ((f1 + f2) ∘ₗ g ∘ₗ ã ∘ₗ Č) =
        ö ∘ₗ f1 ∘ₗ g ∘ₗ ã ∘ₗ Č + ö ∘ₗ f2 ∘ₗ g ∘ₗ ã ∘ₗ Č := Ô λ p => by
      simp only [Ň, Ŧ, Ÿ]
    exact (Ă æ h).trans (ŏ _ _)
  map_smul' c f := by
    ext g
    have h : ö ∘ₗ ((c • f) ∘ₗ g ∘ₗ ã ∘ₗ Č) =
        c • ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č := Ô λ p => by
      have := Ε ö (algebraMap Õ Λ c) (f (g (ã (Č p))))
      simp only [algebraMap_smul] at this; exact this
    change æ (ö ∘ₗ ((c • f) ∘ₗ g ∘ₗ ã ∘ₗ Č)) = c * _
    rw [h]; unfold æ
    have b : ∀ a : Λ, ý (c • a) = c * ý a := Ε ý c
    change ý (c • _) + ý (c • _) = c * (_ + _)
    rw [b, b, mul_add]

lemma ἇ {W : ξ} [ë W] [Ö Λ W]
    [Ö Õ W] [ī Õ Λ W]
    (f : W →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] W) :
    ĩ W f g = æ (ö ∘ₗ ã ∘ₗ f ∘ₗ g ∘ₗ Č) := by
  have a : Á ((f ∘ₗ g) ∘ₗ ã - ã ∘ₗ f ∘ₗ g) := by
    have hd := Ķ (f ∘ₗ g)
    have h : (f ∘ₗ g) ∘ₗ ã - ã ∘ₗ f ∘ₗ g = 0 := by
      conv_lhs => rw [hd]
      apply Ô; intro x; apply ϥ; funext i
      simp only [Ź, Ň, Ŧ,
        Γ, Ἆ, ἲ]
      have l : ϕ (ã x) = 0 := á Ἤ x
      have o : ã (ϕ x) = 0 := á Ἦ x
      have q : ã (ã x) = 0 := á Œ x
      have e : ∀ (c : Õ) (m : Ç), ã (c • m) = c • ã m := λ c m => by
        have := Ε ã (algebraMap Õ Λ c) m
        simp only [algebraMap_smul] at this; exact this
      rw [Ÿ, Ÿ, e, e, e, l, o, q]
      simp
    rw [h]; exact đ
  have j := ù a
  have d : ö ∘ₗ (((f ∘ₗ g) ∘ₗ ã - ã ∘ₗ f ∘ₗ g) ∘ₗ Č) =
      ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č + ö ∘ₗ ã ∘ₗ f ∘ₗ g ∘ₗ Č := Ô λ p => by
    have b : ∀ z : Ç, -z = z := λ z => by apply ϥ; funext i; exact CharTwo.neg_eq _
    simp only [Ň, Ŧ, 𝔗,
      LinearMap.neg_apply, b, Ÿ]
  rw [d, ŏ] at j
  exact (𝕫.mp j)

lemma ϱ {W : ξ} [ë W] [Ö Λ W]
    [Ö Õ W] [ī Õ Λ W]
    (f : W →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] W) :
    ĩ W f g = ((f ∘ₗ g) (Å 0)).Ë 0 := by
  have a : ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č = ö ∘ₗ (((f ∘ₗ g) ∘ₗ ã) ∘ₗ Č) :=
    Ô λ _ => rfl
  change æ (ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č) = _
  rw [a, 𝓒]
  have d : (f ∘ₗ g) (ã (Å 0)) = (f ∘ₗ g) (Å 1) := by
    have b : ã (Å 0) = Å 1 := by
      apply ϥ; funext r; change (if r = 1 then (Å 0).Ë 0 else 0) = (Å 1).Ë r; fin_cases r <;> decide
    rw [b]
  have e : (f ∘ₗ g) (ã (Å 4)) = 0 := by
    have c : ã (Å 4) = 0 := by
      apply ϥ; funext r; change (if r = 1 then (Å 4).Ë 0 else 0) = 0; fin_cases r <;> decide
    rw [c, ū]
  have h : (((f ∘ₗ g) ∘ₗ ã) (Å 0)).Ë 1 + (((f ∘ₗ g) ∘ₗ ã) (Å 4)).Ë 5 =
      ((f ∘ₗ g) (Å 1)).Ë 1 := by
    change ((f ∘ₗ g) (ã (Å 0))).Ë 1 + ((f ∘ₗ g) (ã (Å 4))).Ë 5 = _
    rw [d, e, 𝔳, ἵ]
  rw [h]
  conv_lhs => rw [Ķ (f ∘ₗ g)]
  simp only [Ŧ, Γ, Ἆ, Ϲ]
  simp [ã, Å]

structure 𝓵 (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] where
  k : ℕ
  g : Fin k → (Ç →ₗ[Λ] W)
  f : Fin k → (W →ₗ[Λ] Ç)
  hd : ∀ i j, ĩ W (f i) (g j) = if i = j then 1 else 0
  hr : ∀ u : Ç →ₗ[Λ] W, (∀ i, ĩ W (f i) u = 0) → Á (u ∘ₗ ã)
  hl : ∀ v : W →ₗ[Λ] Ç, (∀ i, ĩ W v (g i) = 0) → Á (ã ∘ₗ v)

def ő (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] : 𝓵 W := by
  have : 𝓲 Õ (W →ₗ[Λ] Ç) := 𝔴
  have : 𝓲 Õ (Ç →ₗ[Λ] W) := 𝔴
  let Q := ĩ W
  let R := Q.range
  let k := Module.finrank Õ R
  let o := Module.finBasis Õ R
  choose f y using λ i : Fin k => (o i).2
  let e : (Ç →ₗ[Λ] W) →ₗ[Õ] (Fin k → Õ) :=
    ⟨⟨λ u i => Q (f i) u, λ _ _ => Ω λ i => Ÿ (Q (f i)) _ _⟩,
      λ c _ => Ω λ i => Ε (Q (f i)) c _⟩
  have a : ὁ e := by
    have r : LinearIndependent Õ (λ i : Fin k => Q (f i)) := by
      rw [show (λ i : Fin k => Q (f i)) = R.subtype ∘ o from funext y]
      exact o.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
    by_contra hns
    obtain ⟨φ, x, b⟩ := Submodule.exists_le_ker_of_lt_top e.range
      (lt_top_iff_ne_top.mpr λ t => hns (LinearMap.range_eq_top.mp t))
    let c : Fin k → Õ := λ i => φ (Pi.single i 1)
    have s : ∀ v : Fin k → Õ, v = ∑ i : Fin k, v i • Pi.single i (1 : Õ) := λ v =>
      Ω λ j => by simp [Finset.sum_apply, Pi.single_apply]
    have m : ∑ i : Fin k, c i • Q (f i) = 0 := Ô λ u => by
      have p : φ (e u) = 0 := ň.mp (b (ὥ e u))
      rw [s (e u), ᾦ] at p
      simp only [Ε, ᾱ] at p
      simpa [c, e, 𝕦, Ὂ, Γ, ἲ] using p
    have l : ∀ i, c i = 0 := λ i => Fintype.linearIndependent_iff.mp r c m i
    exact x (Ô λ v => by rw [s v, ᾦ]; simp [c, l])
  choose g z using λ j : Fin k => a (Pi.single j 1)
  have h : ∀ v : W →ₗ[Λ] Ç, Q v = ∑ i : Fin k, o.repr ⟨Q v, ⟨v, rfl⟩⟩ i • Q (f i) := λ v => by
    have d := Ă 𝔷 (o.sum_repr ⟨Q v, ⟨v, rfl⟩⟩).symm
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at d
    simpa [y] using d
  have q : ∀ i j, Q (f i) (g j) = if i = j then 1 else 0 := λ i j => by
    simpa [e, Pi.single_apply, eq_comm] using 𝕞 (z j) i
  refine ⟨k, g, f, q, λ u A => (Ϩ _).mpr λ v => by change Q v u = 0; rw [h v]; simp [Q, A],
    λ v B => (Ϟ _).mpr λ u => ?_⟩
  have l : ∀ j : Fin k, o.repr ⟨Q v, ⟨v, rfl⟩⟩ j = 0 := λ j => by
    have w := B j; rw [h v] at w; simp only [Ὂ, Γ, ᾱ, q] at w; simpa using w
  have p : Q v u = 0 := by rw [h v]; simp [l]
  rwa [ἇ] at p

def Ú (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] : W →ₗ[Λ] W :=
  let B := ő W
  ∑ i : Fin B.k, (B.g i) ∘ₗ (ã ∘ₗ (B.f i))

lemma ϭ {b d : ξ} [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b] [ϰ b]
    [ë d] [Ö Λ d] [Ö Õ d] [ī Õ Λ d] [ϰ d] (φ : b →ₗ[Λ] d) :
    Á (φ ∘ₗ (Ú b) - (Ú d) ∘ₗ φ) := by
  let θ := ő b; let e := ő d
  let c : Fin e.k → Fin θ.k → Õ := λ j i => ĩ d (e.f j) (φ ∘ₗ (θ.g i))
  let a : b →ₗ[Λ] d := ∑ i : Fin θ.k, ∑ j : Fin e.k, c j i • ((e.g j) ∘ₗ (ã ∘ₗ (θ.f i)))
  have l : Á (φ ∘ₗ (Ú b) - a) := by
    rw [show φ ∘ₗ (Ú b) - a = ∑ i : Fin θ.k, ((φ ∘ₗ (θ.g i) - ∑ j : Fin e.k, c j i • e.g j) ∘ₗ ã) ∘ₗ (θ.f i) from
      Ô λ x => by simp only [Ú, a, Ź, Ň, Ὂ, Γ, ᾦ, 𝔨]; rfl]
    refine ę 𝔩 _ λ i _ => Ê (e.hr _ λ o => ?_) _
    rw [Ἴ, ᾦ]; simp only [Ε, ᾱ, e.hd]; simp [c]
  have m : Á ((Ú d) ∘ₗ φ - a) := by
    rw [show (Ú d) ∘ₗ φ - a = ∑ j : Fin e.k, (e.g j) ∘ₗ (ã ∘ₗ ((e.f j) ∘ₗ φ - ∑ i : Fin θ.k, c j i • θ.f i)) from
      Ô λ x => by
        simp only [Ú, a, Ź, Ň, Ὂ, Γ, ᾦ, Ἴ, ó]
        rw [ᾴ, ← 𝔨]]
    refine ę 𝔩 _ λ j _ => Æ _ (θ.hl _ λ h => ?_)
    rw [Ἴ, ᾦ]; simp only [Ź, Ὂ, Ε, Γ, ᾱ, θ.hd]
    rw [show ĩ b ((e.f j) ∘ₗ φ) (θ.g h) = c j h from rfl]; simp
  rw [show φ ∘ₗ (Ú b) - (Ú d) ∘ₗ φ = (φ ∘ₗ (Ú b) - a) - ((Ú d) ∘ₗ φ - a) by abel]
  exact é l m

lemma Ἐ (u : Ç →ₗ[Λ] Ç) : ã ∘ₗ u ∘ₗ ã = 0 := Ô λ x => by
  simp only [Ň, ἲ]; rw [Ķ u]; simp only [Ŧ, Γ, Ἆ, Ÿ, ó]
  rw [show ϕ (ã x) = 0 from á Ἤ x, show ã (ã x) = 0 from á Œ x]; simp

lemma ἶ (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] :
    (Ú W) ∘ₗ (Ú W) = 0 := Ô λ x => by
  let B := ő W
  simp only [Ú, Ň, Ὂ, ᾦ, ἲ]
  refine Ὦ λ j _ => Ὦ λ i _ => ?_
  have a := á (Ἐ ((B.f i) ∘ₗ (B.g j))) (B.f j x)
  simp only [Ň, ἲ] at a; rw [a, ū]

def ú (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] : W →ₗ[Λ] W :=
  Ἥ (Ú (À W))

def È (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] : W →ₗ[Λ] W :=
  Ú W + ú W

lemma ῴ {a b : ξ} [ë a] [Ö Λ a] [Ö Õ a] [ī Õ Λ a] [ϰ a]
    [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b] [ϰ b] (φ : a →ₗ[Λ] b) :
    Á (φ ∘ₗ (ú a) - (ú b) ∘ₗ φ) := by
  have c := Ý (ϭ (Ñ φ))
  rw [show φ ∘ₗ (ú a) - (ú b) ∘ₗ φ = Ἥ ((Ñ φ) ∘ₗ (Ú (À a)) - (Ú (À b)) ∘ₗ (Ñ φ)) from Ô λ _ => rfl]
  exact Æ _ (Ê c _)

lemma Ϣ {a b : ξ} [ë a] [Ö Λ a] [Ö Õ a] [ī Õ Λ a] [ϰ a]
    [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b] [ϰ b] (φ : a →ₗ[Λ] b) :
    Á (φ ∘ₗ (È a) - (È b) ∘ₗ φ) := by
  rw [show φ ∘ₗ (È a) - (È b) ∘ₗ φ = (φ ∘ₗ (Ú a) - (Ú b) ∘ₗ φ) + (φ ∘ₗ (ú a) - (ú b) ∘ₗ φ) from
    Ô λ _ => by simp only [È, Ź, Ŧ, Ň, Ÿ]; abel]
  exact Ò (ϭ φ) (ῴ φ)

lemma Ψ (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] :
    (È W) ∘ₗ (È W) = 0 := by
  let B := ő W; let d := ő (À W)
  have p := ἶ W
  have s : (ú W) ∘ₗ (ú W) = 0 := Ô λ x => Ă À.val (á (ἶ (À W)) ⟨x⟩)
  have q : (Ú W) ∘ₗ (ú W) = 0 := Ô λ x => by
    have c : ú W x = ∑ j : Fin d.k, (d.g j (ã (d.f j ⟨x⟩))).1 := by
      change (Ú (À W) ⟨x⟩).1 = _; rw [Ú, Ὂ, Ἄ]; rfl
    simp only [Ň, ἲ]; rw [c, Ú, Ὂ]; refine Ὦ λ i _ => ?_
    simp only [Ň, ᾦ]; refine Ὦ λ j _ => ?_
    let a : À Ç →ₗ[Λ] Ç := (B.f i) ∘ₗ ((ὅ (W)).comp (Ñ (d.g j)))
    have b := á (ἱ a) ⟨d.f j ⟨x⟩⟩
    simp only [Ň, ἲ] at b
    change B.g i (ã (a (Ñ ã ⟨d.f j ⟨x⟩⟩))) = 0; rw [b, ū, ū]
  have r : (ú W) ∘ₗ (Ú W) = 0 := Ô λ x => by
    change (Ú (À W) ⟨Ú W x⟩).1 = 0
    suffices Ú (À W) ⟨Ú W x⟩ = 0 by rw [this]; rfl
    rw [Ú, Ὂ]; refine Ὦ λ j _ => ?_
    have e : (⟨Ú W x⟩ : À W) = ∑ i : Fin B.k, ⟨B.g i (ã (B.f i x))⟩ :=
      Υ (by rw [Ú, Ὂ, Ἄ]; rfl)
    change d.g j (ã (d.f j ⟨Ú W x⟩)) = 0
    rw [e, ᾦ, ᾦ, ᾦ]; refine Ὦ λ i _ => ?_
    let a : Ç →ₗ[Λ] À Ç := (Ñ (d.f j)) ∘ₗ ((ũ (W)).comp (B.g i))
    have c : d.f j ⟨B.g i (ã (B.f i x))⟩ = 0 := Ă À.val (á (ſ a) (B.f i x))
    rw [c, ū, ū]
  exact Ô λ x => by
    simp only [È, Ň, Ŧ, Ÿ, ἲ]
    have h := á p x; have l := á q x; have m := á r x; have o := á s x
    simp only [Ň, ἲ] at h l m o; simp [h, l, m, o]

def ᾣ (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] : W ≃ₗ[Λ] W where
  toFun x := x + È W x
  invFun x := x + È W x
  left_inv x := by
    dsimp only; have a := á (Ψ W) x; simp only [Ň, ἲ] at a
    rw [Ÿ, a, ἵ, 𝓢, Ď, ἵ]
  right_inv x := by
    dsimp only; have a := á (Ψ W) x; simp only [Ň, ἲ] at a
    rw [Ÿ, a, ἵ, 𝓢, Ď, ἵ]
  map_add' _ _ := by rw [Ÿ]; abel
  map_smul' _ _ := by simp only [𝕧, 𝔲, Ε]

lemma Ί (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W] :
    Á (Ñ (È W) - È (À W)) := by
  have b : Á (Ñ (Ú W) - ú (À W)) := by
    have a := Ý (ϭ (ũ (W)))
    rw [show Ñ (Ú W) - ú (À W) = (ὅ (À W)).comp
      (Ñ ((ũ (W)).comp (Ú W) -
        (Ú (À (À W))) ∘ₗ (ũ (W)))) from Ô λ _ => rfl]
    exact Æ _ a
  rw [show Ñ (È W) - È (À W) = Ñ (Ú W) - ú (À W) from
    Ô λ x => Υ (by
      change (Ú W x.1 + ú W x.1) - ((Ú (À W) x).1 + (ú (À W) x).1) =
        Ú W x.1 - (ú (À W) x).1
      change (Ú W x.1 + (Ú (À W) x).1) - ((Ú (À W) x).1 + (ú (À W) x).1) = _; abel)]
  exact b

lemma Ὸ : Á (È Ç - ã) := by
  have e : Á (Ú Ç - ã) := by
    let B := ő Ç
    let c : Fin B.k → Õ := λ i => ĩ Ç (B.f i) Ť
    have a : Á ((Ť - ∑ i : Fin B.k, c i • B.g i) ∘ₗ ã) := B.hr _ λ j => by
      rw [Ἴ, ᾦ]; simp only [Ε, ᾱ, B.hd]; simp [c]
    rw [show Ú Ç - ã = (∑ i : Fin B.k, (B.g i) ∘ₗ (ã ∘ₗ (B.f i) - c i • ã)) -
        ((Ť - ∑ i : Fin B.k, c i • B.g i) ∘ₗ ã) from Ô λ x => by
      simp only [Ú, Ź, Ň, Ὂ, Γ, Ἆ, Ἴ, ó, 𝔨]; abel]
    refine é (ę 𝔩 _ λ i _ => Æ _ ?_) a
    have hd := Ķ (B.f i)
    have d : c i = (B.f i (Å 0)).Ë 0 := ϱ (B.f i) Ť
    rw [show ã ∘ₗ (B.f i) - c i • ã = 0 from Ô λ x => by
      simp only [Ź, Ň, Γ, ἲ]; rw [hd]; simp only [Ŧ, Γ, Ἆ, Ÿ, ó]
      rw [show ã (ã x) = 0 from á Œ x, show ã (ϕ x) = 0 from á Ἦ x, d]; simp]
    exact đ
  have h : Á (ú Ç) := by
    let b := ő (À Ç)
    rw [show ú Ç = ∑ j : Fin b.k, ((ὅ (Ç)).comp (Ñ (b.g j))).comp
        ((Ñ ã) ∘ₗ ((Ñ (b.f j)) ∘ₗ (ũ (Ç)))) from
      Ô λ x => by change (Ú (À Ç) ⟨x⟩).1 = _; rw [Ú, Ὂ, Ἄ, Ὂ]; rfl]
    exact ę 𝔩 _ λ j _ =>
      Ê (œ _) _
  rw [show È Ç - ã = (Ú Ç - ã) + ú Ç from Ô λ _ => by simp only [È, Ź, Ŧ]; abel]
  exact Ò e h

lemma ŧ (W : ξ) [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W]
    (e : ∀ f g, ĩ W f g = 0) (h : ∀ f g, ĩ (À W) f g = 0) : È W = 0 := by
  have d : ∀ (V : ξ) [ë V] [Ö Λ V] [Ö Õ V] [ī Õ Λ V] [ϰ V],
      (∀ f g, ĩ V f g = 0) → Ú V = 0 := λ V _ _ _ _ _ hq => by
    let B := ő V
    have j : B.k = 0 := by
      by_contra hne
      have c := B.hd ⟨0, Nat.pos_of_ne_zero hne⟩ ⟨0, Nat.pos_of_ne_zero hne⟩
      rw [hq, if_pos rfl] at c; exact zero_ne_one c
    exact Ô λ x => by change (∑ i : Fin B.k, (B.g i) ∘ₗ (ã ∘ₗ (B.f i))) x = 0; rw [Ὂ]; exact Ὦ λ i _ => absurd i.isLt (by omega)
  have a := d W e; have b := d (À W) h
  exact Ô λ x => by
    change Ú W x + (Ú (À W) ⟨x⟩).1 = 0
    rw [a, b]; exact add_zero 0

end

end

section

open Ç CategoryTheory.Pretriangulated

abbrev Ŀ (N : ξ) [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N] : Ì := ⟨Š N⟩

abbrev ὗ (N : ξ) [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N] : Ì := ⟨P1 N⟩

instance instFintypeSubmodule {X : ξ} [ë X] [Ö Λ X]
    [ϰ X] (S : 𝔚 Λ X) : ϰ S := by
  classical exact inferInstance

lemma ϙ {P Q : Ì} (f : P ⟶ Q) : -f = f :=
  ņ λ x => ĸ (Þ f x)

lemma û {X K P W : Type*}
    [ë X] [Ö Λ X] [ë K] [Ö Λ K]
    [ë P] [Ö Λ P] [ë W] [Ö Λ W]
    {ι : K →ₗ[Λ] P} {π : P →ₗ[Λ] W}
    (h : Ἷ ι) (hex : π.ker = ι.range)
    {f : X →ₗ[Λ] P} (i : π ∘ₗ f = 0) :
    ∃ g : X →ₗ[Λ] K, ι ∘ₗ g = f := by
  have d : ∀ x : X, ∃ k : K, ι k = f x := λ x => by
    have e : f x ∈ π.ker := á i x
    rw [hex] at e
    exact e
  choose c b using d
  refine ⟨(ᾓ c (λ x y => h (by rw [Ÿ, b, b, b, Ÿ])) (λ a x => h (by simp only [Ε, b]))), Ô λ x => b x⟩

lemma Ù {K P W Y : Type*}
    [ë K] [Ö Λ K] [ë P] [Ö Λ P]
    [ë W] [Ö Λ W] [ë Y] [Ö Λ Y]
    {ι : K →ₗ[Λ] P} {π : P →ₗ[Λ] W}
    (hπ : ὁ π) (hex : π.ker = ι.range)
    {f : P →ₗ[Λ] Y} (o : f ∘ₗ ι = 0) :
    ∃ g : W →ₗ[Λ] Y, g ∘ₗ π = f := by
  choose c b using hπ
  have e : ∀ i j : P, π i = π j → f i = f j := by
    intro i j r
    have d : i - j ∈ π.ker := by
      simp only [ň, Ἴ, r, 𝓍]
    rw [hex] at d
    obtain ⟨k, q⟩ := d
    have h : f (i - j) = 0 := by rw [← q]; exact á o k
    rw [Ἴ] at h
    exact 𝓌.mp h
  refine ⟨(ᾓ (λ w => f (c w)) (λ l m => by
      rw [← Ÿ]
      exact e (c (l + m)) (c l + c m) (by rw [Ÿ, b, b, b])) (λ a w => by
      simp only [← Ε]
      exact e (c (a • w)) (a • c w) (by rw [Ε, b, b]))), Ô λ p => e (c (π p)) p (b (π p))⟩

lemma ϒ {c e d h : ξ}
    [ë c] [Ö Λ c] [ë e] [Ö Λ e]
    [ë d] [Ö Λ d] [ë h] [Ö Λ h]
    {P1 P2 : Ì}
    {m : c →ₗ[Λ] P1.Â} {p : P1.Â →ₗ[Λ] e}
    {o : d →ₗ[Λ] P2.Â} {b : P2.Â →ₗ[Λ] h}
    (i : p ∘ₗ m = 0)
    (j : Ἷ o) (l : ὁ b)
    (a : b.ker = o.range)
    (φ : e →ₗ[Λ] h) :
    ∃ (L : P1.Â →ₗ[Λ] P2.Â) (ψ : c →ₗ[Λ] d),
      b ∘ₗ L = φ ∘ₗ p ∧ o ∘ₗ ψ = L ∘ₗ m := by
  have := P1.proj
  obtain ⟨L, q⟩ := 𝔎 b (φ ∘ₗ p) l
  have hcomp : b ∘ₗ L ∘ₗ m = 0 := by
    rw [← ĥ, q, ĥ, i, 𝕍]
  obtain ⟨ψ, r⟩ := û j a hcomp
  exact ⟨L, ψ, q, r⟩

lemma Ἒ {a c b d : ξ}
    [ë a] [Ö Λ a] [Ö Õ a] [ī Õ Λ a]
    [ë c] [Ö Λ c] [Ö Õ c] [ī Õ Λ c]
    [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b]
    [ë d] [Ö Λ d] [Ö Õ d] [ī Õ Λ d]
    {P1 P2 : Ì}
    {h : a →ₗ[Λ] P1.Â} {o : P1.Â →ₗ[Λ] c}
    {m : b →ₗ[Λ] P2.Â} {p : P2.Â →ₗ[Λ] d}
    (j : Ἷ h) (l : ὁ o)
    (e : o.ker = h.range)
    (i : p ∘ₗ m = 0)
    (ψ : a →ₗ[Λ] b) :
    ∃ (L : P1.Â →ₗ[Λ] P2.Â) (φ : c →ₗ[Λ] d),
      L ∘ₗ h = m ∘ₗ ψ ∧ φ ∘ₗ o = p ∘ₗ L := by
  obtain ⟨L, q⟩ := Ì.injective P2 h j (m ∘ₗ ψ)
  have hcomp : (p ∘ₗ L) ∘ₗ h = 0 := by
    rw [ĥ, q, ← ĥ, i, 𝕁]
  obtain ⟨φ, r⟩ := Ù l e hcomp
  exact ⟨L, φ, q, r⟩

lemma Δ {e i h j : ξ}
    [ë e] [Ö Λ e] [ë i] [Ö Λ i]
    [ë h] [Ö Λ h] [ë j] [Ö Λ j]
    {P1 P2 : Ì}
    {d : e →ₗ[Λ] P1.Â} {B : P1.Â →ₗ[Λ] i}
    {l : h →ₗ[Λ] P2.Â} {m : P2.Â →ₗ[Λ] j}
    (c : Ἷ l) (a : m.ker = l.range)
    {φ : i →ₗ[Λ] j}
    {o p : P1.Â →ₗ[Λ] P2.Â} {w x : e →ₗ[Λ] h}
    (q : m ∘ₗ o = φ ∘ₗ B) (r : m ∘ₗ p = φ ∘ₗ B)
    (u : l ∘ₗ w = o ∘ₗ d) (v : l ∘ₗ x = p ∘ₗ d) :
    Á (w - x) := by
  have b : m ∘ₗ (o - p) = 0 := by
    rw [𝓁, q, r, 𝓍]
  obtain ⟨s, C⟩ := û c a b
  have t : w - x = s ∘ₗ d := by
    apply Ô; intro k; apply c
    have y := á u k
    have z := á v k
    have A := á C (d k)
    simp only [Ň, Ź, Ἴ] at y z A ⊢
    rw [y, z, ← A]
  rw [t]
  exact ⟨P1, d, s, rfl⟩

lemma Ὁ {d h e i : ξ}
    [ë d] [Ö Λ d] [ë h] [Ö Λ h]
    [ë e] [Ö Λ e] [ë i] [Ö Λ i]
    {P1 P2 : Ì}
    {j : d →ₗ[Λ] P1.Â} {l : P1.Â →ₗ[Λ] h}
    {D : e →ₗ[Λ] P2.Â} {m : P2.Â →ₗ[Λ] i}
    (c : ὁ l) (a : l.ker = j.range)
    {ψ : d →ₗ[Λ] e}
    {o q : P1.Â →ₗ[Λ] P2.Â} {y z : h →ₗ[Λ] i}
    (r : o ∘ₗ j = D ∘ₗ ψ) (t : q ∘ₗ j = D ∘ₗ ψ)
    (v : y ∘ₗ l = m ∘ₗ o) (x : z ∘ₗ l = m ∘ₗ q) :
    Á (y - z) := by
  have b : (o - q) ∘ₗ j = 0 := by
    rw [𝔀, r, t, 𝓍]
  obtain ⟨s, E⟩ := Ù c a b
  have u : y - z = m ∘ₗ s := Ô λ w => by
    obtain ⟨p, rfl⟩ := c w
    have A := á v p
    have B := á x p
    have C := á E p
    simp only [Ň, Ź] at A B C ⊢
    rw [A, B, ← Ἴ, ← C]
  rw [u]
  exact ⟨P2, s, m, rfl⟩

lemma ϴ {d m e o : ξ}
    [ë d] [Ö Λ d] [ë m] [Ö Λ m]
    [ë e] [Ö Λ e] [ë o] [Ö Λ o]
    {P1 P2 : Ì}
    {j : d →ₗ[Λ] P1.Â} {a : P1.Â →ₗ[Λ] m}
    {l : e →ₗ[Λ] P2.Â} {c : P2.Â →ₗ[Λ] o}
    (q : a ∘ₗ j = 0)
    (s : Ἷ l) (t : ὁ c)
    (i : c.ker = l.range)
    {φ : m →ₗ[Λ] o} (y : Á φ)
    {L : P1.Â →ₗ[Λ] P2.Â} {ψ : d →ₗ[Λ] e}
    (w : c ∘ₗ L = φ ∘ₗ a) (z : l ∘ₗ ψ = L ∘ₗ j) :
    Á ψ := by
  rcases y with ⟨Q, g, h, rfl⟩
  have := Q.proj
  obtain ⟨h', hh'⟩ := 𝔎 c h t
  let v : P1.Â →ₗ[Λ] P2.Â := h' ∘ₗ g ∘ₗ a
  have r : c ∘ₗ v = (h ∘ₗ g) ∘ₗ a := by
    ext p; change c (h' (g (a p))) = h (g (a p))
    exact á hh' (g (a p))
  have u : l ∘ₗ (0 : d →ₗ[Λ] e) = v ∘ₗ j := by
    ext k; change l 0 = h' (g (a (j k)))
    have x : a (j k) = 0 := á q k
    rw [x, ū, ū, ū]
  have b := Δ s i w r z u
  simpa using b

lemma Ἡ {e b i c : ξ}
    [ë e] [Ö Λ e] [Ö Õ e] [ī Õ Λ e]
    [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b]
    [ë i] [Ö Λ i] [Ö Õ i] [ī Õ Λ i]
    [ë c] [Ö Λ c] [Ö Õ c] [ī Õ Λ c]
    {P1 P2 : Ì}
    {j : e →ₗ[Λ] P1.Â} {m : P1.Â →ₗ[Λ] b}
    {a : i →ₗ[Λ] P2.Â} {o : P2.Â →ₗ[Λ] c}
    (s : Ἷ j) (t : ὁ m)
    (l : m.ker = j.range)
    (q : o ∘ₗ a = 0)
    {ψ : e →ₗ[Λ] i} (z : Á ψ)
    {L : P1.Â →ₗ[Λ] P2.Â} {φ : b →ₗ[Λ] c}
    (w : L ∘ₗ j = a ∘ₗ ψ) (y : φ ∘ₗ m = o ∘ₗ L) :
    Á φ := by
  rcases z with ⟨Q, g, h, rfl⟩
  obtain ⟨g', hg'⟩ := Ì.injective Q j s g
  let v : P1.Â →ₗ[Λ] P2.Â := (a ∘ₗ h) ∘ₗ g'
  have r : v ∘ₗ j = a ∘ₗ h ∘ₗ g := by
    apply Ô; intro k; change a (h (g' (j k))) = a (h (g k))
    exact Ă (λ x => a (h x)) (á hg' k)
  have u : (0 : b →ₗ[Λ] c) ∘ₗ m = o ∘ₗ v := by
    apply Ô; intro p; change 0 = o (a (h (g' p)))
    exact (á q (h (g' p))).symm
  have d := Ὁ t l w r y u
  simpa using d

lemma ἠ {K W : ξ} [ë K] [Ö Λ K] [Ö Õ K] [ī Õ Λ K] [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W]
    {P : Ì} {ι : K →ₗ[Λ] P.Â} {π : P.Â →ₗ[Λ] W} (_hπ_comp_ι : π ∘ₗ ι = 0)
    (f : W →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] W)
    {w : P.Â →ₗ[Λ] Ĉ} {h : K →ₗ[Λ] À Ç} (C : Č ∘ₗ w = f ∘ₗ π) (E : ť ∘ₗ h = w ∘ₗ ι)
    {y : Ĉ →ₗ[Λ] P.Â} {i : À Ç →ₗ[Λ] K} (D : π ∘ₗ y = g ∘ₗ Č) (G : ι ∘ₗ i = y ∘ₗ ť) :
    ĩ W f g = ĩ (À K) ((ὅ (Ç)) ∘ₗ (Ñ h)) ((Ñ i) ∘ₗ (ũ (Ç))) := by
  have z := ϱ f g
  generalize hu_def : f ∘ₗ g = u at z ⊢
  let c : Õ := (u (Å 0)).Ë 0; let b : Õ := (u (Å 0)).Ë 1 + (u (Å 4)).Ë 5; let d : Õ := (u (Å 4)).Ë 5
  let v : Ĉ →ₗ[Λ] Ĉ := c • Ť + b • ĝ
  let A : À Ç →ₗ[Λ] À Ç := c • Ť + b • Ñ (ã + ϕ)
  have B : Č ∘ₗ v = (c • Ť + b • ã) ∘ₗ Č := Ô λ p => by
    simp only [v, Ň, Ŧ, Γ, Ἆ, Ÿ, ó, Ἠ Ń p]
  have H : ť ∘ₗ A = v ∘ₗ ť := Ô λ x => by
    simp only [v, A, Ň, Ŧ, Γ, Ἆ, Ÿ, ó, Ἠ Ř x]
  have j : Č ∘ₗ (w ∘ₗ y - v) = (d • ϕ) ∘ₗ Č := by
    rw [𝓁, show Č ∘ₗ w ∘ₗ y = u ∘ₗ Č by rw [← hu_def, ← ĥ, C, ĥ, D, ← ĥ], B, Ķ u]
    exact Ô λ p => ϥ (Ω λ r => by simp only [c, b, d, Ź, Ň, Ŧ, Γ, Ἆ, 𝔍, 𝓕, 𝓧]; ring)
  have l : ť ∘ₗ (h ∘ₗ i - A) = (w ∘ₗ y - v) ∘ₗ ť := by
    rw [𝓁, 𝔀, show ť ∘ₗ h ∘ₗ i = (w ∘ₗ y) ∘ₗ ť by rw [← ĥ, E, ĥ, G, ← ĥ], H]
  have o := ϴ (P1 := Ō) (P2 := Ō) Ļ ϝ Ŝ ô
    (Ć d ñ) j l
  have q : Á (h ∘ₗ i - (c • Ť + b • Ñ ã)) := by
    rw [show h ∘ₗ i - (c • Ť + b • Ñ ã) = (h ∘ₗ i - A) + b • Ñ ϕ from Ô λ x => Υ (ϥ (Ω λ r => by
      simp only [A, Ź, Ŧ, Ň, Γ, Ἆ, À.map]
      change (h (i x)).1.Ë r - (c * x.1.Ë r + b * (ã x.1).Ë r) =
        ((h (i x)).1.Ë r - (c * x.1.Ë r + b * ((ã x.1).Ë r + (ϕ x.1).Ë r))) + b * (ϕ x.1).Ë r; ring))]
    exact Ò o (Ć b (Ý ñ))
  let a : À K →ₗ[Λ] Ç := (ὅ (Ç)) ∘ₗ (Ñ h)
  let e : Ç →ₗ[Λ] À K := (Ñ i) ∘ₗ (ũ (Ç))
  have s : Á (a ∘ₗ e - (c • Ť + b • ã)) := by
    rw [show a ∘ₗ e - (c • Ť + b • ã) = Ἥ (h ∘ₗ i - (c • Ť + b • Ñ ã)) from Ô λ _ => ϥ (Ω λ _ => rfl)]
    exact Æ _ (Ê (Ý q) _)
  have t : Á ((a ∘ₗ e) ∘ₗ ã - c • ã) := by
    have hr := Ê s ã
    rwa [show (a ∘ₗ e - (c • Ť + b • ã)) ∘ₗ ã = (a ∘ₗ e) ∘ₗ ã - c • ã from Ô λ x => ϥ (Ω λ _ => by
      simp only [Ň, Ź, Ŧ, Γ, Ἆ, ύ Œ x, ᾲ, ἵ])] at hr
  have m := ù t
  rw [show ö ∘ₗ (((a ∘ₗ e) ∘ₗ ã - c • ã) ∘ₗ Č) = ö ∘ₗ a ∘ₗ e ∘ₗ ã ∘ₗ Č + c • (ö ∘ₗ ã ∘ₗ Č) from
    Ô λ p => by simp only [Ň, Ŧ, Γ, 𝔗, ĸ, Ÿ, ó],
    ŏ, ϓ, ή, 𝕎] at m
  exact z.trans (𝕫.mp m).symm

lemma Ὑ {K W : ξ} [ë K] [Ö Λ K] [Ö Õ K] [ī Õ Λ K] [ϰ K]
    [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W]
    {P : Ì} {ι : K →ₗ[Λ] P.Â} {π : P.Â →ₗ[Λ] W}
    (V : Ἷ ι) (hπ : ὁ π) (hex : π.ker = ι.range) (a : π ∘ₗ ι = 0)
    {d : ℕ} {C : Fin d → (Ç →ₗ[Λ] W)} {p : Fin d → (W →ₗ[Λ] Ç)}
    (N : ∀ i j, ĩ W (p i) (C j) = if i = j then 1 else 0)
    (O : ∀ f : W →ₗ[Λ] Ç, (∀ i, ĩ W f (C i) = 0) → Á (ã ∘ₗ f))
    {R : Fin d → (P.Â →ₗ[Λ] Ĉ)} {B : Fin d → (K →ₗ[Λ] À Ç)}
    (L : ∀ i, Č ∘ₗ R i = (p i) ∘ₗ π) (H : ∀ i, ť ∘ₗ B i = (R i) ∘ₗ ι)
    {S : Fin d → (Ĉ →ₗ[Λ] P.Â)} {D : Fin d → (À Ç →ₗ[Λ] K)}
    (M : ∀ i, π ∘ₗ S i = (C i) ∘ₗ Č) (I : ∀ i, ι ∘ₗ D i = (S i) ∘ₗ ť)
    (b : À K →ₗ[Λ] Ç) (u : Ç →ₗ[Λ] À K) :
    let h : Fin d → (Ç →ₗ[Λ] À K) := λ i => (Ñ (D i)) ∘ₗ (ũ (Ç))
    let e : Fin d → (À K →ₗ[Λ] Ç) := λ i => (ὅ (Ç)) ∘ₗ (Ñ (B i))
    ĩ (À K) (b - ∑ i : Fin d, ĩ (À K) b (h i) • e i) u = 0 := by
  intro h e
  let c : Fin d → Õ := λ i => ĩ (À K) b (h i)
  let s : K →ₗ[Λ] À Ç := (Ñ b) ∘ₗ (ũ (K))
  let J : À Ç →ₗ[Λ] K := (ὅ (K)) ∘ₗ (Ñ u)
  obtain ⟨Lv, r, w, x⟩ := Ἒ (P1 := P) (P2 := Ō) V hπ hex Ļ s
  obtain ⟨Lu, q, t, v⟩ := Ἒ (P1 := Ō) (P2 := P) ϝ Ŝ ô a J
  have o : (ὅ (Ç)) ∘ₗ (Ñ s) = b := Ô λ _ => rfl
  have y : (Ñ J) ∘ₗ (ũ (Ç)) = u := Ô λ _ => rfl
  have m : ĩ (À K) b u = ĩ W r q := by rw [← o, ← y]; exact (ἠ a r q x.symm w.symm v.symm t.symm).symm
  have l : ∀ i, ĩ (À K) (e i) u = ĩ W (p i) q := λ i => by rw [← y]; exact (ἠ a (p i) q (L i) (H i) v.symm t.symm).symm
  have z : ∀ i, c i = ĩ W r (C i) := λ i => by change ĩ (À K) b (h i) = _; rw [← o]; exact (ἠ a r (C i) x.symm w.symm (M i) (I i)).symm
  have A : Á (ã ∘ₗ (r - ∑ i : Fin d, c i • p i)) := O _ λ T => by
    rw [Ἴ, ᾦ]; simp only [Ź, Ὂ, Ε, Γ, ᾱ, N]
    rw [ŭ T (λ j _ U => by simp [U]) (by simp), if_pos rfl, 𝕎, z T, 𝓍]
  have Q : ĩ W (r - ∑ i : Fin d, c i • p i) q = 0 := by
    rw [ἇ, show ö ∘ₗ ã ∘ₗ (r - ∑ i : Fin d, c i • p i) ∘ₗ q ∘ₗ Č =
      ö ∘ₗ ((ã ∘ₗ (r - ∑ i : Fin d, c i • p i)) ∘ₗ q) ∘ₗ Č from rfl]
    exact ù (Ê A q)
  have E := á (Ἴ (ĩ (À K)) b (∑ i : Fin d, c i • e i)) u
  have G := á (Ἴ (ĩ W) r (∑ i : Fin d, c i • p i)) q
  simp only [Ź, ᾦ, Ὂ, Ε, Γ, ᾱ] at E G
  rw [E, m, ı rfl λ i _ => Ă (c i * ·) (l i), ← G, Q]

lemma ᾳ {K W : ξ} [ë K] [Ö Λ K] [Ö Õ K] [ī Õ Λ K] [ϰ K]
    [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W]
    {P : Ì} {ι : K →ₗ[Λ] P.Â} {π : P.Â →ₗ[Λ] W}
    (H : Ἷ ι) (hπ : ὁ π) (hex : π.ker = ι.range)
    {L : P.Â →ₗ[Λ] P.Â} {E : K →ₗ[Λ] K}
    (J : π ∘ₗ L = (Ú W) ∘ₗ π) (G : ι ∘ₗ E = L ∘ₗ ι) :
    Á (E - ú K) := by
  have h : π ∘ₗ ι = 0 := Ô λ k => by change π (ι k) = 0; exact ň.mp (hex.symm ▸ ὥ ι k)
  let θ := ő W
  choose Lf f1' B hf1' using λ i : Fin θ.k =>
    ϒ (P1 := P) (P2 := Ō) h ϝ Ŝ ô (θ.f i)
  choose Lg g1' C hg1' using λ i : Fin θ.k =>
    ϒ (P1 := Ō) (P2 := P) Ļ H hπ hex (θ.g i)
  let o : P.Â →ₗ[Λ] P.Â := ∑ i : Fin θ.k, (Lg i) ∘ₗ (ĝ ∘ₗ (Lf i))
  let a : K →ₗ[Λ] K := ∑ i : Fin θ.k, (g1' i) ∘ₗ ((Ñ (ã + ϕ)) ∘ₗ (f1' i))
  have D : Ú W = ∑ i : Fin θ.k, (θ.g i) ∘ₗ (ã ∘ₗ (θ.f i)) := rfl
  have A : π ∘ₗ o = (Ú W) ∘ₗ π := by
    apply Ô; intro p; rw [D]; simp only [o, Ň, Ὂ, ᾦ]
    refine ı rfl λ i _ => ?_
    rw [show π (Lg i (ĝ (Lf i p))) = θ.g i (Č (ĝ (Lf i p))) from á (C i) (ĝ (Lf i p)),
        show Č (ĝ (Lf i p)) = ã (Č (Lf i p)) from á Ń (Lf i p),
        show Č (Lf i p) = θ.f i (π p) from á (B i) p]
  have w : ι ∘ₗ a = o ∘ₗ ι := Ô λ k => by
    simp only [a, o, Ň, Ὂ, ᾦ]
    refine ı rfl λ i _ => ?_
    rw [show ι (g1' i (Ñ (ã + ϕ) (f1' i k))) = Lg i (ť (Ñ (ã + ϕ) (f1' i k))) from á (hg1' i) (Ñ (ã + ϕ) (f1' i k)),
        show ť (Ñ (ã + ϕ) (f1' i k)) = ĝ (ť (f1' i k)) from (á Ř (f1' i k)).symm,
        show ť (f1' i k) = Lf i (ι k) from á (hf1' i) k]
  have y := Δ H hex J A G w
  let b : K →ₗ[Λ] K := ∑ i : Fin θ.k, (g1' i) ∘ₗ ((Ñ ã) ∘ₗ (f1' i))
  have r : Á (a - b) := by
    rw [show a - b = ∑ i : Fin θ.k, (g1' i) ∘ₗ ((Ñ ϕ) ∘ₗ (f1' i)) from Ô λ k => by
      simp only [a, b, Ź, Ὂ, Ň, ← 𝔨]
      refine ı rfl λ i _ => by rw [← Ἴ]; refine Ă (g1' i) (Υ ?_); change (ã _ + ϕ _) - ã _ = _; abel]
    exact ę 𝔩 _ λ i _ =>
      Æ _ (Ê (Ý ñ) _)
  have z : Á (Ñ b - Ú (À K)) := by
    let q := ő (À K)
    let e : Fin θ.k → (Ç →ₗ[Λ] À K) := λ i => (Ñ (g1' i)) ∘ₗ (ũ (Ç))
    let d : Fin θ.k → (À K →ₗ[Λ] Ç) := λ i => (ὅ (Ç)).comp (Ñ (f1' i))
    have s : Ñ b = ∑ i : Fin θ.k, (e i) ∘ₗ (ã ∘ₗ (d i)) :=
      Ô λ x => Υ (by change b x.1 = _; simp only [b, Ὂ, Ἄ]; rfl)
    rw [s]
    let c : Fin q.k → Fin θ.k → Õ := λ j i => ĩ (À K) (q.f j) (e i)
    let l : À K →ₗ[Λ] À K := ∑ i : Fin θ.k, ∑ j : Fin q.k, c j i • ((q.g j) ∘ₗ (ã ∘ₗ (d i)))
    have t : Á ((∑ i : Fin θ.k, (e i) ∘ₗ (ã ∘ₗ (d i))) - l) := by
      rw [show (∑ i : Fin θ.k, (e i) ∘ₗ (ã ∘ₗ (d i))) - l =
          ∑ i : Fin θ.k, ((e i - ∑ j : Fin q.k, c j i • q.g j) ∘ₗ ã) ∘ₗ (d i) from
        Ô λ x => by simp only [l, Ź, Ň, Ὂ, Γ, 𝔨]]
      refine ę 𝔩 _ λ i _ => Ê (q.hr _ λ M => ?_) _
      rw [Ἴ, ᾦ]; simp only [Ε, ᾱ, q.hd]; simp [c]
    have v : Á (Ú (À K) - l) := by
      rw [show Ú (À K) - l = ∑ j : Fin q.k, (q.g j) ∘ₗ (ã ∘ₗ (q.f j - ∑ i : Fin θ.k, c j i • d i)) from
        Ô λ x => by
          simp only [Ú, l, Ź, Ň, Ὂ, Γ, ᾦ, Ἴ, ó]
          rw [ᾴ, ← 𝔨]]
      refine ę 𝔩 _ λ j _ => Æ _ ((Ϟ _).mpr λ u => ?_)
      have I := Ὑ H hπ hex h θ.hd θ.hl B hf1' C hg1' (q.f j) u
      dsimp only at I; rwa [ἇ] at I
    rw [show (∑ i : Fin θ.k, (e i) ∘ₗ (ã ∘ₗ (d i))) - Ú (À K) =
        ((∑ i : Fin θ.k, (e i) ∘ₗ (ã ∘ₗ (d i))) - l) - (Ú (À K) - l) by abel]
    exact é t v
  have m : Á (b - ú K) := (Ā (b - ú K)).mp (by
    rw [show Ñ (b - ú K) = Ñ b - Ú (À K) from Ô λ _ => rfl]; exact z)
  rw [show E - ú K = (E - a) + (a - b) + (b - ú K) by abel]
  exact Ò (Ò y r) m

lemma 𝒾 {K W : ξ} [ë K] [Ö Λ K] [Ö Õ K] [ī Õ Λ K] [ϰ K]
    [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W]
    {P : Ì} {ι : K →ₗ[Λ] P.Â} {π : P.Â →ₗ[Λ] W}
    (q : Ἷ ι) (hπ : ὁ π) (hex : π.ker = ι.range)
    {L : P.Â →ₗ[Λ] P.Â} {a : K →ₗ[Λ] K}
    (o : π ∘ₗ L = (ú W) ∘ₗ π) (e : ι ∘ₗ a = L ∘ₗ ι) :
    Á (a - Ú K) := by
  obtain ⟨i, j, c⟩ := ὶ q hπ hex
  have d : (Ñ π) ∘ₗ (Ñ L) = (Ú (À W)) ∘ₗ (Ñ π) := Ô λ p => Υ (á o p.1)
  have b : (Ñ ι) ∘ₗ (Ñ a) = (Ñ L) ∘ₗ (Ñ ι) := Ô λ k => Υ (á e k.1)
  have l := ᾳ (P := Ì.𝓅 P) i j c d b
  have h : Á (Ñ (Ú K) - ú (À K)) := by
    have m := Ý (ϭ (ũ (K)))
    rw [show Ñ (Ú K) - ú (À K) = (ὅ (À K)).comp
      (Ñ ((ũ (K)).comp (Ú K) -
        (Ú (À (À K))) ∘ₗ (ũ (K)))) from Ô λ _ => rfl]
    exact Æ _ m
  rw [← Ā]
  rw [show Ñ (a - Ú K) = (Ñ a - ú (À K)) - (Ñ (Ú K) - ú (À K)) from
    Ô λ x => Υ (by
      change a x.1 - Ú K x.1 = (a x.1 - (ú (À K) x).1) - (Ú K x.1 - (ú (À K) x).1); abel)]
  exact é l h

lemma Ὶ {K W : ξ} [ë K] [Ö Λ K] [Ö Õ K] [ī Õ Λ K] [ϰ K]
    [ë W] [Ö Λ W] [Ö Õ W] [ī Õ Λ W] [ϰ W]
    {P : Ì} {ι : K →ₗ[Λ] P.Â} {π : P.Â →ₗ[Λ] W}
    (m : Ἷ ι) (hπ : ὁ π) (hex : π.ker = ι.range)
    {L : P.Â →ₗ[Λ] P.Â} {o : K →ₗ[Λ] K}
    (q : π ∘ₗ L = (È W) ∘ₗ π) (p : ι ∘ₗ o = L ∘ₗ ι) :
    Á (o - È K) := by
  have a : π ∘ₗ ι = 0 := Ô λ k => by change π (ι k) = 0; exact ň.mp (hex.symm ▸ ὥ ι k)
  obtain ⟨L1, d, i, b⟩ := ϒ a m hπ hex (Ú W)
  obtain ⟨L2, e, l, c⟩ := ϒ a m hπ hex (ú W)
  have j : π ∘ₗ (L1 + L2) = (È W) ∘ₗ π := by rw [𝔭, i, l]; exact Ô λ _ => rfl
  have h : ι ∘ₗ (d + e) = (L1 + L2) ∘ₗ ι := by rw [𝔭, 𝔽, b, c]
  have r := Δ m hex q j p h
  rw [show o - È K = (o - (d + e)) + (d - ú K) + (e - Ú K) from
    Ô λ _ => by simp only [È, Ź, Ŧ]; abel]
  exact Ò (Ò r (ᾳ m hπ hex i b)) (𝒾 m hπ hex l c)

def ā (K : Type*) [ë K] [Ö Λ K]
    [Ö Õ K] [ī Õ Λ K] :
    K →ₗ[Λ] Š (À K) :=
  (ὺ (À K)) ∘ₗ (ũ (K))

lemma ὂ {K : Type*} [ë K] [Ö Λ K]
    [Ö Õ K] [ī Õ Λ K] :
    Ἷ (ā K) :=
  𝔱.comp (À.Θ (N := K)).symm.injective

lemma ŕ {K : Type*} [ë K] [Ö Λ K]
    [Ö Õ K] [ī Õ Λ K] :
    (č (À K)) ∘ₗ (ā K) = 0 :=
  Ô λ k => Ὢ (N := À K) ⟨⟨k⟩⟩

lemma İ {K : Type*} [ë K] [Ö Λ K]
    [Ö Õ K] [ī Õ Λ K] :
    (č (À K)).ker = (ā K).range := by
  rw [Ὗ]
  ext f; simp only [ώ, ā, Ň]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.1.1, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨⟨⟨k⟩⟩, rfl⟩

lemma ϲ {a b : Type*} [ë a] [Ö Λ a]
    [Ö Õ a] [ī Õ Λ a]
    [ë b] [Ö Λ b] [Ö Õ b] [ī Õ Λ b]
    (φ : a →ₗ[Λ] b) :
    (ś (Ñ φ)) ∘ₗ (ā a) = (ā b) ∘ₗ φ := by
  apply Ô; intro k; apply ᾕ; funext u
  exact 𝕞 (Ă Š.Ę (á (𝓦 (Ñ φ)) ⟨⟨k⟩⟩)) u

def ĕ (T : Triangle Ì) : Prop :=
  (Þ T.mor₂).ker = (Þ T.mor₁).range ∧
  (Þ T.mor₃).ker = (Þ T.mor₂).range ∧
  (Ñ (Þ T.mor₁)).ker = (Þ T.mor₃).range

abbrev â (T : Triangle Ì) : 𝔚 Λ T.obj₁.Â :=
  (Þ T.mor₁).ker

def ĭ (T : Triangle Ì) : â T →ₗ[Λ] T.obj₁.Â :=
  (â T).subtype

lemma ϩ (T : Triangle Ì) : Ἷ (ĭ T) :=
  𝕣 _

def Į (T : Triangle Ì) (c : ĕ T) :
    T.obj₃.Â →ₗ[Λ] À (â T) where
  toFun z := ⟨⟨(Þ T.mor₃ z).1, by
    have b : Þ T.mor₃ z ∈ (Ñ (Þ T.mor₁)).ker := by
      rw [c.2.2]; exact ὥ _ z
    exact Ă À.val b⟩⟩
  map_add' z1 z2 := by
    apply Υ; apply ῗ
    exact Ă À.val (Ÿ (Þ T.mor₃) z1 z2)
  map_smul' a z := by
    apply Υ; apply ῗ
    exact Ă À.val (Ε (Þ T.mor₃) a z)

lemma Ὅ (T : Triangle Ì) (a : ĕ T) :
    (Ñ (ĭ T)) ∘ₗ (Į T a) = Þ T.mor₃ := by
  apply Ô; intro z; rfl

lemma Ἂ (T : Triangle Ì) (b : ĕ T) :
    ὁ (Į T b) := by
  intro ⟨⟨x, hx⟩⟩
  have a : (⟨x⟩ : À T.obj₁.Â) ∈ (Þ T.mor₃).range := by
    rw [← b.2.2]; exact Υ hx
  obtain ⟨z, c⟩ := a
  exact ⟨z, Υ (ῗ (Ă À.val c))⟩

lemma ľ (T : Triangle Ì) (b : ĕ T) :
    (Į T b).ker = (Þ T.mor₂).range := by
  rw [← b.2.1]; ext z; simp only [ň]
  constructor
  · intro a; apply Υ; exact Ă (λ t => t.1.1) a
  · intro a; apply Υ; apply ῗ; exact Ă À.val a

lemma Ἱ (T : Triangle Ì) (a : ĕ T) :
    (Į T a) ∘ₗ (Þ T.mor₂) = 0 := Ô λ y => by
  change Į T a (Þ T.mor₂ y) = 0
  exact ň.mp ((ľ T a).symm ▸ ὥ _ y)

lemma ὸ (T : Triangle Ì) (a : ĕ T) :
    (Þ T.mor₂) ∘ₗ (Þ T.mor₁) = 0 := Ô λ x => by
  change Þ T.mor₂ (Þ T.mor₁ x) = 0
  exact ň.mp (a.1.symm ▸ ὥ _ x)

def Ζ {a : ξ} [ë a] [Ö Λ a]
    [Ö Õ a] [ī Õ Λ a]
    (b : Triangle Ì) (c : ĕ b)
    (ψ : À a →ₗ[Λ] À (â b)) (α : a →ₗ[Λ] â b) : Prop :=
  ∃ (u0 : Š (À a) →ₗ[Λ] b.obj₁.Â)
    (u1 : P1 (À a) →ₗ[Λ] b.obj₂.Â)
    (u2 : Š (À a) →ₗ[Λ] b.obj₃.Â),
    (Į b c) ∘ₗ u2 = ψ ∘ₗ (ð (À a)) ∧
    (Þ b.mor₂) ∘ₗ u1 = u2 ∘ₗ (Ċ (À a)) ∧
    (Þ b.mor₁) ∘ₗ u0 = u1 ∘ₗ (č (À a)) ∧
    (ĭ b) ∘ₗ α = u0 ∘ₗ (ā a)

lemma Ξ {a : ξ} [ë a] [Ö Λ a]
    [Ö Õ a] [ī Õ Λ a] [ϰ a]
    (b : Triangle Ì) (c : ĕ b)
    (ψ : À a →ₗ[Λ] À (â b)) :
    ∃ α : a →ₗ[Λ] â b, Ζ b c ψ α := by
  have : 𝓖 Λ (Š (À a)) := (Ŀ (À a)).proj
  have : 𝓖 Λ (P1 (À a)) := (ὗ (À a)).proj
  obtain ⟨u, r⟩ := 𝔎 (Į b c)
    (ψ ∘ₗ (ð (À a))) (Ἂ b c)
  have e : ∀ p : P1 (À a), u (Ċ (À a) p) ∈ (Þ b.mor₂).range := by
    intro p; rw [← ľ b c, ň]
    have := á r (Ċ (À a) p)
    simp only [Ň] at this
    rw [this, ŋ, ū]
  let w : b.obj₂.Â →ₗ[Λ] (Þ b.mor₂).range := (Þ b.mor₂).rangeRestrict
  let j : P1 (À a) →ₗ[Λ] (Þ b.mor₂).range :=
    (u ∘ₗ (Ċ (À a))).codRestrict _ e
  obtain ⟨s, q⟩ := 𝔎 w j (𝓯 _)
  have o : (Þ b.mor₂) ∘ₗ s = u ∘ₗ (Ċ (À a)) := by
    ext p; exact Ă 𝔷 (á q p)
  have d : ∀ p : Š (À a), s (č (À a) p) ∈ (Þ b.mor₁).range := by
    intro p; rw [← c.1, ň]
    have := á o (č (À a) p)
    simp only [Ň] at this
    rw [this, Ŕ, ū]
  let v : b.obj₁.Â →ₗ[Λ] (Þ b.mor₁).range := (Þ b.mor₁).rangeRestrict
  let i : Š (À a) →ₗ[Λ] (Þ b.mor₁).range :=
    (s ∘ₗ (č (À a))).codRestrict _ d
  obtain ⟨t, m⟩ := 𝔎 v i (𝓯 _)
  have l : (Þ b.mor₁) ∘ₗ t = s ∘ₗ (č (À a)) := by
    ext p; exact Ă 𝔷 (á m p)
  have h : (Þ b.mor₁) ∘ₗ (t ∘ₗ (ā a)) = 0 := by
    rw [← ĥ, l, ĥ, ŕ, 𝕍]
  let α : a →ₗ[Λ] â b := (t ∘ₗ (ā a)).codRestrict (â b) (λ k => á h k)
  exact ⟨α, t, s, u, r, o, l, Ô λ _ => rfl⟩

lemma ō {a : ξ} [ë a] [Ö Λ a]
    [Ö Õ a] [ī Õ Λ a] [ϰ a]
    (b : Triangle Ì) (l : ĕ b)
    (ψ : À a →ₗ[Λ] À (â b)) {α u : a →ₗ[Λ] â b}
    (M : Ζ b l ψ α) (N : Ζ b l ψ u) :
    Á (α - u) := by
  have : 𝓖 Λ (Š (À a)) := (Ŀ (À a)).proj
  have : 𝓖 Λ (P1 (À a)) := (ὗ (À a)).proj
  rcases M with ⟨K, P, H, A, z, y, O⟩
  rcases N with ⟨L, Q, I, D, C, B, hα'⟩
  have e : ∀ p : Š (À a), (H - I) p ∈ (Þ b.mor₂).range := by
    intro p; rw [← ľ b l, ň]
    have c := á A p; have d := á D p
    simp only [Ň, Ź, Ἴ] at c d ⊢
    rw [c, d, 𝓍]
  obtain ⟨J, r⟩ := 𝔎 (Þ b.mor₂).rangeRestrict
    ((H - I).codRestrict _ e) (𝓯 _)
  have x : (Þ b.mor₂) ∘ₗ J = H - I := by
    ext p; exact Ă 𝔷 (á r p)
  let s : P1 (À a) →ₗ[Λ] b.obj₂.Â := (P - Q) - J ∘ₗ (Ċ (À a))
  have j : ∀ p : P1 (À a), s p ∈ (Þ b.mor₁).range := by
    intro p; rw [← l.1, ň]
    have c := á z p; have d := á C p
    have h := á x (Ċ (À a) p)
    simp only [s, Ň, Ź, Ἴ] at c d h ⊢
    rw [c, d, h, 𝓍]
  obtain ⟨G, q⟩ := 𝔎 (Þ b.mor₁).rangeRestrict
    (s.codRestrict _ j) (𝓯 _)
  have w : (Þ b.mor₁) ∘ₗ G = s := by
    ext p; exact Ă 𝔷 (á q p)
  let t : Š (À a) →ₗ[Λ] b.obj₁.Â := (K - L) - G ∘ₗ (č (À a))
  have i : ∀ p : Š (À a), Þ b.mor₁ (t p) = 0 := by
    intro p
    have c := á y p; have d := á B p
    have h := á w (č (À a) p)
    simp only [t, s, Ň, Ź, Ἴ] at c d h ⊢
    rw [c, d, h, Ŕ, ū, 𝓎, 𝓍]
  let E : Š (À a) →ₗ[Λ] â b := t.codRestrict (â b) i
  have v : α - u = E ∘ₗ (ā a) := by
    apply Ô; intro k; apply ῗ
    have m := á O k; have o := á hα' k
    simp only [E, t, Ň, Ź] at m o ⊢
    change (ĭ b (α k) - ĭ b (u k)) = (K (ā a k) - L (ā a k)) - G (č (À a) (ā a k))
    rw [m, o, show č (À a) (ā a k) = 0 from á ŕ k,
        ū, 𝓎]
  rw [v]
  exact ⟨Ŀ (À a), ā a, E, rfl⟩

abbrev ŀ (T : Triangle Ì) (a : ĕ T) (α : â T →ₗ[Λ] â T) : Prop :=
  Ζ T a Ť α

def ï (T : Triangle Ì) : Prop :=
  ∃ (hT : ĕ T) (α : â T →ₗ[Λ] â T),
    ŀ T hT α ∧ Á (α - (Ť + È (â T)))

lemma ċ (T : Triangle Ì) (a : ĕ T)
    {α : â T →ₗ[Λ] â T} (c : ŀ T a α) :
    ï T ↔ Á (α - (Ť + È (â T))) := by
  constructor
  · rintro ⟨hT', α', hL', hF'⟩
    have e := ō T a Ť c hL'
    have b : α - (Ť + È (â T)) =
        (α - α') + (α' - (Ť + È (â T))) := by abel
    rw [b]; exact Ò e hF'
  · intro d; exact ⟨a, α, c, d⟩

lemma ϡ {b a : Triangle Ì}
    (r : ĕ b) (e : ĕ a) (m : b ⟶ a)
    {E : â b →ₗ[Λ] â b} {G : â a →ₗ[Λ] â a}
    (o : ŀ b r E) (q : ŀ a e G) :
    let φ : â b →ₗ[Λ] â a :=
      ((Þ m.hom₁) ∘ₗ (ĭ b)).codRestrict (â a) (λ k => by
        have L := á m.comm₁ k.1
        change Þ a.mor₁ (Þ m.hom₁ k.1) = 0
        have J : Þ m.hom₂ (Þ b.mor₁ k.1) = Þ a.mor₁ (Þ m.hom₁ k.1) := L
        rw [← J, k.2, ū])
    Á (φ ∘ₗ E - G ∘ₗ φ) := by
  intro φ
  rcases o with ⟨H, I, h, y, x, w, C⟩
  rcases q with ⟨N, O, P, B, A, z, D⟩
  have c : Ζ a e (Ñ φ) (φ ∘ₗ E) := by
    refine ⟨(Þ m.hom₁) ∘ₗ H, (Þ m.hom₂) ∘ₗ I, (Þ m.hom₃) ∘ₗ h,
      ?_, ?_, ?_, ?_⟩
    · apply Ô; intro p; apply Υ; apply ῗ
      have v := á m.comm₃ (h p)
      have K : (Ñ (Þ m.hom₁)) (Þ b.mor₃ (h p)) =
          Þ a.mor₃ (Þ m.hom₃ (h p)) := v
      have l := Ă (λ t => t.1.1) (á y p)
      change (Þ a.mor₃ (Þ m.hom₃ (h p))).1 = Þ m.hom₁ (ð (À (â b)) p).1.1
      rw [← K]; change Þ m.hom₁ (Þ b.mor₃ (h p)).1 = _
      exact Ă (Þ m.hom₁) l
    · ext p
      have u := á m.comm₂ (I p)
      have j := á x p
      exact u.symm.trans (Ă (Þ m.hom₃) j)
    · ext p
      have s := á m.comm₁ (H p)
      have i := á w p
      exact s.symm.trans (Ă (Þ m.hom₂) i)
    · ext k
      have M := á C k
      exact Ă (Þ m.hom₁) M
  have d : Ζ a e (Ñ φ) (G ∘ₗ φ) := by
    refine ⟨N ∘ₗ (ś (Ñ φ)), O ∘ₗ (ὠ (Ñ φ)),
      P ∘ₗ (ś (Ñ φ)), ?_, ?_, ?_, ?_⟩
    · rw [← ĥ, B, 𝔾, ← ϛ]
    · rw [← ĥ, A, ĥ, ← Ϗ, ĥ]
    · rw [← ĥ, z, ĥ, ← ϐ, ĥ]
    · rw [← ĥ, D, ĥ, ← ϲ, ĥ]
  exact ō a e (Ñ φ) c d

lemma 𝓔 {a b : Triangle Ì} (m : a ⟶ b) (x : a.obj₁.Â) :
    Þ m.hom₂ (Þ a.mor₁ x) = Þ b.mor₁ (Þ m.hom₁ x) :=
  á m.comm₁ x

lemma 𝕜 {a b : Triangle Ì} (m : a ⟶ b) (y : a.obj₂.Â) :
    Þ m.hom₃ (Þ a.mor₂ y) = Þ b.mor₂ (Þ m.hom₂ y) :=
  á m.comm₂ y

lemma 𝕝 {a b : Triangle Ì} (m : a ⟶ b) (z : a.obj₃.Â) :
    Ñ (Þ m.hom₁) (Þ a.mor₃ z) = Þ b.mor₃ (Þ m.hom₃ z) :=
  á m.comm₃ z

lemma Ὕ {A B C d b e : Type*}
    [ë A] [Ö Λ A] [ë B] [Ö Λ B] [ë C] [Ö Λ C] [ë d] [Ö Λ d] [ë b] [Ö Λ b] [ë e] [Ö Λ e]
    {f : A →ₗ[Λ] B} {g : B →ₗ[Λ] C} {i : d →ₗ[Λ] b} {c : b →ₗ[Λ] e}
    {𝒸 : A →ₗ[Λ] d} {a : B →ₗ[Λ] b} {h : C →ₗ[Λ] e}
    (q : ὁ 𝒸) (r : Ἷ a) (s : Ἷ h)
    (m : a ∘ₗ f = i ∘ₗ 𝒸) (o : h ∘ₗ g = c ∘ₗ a) (hex : c.ker = i.range) : g.ker = f.range := by
  ext y; simp only [ň, ώ]
  refine ⟨λ t => ?_, λ ⟨x, hx⟩ => by
    rw [← hx]; exact s (by rw [ū, show h (g (f x)) = c (a (f x)) from á o _,
      show a (f x) = i (𝒸 x) from á m x]; exact ň.mp (hex.symm ▸ ὥ i _))⟩
  have j : a y ∈ c.ker := by rw [ň, show c (a y) = h (g y) from (á o y).symm, t, ū]
  obtain ⟨u, l⟩ := hex ▸ j
  obtain ⟨p, rfl⟩ := q u
  exact ⟨p, r ((á m p).trans l)⟩

lemma ć (d : Triangle Ì) (t : ï d)
    (c : Triangle Ì) (e : c ≅ d) : ï c := by
  rcases t with ⟨i, I, w, v⟩
  have l : ∀ {P Q : Ì} (f : P ⟶ Q) (g : Q ⟶ P), ἐ f g = 𝟙 P → ἐ g f = 𝟙 Q → Ἷ (Þ f) ∧ ὁ (Þ f) :=
    λ f g p z => ⟨λ x y h => (á p x).symm.trans ((Ă (Þ g) h).trans (á p y)), λ y => ⟨Þ g y, á z y⟩⟩
  obtain ⟨A, s⟩ := l e.hom.hom₁ e.inv.hom₁ (Iso.hom_inv_id_triangle_hom₁ e) (Iso.inv_hom_id_triangle_hom₁ e)
  obtain ⟨q, B⟩ := l e.hom.hom₂ e.inv.hom₂ (Iso.hom_inv_id_triangle_hom₂ e) (Iso.inv_hom_id_triangle_hom₂ e)
  obtain ⟨r, C⟩ := l e.hom.hom₃ e.inv.hom₃ (Iso.hom_inv_id_triangle_hom₃ e) (Iso.inv_hom_id_triangle_hom₃ e)
  have j : Ἷ (Ñ (Þ e.hom.hom₁)) := λ _ _ h => Υ (A (Ă À.val h))
  have H : ὁ (Ñ (Þ e.hom.hom₁)) := λ y => let ⟨x, hx⟩ := s y.1; ⟨⟨x⟩, Υ hx⟩
  have u : (Ñ (Þ e.hom.hom₂)) ∘ₗ (Ñ (Þ c.mor₁)) = (Ñ (Þ d.mor₁)) ∘ₗ (Ñ (Þ e.hom.hom₁)) :=
    Ô λ x => Υ (á e.hom.comm₁ x.1)
  have m : ĕ c :=
    ⟨Ὕ s q r e.hom.comm₁ e.hom.comm₂ i.1,
     Ὕ B r j e.hom.comm₂ e.hom.comm₃ i.2.1,
     Ὕ C j (λ _ _ h => Υ (q (Ă À.val h))) e.hom.comm₃ u i.2.2⟩
  obtain ⟨D, o⟩ := Ξ c m Ť
  rw [ċ c m o]
  have hcomp := ϡ m i e.hom o w
  dsimp only at hcomp
  let φ : â c →ₗ[Λ] â d := ((Þ e.hom.hom₁) ∘ₗ (ĭ c)).codRestrict (â d) (λ k => by
    change Þ d.mor₁ (Þ e.hom.hom₁ k.1) = 0; rw [← 𝓔 e.hom k.1, k.2, ū])
  let a : â d →ₗ[Λ] â c := ((Þ e.inv.hom₁) ∘ₗ (ĭ d)).codRestrict (â c) (λ k => by
    change Þ c.mor₁ (Þ e.inv.hom₁ k.1) = 0; rw [← 𝓔 e.inv k.1, k.2, ū])
  have b : a ∘ₗ φ = Ť := Ô λ k => ῗ (á (Iso.hom_inv_id_triangle_hom₁ e) k.1)
  rw [show D - (Ť + È (â c)) =
      a ∘ₗ (φ ∘ₗ D - I ∘ₗ φ) + a ∘ₗ ((I - (Ť + È (â d))) ∘ₗ φ) -
      a ∘ₗ (φ ∘ₗ (È (â c)) - (È (â d)) ∘ₗ φ) from Ô λ k => by
    simp only [Ź, Ŧ, Ň, Ἆ, Ἴ, Ÿ]
    have t := á b (D k); have E := á b k; have G := á b (È (â c) k)
    simp only [Ň, Ἆ] at t E G; rw [t, E, G]; abel]
  exact é
    (Ò (Æ a hcomp)
      (Æ a (Ê v φ)))
    (Æ a (Ϣ φ))

lemma Τ (Z : Ì) (d : Limits.IsZero Z) : 𝔘 Z.Â := by
  have a : (𝟙 Z) = 0 := d.eq_of_src _ _
  refine ⟨λ x y => ?_⟩
  have b : x = 0 := á a x
  have c : y = 0 := á a y
  rw [b, c]

lemma Α (X : Ì) :
    ï (contractibleTriangle X) := by
  have : 𝔘 (contractibleTriangle X).obj₃.Â :=
    Τ _ (Limits.isZero_zero Ì)
  have d : ĕ (contractibleTriangle X) := by
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [ň]
      exact ⟨λ _ => ⟨x, rfl⟩, λ _ => Subsingleton.elim _ _⟩
    · ext z; simp only [ň, ώ]
      exact ⟨λ _ => ⟨0, Subsingleton.elim _ _⟩, λ _ => rfl⟩
    · ext x; simp only [ň]
      constructor
      · intro i; refine ⟨0, ?_⟩
        change (0 : À X.Â) = x
        exact (Υ (Ă À.val i)).symm
      · rintro ⟨_, rfl⟩
        change Ñ (Ť : X.Â →ₗ[Λ] X.Â) (0 : À X.Â) = 0
        rfl
  obtain ⟨α, h⟩ := Ξ (contractibleTriangle X) d Ť
  rw [ċ _ d h]
  have e : 𝔘 (â (contractibleTriangle X)) :=
    ⟨λ a b => ῗ (a.2.trans b.2.symm)⟩
  have c : α - (Ť + È (â (contractibleTriangle X))) = 0 :=
    Ô λ _ => Subsingleton.elim _ _
  rw [c]; exact đ

lemma Ħ {A B C : Type*} [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B] [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    (Q : Ì) {ι : A →ₗ[Λ] B} {d : B →ₗ[Λ] C} (hex : d.ker = ι.range)
    {g : B →ₗ[Λ] Q.Â} (a : g ∘ₗ ι = 0) :
    ∃ u : C →ₗ[Λ] Q.Â, u ∘ₗ d = g := by
  obtain ⟨v, c⟩ := Ù (𝓯 d) (by rw [𝕠]; exact hex) a
  obtain ⟨u, b⟩ := Ì.injective Q (d.range).subtype (𝕣 _) v
  exact ⟨u, Ô λ p => (á b ⟨d p, p, rfl⟩).trans (á c p)⟩

lemma ϻ {X Y : Ì} (f : X ⟶ Y) :
    let j : X.Â →ₗ[Λ] Y.Â := Þ f
    let K : 𝔚 Λ X.Â := j.ker
    let I : 𝔚 Λ Y.Â := j.range
    let C := Y.Â ⧸ I
    let Q : Ì := Ŀ (À C)
    let e : Y.Â →ₗ[Λ] Q.Â := (ā C) ∘ₗ I.mkQ
    let W : 𝔚 Λ (P1 (À C)) := (č (À C)).range
    let i : Q.Â →ₗ[Λ] W := (č (À C)).rangeRestrict
    ∃ (s : Š (À K) →ₗ[Λ] X.Â) (o : P1 (À K) →ₗ[Λ] Y.Â)
      (q : Š (À K) →ₗ[Λ] Q.Â) (φ : À K →ₗ[Λ] W) (ψ : W →ₗ[Λ] À K)
      (t : À K →ₗ[Λ] Š (À K)) (b : W →ₗ[Λ] Q.Â),
      e.ker = j.range ∧ i.ker = e.range ∧ i ∘ₗ e = 0 ∧
      s ∘ₗ (ā K) = K.subtype ∧ o ∘ₗ (č (À K)) = j ∘ₗ s ∧
      q ∘ₗ (Ċ (À K)) = e ∘ₗ o ∧ φ ∘ₗ (ð (À K)) = i ∘ₗ q ∧
      ψ ∘ₗ φ + (ð (À K)) ∘ₗ t = Ť ∧ φ ∘ₗ ψ + i ∘ₗ b = Ť := by
  classical
  intro j K I C Q e W i
  let ι : K →ₗ[Λ] X.Â := K.subtype
  have a : e.ker = j.range := by
    ext y; simp only [e, ň, Ň]
    exact ⟨λ M => (𝕓 I).mp (ὂ (M.trans (ū _).symm)),
      λ M => by change ā C (I.mkQ y) = 0; rw [show I.mkQ y = 0 from (𝕓 I).mpr M, ū]⟩
  have h : ὁ i := 𝓯 _
  have d : i.ker = e.range := by
    have T : e.range = (ā C).range := by
      ext z; simp only [e, ώ, Ň]
      exact ⟨λ ⟨y, M⟩ => ⟨I.mkQ y, M⟩, λ ⟨c, hc⟩ => by obtain ⟨y, rfl⟩ := 𝕗 I c; exact ⟨y, hc⟩⟩
    rw [𝕠, T, İ]
  have l : i ∘ₗ e = 0 := Ô λ y => by change i (e y) = 0; exact ň.mp (d.symm ▸ ὥ e y)
  have u : e ∘ₗ j = 0 := Ô λ x => by change e (j x) = 0; exact ň.mp (a.symm ▸ ὥ j x)
  have m : j.ker = ι.range := (Submodule.range_subtype K).symm
  obtain ⟨s, D⟩ := Ì.injective X (ā K) ὂ ι
  obtain ⟨o, E⟩ := Ħ Y İ (g := j ∘ₗ s)
    (by rw [ĥ, D]; exact Ô λ ⟨_, hx⟩ => hx)
  obtain ⟨q, G⟩ := Ħ Q Ū (g := e ∘ₗ o)
    (by rw [ĥ, E, ← ĥ, u, 𝕁])
  obtain ⟨φ, Z⟩ := Ù ϳ Ŏ (f := i ∘ₗ q)
    (by rw [ĥ, G, ← ĥ, l, 𝕁])
  obtain ⟨B, H⟩ := Ì.injective (Ŀ (À K)) ι (𝕣 K) (ā K)
  obtain ⟨A, J⟩ := Ħ (ὗ (À K)) m (g := (č (À K)) ∘ₗ B)
    (by rw [ĥ, H, ŕ])
  obtain ⟨v, L⟩ := Ħ (Ŀ (À K)) a (g := (Ċ (À K)) ∘ₗ A)
    (by rw [ĥ, J, ← ĥ]; exact Ô λ x => Ŕ (B x))
  obtain ⟨ψ, hψ⟩ := Ù h d (f := (ð (À K)) ∘ₗ v)
    (Ô λ y => by change ð _ (v (e y)) = 0; rw [show v (e y) = Ċ _ (A y) from á L y]; exact ŋ _)
  obtain ⟨s0, U⟩ := Ħ (Ŀ (À K)) İ (g := B ∘ₗ s - Ť)
    (Ô λ k => by simp [show s (ā K k) = ι k from á D k, show B (ι k) = ā K k from á H k])
  obtain ⟨s1, V⟩ := Ħ (ὗ (À K)) Ū
    (g := (A ∘ₗ o - Ť) - (č (À K)) ∘ₗ s0)
    (Ô λ p => by simp [show o (č _ p) = j (s p) from á E p,
      show A (j (s p)) = č _ (B (s p)) from á J (s p),
      show s0 (č _ p) = B (s p) - p from á U p])
  obtain ⟨t, ht⟩ := Ù ϳ Ŏ
    (f := (v ∘ₗ q - Ť) - (Ċ (À K)) ∘ₗ s1)
    (Ô λ p => by simp [show q (Ċ _ p) = e (o p) from á G p,
      show v (e (o p)) = Ċ _ (A (o p)) from á L (o p),
      show s1 (Ċ _ p) = (A (o p) - p) - č _ (s0 p) from á V p, Ŕ])
  obtain ⟨N, R⟩ := Ħ X m (g := s ∘ₗ B - Ť)
    (by rw [𝔀, ĥ, H, D, 𝔾, 𝓍])
  obtain ⟨O, S⟩ := Ħ Y a (g := (o ∘ₗ A - Ť) - j ∘ₗ N)
    (Ô λ x => by simp [show A (j x) = č _ (B x) from á J x,
      show o (č _ (B x)) = j (s (B x)) from á E (B x), show N (j x) = s (B x) - x from á R x])
  obtain ⟨b, hb⟩ := Ù h d (f := (q ∘ₗ v - Ť) - e ∘ₗ O)
    (Ô λ y => by simp [show v (e y) = Ċ _ (A y) from á L y,
      show q (Ċ _ (A y)) = e (o (A y)) from á G (A y),
      show O (e y) = (o (A y) - y) - j (N y) from á S y, show e (j (N y)) = 0 from á u _])
  refine ⟨s, o, q, φ, ψ, t, b, a, d, l, D, E, G, Z, Ô λ x => ?_, Ô λ w => ?_⟩
  · obtain ⟨p, rfl⟩ := ϳ x
    have P : ð (À K) (t (ð (À K) p)) = ψ (φ (ð (À K) p)) - ð (À K) p := by
      rw [show t (ð _ p) = (v (q p) - p) - Ċ _ (s1 p) from á ht p, Ἴ, ŋ, 𝓎, Ἴ,
        show ð _ (v (q p)) = ψ (i (q p)) from (á hψ (q p)).symm, show i (q p) = φ (ð _ p) from (á Z p).symm]
    simp only [Ŧ, Ň, Ἆ]; rw [P, 𝔗, ĸ, ← 𝓢, Ď, ὖ]
  · obtain ⟨r, rfl⟩ := h w
    have P : i (b (i r)) = φ (ψ (i r)) - i r := by
      rw [show b (i r) = (q (v r) - r) - e (O r) from á hb r, Ἴ, show i (e (O r)) = 0 from á l _,
        𝓎, Ἴ, show i (q (v r)) = φ (ð _ (v r)) from (á Z (v r)).symm,
        show ð _ (v r) = ψ (i r) from (á hψ r).symm]
    simp only [Ŧ, Ň, Ἆ]; rw [P, 𝔗, ĸ, ← 𝓢, Ď, ὖ]

set_option maxHeartbeats 800000 in
lemma Ϫ {X Y : Ì} (f : X ⟶ Y) :
    ∃ (Z : Ì) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), ï (Triangle.mk f g h) := by
  classical
  let fl := Þ f; let K := fl.ker; let ι := K.subtype; let I := fl.range
  let C := Y.Â ⧸ I; let Q := Ŀ (À C)
  let A : Y.Â →ₗ[Λ] Q.Â := (ā C) ∘ₗ I.mkQ
  let W := (č (À C)).range; let pQ : Q.Â →ₗ[Λ] W := (č (À C)).rangeRestrict
  have H : ὁ pQ := 𝓯 _
  obtain ⟨u0, u1, u2, φ, ψ, t, b, N, R, G, b4, b5, b6, hφ, ht, hb⟩ := ϻ f
  let l : W × Š (À K) →ₗ[Λ] À K := ψ.coprod (ð (À K))
  let o : À K →ₗ[Λ] W × Š (À K) := φ.prod t
  have B : l ∘ₗ o = Ť := Ô λ x => á ht x
  let E := l.ker
  have : 𝓖 Λ E := by
    let c2 : E →ₗ[Λ] Š (À K) × Q.Â := ⟨⟨λ z => (z.1.2, b z.1.1), λ _ _ => Ϡ rfl (Ÿ b _ _)⟩, λ a _ => Ϡ rfl (Ε b a _)⟩
    let m : Š (À K) × Q.Â →ₗ[Λ] W × Š (À K) :=
      ⟨⟨λ rq => (φ (ð (À K) rq.1) + pQ rq.2, rq.1), λ _ _ => by ext <;> simp [Ÿ]; abel⟩, λ _ _ => by ext <;> simp⟩
    let S := (Ť + o ∘ₗ l).codRestrict E λ z => by
      simp only [E, ň, Ŧ, Ἆ, Ň, Ÿ]; rw [show l (o (l z)) = l z from á B _, Ď]
    exact 𝔓 c2 (S ∘ₗ m) (Ô λ ⟨⟨w, r⟩, hwr⟩ => ῗ (by
      have a7 : ψ w + ð (À K) r = 0 := hwr
      have c0 : ψ w = ð (À K) r := by simpa [𝓢, Ď] using Ă (· + ð (À K) r) a7
      have hw : φ (ð (À K) r) + pQ (b w) = w := by rw [← c0]; exact á hb w
      have a8 : m (r, b w) = (w, r) := Ϡ hw rfl
      change m (r, b w) + o (l (m (r, b w))) = (w, r); rw [a8, hwr, ū, ἵ]))
  let T : Ì := ⟨E⟩
  let ρ : Q.Â × Š (À K) →ₗ[Λ] W × Š (À K) := LinearMap.prodMap pQ Ť
  have D : ὁ ρ := λ ⟨w, r⟩ => let ⟨q0, hq0⟩ := H w; ⟨(q0, r), Ϡ hq0 rfl⟩
  obtain ⟨σ, hσ⟩ := 𝔎 ρ E.subtype D
  obtain ⟨τ, hτ⟩ := Ì.injective T σ (λ x y b7 => 𝕣 E ((á hσ x).symm.trans ((Ă ρ b7).trans (á hσ y)))) Ť
  let q := τ.ker
  let d := (Ť + σ ∘ₗ τ).codRestrict q λ z => by
    simp only [q, ň, Ŧ, Ἆ, Ň, Ÿ]; rw [show τ (σ (τ z)) = τ z from á hτ _, Ď]
  have : 𝓖 Λ q := 𝔓 q.subtype d (Ô λ ⟨z, M⟩ => ῗ (by change z + σ (τ z) = z; rw [M, ū, ἵ]))
  let Z0 : Ì := ⟨q⟩
  let e : Y ⟶ Z0 := d ∘ₗ (A.prod 0)
  let c : Z0.Â →ₗ[Λ] À K := (l ∘ₗ ρ) ∘ₗ q.subtype
  have a1 : (l ∘ₗ ρ) ∘ₗ σ = 0 := Ô λ z => by change l (ρ (σ z)) = 0; rw [show ρ (σ z) = z.1 from á hσ z]; exact z.2
  have j : c ∘ₗ d = l ∘ₗ ρ := Ô λ z => by
    change l (ρ (z + σ (τ z))) = l (ρ z); rw [Ÿ, Ÿ, show l (ρ (σ (τ z))) = 0 from á a1 _, ἵ]
  let β := ᾣ (À K)
  let V : Z0.Â →ₗ[Λ] À K := (ź β).comp c
  let u : Z0 ⟶ X⟦(1 : ℤ)⟧ := (Ñ ι) ∘ₗ V
  have O : (Þ e).ker = fl.range := by
    rw [← N]; ext y; simp only [ň]
    refine ⟨λ hy => ?_, λ hy => ῗ (by
      have a2 : (A y, (0 : Š (À K))) = 0 := Ϡ hy rfl
      change (A y, (0 : Š (À K))) + σ (τ (A y, 0)) = 0; rw [a2, ū, ū, ἵ])⟩
    have U : (A y, (0 : Š (À K))) + σ (τ (A y, 0)) = 0 := Ă 𝔷 hy
    have b8 : ρ (A y, (0 : Š (À K))) = 0 := Ϡ (á G y) rfl
    have b9 : τ (A y, (0 : Š (À K))) = 0 := ῗ (by
      have := Ă ρ U; rw [Ÿ, ū, b8, ὖ] at this
      rwa [show ρ (σ (τ (A y, 0))) = (τ (A y, 0)).1 from á hσ _] at this)
    rw [b9, ū, ἵ] at U; exact Ă Prod.fst U
  have P : c.ker = (Þ e).range := by
    ext ⟨z, M⟩; simp only [ň, ώ]
    refine ⟨λ U => ?_, λ ⟨y, hy⟩ => by
      rw [← hy]; change c (d (A y, 0)) = 0
      rw [show c (d (A y, 0)) = l (ρ (A y, 0)) from á j _]
      simp [l, ρ, show pQ (A y) = 0 from á G y]⟩
    let z' := z + σ ⟨ρ z, U⟩
    have hρz' : ρ z' = 0 := by simp [z', Ÿ, show ρ (σ ⟨ρ z, U⟩) = ρ z from á hσ _, Ď]
    have a9 : z'.1 ∈ A.range := by rw [← R, ň]; exact Ă Prod.fst hρz'
    obtain ⟨y, hy⟩ := a9
    have a0 : z' = (A y, 0) := Ϡ hy.symm (show z'.2 = 0 from Ă Prod.snd hρz')
    refine ⟨y, ῗ ?_⟩
    change (A y, (0 : Š (À K))) + σ (τ (A y, 0)) = z
    rw [← a0, show τ z' = ⟨ρ z, U⟩ by rw [Ÿ, M, ὖ]; exact á hτ _]
    change (z + σ ⟨ρ z, U⟩) + σ ⟨ρ z, U⟩ = z; rw [𝓢, Ď, ἵ]
  have v : ὁ c := λ x =>
    let ⟨z, M⟩ := D (o x)
    ⟨d z, by rw [show c (d z) = l (ρ z) from á j z, M]; exact á B x⟩
  have hT : ĕ (Triangle.mk f e u) := ⟨O,
    by change ((Ñ ι) ∘ₗ ((ź β).comp c)).ker = (Þ e).range
       rw [← P]; ext z; simp only [ň, Ň, ῥ]
       exact ⟨λ M => β.injective (by rw [ū]; exact Υ (𝕣 K (Ă À.val M))), λ M => by rw [M, ū, ū]⟩,
    by ext x; simp only [Triangle.mk_mor₁, Triangle.mk_mor₃, ň]
       exact ⟨λ hx => let ⟨z, M⟩ := v (β.symm ⟨⟨x.1, Ă À.val hx⟩⟩)
         ⟨z, by change Ñ ι (β (c z)) = x; rw [M, β.apply_symm_apply]; rfl⟩,
         λ ⟨z, M⟩ => by rw [← M]; exact Υ (β (c z)).1.2⟩⟩
  let s : Š (À K) →ₗ[Λ] Z0.Â := d ∘ₗ (u2.prod (t ∘ₗ (ð (À K))))
  have L : c ∘ₗ s = ð (À K) := Ô λ p => by
    have h1 := á j (u2 p, t (ð (À K) p))
    simp only [s, Ň, LinearMap.prod_apply, Function.prod_apply] at h1 ⊢; rw [h1]
    simp only [l, ρ, LinearMap.coprod_apply, LinearMap.prodMap_apply, Ἆ]
    rw [show pQ (u2 p) = φ (ð (À K) p) from (á hφ p).symm]; exact á ht _
  have J : s ∘ₗ (Ċ (À K)) = (Þ e) ∘ₗ u1 := Ô λ p => by
    change d (u2 (Ċ (À K) p), t (ð (À K) (Ċ (À K) p))) = d (A (u1 p), 0)
    rw [show u2 (Ċ (À K) p) = A (u1 p) from á b6 p, ŋ, ū]
  let i := Ἥ (ź β)
  have hL : ŀ (Triangle.mk f e u) hT i :=
    ⟨u0 ∘ₗ (ś (ź β)), u1 ∘ₗ (ὠ (ź β)), s ∘ₗ (ś (ź β)),
     Ô λ p => by
       change β (c (s (ś (ź β) p))) = ð (À K) p
       rw [show c (s (ś (ź β) p)) = ð (À K) (ś (ź β) p) from á L _,
         show ð (À K) (ś (ź β) p) = β (ð (À K) p) from (á (ϛ (ź β)) p).symm]
       exact β.left_inv _,
     by change (Þ e) ∘ₗ (u1 ∘ₗ (ὠ (ź β))) = (s ∘ₗ (ś (ź β))) ∘ₗ (Ċ (À K))
        rw [← ĥ, ← J, ĥ, ĥ]; exact Ă (s ∘ₗ ·) (Ϗ (ź β)).symm,
     by change fl ∘ₗ (u0 ∘ₗ (ś (ź β))) = (u1 ∘ₗ (ὠ (ź β))) ∘ₗ (č (À K))
        rw [← ĥ, ← b5, ĥ, ĥ]; exact Ă (u1 ∘ₗ ·) (ϐ (ź β)).symm,
     Ô λ k => by
       change ι (i k) = u0 (ś (ź β) (ā K k))
       rw [show ś (ź β) (ā K k) = ā K (i k) from á (𝓦 (ź β)) ⟨⟨k⟩⟩,
         show u0 (ā K (i k)) = ι (i k) from á b4 _]⟩
  refine ⟨Z0, e, u, hT, i, hL, ?_⟩
  suffices Á (i - ((Ť : K →ₗ[Λ] K) + È K)) from this
  rw [show i - (Ť + È K) = Ἥ (-(Ñ (È K) - È (À K))) from Ô λ k => by
    change (k + (È (À K) ⟨k⟩).1) - (k + È K k) = -(È K k - (È (À K) ⟨k⟩).1); abel]
  exact Æ _ (Ê (Ý (ĺ (Ί K))) _)

lemma ἦ {A B C : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {u : A →ₗ[Λ] B} {p : B →ₗ[Λ] C} (h : p ∘ₗ u = 0) :
    (ś p) ∘ₗ (ś u) = 0 := by
  apply Ô; intro f; apply ᾕ; funext w; exact á h (f.Ę w)

lemma ᾄ {A B C : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {u : A →ₗ[Λ] B} {p : B →ₗ[Λ] C} (h : p ∘ₗ u = 0) :
    (ὠ p) ∘ₗ (ὠ u) = 0 := by
  apply Ô; intro f; apply 𝓆; funext q; exact á h (f.Ę q)

lemma Ŵ (T : Triangle Ì) :
    ĕ T ↔ ĕ T.rotate := by
  have a : Þ T.rotate.mor₃ = Ñ (Þ T.mor₁) := by
    change Þ (-(T.mor₁⟦(1 : ℤ)⟧')) = _
    rw [ϙ]; rfl
  constructor
  · rintro ⟨j, d, e⟩
    refine ⟨d, ?_, ?_⟩
    · rw [a]; exact e
    · rw [a]; ext y; simp only [ň]
      constructor
      · intro i
        have hy' : y.1 ∈ (Þ T.mor₂).ker := Ă À.val i
        rw [j] at hy'
        obtain ⟨x, h⟩ := hy'
        exact ⟨⟨x⟩, Υ h⟩
      · rintro ⟨x, rfl⟩
        apply Υ
        exact ň.mp (j.symm ▸ ὥ (Þ T.mor₁) x.1)
  · rintro ⟨d, e, c⟩
    dsimp only [Triangle.rotate, Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃,
      Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃] at d e c
    have h3' : (Ñ (Þ T.mor₁)).ker = (Þ T.mor₃).range := by
      rw [← a]; exact e
    have h1t' : (Ñ (Þ T.mor₂)).ker = (Ñ (Þ T.mor₁)).range := by
      rw [← a]; exact c
    refine ⟨?_, d, h3'⟩
    ext y; simp only [ň, ώ]
    constructor
    · intro i
      have hy' : (⟨y⟩ : À T.obj₂.Â) ∈ (Ñ (Þ T.mor₂)).ker :=
        Υ i
      rw [h1t'] at hy'
      obtain ⟨x, h⟩ := hy'
      exact ⟨x.1, Ă À.val h⟩
    · rintro ⟨x, rfl⟩
      have b : (⟨Þ T.mor₁ x⟩ : À T.obj₂.Â) ∈ (Ñ (Þ T.mor₁)).range :=
        ⟨⟨x⟩, rfl⟩
      rw [← h1t'] at b
      exact Ă À.val b

def ᾤ (T : Triangle Ì) (a : ĕ T) :
    T.obj₁.Â →ₗ[Λ] â T.rotate :=
  (Þ T.mor₁).codRestrict (â T.rotate) (λ x => á (ὸ T a) x)

lemma Ὄ (T : Triangle Ì) (l : ĕ T)
    {α : â T →ₗ[Λ] â T} {β : â T.rotate →ₗ[Λ] â T.rotate}
    (Y : ŀ T l α) (P : ŀ T.rotate ((Ŵ T).mp l) β) :
    ∃ (L : T.obj₁.Â →ₗ[Λ] T.obj₁.Â) (O : â T →ₗ[Λ] â T),
      (ᾤ T l) ∘ₗ L = β ∘ₗ (ᾤ T l) ∧ (ĭ T) ∘ₗ O = L ∘ₗ (ĭ T) ∧
      Á (O - α) := by
  let b := ᾤ T l; let K := â T; let I := â T.rotate
  let ι := ĭ T; let X := ĭ T.rotate
  have D : Þ T.rotate.mor₃ = Ñ (Þ T.mor₁) := by change Þ (-(T.mor₁⟦(1 : ℤ)⟧')) = _; rw [ϙ]; rfl
  have c : b ∘ₗ ι = 0 := Ô λ k => ῗ k.2
  rcases P with ⟨v0, v1, W, U, S, R, hβ⟩
  let d := Ñ ι; let e := Ñ b
  have h : Ἷ d := λ _ _ Q => Υ (ϩ T (Ă À.val Q))
  have a : e ∘ₗ d = 0 := Ô λ k => Υ (á c k.1)
  have i : e.ker = d.range := by
    ext x; simp only [ň, ώ]
    exact ⟨λ Z => ⟨⟨⟨x.1, Ă (λ t : À I => t.1.1) Z⟩⟩, rfl⟩, λ ⟨k, hk⟩ => by rw [← hk]; exact á a k⟩
  let y := ś d; let m := ś e; let V := ὠ d; let z := ὠ e
  have : 𝓖 Λ (Š (À T.obj₁.Â)) := (Ŀ (À T.obj₁.Â)).proj
  have : 𝓖 Λ (P1 (À T.obj₁.Â)) := (ὗ (À T.obj₁.Â)).proj
  let v0' : Š (À I) →ₗ[Λ] T.obj₂.Â := v0
  let v1' : P1 (À I) →ₗ[Λ] T.obj₃.Â := v1
  let v2' : Š (À I) →ₗ[Λ] À T.obj₁.Â := W
  have w : e ∘ₗ v2' = ð (À I) := Ô λ p => Υ (ῗ ((Ă À.val (á D (W p))).symm.trans (Ă (λ t : À I => t.1.1) (á U p))))
  have o : e ∘ₗ (v2' ∘ₗ m - ð (À T.obj₁.Â)) = 0 := by rw [𝓁, ← ĥ, w, ϛ e, 𝓍]
  obtain ⟨w2', hw2'⟩ := û h i o
  obtain ⟨s, j⟩ := 𝔎 (Į T l) w2' (Ἂ T l)
  have M : (Þ T.mor₃) ∘ₗ s = v2' ∘ₗ m - ð (À T.obj₁.Â) := Ô λ p =>
    (á (Ὅ T l) (s p)).symm.trans ((Ă d (á j p)).trans (á hw2' p))
  have r : ∀ p, (v1' ∘ₗ z - s ∘ₗ Ċ (À T.obj₁.Â)) p ∈ (Þ T.mor₂).range := λ p => by
    rw [← l.2.1, ň]; change Þ T.mor₃ (v1' (z p) - s (Ċ (À T.obj₁.Â) p)) = 0
    rw [Ἴ, show Þ T.mor₃ (v1' (z p)) = v2' (Ċ (À I) (z p)) from á S (z p), 𝔐 M (Ċ (À T.obj₁.Â) p)]
    change v2' (Ċ (À I) (z p)) - (v2' (m (Ċ (À T.obj₁.Â) p)) - ð (À T.obj₁.Â) (Ċ (À T.obj₁.Â) p)) = 0
    rw [ŋ, 𝓎, Ἠ (Ϗ e) p, 𝓍]
  obtain ⟨B, J⟩ := 𝔎 (Þ T.mor₂).rangeRestrict ((v1' ∘ₗ z - s ∘ₗ Ċ (À T.obj₁.Â)).codRestrict _ r) (𝓯 _)
  have H : (Þ T.mor₂) ∘ₗ B = v1' ∘ₗ z - s ∘ₗ Ċ (À T.obj₁.Â) := Ô λ p => Ă 𝔷 (á J p)
  have q : ∀ p, (v0' ∘ₗ m - B ∘ₗ č (À T.obj₁.Â)) p ∈ (Þ T.mor₁).range := λ p => by
    rw [← l.1, ň]; change Þ T.mor₂ (v0' (m p) - B (č (À T.obj₁.Â) p)) = 0
    rw [Ἴ, show Þ T.mor₂ (v0' (m p)) = v1' (č (À I) (m p)) from á R (m p), 𝔐 H (č (À T.obj₁.Â) p)]
    change v1' (č (À I) (m p)) - (v1' (z (č (À T.obj₁.Â) p)) - s (Ċ (À T.obj₁.Â) (č (À T.obj₁.Â) p))) = 0
    rw [Ŕ, ū, 𝓎, Ἠ (ϐ e) p, 𝓍]
  obtain ⟨N, G⟩ := 𝔎 (Þ T.mor₁).rangeRestrict ((v0' ∘ₗ m - B ∘ₗ č (À T.obj₁.Â)).codRestrict _ q) (𝓯 _)
  have E : (Þ T.mor₁) ∘ₗ N = v0' ∘ₗ m - B ∘ₗ č (À T.obj₁.Â) := Ô λ p => Ă 𝔷 (á G p)
  let L := N ∘ₗ ā T.obj₁.Â
  have C : b ∘ₗ L = β ∘ₗ b := Ô λ x => ῗ (by
    change Þ T.mor₁ (N (ā T.obj₁.Â x)) = X (β (b x))
    rw [𝔐 E (ā T.obj₁.Â x)]; simp only [Ź, Ň]
    rw [ύ ŕ x, ū, 𝓎, Ἠ (ϲ b) x]; exact (á hβ (b x)).symm)
  have u : (Þ T.mor₁) ∘ₗ L ∘ₗ ι = 0 := Ô λ k => by
    change X (b (L (ι k))) = 0; rw [Ἠ C (ι k), ύ c k, ū, ū]
  let O := (L ∘ₗ ι).codRestrict K λ k => á u k
  have v : ŀ T l O := ⟨N ∘ₗ y, B ∘ₗ V, s ∘ₗ y,
    Ô λ p => h (by
      change Þ T.mor₃ (s (y p)) = d (ð (À K) p)
      have A : Þ T.mor₃ (s (y p)) = v2' (m (y p)) - ð (À T.obj₁.Â) (y p) := á M (y p)
      rw [A, ύ (ἦ a) p, ū, 𝔙, ĸ]; exact (á (ϛ d) p).symm),
    Ô λ p => by
      have A := á H (V p); simp only [Ň, Ź] at A ⊢
      rw [A, ύ (ᾄ a) p, ū, 𝔙, ĸ]; exact Ă s (Ἠ (Ϗ d) p).symm,
    Ô λ p => by
      have A := á E (y p); simp only [Ň, Ź] at A ⊢
      rw [A, ύ (ἦ a) p, ū, 𝔙, ĸ]; exact Ă B (Ἠ (ϐ d) p).symm,
    Ô λ k => by change L (ι k) = N (y (ā K k)); rw [Ἠ (ϲ ι) k]; rfl⟩
  exact ⟨L, O, C, Ô λ _ => rfl, ō T l Ť v Y⟩

lemma Ŗ (T : Triangle Ì) :
    ï T ↔ ï T.rotate := by
  have o : ∀ (l : ĕ T) (α : â T →ₗ[Λ] â T) (β : â T.rotate →ₗ[Λ] â T.rotate),
      ŀ T l α → ŀ T.rotate ((Ŵ T).mp l) β →
      (Á (α - (Ť + È (â T))) ↔
       Á (β - (Ť + È (â T.rotate)))) := by
    intro l α β r hL'
    let a := ᾤ T l
    have b : ὁ a := λ ⟨y, hy⟩ => by
      obtain ⟨x, v⟩ := (l.1 ▸ hy : y ∈ (Þ T.mor₁).range); exact ⟨x, ῗ v⟩
    have c : a.ker = (ĭ T).range := by
      ext x; exact ⟨λ h => ⟨⟨x, Ă 𝔷 h⟩, rfl⟩, λ ⟨k, hk⟩ => by rw [← hk]; exact ῗ k.2⟩
    have d : a ∘ₗ (ĭ T) = 0 := Ô λ k => ῗ k.2
    obtain ⟨L, u, z, A, D⟩ := Ὄ T l r hL'
    obtain ⟨L', α', hfL', hα'⟩ := ϒ d (ϩ T) b c (Ť + È (â T.rotate))
    have j : Á (α' - (Ť + È (â T))) := by
      have s : a ∘ₗ (L' - Ť) = (È (â T.rotate)) ∘ₗ a :=
        Ô λ x => by have v := á hfL' x; simp only [Ň, Ź, Ŧ, Ἆ, Ἴ] at v ⊢; rw [v]; abel
      have t : (ĭ T) ∘ₗ (α' - Ť) = (L' - Ť) ∘ₗ (ĭ T) := by rw [𝓁, 𝔀, hα', 𝕨, 𝔾]
      have hd := Ὶ (ϩ T) b c s t
      rwa [show α' - (Ť + È (â T)) = (α' - Ť) - È (â T) by abel]
    have e : (L - L') ∘ₗ (ĭ T) = (ĭ T) ∘ₗ (u - α') := by rw [𝔀, 𝓁, A, hα']
    have i : (β - (Ť + È (â T.rotate))) ∘ₗ a = a ∘ₗ (L - L') :=
      Ô λ x => by have B := á z x; have C := á hfL' x; simp only [Ň, Ź, Ἴ] at B C ⊢; rw [B, C]
    refine ⟨λ w => Ἡ (ϩ T) b c d ?_ e i, λ p => ?_⟩
    · rw [show u - α' = (u - α) + (α - (Ť + È (â T))) - (α' - (Ť + È (â T))) by abel]
      exact é (Ò D w) j
    · have q := ϴ d (ϩ T) b c p i.symm e.symm
      rw [show α - (Ť + È (â T)) = -(u - α) + (u - α') + (α' - (Ť + È (â T))) by abel]
      exact Ò (Ò (ĺ D) q) j
  refine ⟨λ ⟨l, α, r, w⟩ => ?_, λ ⟨m, β, hL', p⟩ => ?_⟩
  · have m := (Ŵ T).mp l
    obtain ⟨β, hL'⟩ := Ξ T.rotate m Ť
    exact (ċ T.rotate m hL').mpr ((o l α β r hL').mp w)
  · have l := (Ŵ T).mpr m
    obtain ⟨α, r⟩ := Ξ T l Ť
    exact (ċ T l r).mpr ((o l α β r hL').mpr p)

lemma χ (h e : Triangle Ì) (C : ï h) (D : ï e)
    (a : h.obj₁ ⟶ e.obj₁) (b : h.obj₂ ⟶ e.obj₂) (r : ἐ h.mor₁ b = ἐ a e.mor₁) :
    ∃ c : h.obj₃ ⟶ e.obj₃, ἐ h.mor₂ c = ἐ b e.mor₂ ∧ ἐ h.mor₃ (a⟦(1 : ℤ)⟧') = ἐ c e.mor₃ := by
  rcases C with ⟨i, S, H, E⟩; rcases D with ⟨l, T, I, G⟩
  let φ : â h →ₗ[Λ] â e := ((Þ a) ∘ₗ (ĭ h)).codRestrict (â e) λ k => by
    change Þ e.mor₁ (Þ a k.1) = 0; rw [← Ἠ r k.1, k.2, ū]
  obtain ⟨v, s⟩ := Ħ e.obj₃ i.1 (g := (Þ e.mor₂) ∘ₗ (Þ b))
    (Ô λ x => by change Þ e.mor₂ (Þ b (Þ h.mor₁ x)) = 0; rw [Ἠ r x]; exact ύ (ὸ e l) _)
  have m : ((Į e l) ∘ₗ v) ∘ₗ (Þ h.mor₂) = 0 := by rw [ĥ, s, ← ĥ, Ἱ e l, 𝕁]
  obtain ⟨ψ, U⟩ := Ù (Ἂ h i) (ľ h i) m
  let j := Ἥ ψ
  rcases H with ⟨V, W, X, M, L, K, Q⟩; rcases I with ⟨Y, Z, v2, P, O, N, R⟩
  have w : Ζ e l ψ (φ ∘ₗ S) := ⟨(Þ a) ∘ₗ V, (Þ b) ∘ₗ W, v ∘ₗ X,
    by rw [← ĥ, ← U, ĥ, M, 𝔾], by rw [← ĥ, ← s, ĥ, L, ĥ],
    Ô λ p => (Ἠ r (V p)).symm.trans (Ă (Þ b) (á K p)), Ô λ k => Ă (Þ a) (á Q k)⟩
  have A : Ζ e l ψ (T ∘ₗ j) := ⟨Y ∘ₗ (ś ψ), Z ∘ₗ (ὠ ψ), v2 ∘ₗ (ś ψ),
    by rw [← ĥ, P, 𝔾, ← ϛ], by rw [← ĥ, O, ĥ, ← Ϗ, ĥ],
    by rw [← ĥ, N, ĥ, ← ϐ, ĥ], by rw [← ĥ, R, ĥ, ← show Ñ j = ψ from Ô λ _ => rfl, ← ϲ, ĥ]⟩
  have u : Á ((Ť + È (â e)) ∘ₗ (φ - j)) := by
    rw [show (Ť + È (â e)) ∘ₗ (φ - j) =
        (φ ∘ₗ S - T ∘ₗ j) - φ ∘ₗ (S - (Ť + È (â h))) +
        (T - (Ť + È (â e))) ∘ₗ j - (φ ∘ₗ È (â h) - È (â e) ∘ₗ φ) from
      Ô λ _ => by simp only [Ň, Ŧ, Ź, Ἆ, Ἴ, Ÿ]; abel]
    exact é (Ò
      (é (ō e l ψ w A) (Æ φ E))
      (Ê G j)) (Ϣ φ)
  have o : Á (φ - j) := by
    have B := Æ (ź (ᾣ (â e))) u
    rwa [show (ź (ᾣ (â e))) ∘ₗ (Ť + È (â e)) ∘ₗ (φ - j) = φ - j from Ô λ k => (ᾣ (â e)).left_inv _] at B
  have q : Á (Ñ φ - ψ) := by
    have J := Ý o
    rwa [show Ñ (φ - j) = Ñ φ - ψ from Ô λ _ => rfl] at J
  obtain ⟨d, hd⟩ := (Ġ e.obj₃ (Į e l) (Ἂ e l) _).mp q
  refine ⟨v + d ∘ₗ (Į h i),
    ņ λ y => by change v (Þ h.mor₂ y) + d (Į h i (Þ h.mor₂ y)) = Þ e.mor₂ (Þ b y); rw [ύ (Ἱ h i) y, ū, ἵ]; exact á s y,
    ņ λ z => Υ (by
      have C := Ă (λ t : À (â e) => t.1.1) (Ἠ U z).symm
      have D := Ă (λ t : À (â e) => t.1.1) (𝔐 hd.symm (Į h i z))
      change Þ a (Þ h.mor₃ z).1 = (Þ e.mor₃ (v z + d (Į h i z))).1; rw [Ÿ]
      change Þ a (Þ h.mor₃ z).1 = (Į e l (v z)).1.1 + (Į e l (d (Į h i z))).1.1
      rw [C, D]; change Þ a (Þ h.mor₃ z).1 = (ψ (Į h i z)).1.1 + (Þ a (Þ h.mor₃ z).1 - (ψ (Į h i z)).1.1); abel)⟩

instance instPretriangulatedProjΛ : Pretriangulated Ì where
  distinguishedTriangles := { T | ï T }
  isomorphic_distinguished := ć
  contractible_distinguished := Α
  distinguished_cocone_triangle := Ϫ
  rotate_distinguished_triangle := Ŗ
  complete_distinguished_triangle_morphism := χ

end

section

open Ç CategoryTheory.Pretriangulated

instance instFintypeQuotient {X : ξ} [ë X] [Ö Λ X]
    [ϰ X] (S : 𝔚 Λ X) : ϰ (X ⧸ S) := by
  classical exact inferInstance

lemma ŷ {x : Õ} (a : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl a
  · rfl

lemma ᾅ {X : Type*} [ë X] [Ö Λ X] (x : X) : x + x = 0 := by
  have a : (1 : Λ) + (1 : Λ) = 0 := by
    apply Ἣ; funext b; change (1 : Λ).É b + (1 : Λ).É b = 0; exact CharTwo.add_self_eq_zero _
  calc x + x = (1 : Λ) • x + (1 : Λ) • x := by rw [𝔟]
    _ = ((1 : Λ) + (1 : Λ)) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [a, 𝓰]

lemma ύ {X : Type*} [ë X] [Ö Λ X] (x : X) : -x = x :=
  eq_of_sub_eq_zero (by rw [𝔗]; exact ᾅ (-x))

lemma υ {X : Type*} [ë X] [Ö Λ X] {x y : X}
    (h : x + y = 0) : x = y := by
  rw [eq_neg_of_add_eq_zero_left h, ύ]

lemma Ņ {N : ξ} [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N]
    (f : N →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] N)
    (h : Á ((f ∘ₗ g) ∘ₗ ã)) :
    ĩ N f g = 0 := by
  have a : ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č = ö ∘ₗ (((f ∘ₗ g) ∘ₗ ã) ∘ₗ Č) :=
    Ô λ _ => rfl
  change æ (ö ∘ₗ f ∘ₗ g ∘ₗ ã ∘ₗ Č) = 0
  rw [a]; exact ù h

lemma ὢ {N : ξ} [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N]
    (f : N →ₗ[Λ] Ç) (g a : Ç →ₗ[Λ] N)
    (h : Á ((f ∘ₗ (g - a)) ∘ₗ ã)) :
    ĩ N f g = ĩ N f a := by
  apply 𝓌.mp
  rw [← Ἴ]
  exact Ņ f (g - a) h

lemma Ἳ (x : Ç) :
    (Ã (ì 2 0 0 rfl) • x).Ë 0 = 0 := by
  rw [ď]
  change ∑ c : Fin 7, õ (ì 2 0 0 rfl) 0 c * x.Ë c = 0
  have a : ∀ c : Fin 7, õ (ì 2 0 0 rfl) 0 c = 0 := λ c => by fin_cases c <;> decide
  simp [a]

lemma ᾰ : ĝ ∘ₗ ĝ = 0 := Ô λ p => by
  exact Ϡ rfl (ĳ (𝓡))

def ω : Ĩ →ₗ[Λ] Ĩ :=
  (ź Ą).comp ((Ñ ĝ) ∘ₗ ź Ą.symm)

lemma Ῥ : Ś ∘ₗ ω = (Ñ ã) ∘ₗ Ś := by
  apply Ô; intro p; apply Υ
  simp only [Ś, ω, Ň, ῥ,
    𝓂]
  exact á Ń (Ą.symm p).1

lemma ῦ : ω ∘ₗ ö = ö ∘ₗ (ã + ϕ) := Ô λ m => by
  simp only [ω, ö, Ň, ῥ,
    𝓂]
  exact Ă (λ p : Ĉ => Ą ⟨p⟩) (á Ř ⟨m⟩)

lemma ἔ (w : Ç →ₗ[Λ] Ç)
    {L : Ĉ →ₗ[Λ] Ĉ} {s : À Ç →ₗ[Λ] À Ç}
    (t : Č ∘ₗ L = w ∘ₗ Č) (u : ť ∘ₗ s = L ∘ₗ ť) :
    Á (s - (((w (Å 0)).Ë 0) • Ť +
      ((w (Å 0)).Ë 1 + (w (Å 4)).Ë 5) • Ñ ã)) := by
  have v := Ķ w
  let c : Õ := (w (Å 0)).Ë 0
  let b : Õ := (w (Å 0)).Ë 1 + (w (Å 4)).Ë 5
  let d : Õ := (w (Å 4)).Ë 5
  let j : Ĉ →ₗ[Λ] Ĉ := c • Ť + b • ĝ
  let l : À Ç →ₗ[Λ] À Ç := c • Ť + b • Ñ (ã + ϕ)
  have m : Č ∘ₗ j = (c • Ť + b • ã) ∘ₗ Č := Ô λ p => by
    simp only [j, Ň, Ŧ, Γ,
      Ἆ, Ÿ, ó]
    rw [show Č (ĝ p) = ã (Č p) from á Ń p]
  have q : ť ∘ₗ l = j ∘ₗ ť := Ô λ x => by
    simp only [j, l, Ň, Ŧ, Γ,
      Ἆ, Ÿ, ó]
    rw [show ĝ (ť x) = ť (Ñ (ã + ϕ) x) from á Ř x]
  have a : Č ∘ₗ (L - j) = (d • ϕ) ∘ₗ Č := by
    rw [𝓁, t, m, v]
    apply Ô; intro p; apply ϥ; funext r
    simp only [c, b, d, Ź, Ň, Ŧ,
      Γ, Ἆ, 𝔍, 𝓕, 𝓧]
    ring
  have e : ť ∘ₗ (s - l) = (L - j) ∘ₗ ť := by
    rw [𝓁, 𝔀, u, q]
  have h := ϴ (P1 := Ō) (P2 := Ō) Ļ ϝ Ŝ
    ô (Ć d ñ) a e
  have i : Á (b • Ñ ϕ) :=
    Ć b (Ý ñ)
  have o : s - (c • Ť + b • Ñ ã) = (s - l) + b • Ñ ϕ := by
    apply Ô; intro x; apply Υ; apply ϥ; funext r
    change (s x).1.Ë r - (c * x.1.Ë r + b * (ã x.1).Ë r) =
      ((s x).1.Ë r - (c * x.1.Ë r + b * ((ã x.1).Ë r + (ϕ x.1).Ë r))) +
        b * (ϕ x.1).Ë r
    ring
  rw [o]; exact Ò h i

lemma ὴ (w : À Ç →ₗ[Λ] À Ç)
    {L : Ĩ →ₗ[Λ] Ĩ} {s : Ç →ₗ[Λ] Ç}
    (j : Ś ∘ₗ L = w ∘ₗ Ś) (l : ö ∘ₗ s = L ∘ₗ ö) :
    let a : Ç →ₗ[Λ] Ç :=
      (ὅ (Ç)).comp
        ((Ñ w) ∘ₗ (ũ (Ç)))
    Á (s - (((a (Å 0)).Ë 0) • Ť +
      ((a (Å 0)).Ë 1 + (a (Å 4)).Ë 5) • ã)) := by
  intro a
  let i : Ĉ →ₗ[Λ] Ĉ := (ź Ĵ).comp ((Ñ L) ∘ₗ ź Ĵ.symm)
  have c : Č ∘ₗ i = a ∘ₗ Č := Ô λ p => by
    have b := Ă À.val (á j (Ą ⟨p⟩))
    simp only [Ś, Ň, ῥ,
      𝓂] at b
    exact b
  have e : ť ∘ₗ (Ñ s) = i ∘ₗ ť := Ô λ x => by
    have b := Ă (λ q : Ĩ => (Ą.symm q).1) (á l x.1)
    simp only [ö, Ň, ῥ,
      𝓂] at b
    exact b
  have h := ἔ a c e
  rw [← Ā]
  have d : Ñ (s - (((a (Å 0)).Ë 0) • Ť +
        ((a (Å 0)).Ë 1 + (a (Å 4)).Ë 5) • ã)) =
      Ñ s - (((a (Å 0)).Ë 0) • Ť +
        ((a (Å 0)).Ë 1 + (a (Å 4)).Ë 5) • Ñ ã) := by
    apply Ô; intro x; apply Υ; rfl
  rw [d]; exact h

structure ų {A K P Q : ξ} [ë A] [Ö Λ A] [ë K] [Ö Λ K] [ë P] [Ö Λ P] [ë Q] [Ö Λ Q]
    (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) (π : P →ₗ[Λ] Q) where
  hκ : Ἷ κ
  hπ : ὁ π
  hex : π.ker = κ.range
  hcomp : π ∘ₗ κ = 0

def ş {A K P : ξ} [ë A] [Ö Λ A] [ë K] [Ö Λ K] [ë P] [Ö Λ P]
    (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : 𝔚 Λ (A × P) := (f.prod κ).range

def ο {A K P : ξ} [ë A] [Ö Λ A] [ë K] [Ö Λ K] [ë P] [Ö Λ P]
    (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : ξ := (A × P) ⧸ ş f κ

section
variable {A K P Q : ξ} [ë A] [Ö Λ A] [ë K] [Ö Λ K] [ë P] [Ö Λ P] [ë Q] [Ö Λ Q]
  {f : K →ₗ[Λ] A} {κ : K →ₗ[Λ] P} {π : P →ₗ[Λ] Q}

instance : ë (ο f κ) := Submodule.Quotient.addCommGroup _
instance : Ö Λ (ο f κ) := Submodule.Quotient.module _
instance [Ö Õ A] [ī Õ Λ A] [Ö Õ P] [ī Õ Λ P] : Ö Õ (ο f κ) := Submodule.Quotient.module' _
instance [Ö Õ A] [ī Õ Λ A] [Ö Õ P] [ī Õ Λ P] : ī Õ Λ (ο f κ) := ⟨λ c a x => by
  obtain ⟨p, rfl⟩ := 𝕗 (ş f κ) x; change (ş f κ).mkQ ((c • a) • p) = (ş f κ).mkQ (c • (a • p)); rw [𝓋]⟩
instance [ϰ A] [ϰ P] : ϰ (ο f κ) := instFintypeQuotient _

def 𝒮 (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : A × P →ₗ[Λ] ο f κ := (ş f κ).mkQ
def Ή (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : A →ₗ[Λ] ο f κ := (𝒮 f κ) ∘ₗ (𝕀 Λ A P)
def 𝓈 (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : P →ₗ[Λ] ο f κ := (𝒮 f κ) ∘ₗ (𝕢 Λ A P)
def Ώ (d : ų f κ π) : ο f κ →ₗ[Λ] Q :=
  (ş f κ).liftQ ((0 : A →ₗ[Λ] Q).coprod π) (by rintro _ ⟨x, rfl⟩; simp only [ň, LinearMap.coprod_apply, LinearMap.prod_apply, ἲ, ὖ]; exact á d.hcomp x)

lemma 𝓇 (d : ų f κ π) : Ἷ (Ή f κ) := λ c e h => by
  obtain ⟨x, i⟩ := (𝕓 (ş f κ)).mp (show Ή f κ (c - e) = 0 by rw [Ἴ, h, 𝓍])
  have b : x = 0 := d.hκ ((Ă Prod.snd i).trans (ū κ).symm)
  have a : f x = c - e := Ă Prod.fst i; rw [b, ū] at a; exact 𝓌.mp a.symm

lemma 𝒯 (d : ų f κ π) : ὁ (Ώ d) := λ q =>
  let ⟨p, hp⟩ := d.hπ q; ⟨𝓈 f κ p, by change 0 + π p = q; rw [ὖ, hp]⟩

lemma ῐ (d : ų f κ π) : (Ώ d) ∘ₗ (Ή f κ) = 0 := Ô λ _ => by change 0 + π 0 = 0; rw [ū, ἵ]
lemma 𝓉 (d : ų f κ π) : (Ώ d) ∘ₗ (𝓈 f κ) = π := Ô λ p => by change 0 + π p = π p; exact ὖ

lemma 𝔅 (f : K →ₗ[Λ] A) (κ : K →ₗ[Λ] P) : (Ή f κ) ∘ₗ f = (𝓈 f κ) ∘ₗ κ := Ô λ x =>
  υ (by
    change 𝒮 f κ (f x, 0) + 𝒮 f κ (0, κ x) = 0
    rw [← Ÿ, show (f x, (0 : P)) + (0, κ x) = (f x, κ x) from Ϡ (ἵ) (ὖ)]; exact (𝕓 _).mpr ⟨x, rfl⟩)

lemma 𝓊 (d : ų f κ π) : (Ώ d).ker = (Ή f κ).range := by
  ext z; simp only [ň, ώ]; obtain ⟨⟨a, p⟩, rfl⟩ := 𝕗 (ş f κ) z
  refine ⟨λ h => ?_, λ ⟨a0, ha0⟩ => by rw [← ha0]; exact á (ῐ d) a0⟩
  obtain ⟨x, b⟩ := (d.hex ▸ (by change 0 + π p = 0 at h; rwa [ὖ] at h) : p ∈ κ.range)
  refine ⟨a - f x, by
    change 𝒮 f κ (a - f x, 0) = 𝒮 f κ (a, p); rw [← 𝓌, ← Ἴ]
    exact (𝕓 _).mpr ⟨x, Ϡ (by change f x = (a - f x) - a; rw [sub_sub_cancel_left, ύ])
      (by change κ x = 0 - p; rw [b, 𝔙, ύ])⟩⟩
end

lemma ὧ : ų ã ö Ś := ⟨Ὀ, ű, ė, ϫ⟩
abbrev 𝕆 := ş ã ö
abbrev į := ο ã ö
abbrev 𝕂 := 𝒮 ã ö
lemma 𝓤 : ὁ 𝕂 := 𝕗 𝕆
lemma 𝓬 {p : Ç × Ĩ} : 𝕂 p = 0 ↔ p ∈ 𝕆 := 𝕓 𝕆
abbrev ἒ := Ή ã ö
abbrev 𝒵 := 𝓈 ã ö
abbrev Ὥ := Ώ ὧ
lemma ὑ : Ἷ ἒ := 𝓇 ὧ
lemma 𝕄 : ὁ Ὥ := 𝒯 ὧ
lemma 𝒰 : Ὥ ∘ₗ ἒ = 0 := ῐ ὧ
lemma ὔ : Ὥ ∘ₗ 𝒵 = Ś := 𝓉 ὧ
lemma ὐ : ἒ ∘ₗ ã = 𝒵 ∘ₗ ö := 𝔅 ã ö
lemma ł : Ὥ.ker = ἒ.range := 𝓊 ὧ

lemma ϟ : (𝒵 ∘ₗ ω) ∘ₗ ö = 0 := Ô λ m => by
  change 𝒵 (ω (ö m)) = 0
  rw [show ω (ö m) = ö (ã m + ϕ m) from á ῦ m,
      show 𝒵 (ö (ã m + ϕ m)) = ἒ (ã (ã m + ϕ m)) from (á ὐ _).symm,
      Ÿ, show ã (ã m) = 0 from á Œ m, show ã (ϕ m) = 0 from á Ἦ m, ἵ, ū]

def 𝒲 : À Ç →ₗ[Λ] į :=
  (Ù ű ė ϟ).choose
lemma 𝓪 : 𝒲 ∘ₗ Ś = 𝒵 ∘ₗ ω :=
  (Ù ű ė ϟ).choose_spec
lemma ὓ : Ὥ ∘ₗ 𝒲 = Ñ ã := Ô λ x => by
  obtain ⟨p, rfl⟩ := ű x
  change Ὥ (𝒲 (Ś p)) = Ñ ã (Ś p)
  rw [show 𝒲 (Ś p) = 𝒵 (ω p) from á 𝓪 p, show Ὥ (𝒵 (ω p)) = Ś (ω p) from á ὔ _]
  exact á Ῥ p

lemma Ὠ : ų 𝒲 ť Č := ⟨ϝ, Ŝ, ô, Ļ⟩
abbrev 𝔣 := ş 𝒲 ť
abbrev ä := ο 𝒲 ť
abbrev ῧ := 𝒮 𝒲 ť
lemma Ῠ : ὁ ῧ := 𝕗 𝔣
lemma 𝔶 {p : į × Ĉ} : ῧ p = 0 ↔ p ∈ 𝔣 := 𝕓 𝔣
abbrev ἣ := Ή 𝒲 ť
abbrev 𝔊 := 𝓈 𝒲 ť
abbrev Ἧ := Ώ Ὠ
lemma Ῡ : Ἷ ἣ := 𝓇 Ὠ
lemma 𝕃 : ὁ Ἧ := 𝒯 Ὠ
lemma 𝒬 : Ἧ ∘ₗ ἣ = 0 := ῐ Ὠ
lemma ὒ : Ἧ ∘ₗ 𝔊 = Č := 𝓉 Ὠ
lemma ᾢ : ἣ ∘ₗ 𝒲 = 𝔊 ∘ₗ ť := 𝔅 𝒲 ť
lemma ϣ : Ἧ.ker = ἣ.range := 𝓊 Ὠ

lemma Η (f : į →ₗ[Λ] Ç) :
    ((f ∘ₗ ἒ) (Å 0)).Ë 0 = 0 := by
  have a : Á ((f ∘ₗ ἒ) ∘ₗ ã) := by
    rw [ĥ, ὐ, ← ĥ]
    exact ⟨ἤ, ö, f ∘ₗ 𝒵, rfl⟩
  have hd := Ķ (f ∘ₗ ἒ)
  have b : (f ∘ₗ ἒ) ∘ₗ ã = ((f ∘ₗ ἒ) (Å 0)).Ë 0 • ã := by
    conv_lhs => rw [hd]
    apply Ô; intro m
    simp only [Ň, Ŧ, Γ, Ἆ]
    rw [show ã (ã m) = 0 from á Œ m,
        show ϕ (ã m) = 0 from á Ἤ m, ᾲ, ᾲ, ἵ, ἵ]
  rw [b] at a
  by_contra hc
  rw [ŷ hc, 𝔟] at a
  exact Ϯ a

lemma 𝒜 (f : į →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] į) :
    ĩ į f g = 0 := by
  obtain ⟨h, o⟩ := (Ų (Ὥ ∘ₗ g)).mp (Ϸ (Ὥ ∘ₗ g))
  have c : Ὥ ∘ₗ (g - 𝒵 ∘ₗ h) = 0 := by
    rw [𝓁, ← ĥ, ὔ, o, 𝓍]
  obtain ⟨u, p⟩ := û ὑ ł c
  have l : g = ἒ ∘ₗ u + 𝒵 ∘ₗ h := Ô λ m => by
    have j := á p m
    simp only [Ň, Ź] at j
    change g m = ἒ (u m) + 𝒵 (h m)
    rw [j]; abel
  have e : f ∘ₗ ἒ = (((f ∘ₗ ἒ) (Å 0)).Ë 1 + ((f ∘ₗ ἒ) (Å 4)).Ë 5) • ã +
      ((f ∘ₗ ἒ) (Å 4)).Ë 5 • ϕ := by
    have hd := Ķ (f ∘ₗ ἒ)
    rw [Η f, 𝓰, ὖ] at hd
    exact hd
  have b : Á ((f ∘ₗ g) ∘ₗ ã) := by
    have d : (f ∘ₗ g) ∘ₗ ã =
        ((f ∘ₗ ἒ) (Å 4)).Ë 5 • (ϕ ∘ₗ u ∘ₗ ã) + ((f ∘ₗ 𝒵) ∘ₗ h) ∘ₗ ã := Ô λ m => by
      have i : g (ã m) = ἒ (u (ã m)) + 𝒵 (h (ã m)) := á l (ã m)
      have a := á e (u (ã m))
      simp only [Ň, Ŧ, Γ] at a ⊢
      rw [i, Ÿ, a,
          show ã (u (ã m)) = 0 from á (Ἐ u) m,
          ᾲ, ὖ]
    rw [d]
    exact Ò
      (Ć _ (Ê ñ _))
      (Ê ⟨ἤ, h, f ∘ₗ 𝒵, rfl⟩ ã)
  exact Ņ f g b

lemma Ι (e : À Ç →ₗ[Λ] į) :
    let w : Ç →ₗ[Λ] Ç :=
      (ὅ (Ç)).comp
        ((Ñ (Ὥ ∘ₗ e)) ∘ₗ (ũ (Ç)))
    Ὥ ∘ₗ e = ((w (Å 0)).Ë 1 + (w (Å 4)).Ë 5) • Ñ ã +
      ((w (Å 4)).Ë 5) • Ñ ϕ := by
  intro w
  have : 𝓖 Λ Ĩ := ἤ.proj
  obtain ⟨i, l⟩ := 𝔎 𝕂 (e ∘ₗ Ś) 𝓤
  let a : Ĩ →ₗ[Λ] Ç := (𝕒 Λ Ç Ĩ) ∘ₗ i
  let L : Ĩ →ₗ[Λ] Ĩ := (𝔁 Λ Ç Ĩ) ∘ₗ i
  have b : e ∘ₗ Ś = ἒ ∘ₗ a + 𝒵 ∘ₗ L := Ô λ p => by
    have q := á l p
    simp only [Ň] at q
    change e (Ś p) = 𝕂 (a p, 0) + 𝕂 (0, L p)
    rw [← Ÿ, ← q]; congr 1; exact Ϡ (ἵ).symm (ὖ).symm
  have z : Ś ∘ₗ L = (Ὥ ∘ₗ e) ∘ₗ Ś := Ô λ p => by
    have q := á b p
    simp only [Ň, Ŧ] at q
    change Ś (L p) = Ὥ (e (Ś p))
    rw [q, Ÿ, show Ὥ (ἒ (a p)) = 0 from á 𝒰 (a p), ὖ]
    exact (á ὔ (L p)).symm
  have c : Ś ∘ₗ L ∘ₗ ö = 0 := by
    rw [← ĥ, z, ĥ, ϫ, 𝕍]
  obtain ⟨s, A⟩ := û Ὀ ė c
  have d : Á (ã ∘ₗ s) := by
    have j : ã ∘ₗ s = a ∘ₗ ö := by
      apply Ô; intro m; apply ὑ
      have B : e (Ś (ö m)) = 0 := by
        rw [show Ś (ö m) = 0 from á ϫ m, ū]
      have u := á b (ö m)
      simp only [Ň, Ŧ] at u
      rw [B] at u
      have y := á A m
      simp only [Ň] at y
      rw [← y, show 𝒵 (ö (s m)) = ἒ (ã (s m)) from (á ὐ (s m)).symm] at u
      exact (υ u.symm).symm
    rw [j]; exact ⟨ἤ, ö, a, rfl⟩
  have r := ὴ (Ὥ ∘ₗ e) z A
  have o := Æ ã r
  have h : Á (((w (Å 0)).Ë 0) • ã) := by
    have j : ((w (Å 0)).Ë 0) • ã = ã ∘ₗ s -
        ã ∘ₗ (s - (((w (Å 0)).Ë 0) • Ť +
          ((w (Å 0)).Ë 1 + (w (Å 4)).Ë 5) • ã)) := Ô λ m => by
      simp only [Ź, Ň, Ŧ,
        Γ, Ἆ, Ἴ, Ÿ, ó]
      rw [show ã (ã m) = 0 from á Œ m, ᾲ, ἵ]
      abel
    rw [j]; exact é d o
  have v : (w (Å 0)).Ë 0 = 0 := by
    by_contra hc
    rw [ŷ hc, 𝔟] at h
    exact Ϯ h
  have t := Ķ w
  rw [v, 𝓰, ὖ] at t
  apply Ô; intro x; apply Υ
  have C := á t x.1
  exact C

lemma ᾁ (f : À į →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] À į) :
    ĩ (À į) f g = 0 := by
  let f' : į →ₗ[Λ] À Ç := (Ñ f) ∘ₗ (ũ (į))
  let g' : À Ç →ₗ[Λ] į := (ὅ (į)).comp (Ñ g)
  have c : (f' ∘ₗ 𝒵) ∘ₗ ö = 0 := by
    rw [ĥ, ← ὐ, ← ĥ]
    exact ſ (f' ∘ₗ ἒ)
  obtain ⟨v, m⟩ := Ù ű ė c
  let r : į →ₗ[Λ] À Ç := f' - v ∘ₗ Ὥ
  have e : (Ὥ ∘ₗ g') ∘ₗ (Ñ ã) = 0 := by
    rw [Ι g']
    apply Ô; intro x; apply Υ
    simp only [Ň, Ŧ, Γ, ἲ]
    change _ • (ã (ã x.1)) + _ • (ϕ (ã x.1)) = 0
    rw [show ã (ã x.1) = 0 from á Œ x.1,
        show ϕ (ã x.1) = 0 from á Ἤ x.1, ᾲ, ᾲ, ἵ]
  have a : Ὥ ∘ₗ (g' ∘ₗ (Ñ ã)) = 0 := by
    rw [← ĥ]; exact e
  obtain ⟨u, l⟩ := û ὑ ł a
  have b : Á ((f' ∘ₗ g') ∘ₗ (Ñ ã)) := by
    have d : (f' ∘ₗ g') ∘ₗ (Ñ ã) = (r ∘ₗ ἒ) ∘ₗ u := Ô λ x => by
      have i : g' (Ñ ã x) = ἒ (u x) := (á l x).symm
      have j : Ὥ (g' (Ñ ã x)) = 0 := á a x
      change f' (g' (Ñ ã x)) = (f' (ἒ (u x)) - v (Ὥ (ἒ (u x))))
      rw [← i, j, ū, 𝓎]
    rw [d]; exact Æ (r ∘ₗ ἒ) (œ u)
  have h : Á ((f ∘ₗ g) ∘ₗ ã) := by
    rw [← Ā]
    have d : Ñ ((f ∘ₗ g) ∘ₗ ã) = (f' ∘ₗ g') ∘ₗ (Ñ ã) := by
      apply Ô; intro x; rfl
    rw [d]; exact b
  exact Ņ f g h

lemma ῶ : È į = 0 :=
  ŧ į 𝒜 ᾁ

lemma ŝ (h : À Ç →ₗ[Λ] ä) : Á h := by
  obtain ⟨k, r⟩ := (ļ (Ἧ ∘ₗ h)).mp (œ (Ἧ ∘ₗ h))
  have e : Ἧ ∘ₗ (h - 𝔊 ∘ₗ k) = 0 := by
    rw [𝓁, ← ĥ, ὒ, r, 𝓍]
  obtain ⟨g', hg'⟩ := û Ῡ ϣ e
  have o := Ι g'
  dsimp only at o
  obtain ⟨l, hl⟩ := (Ų (Ñ ϕ)).mp
    (Ý ñ)
  let b : Õ := (((ὅ (Ç)).comp
    ((Ñ (Ὥ ∘ₗ g')) ∘ₗ (ũ (Ç)))) (Å 0)).Ë 1 +
    (((ὅ (Ç)).comp
    ((Ñ (Ὥ ∘ₗ g')) ∘ₗ (ũ (Ç)))) (Å 4)).Ë 5
  let d : Õ := (((ὅ (Ç)).comp
    ((Ñ (Ὥ ∘ₗ g')) ∘ₗ (ũ (Ç)))) (Å 4)).Ë 5
  have c : Ὥ ∘ₗ (g' - (b • 𝒲 + d • 𝒵 ∘ₗ l)) = 0 := Ô λ x => by
    simp only [Ň, Ź, Ŧ, Γ,
      Ἴ, Ÿ, ó, ἲ]
    rw [show Ὥ (g' x) = b • Ñ ã x + d • Ñ ϕ x from á o x,
        show Ὥ (𝒲 x) = Ñ ã x from á ὓ x,
        show Ὥ (𝒵 (l x)) = Ś (l x) from á ὔ (l x),
        show Ś (l x) = Ñ ϕ x from (á hl x).symm, 𝓍]
  obtain ⟨w, s⟩ := û ὑ ł c
  have a : h = 𝔊 ∘ₗ k + b • (𝔊 ∘ₗ ť) + d • ((ἣ ∘ₗ 𝒵) ∘ₗ l) + (ἣ ∘ₗ ἒ) ∘ₗ w := Ô λ x => by
    have i := á hg' x
    have j := á s x
    simp only [Ň, Ź, Ŧ, Γ] at i j ⊢
    have p : g' x = ἒ (w x) + b • 𝒲 x + d • 𝒵 (l x) := by
      have := Ă (· + (b • 𝒲 x + d • 𝒵 (l x))) j
      simpa [𝓢] using this.symm
    have q : ἣ (g' x) = ἣ (ἒ (w x)) + b • 𝔊 (ť x) + d • ἣ (𝒵 (l x)) := by
      rw [p, Ÿ, Ÿ, ó, ó, show ἣ (𝒲 x) = 𝔊 (ť x) from á ᾢ x]
    have m := Ă (· + 𝔊 (k x)) i
    simp only [sub_add_cancel] at m
    rw [← m, q]; abel
  rw [a]
  exact Ò
    (Ò
      (Ò ⟨Ō, k, 𝔊, rfl⟩
        (Ć b ⟨Ō, ť, 𝔊, rfl⟩))
      (Ć d ⟨ἤ, l, ἣ ∘ₗ 𝒵, rfl⟩))
    (Æ (ἣ ∘ₗ ἒ) (œ w))

lemma ᾂ (f : À ä →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] À ä) :
    ĩ (À ä) f g = 0 := by
  let g' : À Ç →ₗ[Λ] ä := (ὅ (ä)).comp (Ñ g)
  have a : Á g := by
    rw [← Ā]
    have c := Ý (ŝ g')
    have b : Ñ g = (ũ (ä)).comp g' := by
      apply Ô; intro x; rfl
    rw [b]; exact Æ _ (ŝ g')
  exact Ņ f g (Ê (Æ f a) ã)

lemma ὡ (g : Ç →ₗ[Λ] ä) :
    Ἧ ∘ₗ g = (((Ἧ ∘ₗ g) (Å 0)).Ë 1 + ((Ἧ ∘ₗ g) (Å 4)).Ë 5) • ã +
      (((Ἧ ∘ₗ g) (Å 4)).Ë 5) • ϕ := by
  have : 𝓖 Λ Ĉ := Ō.proj
  obtain ⟨h, i⟩ := 𝔎 ῧ (g ∘ₗ Č) Ῠ
  let a : Ĉ →ₗ[Λ] į := (𝕒 Λ į Ĉ) ∘ₗ h
  let L : Ĉ →ₗ[Λ] Ĉ := (𝔁 Λ į Ĉ) ∘ₗ h
  have b : g ∘ₗ Č = ἣ ∘ₗ a + 𝔊 ∘ₗ L := Ô λ p => by
    have m := á i p
    simp only [Ň] at m
    change g (Č p) = ῧ (a p, 0) + ῧ (0, L p)
    rw [← Ÿ, ← m]; congr 1; exact Ϡ (ἵ).symm (ὖ).symm
  have v : Č ∘ₗ L = (Ἧ ∘ₗ g) ∘ₗ Č := Ô λ p => by
    have m := á b p
    simp only [Ň, Ŧ] at m
    change Č (L p) = Ἧ (g (Č p))
    rw [m, Ÿ, show Ἧ (ἣ (a p)) = 0 from á 𝒬 (a p), ὖ]
    exact (á ὒ (L p)).symm
  have c : Č ∘ₗ L ∘ₗ ť = 0 := by
    rw [← ĥ, v, ĥ, Ļ, 𝕍]
  obtain ⟨s, w⟩ := û ϝ ô c
  have l : 𝒲 ∘ₗ s = a ∘ₗ ť := by
    apply Ô; intro x; apply Ῡ
    have y : g (Č (ť x)) = 0 := by
      rw [show Č (ť x) = 0 from á Ļ x, ū]
    have q := á b (ť x)
    simp only [Ň, Ŧ] at q
    rw [y] at q
    have u := á w x
    simp only [Ň] at u
    rw [← u, show 𝔊 (ť (s x)) = ἣ (𝒲 (s x)) from (á ᾢ (s x)).symm] at q
    exact (υ q.symm).symm
  have d : Á ((Ñ ã) ∘ₗ s) := by
    rw [← ὓ, ĥ, l, ← ĥ]
    exact ⟨Ō, ť, Ὥ ∘ₗ a, rfl⟩
  have o := ἔ (Ἧ ∘ₗ g) v w
  have j := Æ (Ñ ã) o
  have e : Á ((((Ἧ ∘ₗ g) (Å 0)).Ë 0) • Ñ ã) := by
    have t : (((Ἧ ∘ₗ g) (Å 0)).Ë 0) • Ñ ã = (Ñ ã) ∘ₗ s -
        (Ñ ã) ∘ₗ (s - ((((Ἧ ∘ₗ g) (Å 0)).Ë 0) • Ť +
          (((Ἧ ∘ₗ g) (Å 0)).Ë 1 + ((Ἧ ∘ₗ g) (Å 4)).Ë 5) • Ñ ã)) := by
      apply Ô; intro x; apply Υ
      change ((Ἧ ∘ₗ g) (Å 0)).Ë 0 • ã x.1 =
        ã (s x).1 - ã ((s x).1 - (((Ἧ ∘ₗ g) (Å 0)).Ë 0 • x.1 +
          (((Ἧ ∘ₗ g) (Å 0)).Ë 1 + ((Ἧ ∘ₗ g) (Å 4)).Ë 5) • ã x.1))
      rw [Ἴ, Ÿ, ó, ó,
          show ã (ã x.1) = 0 from á Œ x.1, ᾲ, ἵ]
      abel
    rw [t]; exact é d j
  have r : ((Ἧ ∘ₗ g) (Å 0)).Ë 0 = 0 := by
    by_contra hc
    rw [ŷ hc, 𝔟] at e
    exact Ϯ ((Ā ã).mp e)
  have hd := Ķ (Ἧ ∘ₗ g)
  rw [r, 𝓰, ὖ] at hd
  exact hd

lemma Ὡ (f : ä →ₗ[Λ] Ç) (g : Ç →ₗ[Λ] ä) : ĩ ä f g = 0 := by
  have K := ὡ g
  let b : Õ := ((Ἧ ∘ₗ g) (Å 0)).Ë 1 + ((Ἧ ∘ₗ g) (Å 4)).Ë 5
  let d : Õ := ((Ἧ ∘ₗ g) (Å 4)).Ë 5
  obtain ⟨k, J⟩ := (ļ (d • ϕ)).mp (Ć d ñ)
  let q : Ç →ₗ[Λ] ä := g - 𝔊 ∘ₗ k
  rw [ὢ f g q (by rw [show g - q = 𝔊 ∘ₗ k by simp [q]]; exact Ê ⟨Ō, k, f ∘ₗ 𝔊, rfl⟩ ã)]
  have H : Ἧ ∘ₗ q = b • ã := Ô λ m => by
    change Ἧ (g m - 𝔊 (k m)) = b • ã m
    rw [Ἴ, 𝔐 ὒ (k m), show Č (k m) = (d • ϕ) m from (á J m).symm, 𝔐 K m]; change (b • ã m + d • ϕ m) - d • ϕ m = b • ã m; abel
  have t : Ἧ ∘ₗ (q ∘ₗ Č - b • (𝔊 ∘ₗ ĝ)) = 0 := Ô λ p => by
    simp only [Ň, Ź, Γ, Ἴ, ó, ἲ, 𝔐 H (Č p), 𝔐 ὒ _, Ἠ Ń p, 𝓍]
  obtain ⟨a, I⟩ := û Ῡ ϣ t
  have A : a ∘ₗ ť = b • (𝒲 ∘ₗ Ñ (ã + ϕ)) := Ô λ x => Ῡ (by
    have j := á I (ť x); simp only [Ň, Ź, Γ] at j ⊢
    rw [ύ Ļ x, ū, 𝔙, ύ, Ἠ Ř x, (Ἠ ᾢ _).symm] at j
    rw [j, ó])
  have w : (Ὥ ∘ₗ a) ∘ₗ ť = 0 := by
    rw [ĥ, A]; refine Ô λ x => ?_
    simp only [Ň, Γ, ó, ἲ, 𝔐 ὓ _]
    rw [show Ñ ã (Ñ (ã + ϕ) x) = 0 from Υ (by change ã (ã x.1 + ϕ x.1) = 0; rw [Ÿ, ύ Œ _, ύ Ἦ _, ἵ]), ᾲ]
  obtain ⟨r, hr⟩ := Ù Ŝ ô w
  have e : Ὥ ∘ₗ a ∘ₗ ĝ = 0 := by rw [← ĥ, ← hr, ĥ, Ń, ← ĥ, ſ r, 𝕁]
  obtain ⟨m, E⟩ := û ὑ ł e
  have G : m ∘ₗ ť = 0 := Ô λ x => ὑ (by
    change ἒ (m (ť x)) = ἒ 0
    rw [ū, Ἠ E (ť x), Ἠ Ř x, 𝔐 A _, Γ, Ň]
    rw [show Ñ (ã + ϕ) (Ñ (ã + ϕ) x) = 0 from Υ (by
      change (ã + ϕ) (ã x.1 + ϕ x.1) = 0
      simp only [Ŧ, Ÿ, ύ Œ _, ύ Ἦ _, ύ Ἤ _, ύ 𝔄 _, ἵ]), ū, ᾲ])
  obtain ⟨h, D⟩ := Ù Ŝ ô G
  have u : (h (Å 0)).Ë 0 = 0 := by
    have B : Č (Î.ţ 0, 0) = Å 0 := ϥ (Ω λ i => by fin_cases i <;> decide)
    have c : ĝ (Î.ţ 0, 0) = Ã (ì 2 0 0 rfl) • ((0, Î.ţ 2) : Ĉ) :=
      Ϡ (by change (0 : Î 0) = Ã (ì 2 0 0 rfl) • 0; rw [ᾲ]) (ĳ (by
        change Í 0 * Ã (ì 2 0 0 rfl) = Ã (ì 2 0 0 rfl) * Í 2
        rw [Í, Í, Ï, Ï,
          show ß (Û 0) (ì 2 0 0 rfl) = some (ì 2 0 0 rfl) by decide,
          show ß (ì 2 0 0 rfl) (Û 2) = some (ì 2 0 0 rfl) by decide]))
    have C : ἒ (h (Å 0)) = Ã (ì 2 0 0 rfl) • a (0, Î.ţ 2) := by
      rw [← B, 𝔐 D _, Ἠ E _, c, Ε]
    obtain ⟨⟨x, y⟩, hxy⟩ := 𝓤 (a (0, Î.ţ 2))
    rw [← hxy, ← Ε] at C
    obtain ⟨z, L⟩ := (𝓬 (p := (h (Å 0) - Ã (ì 2 0 0 rfl) • x, -(Ã (ì 2 0 0 rfl) • y)))).mp (by
      rw [show ((h (Å 0) - Ã (ì 2 0 0 rfl) • x, -(Ã (ì 2 0 0 rfl) • y)) : Ç × Ĩ) =
        (h (Å 0), 0) - (Ã (ì 2 0 0 rfl) • x, Ã (ì 2 0 0 rfl) • y) from Ϡ rfl (𝔙).symm, Ἴ]
      exact 𝓌.mpr C)
    have s := Ă (λ v : Ç => v.Ë 0) (Ă Prod.fst L).symm
    simp only [𝓕, Ἳ, 𝓎] at s; exact s.trans rfl
  have o : q ∘ₗ ã ∘ₗ Č = (ἣ ∘ₗ ἒ ∘ₗ h) ∘ₗ Č := Ô λ p => by
    have j := á I (ĝ p)
    simp only [Ň, Ź, Γ, ύ ᾰ p, ū, ᾲ, 𝓎, Ἠ Ń p] at j
    change q (ã (Č p)) = ἣ (ἒ (h (Č p))); rw [← j, 𝔐 D p, Ἠ E p]
  have l : (f ∘ₗ ἣ) ∘ₗ ἒ = ((((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 0)).Ë 1 + (((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 4)).Ë 5) • ã + (((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 4)).Ë 5 • ϕ := by
    have hd := Ķ ((f ∘ₗ ἣ) ∘ₗ ἒ); rw [Η (f ∘ₗ ἣ), 𝓰, ὖ] at hd; exact hd
  change æ (ö ∘ₗ f ∘ₗ q ∘ₗ ã ∘ₗ Č) = 0; rw [o]
  rw [show ö ∘ₗ f ∘ₗ (ἣ ∘ₗ ἒ ∘ₗ h) ∘ₗ Č =
      ((((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 0)).Ë 1 + (((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 4)).Ë 5) • (ö ∘ₗ ã ∘ₗ Ť ∘ₗ h ∘ₗ Č) +
      (((f ∘ₗ ἣ) ∘ₗ ἒ) (Å 4)).Ë 5 • (ö ∘ₗ (ϕ ∘ₗ h) ∘ₗ Č) from Ô λ p => by
    have j := á l (h (Č p)); simp only [Ň, Ŧ, Γ, Ἆ] at j ⊢; rw [j, Ÿ, ó, ó],
    ŏ, ϓ, ϓ,
    show æ (ö ∘ₗ ã ∘ₗ Ť ∘ₗ h ∘ₗ Č) = 0 by rw [← ἇ Ť h, ϱ Ť h]; exact u,
    ù (Ê ñ h), 𝓛, 𝓛, ἵ]

lemma ῷ : È ä = 0 :=
  ŧ ä Ὡ ᾂ

abbrev à (N : ξ) [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N] : Triangle Ì :=
  Triangle.mk (X := Ŀ (À N)) (Y := ὗ (À N)) (Z := Ŀ (À N))
    (č (À N)) (Ċ (À N)) ((Ñ (ā N)) ∘ₗ (ð (À N)))

lemma 𝒟 (N : ξ) [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N] :
    ĕ (à N) := by
  refine ⟨Ū, ?_, ?_⟩
  · change ((Ñ (ā N)) ∘ₗ (ð (À N))).ker = (Ċ (À N)).range
    rw [← Ŏ]
    ext f; simp only [ň, Ň]
    constructor
    · intro a; exact Υ (ὂ ((Ă À.val a).trans (ū (ā N)).symm))
    · intro a; rw [a, ū]
  · ext x; simp only [à, Triangle.mk_mor₁, Triangle.mk_mor₃, ň]
    constructor
    · intro d
      have hx' : x.1 ∈ (č (À N)).ker := Ă À.val d
      rw [İ (K := N)] at hx'
      obtain ⟨n, b⟩ := hx'
      obtain ⟨p, c⟩ := ϳ (N := À N) ⟨n⟩
      refine ⟨p, Υ ?_⟩
      change ā N (ð (À N) p).1 = x.1
      rw [c]; exact b
    · rintro ⟨p, rfl⟩
      apply Υ
      exact á ŕ _

lemma Ŭ (N : ξ) [ë N] [Ö Λ N]
    [Ö Õ N] [ī Õ Λ N] [ϰ N] :
    ï (à N) ↔ Á (È N) := by
  have j := 𝒟 N
  have l : ∀ n : N, ā N n ∈ â (à N) := λ n => á ŕ n
  let o : N →ₗ[Λ] â (à N) := (ā N).codRestrict (â (à N)) l
  have e : Function.Bijective o := by
    refine ⟨λ a b s => ὂ (Ă 𝔷 s), λ ⟨p, w⟩ => ?_⟩
    have hp' : p ∈ (ā N).range := (İ (K := N)) ▸ w
    obtain ⟨n, v⟩ := hp'
    exact ⟨n, ῗ v⟩
  let c : N ≃ₗ[Λ] â (à N) := LinearEquiv.ofBijective o e
  have h : ŀ (à N) j Ť := by
    refine ⟨ś (Ñ (ź c.symm)), ὠ (Ñ (ź c.symm)),
      ś (Ñ (ź c.symm)), ?_, ?_, ?_, ?_⟩
    · apply Ô; intro p; apply Υ; apply ῗ
      change ā N (ð (À N) (ś (Ñ (ź c.symm)) p)).1 = (ð (À (â (à N))) p).1.1
      have d := Ă À.val (á (ϛ (Ñ (ź c.symm))) p)
      simp only [Ň] at d
      rw [← d]
      exact Ă 𝔷 (c.apply_symm_apply (ð (À (â (à N))) p).1)
    · exact (Ϗ (Ñ (ź c.symm))).symm
    · exact (ϐ (Ñ (ź c.symm))).symm
    · apply Ô; intro k
      change k.1 = ś (Ñ (ź c.symm)) (ā (â (à N)) k)
      have d := á (ϲ (ź c.symm)) k
      simp only [Ň] at d
      rw [d]
      exact (Ă 𝔷 (c.apply_symm_apply k)).symm
  rw [ċ (à N) j h]
  have m : (Ť - (Ť + È (â (à N)))) = -(È (â (à N))) := by
    abel
  rw [m]
  have d := Ϣ (ź c)
  constructor
  · intro t
    have hK' := ĺ t
    rw [𝕩] at hK'
    have q := Æ (ź c.symm) d
    have r := Æ (ź c.symm) (Ê hK' (ź c))
    have i : È N =
        (ź c.symm).comp ((ź c).comp (È N) - (È (â (à N))) ∘ₗ ź c) +
        (ź c.symm).comp ((È (â (à N))) ∘ₗ ź c) := Ô λ n => by
      simp only [Ŧ, Ň, Ź,
        ῥ, Ἴ, 𝓂]
      abel
    rw [i]; exact Ò q r
  · intro u
    apply ĺ
    have q := Ê d (ź c.symm)
    have r := Æ (ź c) (Ê u (ź c.symm))
    have i : È (â (à N)) =
        (ź c).comp ((È N) ∘ₗ ź c.symm) -
        ((ź c).comp (È N) - (È (â (à N))) ∘ₗ ź c) ∘ₗ ź c.symm := Ô λ k => by
      simp only [Ź, Ň, ῥ,
        LinearEquiv.apply_symm_apply]
      abel
    rw [i]; exact é r q

lemma ὃ : à į ∈ distTriang Ì := by
  change ï (à į)
  rw [Ŭ, ῶ]
  exact đ

lemma ὄ : à ä ∈ distTriang Ì := by
  change ï (à ä)
  rw [Ŭ, ῷ]
  exact đ

lemma ἡ : à Ç ∉ distTriang Ì := by
  intro h
  have hd : Á (È Ç) := (Ŭ Ç).mp h
  have b : Á ã := by
    have a : ã = È Ç - (È Ç - ã) := by abel
    rw [a]; exact é hd Ὸ
  exact Ϯ b

lemma 𝓳 {A B : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    {u : A →ₗ[Λ] B} (a : Ἷ u) : Ἷ (ś u) :=
  λ _ _ h => ᾕ (Ω λ w => a (𝕞 (Ă Š.Ę h) w))

lemma Ῐ {B C : Type*}
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {p : B →ₗ[Λ] C} (c : ὁ p) : ὁ (ś p) := by
  intro g
  choose b a using c
  refine ⟨⟨λ w => Í w.1.1 • b (g.Ę w), λ w => by
    rw [← 𝒹, Í, Ï, ŉ]⟩, ᾕ (Ω λ w => ?_)⟩
  change p (Í w.1.1 • b (g.Ę w)) = g.Ę w
  rw [Ε, a, g.ě]

lemma 𝓗 {A B C : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {u : A →ₗ[Λ] B} {p : B →ₗ[Λ] C} (h : Ἷ u)
    (hex : p.ker = u.range) :
    (ś p).ker = (ś u).range := by
  ext f; simp only [ň, ώ]
  constructor
  · intro e
    have b : ∀ w : OMA.MO31809.B, ∃ a : A, u a = f.Ę w := λ w => by
      have d : f.Ę w ∈ p.ker := 𝕞 (Ă Š.Ę e) w
      rw [hex] at d; exact d
    choose a c using b
    refine ⟨⟨a, λ w => h (by rw [Ε, c, f.ě])⟩, ᾕ (funext c)⟩
  · rintro ⟨g, rfl⟩
    apply ᾕ; funext w
    have b : u (g.Ę w) ∈ u.range := ὥ u (g.Ę w)
    rw [← hex] at b; exact b

lemma 𝓴 {A B : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    {u : A →ₗ[Λ] B} (a : Ἷ u) : Ἷ (ὠ u) :=
  λ _ _ h => 𝓆 (Ω λ q => a (𝕞 (Ă P1.Ę h) q))

lemma Ῑ {B C : Type*}
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {p : B →ₗ[Λ] C} (c : ὁ p) : ὁ (ὠ p) := by
  intro g
  choose b a using c
  refine ⟨⟨λ q => Í (ÿ q.1.1) • b (g.Ę q), λ q => by
    rw [← 𝒹, Í, Ï, ŉ]⟩, 𝓆 (Ω λ q => ?_)⟩
  change p (Í (ÿ q.1.1) • b (g.Ę q)) = g.Ę q
  rw [Ε, a, g.ě]

lemma 𝓘 {A B C : Type*}
    [ë A] [Ö Λ A] [Ö Õ A] [ī Õ Λ A]
    [ë B] [Ö Λ B] [Ö Õ B] [ī Õ Λ B]
    [ë C] [Ö Λ C] [Ö Õ C] [ī Õ Λ C]
    {u : A →ₗ[Λ] B} {p : B →ₗ[Λ] C} (h : Ἷ u)
    (hex : p.ker = u.range) :
    (ὠ p).ker = (ὠ u).range := by
  ext f; simp only [ň, ώ]
  constructor
  · intro e
    have b : ∀ q : θ, ∃ a : A, u a = f.Ę q := λ q => by
      have d : f.Ę q ∈ p.ker := 𝕞 (Ă P1.Ę e) q
      rw [hex] at d; exact d
    choose a c using b
    refine ⟨⟨a, λ q => h (by rw [Ε, c, f.ě])⟩, 𝓆 (funext c)⟩
  · rintro ⟨g, rfl⟩
    apply 𝓆; funext q
    have b : u (g.Ę q) ∈ u.range := ὥ u (g.Ę q)
    rw [← hex] at b; exact b

lemma ϑ {X Y Z : Ì} (f : X ⟶ Y) (g : Y ⟶ Z)
    (e : Ἷ (Þ f))
    (j : ὁ (Þ g))
    (hex : (Þ g).ker = (Þ f).range) :
    Triangle.mk f g (0 : Z ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang Ì := by
  change ï (Triangle.mk f g 0)
  have d : ĕ (Triangle.mk f g 0) := by
    refine ⟨hex, ?_, ?_⟩
    · ext z; simp only [Triangle.mk_mor₃, ň, ώ]
      exact ⟨λ _ => j z, λ _ => rfl⟩
    · ext x; simp only [Triangle.mk_mor₁, Triangle.mk_mor₃, ň]
      constructor
      · intro l; exact ⟨0, (Υ (e ((Ă À.val l).trans (ū _).symm))).symm⟩
      · rintro ⟨_, rfl⟩; exact ū _
  obtain ⟨α, i⟩ := Ξ (Triangle.mk f g 0) d Ť
  rw [ċ _ d i]
  have h : 𝔘 (â (Triangle.mk f g 0)) :=
    ⟨λ a b => ῗ (e (a.2.trans b.2.symm))⟩
  have c : α - (Ť + È (â (Triangle.mk f g 0))) = 0 :=
    Ô λ _ => Subsingleton.elim _ _
  rw [c]; exact đ

def 𝒱 : į →ₗ[Λ] Ĩ :=
  (Ì.injective ἤ ἒ ὑ ö).choose

lemma 𝔻 : 𝒱 ∘ₗ ἒ = ö :=
  (Ì.injective ἤ ἒ ὑ ö).choose_spec

def 𝒸 : į →ₗ[Λ] Ĩ × Ĉ := 𝒱.prod (ť ∘ₗ Ὥ)

lemma 𝔼 : Ἷ 𝒸 := by
  intro b c h
  have h2' : ť (Ὥ b) = ť (Ὥ c) := Ă Prod.snd h
  have i : Ὥ (b - c) = 0 := by rw [Ἴ, ϝ h2', 𝓍]
  have a : b - c ∈ ἒ.range := ł ▸ i
  obtain ⟨m, d⟩ := a
  have h1' : 𝒱 (b - c) = 0 := by rw [Ἴ]; exact 𝓌.mpr (Ă Prod.fst h)
  rw [← d, show 𝒱 (ἒ m) = ö m from á 𝔻 m] at h1'
  have e : m = 0 := Ὀ (h1'.trans (ū ö).symm)
  rw [e, ū] at d
  exact 𝓌.mp d.symm

def ἴ : 𝔚 Λ (Ĩ × Ĉ) := LinearMap.range 𝒸

def ἰ : ξ := (Ĩ × Ĉ) ⧸ ἴ

instance : ë ἰ := Submodule.Quotient.addCommGroup ἴ
instance : Ö Λ ἰ := Submodule.Quotient.module ἴ
instance : Ö Õ ἰ := Submodule.Quotient.module' ἴ
instance : ī Õ Λ ἰ :=
  ⟨λ c a x => by
    obtain ⟨p, rfl⟩ := 𝕗 ἴ x
    change ἴ.mkQ ((c • a) • p) = ἴ.mkQ (c • (a • p))
    rw [𝓋]⟩
instance : ϰ ἰ := instFintypeQuotient ἴ

def Ἶ : Ĩ × Ĉ →ₗ[Λ] ἰ := ἴ.mkQ

lemma Ὧ : ὁ Ἶ := 𝕗 ἴ

lemma ᾥ : Ἶ.ker = 𝒸.range := Submodule.ker_mkQ ἴ

lemma ῤ : Ἶ ∘ₗ 𝒸 = 0 := by
  apply Ô; intro a; exact (𝕓 ἴ).mpr ⟨a, rfl⟩

lemma ῢ : (Ἶ ∘ₗ (𝕀 Λ Ĩ Ĉ)) ∘ₗ ö = 0 := Ô λ m => by
  change Ἶ (ö m, 0) = 0
  have a : (ö m, (0 : Ĉ)) = 𝒸 (ἒ m) :=
    Ϡ (á 𝔻 m).symm (by
      change 0 = ť (Ὥ (ἒ m)); rw [show Ὥ (ἒ m) = 0 from á 𝒰 m, ū])
  rw [a]; exact á ῤ (ἒ m)

def Ὺ : À Ç →ₗ[Λ] ἰ :=
  (Ù ű ė ῢ).choose

lemma 𝔜 : Ὺ ∘ₗ Ś = Ἶ ∘ₗ (𝕀 Λ Ĩ Ĉ) :=
  (Ù ű ė ῢ).choose_spec

lemma 𝔬 : Ἷ Ὺ := by
  intro r s h
  obtain ⟨b, rfl⟩ := ű r
  obtain ⟨c, rfl⟩ := ű s
  have o : Ἶ (b - c, 0) = 0 := by
    have h1' : Ἶ (b, 0) = Ἶ (c, 0) :=
      (show Ὺ (Ś b) = Ἶ (b, 0) from á 𝔜 b).symm.trans
        (h.trans (show Ὺ (Ś c) = Ἶ (c, 0) from á 𝔜 c))
    have i : (b - c, (0 : Ĉ)) = (b, 0) - (c, 0) := Ϡ rfl (𝓍).symm
    rw [i, Ἴ, h1', 𝓍]
  have e : (b - c, (0 : Ĉ)) ∈ 𝒸.range := ᾥ ▸ o
  obtain ⟨a, l⟩ := e
  have j : Ὥ a = 0 := ϝ ((Ă Prod.snd l).trans (ū ť).symm)
  obtain ⟨m, p⟩ := (ł ▸ j : a ∈ ἒ.range)
  have q : b - c = ö m := by
    have d : 𝒱 a = b - c := Ă Prod.fst l
    rw [← d, ← p]; exact á 𝔻 m
  have hπ : Ś (b - c) = 0 := by rw [q]; exact á ϫ m
  rw [Ἴ] at hπ; exact 𝓌.mp hπ

lemma ΰ : (Č ∘ₗ (𝔁 Λ Ĩ Ĉ)) ∘ₗ 𝒸 = 0 := by
  apply Ô; intro a; exact á Ļ (Ὥ a)

def 𝓟 : ἰ →ₗ[Λ] Ç :=
  (Ù Ὧ ᾥ ΰ).choose

lemma 𝔛 : 𝓟 ∘ₗ Ἶ = Č ∘ₗ (𝔁 Λ Ĩ Ĉ) :=
  (Ù Ὧ ᾥ ΰ).choose_spec

lemma 𝔑 : ὁ 𝓟 := λ m => by
  obtain ⟨p, rfl⟩ := Ŝ m
  exact ⟨Ἶ (0, p), á 𝔛 (0, p)⟩

lemma 𝔪 : 𝓟.ker = Ὺ.range := by
  ext z; simp only [ň, ώ]
  obtain ⟨⟨b, c⟩, rfl⟩ := Ὧ z
  constructor
  · intro j
    have e : Č c = 0 := (show 𝓟 (Ἶ (b, c)) = Č c from á 𝔛 (b, c)).symm.trans j
    obtain ⟨x, h⟩ := (ô ▸ e : c ∈ ť.range)
    obtain ⟨a, i⟩ := 𝕄 x
    refine ⟨Ś (b - 𝒱 a), ?_⟩
    rw [show Ὺ (Ś (b - 𝒱 a)) = Ἶ (b - 𝒱 a, 0) from á 𝔜 (b - 𝒱 a)]
    rw [← 𝓌, ← Ἴ]
    have d : (b - 𝒱 a, (0 : Ĉ)) - (b, c) = 𝒸 (-a) := by
      refine Ϡ ?_ ?_
      · change (b - 𝒱 a) - b = 𝒱 (-a); rw [map_neg]; abel
      · change 0 - c = ť (Ὥ (-a))
        rw [map_neg, map_neg, i, h, 𝔙]
    rw [d]; exact á ῤ (-a)
  · rintro ⟨x, h⟩
    obtain ⟨p, rfl⟩ := ű x
    rw [← h, show Ὺ (Ś p) = Ἶ (p, 0) from á 𝔜 p]
    rw [show 𝓟 (Ἶ (p, 0)) = Č 0 from á 𝔛 (p, 0)]; exact ū Č

lemma ϗ : ∃ (a : Ĉ →ₗ[Λ] Ĩ × Ĉ) (η : Ç →ₗ[Λ] ἰ),
    a ∘ₗ ť = 𝒸 ∘ₗ 𝒲 ∧ η ∘ₗ Č = Ἶ ∘ₗ a :=
  Ἒ (P1 := Ō) (P2 := Ì.prod ἤ Ō) ϝ Ŝ ô ῤ 𝒲

def Ϭ : Ĉ →ₗ[Λ] Ĩ × Ĉ := ϗ.choose
def ί : Ç →ₗ[Λ] ἰ := ϗ.choose_spec.choose

lemma 𝓾 : Ϭ ∘ₗ ť = 𝒸 ∘ₗ 𝒲 := ϗ.choose_spec.choose_spec.1
lemma 𝕐 : ί ∘ₗ Č = Ἶ ∘ₗ Ϭ := ϗ.choose_spec.choose_spec.2

def ῖ : ä →ₗ[Λ] Ĩ × Ĉ :=
  𝔣.liftQ (𝒸.coprod Ϭ) (by
    rintro _ ⟨x, rfl⟩
    simp only [ň, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply]
    change 𝒸 (𝒲 x) + Ϭ (ť x) = 0
    rw [show Ϭ (ť x) = 𝒸 (𝒲 x) from á 𝓾 x, ᾅ])

lemma 𝔒 : ῖ ∘ₗ ἣ = 𝒸 := by
  apply Ô; intro a; change 𝒸 a + Ϭ 0 = 𝒸 a; rw [ū, ἵ]

lemma 𝓿 : Ἶ ∘ₗ ῖ = ί ∘ₗ Ἧ := Ô λ b => by
  obtain ⟨⟨a, p⟩, rfl⟩ := Ῠ b
  change Ἶ (𝒸 a + Ϭ p) = ί (0 + Č p)
  rw [Ÿ, ὖ, show Ἶ (𝒸 a) = 0 from á ῤ a, ὖ]
  exact (á 𝕐 p).symm

lemma 𝔫 : Á (𝓟 ∘ₗ ί - ã) := by
  let i : Ĉ →ₗ[Λ] Ĉ := (𝔁 Λ Ĩ Ĉ) ∘ₗ Ϭ
  have c : i ∘ₗ ť = ť ∘ₗ (Ñ ã) := Ô λ x => by
    have j := Ă Prod.snd (á 𝓾 x)
    simp only [Ň] at j
    change (Ϭ (ť x)).2 = ť (Ñ ã x)
    rw [j]; exact Ă ť (á ὓ x)
  have d : (𝓟 ∘ₗ ί) ∘ₗ Č = Č ∘ₗ i := Ô λ p => by
    change 𝓟 (ί (Č p)) = Č (Ϭ p).2
    rw [show ί (Č p) = Ἶ (Ϭ p) from á 𝕐 p]
    exact á 𝔛 (Ϭ p)
  have e : ĝ ∘ₗ ť = ť ∘ₗ (Ñ (ã + ϕ)) := Ř
  have h : ã ∘ₗ Č = Č ∘ₗ ĝ := Ń.symm
  have a : (i - ĝ) ∘ₗ ť = ť ∘ₗ (Ñ ϕ) := by
    rw [𝔀, c, e]
    apply Ô; intro x
    simp only [Ź, Ň]
    rw [← Ἴ]; apply Ă ť; apply Υ
    change ã x.1 - (ã x.1 + ϕ x.1) = ϕ x.1
    rw [sub_add_cancel_left, ύ]
  have b : (𝓟 ∘ₗ ί - ã) ∘ₗ Č = Č ∘ₗ (i - ĝ) := by
    rw [𝔀, 𝓁, d, h]
  exact Ἡ (P1 := Ō) (P2 := Ō) ϝ Ŝ ô
    Ļ (Ý ñ) a b

lemma 𝓫 (h : ἰ →ₗ[Λ] ä) : Á (h ∘ₗ ί) := by
  obtain ⟨P, j, i, e⟩ := ŝ (h ∘ₗ Ὺ)
  obtain ⟨k1', hk1'⟩ := Ì.injective P Ὺ 𝔬 j
  let a : ἰ →ₗ[Λ] ä := i ∘ₗ k1'
  have c : (h - a) ∘ₗ Ὺ = 0 := Ô λ x => by
    change h (Ὺ x) - i (k1' (Ὺ x)) = 0
    rw [show k1' (Ὺ x) = j x from á hk1' x,
        show i (j x) = h (Ὺ x) from (á e x).symm, 𝓍]
  obtain ⟨ℓ, hℓ⟩ := Ù 𝔑 𝔪 c
  have hℓρ : Á (ℓ ∘ₗ ã) :=
    (Ϩ (ℓ ∘ₗ ã)).mpr λ f => by
      have d : ö ∘ₗ (f ∘ₗ ((ℓ ∘ₗ ã) ∘ₗ Č)) = ö ∘ₗ f ∘ₗ ℓ ∘ₗ ã ∘ₗ Č :=
        Ô λ _ => rfl
      rw [d]; exact Ὡ f ℓ
  have d : h ∘ₗ ί = a ∘ₗ ί + ℓ ∘ₗ (𝓟 ∘ₗ ί - ã) + ℓ ∘ₗ ã := Ô λ m => by
    have l := á hℓ (ί m)
    simp only [Ň, Ź, Ŧ, Ἴ] at l ⊢
    rw [l]; abel
  rw [d]
  have b : Á (a ∘ₗ ί) :=
    ⟨P, k1' ∘ₗ ί, i, Ô λ _ => rfl⟩
  exact Ò
    (Ò b (Æ ℓ 𝔫))
    hℓρ

lemma 𝒞 (x : Ŀ (À į) ⟶ Ŀ (À ä))
    (C : ἐ (à į).mor₂ x = ἐ (ὠ (Ñ ἣ)) (à ä).mor₂)
    (D : ἐ (à į).mor₃ ((ś (Ñ ἣ))⟦(1 : ℤ)⟧') = ἐ x (à ä).mor₃) :
    ∃ s : Ŀ (À ä) ⟶ Ŀ (À ä),
      ἐ s s = 𝟙 (Ŀ (À ä)) ∧ ἐ (à ä).mor₂ s = (à ä).mor₂ ∧
      ἐ s (à ä).mor₃ = (à ä).mor₃ ∧ ἐ (ś (Ñ ἣ)) s = x := by
  let v := Þ x - ś (Ñ ἣ)
  obtain ⟨j, o⟩ := Ù ϳ Ŏ (f := v)
    (Ô λ p => by
      change Þ x (Ċ (À į) p) - ś (Ñ ἣ) (Ċ (À į) p) = 0
      rw [show Þ x (Ċ (À į) p) = Ċ (À ä) (ὠ (Ñ ἣ) p) from á C p, Ἠ (Ϗ (Ñ ἣ)) p, 𝓍])
  have q : (ð (À ä)) ∘ₗ j = 0 := Ô λ a => by
    obtain ⟨p, rfl⟩ := ϳ a; apply Υ; apply ὂ
    have A : ā ä (ð (À ä) (Þ x p)).1 = ś (Ñ ἣ) (ā į (ð (À į) p).1) := (Ă À.val (á D p)).symm
    have t : (ð (À ä) (ś (Ñ ἣ) p)).1 = ἣ (ð (À į) p).1 := Ă À.val (á (ϛ (Ñ ἣ)) p).symm
    change ā ä (ð (À ä) (j (ð (À į) p))).1 = ā ä 0
    rw [ū, 𝔐 o p]; change ā ä (ð (À ä) (Þ x p - ś (Ñ ἣ) p)).1 = 0
    rw [Ἴ]; change ā ä ((ð (À ä) (Þ x p)).1 - (ð (À ä) (ś (Ñ ἣ) p)).1) = 0
    rw [Ἴ, A, t, Ἠ (ϲ ἣ) _, 𝓍]
  obtain ⟨l, d, h⟩ := ὶ 𝔼 Ὧ ᾥ
  obtain ⟨Lv, u⟩ := Ì.injective (Ŀ (À ä)) (Ñ 𝒸) l j
  obtain ⟨r, y⟩ := Ù d h (f := ð (À ä) ∘ₗ Lv) (by rw [ĥ, u, q])
  have e : Á (r ∘ₗ (Ñ ί)) := by
    have w := Ý (𝓫 (Ἥ r))
    rwa [show Ñ ((Ἥ r) ∘ₗ ί) = r ∘ₗ (Ñ ί) from Ô λ _ => rfl] at w
  obtain ⟨B, z⟩ := (Ġ (Ŀ (À ä)) (ð (À ä)) ϳ _).mp e
  let c := Lv ∘ₗ (Ñ ῖ) - B ∘ₗ (Ñ Ἧ)
  have i : (ð (À ä)) ∘ₗ c = 0 := Ô λ b => by
    change ð (À ä) (Lv (Ñ ῖ b) - B (Ñ Ἧ b)) = 0
    rw [Ἴ, (Ἠ y _).symm, show Ñ Ἶ (Ñ ῖ b) = Ñ ί (Ñ Ἧ b) from Υ (á 𝓿 b.1),
      (Ἠ z _).symm, 𝓍]
  have m : c ∘ₗ (Ñ ἣ) = j := Ô λ a => by
    change Lv (Ñ ῖ (Ñ ἣ a)) - B (Ñ Ἧ (Ñ ἣ a)) = j a
    rw [show Ñ Ἧ (Ñ ἣ a) = 0 from Υ (á 𝒬 a.1), ū, 𝓎,
      show Ñ ῖ (Ñ ἣ a) = Ñ 𝒸 a from Υ (á 𝔒 a.1)]; exact á u a
  let s : Ŀ (À ä) ⟶ Ŀ (À ä) := 𝟙 (Ŀ (À ä)) + c ∘ₗ (ð (À ä))
  refine ⟨s,
    ņ λ p => by
      change (p + c (ð (À ä) p)) + c (ð (À ä) (p + c (ð (À ä) p))) = p
      rw [Ÿ, ύ i _, ἵ, 𝓢, ᾅ, ἵ],
    ņ λ p => by
      change Ċ (À ä) p + c (ð (À ä) (Ċ (À ä) p)) = Ċ (À ä) p
      rw [ŋ p, ū, ἵ],
    ņ λ p => Υ (by
      change ā ä (ð (À ä) (p + c (ð (À ä) p))).1 = ā ä (ð (À ä) p).1
      rw [Ÿ, ύ i _, ἵ]),
    ņ λ p => by
      change ś (Ñ ἣ) p + c (ð (À ä) (ś (Ñ ἣ) p)) = Þ x p
      rw [(Ἠ (ϛ (Ñ ἣ)) p).symm, 𝔐 m _, 𝔐 o p]; change ś (Ñ ἣ) p + (Þ x p - ś (Ñ ἣ) p) = Þ x p; abel⟩

set_option maxHeartbeats 800000 in
lemma Ὃ : ¬ IsTriangulated Ì := by
  intro O
  obtain ⟨b, a, c⟩ := ὶ Ῡ 𝕃 ϣ
  let q : Ŀ (À į) ⟶ Ŀ (À ä) := ś (Ñ ἣ)
  let r : Ŀ (À ä) ⟶ Ŀ (À Ç) := ś (Ñ Ἧ)
  let w : ὗ (À į) ⟶ ὗ (À ä) := ὠ (Ñ ἣ)
  let Φ : ὗ (À ä) ⟶ ὗ (À Ç) := ὠ (Ñ Ἧ)
  have D : Triangle.mk q r 0 ∈ distTriang Ì :=
    ϑ q r (𝓳 b) (Ῐ a) (𝓗 b c)
  have I : Triangle.mk w Φ 0 ∈ distTriang Ì :=
    ϑ w Φ (𝓴 b) (Ῑ a) (𝓘 b c)
  have K : ἐ (à į).mor₁ w = ἐ q (à ä).mor₁ := ϐ (Ñ ἣ)
  obtain ⟨Z13, d, H, o⟩ := distinguished_cocone_triangle (ἐ (à į).mor₁ w)
  have j := Triangulated.someOctahedron rfl ὃ I o
  have i := Triangulated.someOctahedron K.symm D ὄ o
  let x : Ŀ (À į) ⟶ Ŀ (À ä) := ἐ j.m₁ i.m₃
  have L : ἐ (à į).mor₂ x = ἐ w (à ä).mor₂ := ņ λ z => by
    change Þ i.m₃ (Þ j.m₁ (Þ (à į).mor₂ z)) = Þ (à ä).mor₂ (Þ w z)
    rw [show Þ j.m₁ (Þ (à į).mor₂ z) = Þ d (Þ w z) from á j.comm₁ z,
      show Þ i.m₃ (Þ d (Þ w z)) = Þ (à ä).mor₂ (Þ w z) from á i.comm₃ _]
  have M : ἐ (à į).mor₃ (q⟦(1 : ℤ)⟧') = ἐ x (à ä).mor₃ := ņ λ z => by
    change Þ (q⟦(1 : ℤ)⟧') (Þ (à į).mor₃ z) = Þ (à ä).mor₃ (Þ i.m₃ (Þ j.m₁ z))
    rw [show Þ (à ä).mor₃ (Þ i.m₃ (Þ j.m₁ z)) = Þ (q⟦(1 : ℤ)⟧') (Þ H (Þ j.m₁ z)) from (á i.comm₄ _).symm,
      show Þ H (Þ j.m₁ z) = Þ (à į).mor₃ z from á j.comm₂ z]
  obtain ⟨s, e, B, C, E⟩ := 𝒞 x L M
  let n3' : Z13 ⟶ Ŀ (À ä) := ἐ i.m₃ s
  have hm1_n3' : ἐ j.m₁ n3' = q := ņ λ z => by
    change Þ s (Þ x z) = Þ q z
    rw [show Þ x z = Þ s (Þ q z) from (á E z).symm, show Þ s (Þ s (Þ q z)) = Þ q z from á e _]
  have hv13_n3' : ἐ d n3' = (à ä).mor₂ := ņ λ z => by
    change Þ s (Þ i.m₃ (Þ d z)) = Þ (à ä).mor₂ z
    rw [show Þ i.m₃ (Þ d z) = Þ (à ä).mor₂ z from á i.comm₃ z]; exact á B z
  let G : Ŀ (À ä) ≅ Ŀ (À ä) := ⟨s, s, e, e⟩
  have h2' : Triangle.mk i.m₁ n3' (ἐ (à ä).mor₃ (r⟦(1 : ℤ)⟧')) ∈ distTriang Ì :=
    isomorphic_distinguished _ i.mem _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) G
      (ņ λ _ => rfl) (ņ λ z => á e (Þ i.m₃ z))
      (ņ λ z => Ă (Þ (r⟦(1 : ℤ)⟧')) (á C z).symm))
  have m : Triangle.mk n3' (ἐ (à ä).mor₃ (r⟦(1 : ℤ)⟧')) (-(i.m₁⟦(1 : ℤ)⟧')) ∈ distTriang Ì :=
    rot_of_distTriang _ h2'
  have t := Triangulated.someOctahedron hm1_n3' j.mem m D
  have h := Ῐ a; have l := Ῑ a
  have u : t.m₁ = (à Ç).mor₂ := ņ λ z => by
    obtain ⟨y, rfl⟩ := l z
    have P : Þ j.m₃ (Þ d y) = Þ Φ y := á j.comm₃ y
    have Q : Þ t.m₁ (Þ j.m₃ (Þ d y)) = Þ r (Þ n3' (Þ d y)) := á t.comm₁ (Þ d y)
    have R : Þ n3' (Þ d y) = Þ (à ä).mor₂ y := á hv13_n3' y
    have J : Þ t.m₁ (Þ Φ y) = Þ r (Þ (à ä).mor₂ y) := by rw [← P, Q, R]
    exact J.trans (á (Ϗ (Ñ Ἧ)) y)
  have v : t.m₃ = (à Ç).mor₃ := ņ λ z => by
    obtain ⟨y, N⟩ := h z
    change Þ t.m₃ z = Þ (à Ç).mor₃ z; rw [← N]
    have J : Þ t.m₃ (Þ r y) = Þ (r⟦(1 : ℤ)⟧') (Þ (à ä).mor₃ y) := á t.comm₃ y
    refine J.trans (Υ ?_).symm
    change ā Ç (ð (À Ç) (ś (Ñ Ἧ) y)).1 = ś (Ñ Ἧ) (ā ä (ð (À ä) y).1)
    rw [show (ð (À Ç) (ś (Ñ Ἧ) y)).1 = Ἧ (ð (À ä) y).1 from Ă À.val (á (ϛ (Ñ Ἧ)) y).symm,
        show ś (Ñ Ἧ) (ā ä (ð (À ä) y).1) = ā Ç (Ἧ (ð (À ä) y).1) from á (ϲ Ἧ) (ð (À ä) y).1]
  have p : ἐ (-(i.m₁⟦(1 : ℤ)⟧')) (j.m₃⟦(1 : ℤ)⟧') = -((à Ç).mor₁⟦(1 : ℤ)⟧') := by
    rw [ϙ, ϙ]
    refine ņ λ z => Υ ?_
    obtain ⟨y, N⟩ := h z.1
    change Þ j.m₃ (Þ i.m₁ z.1) = Þ (à Ç).mor₁ z.1
    rw [← N, show Þ i.m₁ (Þ r y) = Þ d (Þ (à ä).mor₁ y) from á i.comm₁ y,
      show Þ j.m₃ (Þ d (Þ (à ä).mor₁ y)) = Þ Φ (Þ (à ä).mor₁ y) from á j.comm₃ _]
    change ὠ (Ñ Ἧ) (č (À ä) y) = č (À Ç) (ś (Ñ Ἧ) y)
    exact á (ϐ (Ñ Ἧ)) y
  have A := t.mem
  dsimp only [ἐ] at p; rw [u, v, p] at A
  exact ἡ ((rotate_distinguished_triangle (à Ç)).mpr A)

structure Ü (n : ℕ) : ξ where
  𝕟 : Fin n

instance (n : ℕ) : ϰ (Ü n) :=
  Fintype.ofEquiv (Fin n) ⟨Ü.mk, Ü.𝕟, λ _ => rfl, λ _ => rfl⟩

structure ġ : ξ where
  n : ℕ
  addCommGroup : ë (Ü n)
  ϊ : Ö Λ (Ü n)
  ϸ : Ö Õ (Ü n)
  𝓑 : @ī Õ Λ (Ü n) _ ϊ.toSMul ϸ.toSMul
  proj : @𝓖 Λ _ (Ü n) addCommGroup.toAddCommMonoid ϊ

namespace ġ

def toProj (P : ġ) : Ì :=
  @Ì.mk (Ü P.n) P.addCommGroup P.ϊ P.ϸ P.𝓑 inferInstance P.proj

abbrev 𝔞 (P : ġ) : @Ö Λ (Ü P.n) _ P.addCommGroup.toAddCommMonoid :=
  letI : ë (Ü P.n) := P.addCommGroup
  letI : Ö Λ (Ü P.n) := P.ϊ
  Module.compHom (Ü P.n) ą.toRingHom

def 𝓅 (P : ġ) : ġ :=
  letI : ë (Ü P.n) := P.addCommGroup
  letI : Ö Λ (Ü P.n) := 𝔞 P
  letI : Ö Õ (Ü P.n) := P.ϸ
  let d : Ü P.n →ₗ[Λ] À P.toProj.Â := ⟨⟨À.mk, λ _ _ => rfl⟩, λ _ _ => rfl⟩
  let b : À P.toProj.Â →ₗ[Λ] Ü P.n := ⟨⟨À.val, λ _ _ => rfl⟩, λ _ _ => rfl⟩
  ⟨P.n, P.addCommGroup, 𝔞 P, P.ϸ,
    ⟨λ c a x => by
      have e := @IsScalarTower.smul_assoc Õ Λ (Ü P.n) _ P.ϊ.toSMul P.ϸ.toSMul P.𝓑 c (ą a) x
      change @HSMul.hSMul Λ (Ü P.n) (Ü P.n) (@instHSMul _ _ P.ϊ.toSMul) (ą (c • a)) x = _
      rw [𝔯]; exact e⟩,
    𝔓 d b (Ô λ _ => rfl)⟩

def ᾔ (P : Ì) : Σ S : ġ, S.toProj ≅ P := by
  let e : Ü (Fintype.card P.Â) ≃ P.Â :=
    Equiv.trans ⟨Ü.𝕟, Ü.mk, λ _ => rfl, λ _ => rfl⟩ (Fintype.equivFin P.Â).symm
  letI : ë (Ü (Fintype.card P.Â)) := e.addCommGroup
  letI : Ö Λ (Ü (Fintype.card P.Â)) := e.module Λ
  letI : Ö Õ (Ü (Fintype.card P.Â)) := e.module Õ
  let b : Ü (Fintype.card P.Â) ≃ₗ[Λ] P.Â := e.linearEquiv Λ
  have d : 𝓖 Λ (Ü (Fintype.card P.Â)) :=
    𝔓 (ź b) (ź b.symm) (Ô λ x => e.symm_apply_apply x)
  let S : ġ := ⟨Fintype.card P.Â, inferInstance, inferInstance, inferInstance,
    ⟨λ c a x => by change e.symm ((c • a) • e x) = e.symm (c • e (e.symm (a • e x))); simp⟩,
    d⟩
  exact ⟨S, ⟨(ź b), (ź b.symm),
    ņ λ x => e.symm_apply_apply x, ņ λ x => e.apply_symm_apply x⟩⟩

def 𝒻 (P : Ì) : ġ := (ᾔ P).1
def 𝓀 (P : Ì) : (𝒻 P).toProj ≅ P := (ᾔ P).2

def 𝓮 (P : ġ) : (𝓅 P).toProj ≅ P.toProj⟦(1 : ℤ)⟧ where
  hom := ⟨⟨À.mk, λ _ _ => rfl⟩, λ _ _ => rfl⟩
  inv := ⟨⟨À.val, λ _ _ => rfl⟩, λ _ _ => rfl⟩
  hom_inv_id := ņ λ _ => rfl
  inv_hom_id := ņ λ _ => rfl

end ġ

universe u v

structure è : Type u where
  down : ġ

namespace è

instance instCategory : Category.{v, u} è.{u} where
  Hom P Q := ULift.{v} (P.down.toProj ⟶ Q.down.toProj)
  id P := 𝒢 (𝟙 P.down.toProj)
  comp f g := 𝒢 (ἐ f.down g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : Preadditive è.{u} where
  homGroup P Q := inferInstanceAs (ë (ULift.{v} (P.down.toProj ⟶ Q.down.toProj)))
  add_comp _ _ _ f f' g := Ă 𝒢 (Preadditive.add_comp _ _ _ f.down f'.down g.down)
  comp_add _ _ _ f g g' := Ă 𝒢 (Preadditive.comp_add _ _ _ f.down g.down g'.down)

def zeroObj : è.{u} := ⟨ġ.𝒻 Ì.zeroObj⟩

instance : HasZeroObject è.{u} := by
  let e := ġ.𝓀 Ì.zeroObj
  have a : 𝔘 zeroObj.{u}.down.toProj.Â := ⟨λ x y => by
    have b : Þ e.hom x = Þ e.hom y := by cases Þ e.hom x; cases Þ e.hom y; rfl
    exact (á e.hom_inv_id x).symm.trans ((Ă (Þ e.inv) b).trans (á e.hom_inv_id y))⟩
  refine ⟨⟨zeroObj, λ _ => ⟨⟨⟨𝒢 0⟩, λ _ => Ă 𝒢 (ņ λ x => by rw [a.elim x 0, ū]; rfl)⟩⟩,
    λ _ => ⟨⟨⟨𝒢 0⟩, λ _ => Ă 𝒢 (ņ λ _ => a.elim _ _)⟩⟩⟩⟩

def Ŷ : è.{u} ⥤ è.{u} where
  obj P := ⟨ġ.𝓅 P.down⟩
  map {P _} f := 𝒢
    (ᾓ (λ (x : P.down.toProj.Â) => f.down.toFun x) (λ (x y : P.down.toProj.Â) => f.down.map_add' x y) (λ a (x : P.down.toProj.Â) => f.down.map_smul' (ą a) x))
  map_id _ := Ă 𝒢 (ņ λ _ => rfl)
  map_comp _ _ := Ă 𝒢 (ņ λ _ => rfl)

def 𝓃 : Ŷ.{u, v} ⋙ Ŷ.{u, v} ≅ 𝟭 è.{u} :=
  NatIso.ofComponents (λ P =>
    { hom := 𝒢
        (ᾓ (λ (x : P.down.toProj.Â) => x) (λ _ _ => rfl) (λ a (x : P.down.toProj.Â) => by
            let : ë (Ü P.down.n) := P.down.addCommGroup
            let : Ö Λ (Ü P.down.n) := P.down.ϊ
            change (ą (ą a)) • x = a • x; rw [ü]))
      inv := 𝒢
        (ᾓ (λ (x : P.down.toProj.Â) => x) (λ _ _ => rfl) (λ a (x : P.down.toProj.Â) => by
            let : ë (Ü P.down.n) := P.down.addCommGroup
            let : Ö Λ (Ü P.down.n) := P.down.ϊ
            change a • x = (ą (ą a)) • x; rw [ü]))
      hom_inv_id := Ă 𝒢 (ņ λ _ => rfl)
      inv_hom_id := Ă 𝒢 (ņ λ _ => rfl) })
    (λ _ => Ă 𝒢 (ņ λ _ => rfl))

def Ø : Bool → (è.{u} ⥤ è.{u})
  | false => 𝟭 _
  | true => Ŷ.{u, v}

def Ĕ : ∀ a b, Ø.{u, v} (xor a b) ≅ Ø.{u, v} a ⋙ Ø.{u, v} b
  | false, false => (Functor.leftUnitor _).symm
  | false, true => (Functor.leftUnitor _).symm
  | true, false => (Functor.rightUnitor _).symm
  | true, true => 𝓃.{u, v}.symm

def Ἵ (n : ℤ) : è.{u} ⥤ è.{u} := Ø.{u, v} (Ì.ê n)

def ά (m n : ℤ) : Ἵ.{u, v} (m + n) ≅ Ἵ.{u, v} m ⋙ Ἵ.{u, v} n :=
  eqToIso (Ă Ø (Ì.Ĝ m n)) ≪≫ Ĕ (Ì.ê m) (Ì.ê n)

lemma Μ (a b c l m e h : Bool)
    (i : l = xor a b) (j : m = xor b c) (p : e = xor l c) (q : h = xor a m)
    (o : e = h) (X : è.{u}) :
    ἐ ((eqToIso (Ă Ø.{u, v} p) ≪≫ Ĕ l c).hom.app X)
      ((Ø c).map ((eqToIso (Ă Ø.{u, v} i) ≪≫ Ĕ a b).hom.app X)) =
    ἐ (eqToHom (Ă (λ d => (Ø.{u, v} d).obj X) o))
      (ἐ ((eqToIso (Ă Ø.{u, v} q) ≪≫ Ĕ a m).hom.app X)
        ((eqToIso (Ă Ø.{u, v} j) ≪≫ Ĕ b c).hom.app ((Ø a).obj X))) := by
  subst i j p q; cases a <;> cases b <;> cases c <;> exact Ă 𝒢 (ņ λ _ => rfl)

lemma ů (a b z : Bool) (e : z = false) (c : a = b) (h : a = xor z b) (X : è.{u}) :
    (eqToIso (Ă Ø.{u, v} h) ≪≫ Ĕ z b).hom.app X =
      ἐ (eqToHom (Ă (λ d => (Ø.{u, v} d).obj X) c))
        ((Ø b).map ((eqToIso (Ă Ø.{u, v} e)).inv.app X)) := by
  subst e c; cases a <;> exact Ă 𝒢 (ņ λ _ => rfl)

lemma Ů (a b z : Bool) (e : z = false) (c : a = b) (h : a = xor b z) (X : è.{u}) :
    (eqToIso (Ă Ø.{u, v} h) ≪≫ Ĕ b z).hom.app X =
      ἐ (eqToHom (Ă (λ d => (Ø.{u, v} d).obj X) c))
        ((eqToIso (Ă Ø.{u, v} e)).inv.app ((Ø b).obj X)) := by
  subst e c; cases a <;> exact Ă 𝒢 (ņ λ _ => rfl)

def ὲ : ShiftMkCore è.{u} ℤ where
  F := Ἵ.{u, v}
  zero := eqToIso (Ă Ø Ì.Β)
  add := ά
  assoc_hom_app m₁ m₂ m₃ X :=
    Μ _ _ _ _ _ _ _ (Ì.Ĝ m₁ m₂) (Ì.Ĝ m₂ m₃)
      (Ì.Ĝ (m₁ + m₂) m₃) (Ì.Ĝ m₁ (m₂ + m₃)) (Ă Ì.ê (add_assoc m₁ m₂ m₃)) X
  zero_add_hom_app n X :=
    ů _ _ _ Ì.Β (Ă Ì.ê (zero_add n)) (Ì.Ĝ 0 n) X
  add_zero_hom_app n X :=
    Ů _ _ _ Ì.Β (Ă Ì.ê (add_zero n)) (Ì.Ĝ n 0) X

instance instHasShift : HasShift è.{u} ℤ := hasShiftMk è.{u} ℤ ὲ.{u, v}

instance (n : ℤ) : (shiftFunctor è.{u} n).Additive where
  map_add {_ _} f g := by
    change (Ø (Ì.ê n)).map (f + g) = (Ø (Ì.ê n)).map f + (Ø (Ì.ê n)).map g
    cases Ì.ê n <;> exact Ă 𝒢 (ņ λ _ => rfl)

def Ϝ (X : è.{u}) :
    ((@shiftFunctor è.{u} ℤ instCategory.{u, v} _ instHasShift.{u, v} 1).obj X).down.toProj ≅
      X.down.toProj⟦(1 : ℤ)⟧ :=
  ġ.𝓮 X.down

def ἢ (T : @Triangle è.{u} instCategory.{u, v} instHasShift.{u, v}) : Triangle Ì :=
  Triangle.mk T.mor₁.down T.mor₂.down (ἐ T.mor₃.down (Ϝ.{u, v} T.obj₁).hom)

def 𝓐 {a b : @Triangle è.{u} instCategory.{u, v} instHasShift.{u, v}} (e : b ≅ a) :
    ἢ.{u, v} b ≅ ἢ.{u, v} a :=
  Triangle.isoMk _ _
    ⟨e.hom.hom₁.down, e.inv.hom₁.down, Ă (ULift.down ∘ TriangleMorphism.hom₁) e.hom_inv_id, Ă (ULift.down ∘ TriangleMorphism.hom₁) e.inv_hom_id⟩
    ⟨e.hom.hom₂.down, e.inv.hom₂.down, Ă (ULift.down ∘ TriangleMorphism.hom₂) e.hom_inv_id, Ă (ULift.down ∘ TriangleMorphism.hom₂) e.inv_hom_id⟩
    ⟨e.hom.hom₃.down, e.inv.hom₃.down, Ă (ULift.down ∘ TriangleMorphism.hom₃) e.hom_inv_id, Ă (ULift.down ∘ TriangleMorphism.hom₃) e.inv_hom_id⟩
    (Ă ULift.down e.hom.comm₁) (Ă ULift.down e.hom.comm₂)
    (ņ λ x => Υ (á (Ă ULift.down e.hom.comm₃) x))

instance instPretriangulatedULift : Pretriangulated è.{u} where
  distinguishedTriangles := { T | ï (ἢ.{u, v} T) }
  isomorphic_distinguished _ h1 _ e := ć _ h1 _ (𝓐.{u, v} e)
  contractible_distinguished X := by
    let p : è.{u} := (contractibleTriangle X).obj₃
    have q : 𝔘 p.down.toProj.Â := by
      have i : 𝟙 p = 0 := (Limits.isZero_zero _).eq_of_src _ _
      exact ⟨λ x y => (á (Ă ULift.down i) x).trans (á (Ă ULift.down i) y).symm⟩
    have r : 𝔘 (contractibleTriangle X.down.toProj).obj₃.Â := Τ _ (Limits.isZero_zero Ì)
    exact ć (contractibleTriangle X.down.toProj) (Α _) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        ⟨0, 0, ņ λ _ => q.elim _ _, ņ λ _ => r.elim _ _⟩
        (ņ λ _ => rfl) (ņ λ _ => r.elim _ _)
        (ņ λ z => by have o : z = 0 := q.elim z 0; rw [o, ū, ū]))
  distinguished_cocone_triangle f := by
    obtain ⟨Z, g, h, t⟩ := Ϫ f.down
    let s : è.{u} := ⟨ġ.𝒻 Z⟩
    let j := ġ.𝓀 Z
    exact ⟨s, 𝒢 (ἐ g j.inv),
      ULift.up.{v} (ἐ (ἐ j.hom h) (Ϝ.{u, v} _).inv),
      ć (Triangle.mk f.down g h) t _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) j
        (ņ λ _ => rfl) (ņ λ y => á j.inv_hom_id _) (ņ λ _ => rfl))⟩
  rotate_distinguished_triangle T := by
    have d : ἢ.{u, v} T.rotate ≅ (ἢ.{u, v} T).rotate :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Ϝ.{u, v} T.obj₁)
        (ņ λ _ => rfl) (ņ λ _ => rfl) (ņ λ _ => Υ rfl)
    exact ⟨λ h => ć _ ((Ŗ _).mp h) _ d,
      λ h => (Ŗ _).mpr (ć _ h _ d.symm)⟩
  complete_distinguished_triangle_morphism T1 T2 h1 h2 a b hab := by
    obtain ⟨c, l, m⟩ := χ _ _ h1 h2 a.down b.down (Ă ULift.down hab)
    exact ⟨𝒢 c, Ă 𝒢 l, Ă 𝒢 (ņ λ x => Ă À.val (á m x))⟩

lemma Ἔ
    [hU : @IsTriangulated è.{u} instCategory.{u, v} _ _ instHasShift.{u, v} _
      instPretriangulatedULift.{u, v}] : IsTriangulated Ì := by
  refine ⟨?_⟩
  intro X1 X2 X3 Z12 Z23 Z13 i j D m l G s E c y q r t
  let o : Ì → è.{u} := λ P => ⟨ġ.𝒻 P⟩
  let e : ∀ P, (o P).down.toProj ≅ P := ġ.𝓀
  have a : ∀ P x, Þ (e P).hom (Þ (e P).inv x) = x := λ P => á (e P).inv_hom_id
  have I : ∀ P x, Þ (e P).inv (Þ (e P).hom x) = x := λ P => á (e P).hom_inv_id
  let p : ∀ {P Q}, (P ⟶ Q) → (@Quiver.Hom è.{u} instCategory.{u, v}.toQuiver (o P) (o Q)) :=
    λ f => 𝒢 (ἐ (ἐ (e _).hom f) (e _).inv)
  let K : ∀ {Z X}, (Z ⟶ X⟦(1 : ℤ)⟧) → (@Quiver.Hom è.{u} instCategory.{u, v}.toQuiver (o Z)
      ((@shiftFunctor è.{u} ℤ instCategory.{u, v} _ instHasShift.{u, v} 1).obj (o X))) :=
    λ w => 𝒢 (ἐ (ἐ (ἐ (e _).hom w) ((e _).inv⟦(1 : ℤ)⟧')) (Ϝ.{u, v} (o _)).inv)
  have A : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}, Triangle.mk f g h ∈ distTriang Ì →
      ï (ἢ.{u, v} (Triangle.mk (p f) (p g) (K h))) := λ J =>
    ć _ J _ (Triangle.isoMk _ _ (e _) (e _) (e _)
      (ņ λ _ => a _ _) (ņ λ _ => a _ _) (ņ λ _ => Υ (a _ _)))
  have d : ἐ (p i) (p j) = p D := Ă 𝒢 (ņ λ x => by
    change Þ (e X3).inv (Þ j (Þ (e X2).hom (Þ (e X2).inv (Þ i (Þ (e X1).hom x))))) = _
    rw [a, ← m]; rfl)
  obtain ⟨H⟩ := hU.octahedron_axiom d (A s) (A y) (A t)
  refine ⟨⟨ἐ (ἐ (e Z12).inv H.m₁.down) (e Z13).hom, ἐ (ἐ (e Z13).inv H.m₃.down) (e Z23).hom, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ņ λ x => by
      have b := Ă (Þ (e Z13).hom) (á (Ă ULift.down H.comm₁) (Þ (e X2).inv x))
      change Þ (e Z13).hom (Þ H.m₁.down (Þ (e Z12).inv (Þ l (Þ (e X2).hom (Þ (e X2).inv x))))) =
        Þ (e Z13).hom (Þ (e Z13).inv (Þ q (Þ (e X3).hom (Þ (e X3).inv (Þ j (Þ (e X2).hom (Þ (e X2).inv x))))))) at b
      rw [a X2, a X3, a Z13] at b; exact b
  · exact ņ λ z => Υ (by
      have b := Ă (Þ (e X1).hom) (á (Ă ULift.down H.comm₂) (Þ (e Z12).inv z))
      change Þ (e X1).hom (Þ (e X1).inv (Þ r (Þ (e Z13).hom (Þ H.m₁.down (Þ (e Z12).inv z)))).1) =
        Þ (e X1).hom (Þ (e X1).inv (Þ G (Þ (e Z12).hom (Þ (e Z12).inv z))).1) at b
      rw [a Z12, a X1, a X1] at b; exact b)
  · exact ņ λ x => by
      have b := Ă (Þ (e Z23).hom) (á (Ă ULift.down H.comm₃) (Þ (e X3).inv x))
      change Þ (e Z23).hom (Þ H.m₃.down (Þ (e Z13).inv (Þ q (Þ (e X3).hom (Þ (e X3).inv x))))) =
        Þ (e Z23).hom (Þ (e Z23).inv (Þ E (Þ (e X3).hom (Þ (e X3).inv x)))) at b
      rw [a X3, a Z23] at b; exact b
  · exact ņ λ z => Υ (by
      have b := Ă (Þ (e X2).hom) (á (Ă ULift.down H.comm₄) (Þ (e Z13).inv z))
      change Þ (e X2).hom (Þ (e X2).inv (Þ i (Þ (e X1).hom (Þ (e X1).inv (Þ r (Þ (e Z13).hom (Þ (e Z13).inv z))).1)))) =
        Þ (e X2).hom (Þ (e X2).inv (Þ c (Þ (e Z23).hom (Þ H.m₃.down (Þ (e Z13).inv z)))).1) at b
      rw [a Z13, a X1, a X2, a X2] at b; exact b)
  · exact ć _ H.mem _ (Triangle.isoMk _ _ (e Z12).symm (e Z13).symm (e Z23).symm
      (ņ λ _ => I _ _) (ņ λ _ => I _ _)
      (ņ λ z => Υ (by
        have C := a Z23 z; have B := a X2 (Þ c z).1
        change Þ (e Z12).inv (Þ l (Þ c z).1) =
          Þ (e Z12).inv (Þ l (Þ (e X2).hom (Þ (e X2).inv (Þ c (Þ (e Z23).hom (Þ (e Z23).inv z))).1)))
        rw [C, B])))

end è

end

end
end OMA.MO31809

theorem OMA.solution : type_of% @Mathoverflow31809.mathoverflow_31809 := by
  intro h
  have : CategoryTheory.IsTriangulated OMA.MO31809.è := h OMA.MO31809.è
  exact OMA.MO31809.Ὃ OMA.MO31809.è.Ἔ
