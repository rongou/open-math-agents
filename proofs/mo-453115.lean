import OMAStatements.S_mo_453115
import Mathlib

-- Problem: Agemo-of-agemo inclusions for p-groups
-- Upstream: formal-conjectures statements/mo-453115.lean:0 (declaration OMA.S_mo_453115.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The inclusion fails for `p = 2`, `i = 1`, `j = 2`.

Let `H = (ℤ/4)² ⋊ ℤ/4`, the generator `t` acting by the rotation `(a, b) ↦ (-b, a)` (order 64).
`H` has exponent 4, and for `h₁ = (0, t)`, `h₂ = (e₁, t)` the involutions `h₁²`, `h₂²` do not
commute. Let `W = H ≀ C₂` (order `2¹³`). Every square of `W` lies in the base `H × H`, which has
exponent 4, so `℧₂(℧₁(W)) = 1`. The element `X = ((h₁, 1), τ)` has `X⁴ = (h₁², h₁²)`, likewise
`Y⁴ = (h₂², h₂²)`, so `(X⁴Y⁴)² = ((h₁²h₂²)², (h₁²h₂²)²) ≠ 1` lies in `℧₁(℧₂(W))`.
The statement quantifies over `Type u`, so the counterexample used is `ULift W`.
-/

namespace OMA.T453115

open OMA.S_mo_453115

/-- `k ↦ σ ^ k` as a homomorphism out of `ZMod n`, given `σ ^ n = 1`. -/
def cycHom {M : Type*} [Group M] (n : ℕ) [NeZero n] (σ : M) (h : σ ^ n = 1) :
    Multiplicative (ZMod n) →* M where
  toFun k := σ ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h).symm

/-- The rotation `(a, b) ↦ (-b, a)` of `(ZMod 4)²`. -/
def rotA : ZMod 4 × ZMod 4 ≃+ ZMod 4 × ZMod 4 where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]

abbrev N := Multiplicative (ZMod 4 × ZMod 4)

def rot : MulAut N := AddEquiv.toMultiplicative rotA

lemma rot_pow_four : rot ^ 4 = 1 :=
  MulEquiv.ext (by decide)

def φ : Multiplicative (ZMod 4) →* MulAut N := cycHom 4 rot rot_pow_four

abbrev H := N ⋊[φ] Multiplicative (ZMod 4)

instance : Fintype H := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

lemma H_pow_four : ∀ h : H, h ^ 4 = 1 := by decide

abbrev C2 := Multiplicative (ZMod 2)

abbrev W := H ≀ᵣ C2

/-- In the wreath product, an element over the identity of `C2` is a pointwise power. -/
lemma pow_of_right_eq_one (w : W) (hw : w.right = 1) (n : ℕ) : w ^ n = ⟨w.left ^ n, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine RegularWreathProduct.ext ?_ ?_
    · simp only [RegularWreathProduct.mul_left, inv_one, one_mul, pow_succ]
    · simp [hw]

lemma W_sq_right (w : W) : (w ^ 2).right = 1 := by
  have : ∀ q : C2, q ^ 2 = 1 := by decide
  simpa [pow_two] using (this w.right)

def h1 : H := ⟨1, Multiplicative.ofAdd 1⟩
def h2 : H := ⟨Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd 1⟩

lemma h_comm : ((h1 ^ 2 * h2 ^ 2) ^ 2) ≠ 1 := by decide

def X0 : W := ⟨Pi.mulSingle 1 h1, Multiplicative.ofAdd 1⟩
def Y0 : W := ⟨Pi.mulSingle 1 h2, Multiplicative.ofAdd 1⟩

lemma XY_left : ((X0 ^ 4 * Y0 ^ 4) ^ 2).left 1 = (h1 ^ 2 * h2 ^ 2) ^ 2 := by decide

lemma W_pow_four_of (w : W) (hw : w.right = 1) : w ^ 4 = 1 := by
  rw [pow_of_right_eq_one w hw]
  refine RegularWreathProduct.ext ?_ rfl
  funext q
  exact H_pow_four _

/-- A group in which every square lies in a subgroup of exponent 4, and which has two fourth
powers whose product has order 4, refutes the inclusion for `p = 2`, `i = 1`, `j = 2`. -/
theorem not_le_of {G : Type*} [Group G] (K : Subgroup G) (hsq : ∀ x : G, x ^ 2 ∈ K)
    (hK : ∀ x ∈ K, x ^ 4 = 1) (X Y : G) (hXY : (X ^ 4 * Y ^ 4) ^ 2 ≠ 1) :
    ¬ agemo 2 1 (agemo 2 2 (⊤ : Subgroup G)) ≤ agemo 2 2 (agemo 2 1 (⊤ : Subgroup G)) := by
  intro hle
  have h1 : agemo 2 1 (⊤ : Subgroup G) ≤ K :=
    (Subgroup.closure_le _).2 (by rintro _ ⟨x, rfl⟩; exact hsq x)
  have h2 : agemo 2 2 (agemo 2 1 (⊤ : Subgroup G)) ≤ ⊥ :=
    (Subgroup.closure_le _).2 (by
      rintro _ ⟨y, rfl⟩
      exact (Subgroup.mem_bot).2 (hK _ (h1 y.2)))
  have hA : X ^ 4 * Y ^ 4 ∈ agemo 2 2 (⊤ : Subgroup G) :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨⟨X, Subgroup.mem_top X⟩, rfl⟩)
      (Subgroup.subset_closure ⟨⟨Y, Subgroup.mem_top Y⟩, rfl⟩)
  have hw : (X ^ 4 * Y ^ 4) ^ 2 ∈ agemo 2 1 (agemo 2 2 (⊤ : Subgroup G)) :=
    Subgroup.subset_closure ⟨⟨_, hA⟩, rfl⟩
  exact hXY ((Subgroup.mem_bot).1 (h2 (hle hw)))

theorem isPGroup_of {G : Type*} [Group G] (K : Subgroup G) (hsq : ∀ x : G, x ^ 2 ∈ K)
    (hK : ∀ x ∈ K, x ^ 4 = 1) : IsPGroup 2 G := fun x =>
  ⟨3, by rw [show 2 ^ 3 = 2 * 4 by norm_num, pow_mul]; exact hK _ (hsq x)⟩

end OMA.T453115

open OMA.T453115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453115.main) := by
  intro h
  let e : ULift W ≃* W := MulEquiv.ulift
  let KW : Subgroup W := (RegularWreathProduct.rightHom : W →* C2).ker
  have hsqW : ∀ w : W, w ^ 2 ∈ KW := fun w => by
    rw [MonoidHom.mem_ker, RegularWreathProduct.rightHom_eq_right]
    exact W_sq_right w
  have hKW : ∀ w ∈ KW, w ^ 4 = 1 := fun w hw => by
    rw [MonoidHom.mem_ker, RegularWreathProduct.rightHom_eq_right] at hw
    exact W_pow_four_of w hw
  let K : Subgroup (ULift W) := KW.comap e.toMonoidHom
  have hsq : ∀ x : ULift W, x ^ 2 ∈ K := fun x => by
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_pow]
    exact hsqW _
  have hK : ∀ x ∈ K, x ^ 4 = 1 := fun x hx => by
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at hx
    apply e.injective
    rw [map_pow, map_one]
    exact hKW _ hx
  have hXY : (e.symm X0 ^ 4 * e.symm Y0 ^ 4) ^ 2 ≠ 1 := by
    intro hEq
    have hEq' : (X0 ^ 4 * Y0 ^ 4) ^ 2 = 1 := by
      have := congrArg e hEq
      simpa only [map_pow, map_mul, MulEquiv.apply_symm_apply, map_one] using this
    have h3 := congrArg (fun w : W => w.left 1) hEq'
    simp only [XY_left, RegularWreathProduct.one_left, Pi.one_apply] at h3
    exact h_comm h3
  exact not_le_of K hsq hK _ _ hXY
    (h (ULift W) 2 Nat.prime_two (isPGroup_of K hsq hK) 1 2 (by norm_num))
