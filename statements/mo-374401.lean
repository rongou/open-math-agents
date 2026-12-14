import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# MathOverflow 374401: Categorical Interpretation of the Comodulus of a Hopf Algebra

Let $H$ be a Hopf algebra over a commutative ring $K$ with bijective antipode $S$, a right
cointegral $\lambda \in H^*$ with comodulus $a \in H$ satisfying
$(\lambda \otimes \mathrm{id})\Delta(h) = \lambda(h) 1$ and
$(\mathrm{id} \otimes \lambda)\Delta(h) = \lambda(h) a$, and a left integral $c \in H$ with
modulus $\gamma \in H^*$ satisfying $h c = \varepsilon(h) c$, $c h = \gamma(h) c$, and
$\lambda(c) = 1$.

We formalize and establish five results answering the question and its edit:
1. $a \in G(H)$ is grouplike, $\gamma \in G(H^*)$ is an algebra homomorphism, and the Frobenius
   pairing $(x, y) \mapsto \lambda(x y)$ is nondegenerate.
2. Both Nakayama automorphism formulas for $\lambda$ and Radford's $S^4$-formula
   $S^4(h) = a (\gamma \rightharpoonup h \leftharpoonup \gamma^{-1}) a^{-1}$, together with the
   exact intertwining identity $a^{-1} S^2(h) = S^{-2}(\gamma \rightharpoonup h \leftharpoonup
   \gamma^{-1}) a^{-1}$.
3. Complete categorical interpretation in $H\text{-mod}$: left multiplication by $a^{-1} = S(a)$
   defines a canonical monoidal natural isomorphism
   $\psi : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-) \otimes D^{-1}$
   (where $D = K_{\gamma^{-1}}$ is the distinguished invertible object) recovering $a^{-1} =
   \psi_H(1_H)$ and $a = \psi_H^{-1}(1_H)$. Conversely, every monoidal natural transformation
   $\psi : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-) \otimes D^{-1}$ is given by
   left multiplication by a grouplike element $g = \psi_H(1_H)$ differing from $a^{-1}$ by a
   central grouplike element $z \in G(H) \cap Z(H)$. Moreover, the Frobenius--cointegral
   contraction $(\mathrm{id} \otimes \lambda)\Delta(c)$ uniquely pins down the exact comodulus
   $a$ satisfying $(\mathrm{id} \otimes \lambda)\Delta(h) = \lambda(h) a$.
4. Sharpness of the central grouplike torsor: in $\mathbb{Z}[\mathbb{Z}/2\mathbb{Z}]$, there
   exists a non-identity monoidal natural isomorphism
   $\psi' : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-) \otimes D^{-1}$ whose
   associated grouplike element fails the cointegral comodulus equation, proving that Radford's
   $S^4$ intertwining condition alone does not uniquely force the cointegral equation.
5. Explicit non-unimodular, non-counimodular witness: Sweedler's 4-dimensional Hopf algebra
   $H_4$ over $\mathbb{Z}$ has nontrivial non-central comodulus $a \neq 1$, nontrivial modulus
   $\gamma \neq \varepsilon$, and $S^2 \neq \mathrm{id}$.
-/

namespace OMA.S_mo_374401

open scoped TensorProduct

section HopfAlgebra

variable (K H : Type) [CommRing K] [Ring H] [Algebra K H]

/-- The $K$-linear multiplication map $H \otimes_K H \to H$. -/
def mulMap : TensorProduct K H H →ₗ[K] H :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => x * y
          map_add' := fun y₁ y₂ => mul_add x y₁ y₂
          map_smul' := fun r y => by simp [Algebra.mul_smul_comm] }
      map_add' := fun x₁ x₂ => by ext y; exact add_mul x₁ x₂ y
      map_smul' := fun r x => by ext y; simp [Algebra.smul_mul_assoc] }

/-- Componentwise multiplication on $H \otimes_K H$, sending $(a \otimes b, c \otimes d)$ to
$(a c) \otimes (b d)$. -/
def tensorMul : TensorProduct K H H →ₗ[K] TensorProduct K H H →ₗ[K] TensorProduct K H H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            TensorProduct.lift
              { toFun := fun c =>
                  { toFun := fun d => (a * c) ⊗ₜ[K] (b * d)
                    map_add' := fun d₁ d₂ => by
                      rw [mul_add, TensorProduct.tmul_add]
                    map_smul' := fun r d => by
                      simp [Algebra.mul_smul_comm, TensorProduct.tmul_smul] }
                map_add' := fun c₁ c₂ => by
                  ext d; simp [mul_add, TensorProduct.add_tmul]
                map_smul' := fun r c => by
                  ext d; simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul'] }
          map_add' := fun b₁ b₂ =>
            TensorProduct.ext' fun c d => by simp [add_mul, TensorProduct.tmul_add]
          map_smul' := fun r b =>
            TensorProduct.ext' fun c d => by simp [Algebra.smul_mul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ =>
        LinearMap.ext fun b => TensorProduct.ext' fun c d => by simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun r a =>
        LinearMap.ext fun b => TensorProduct.ext' fun c d => by simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul'] }

/-- Minimal Hopf algebra structure on a $K$-algebra $H$ with bijective antipode. -/
structure HopfAlgebraStruct where
  /-- Comultiplication $\Delta : H \to H \otimes_K H$. -/
  comul : H →ₗ[K] TensorProduct K H H
  /-- Counit $\varepsilon : H \to K$. -/
  counit : H →ₗ[K] K
  /-- Antipode $S : H \to H$. -/
  antipode : H →ₗ[K] H
  /-- Inverse antipode $S^{-1} : H \to H$. -/
  antipodeInv : H →ₗ[K] H
  /-- Coassociativity of $\Delta$. -/
  coassoc : ∀ x : H,
    (TensorProduct.assoc K H H H) ((comul.rTensor H) (comul x)) = (comul.lTensor H) (comul x)
  /-- Left counit axiom $(\varepsilon \otimes \mathrm{id}) \circ \Delta = \mathrm{id}$. -/
  counit_left : ∀ x : H, (TensorProduct.lid K H) ((counit.rTensor H) (comul x)) = x
  /-- Right counit axiom $(\mathrm{id} \otimes \varepsilon) \circ \Delta = \mathrm{id}$. -/
  counit_right : ∀ x : H, (TensorProduct.rid K H) ((counit.lTensor H) (comul x)) = x
  /-- $\Delta(1) = 1 \otimes 1$. -/
  comul_one : comul 1 = (1 : H) ⊗ₜ[K] (1 : H)
  /-- Multiplicativity of $\Delta$. -/
  comul_mul : ∀ x y : H, comul (x * y) = tensorMul K H (comul x) (comul y)
  /-- $\varepsilon(1) = 1$. -/
  counit_one : counit 1 = 1
  /-- Multiplicativity of $\varepsilon$. -/
  counit_mul : ∀ x y : H, counit (x * y) = counit x * counit y
  /-- Left antipode axiom $m \circ (S \otimes \mathrm{id}) \circ \Delta = \eta \circ \varepsilon$. -/
  antipode_left : ∀ x : H,
    mulMap K H ((antipode.rTensor H) (comul x)) = algebraMap K H (counit x)
  /-- Right antipode axiom $m \circ (\mathrm{id} \otimes S) \circ \Delta = \eta \circ \varepsilon$. -/
  antipode_right : ∀ x : H,
    mulMap K H ((antipode.lTensor H) (comul x)) = algebraMap K H (counit x)
  /-- $S^{-1} \circ S = \mathrm{id}$. -/
  antipode_left_inv : ∀ x : H, antipodeInv (antipode x) = x
  /-- $S \circ S^{-1} = \mathrm{id}$. -/
  antipode_right_inv : ∀ x : H, antipode (antipodeInv x) = x

variable {K H}

/-- An element $g \in H$ is grouplike if $\Delta(g) = g \otimes g$ and $\varepsilon(g) = 1$. -/
def isGrouplike (B : HopfAlgebraStruct K H) (g : H) : Prop :=
  B.comul g = g ⊗ₜ[K] g ∧ B.counit g = 1

/-- Left hit action $f \rightharpoonup h = (\mathrm{id} \otimes f)(\Delta h) = h_{(1)} f(h_{(2)})$. -/
def hitLeft (B : HopfAlgebraStruct K H) (f : H →ₗ[K] K) : H →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp ((f.lTensor H).comp B.comul)

/-- Right hit action $h \leftharpoonup f = (f \otimes \mathrm{id})(\Delta h) = f(h_{(1)}) h_{(2)}$. -/
def hitRight (B : HopfAlgebraStruct K H) (f : H →ₗ[K] K) : H →ₗ[K] H :=
  (TensorProduct.lid K H).toLinearMap.comp ((f.rTensor H).comp B.comul)

/-- Normalized integral and cointegral data on a Hopf algebra $H$: a right cointegral
$\lambda \in H^*$ with comodulus $a \in H$, and a left integral $c \in H$ with modulus
$\gamma \in H^*$ normalized by $\lambda(c) = 1$. -/
structure IntegralData (B : HopfAlgebraStruct K H) where
  /-- Right cointegral $\lambda \in H^*$. -/
  lam : H →ₗ[K] K
  /-- Comodulus $a \in H$. -/
  comod : H
  /-- Left integral $c \in H$. -/
  leftInt : H
  /-- Modulus $\gamma \in H^*$. -/
  modChar : H →ₗ[K] K
  /-- $(\lambda \otimes \mathrm{id})(\Delta h) = \lambda(h) 1$. -/
  lam_right_coint : ∀ h : H, hitRight B lam h = lam h • (1 : H)
  /-- $(\mathrm{id} \otimes \lambda)(\Delta h) = \lambda(h) a$. -/
  lam_comod : ∀ h : H, hitLeft B lam h = lam h • comod
  /-- $h c = \varepsilon(h) c$. -/
  c_left_int : ∀ h : H, h * leftInt = B.counit h • leftInt
  /-- $c h = \gamma(h) c$. -/
  c_mod : ∀ h : H, leftInt * h = modChar h • leftInt
  /-- Normalization $\lambda(c) = 1$. -/
  lam_c_eq_one : lam leftInt = 1

/-- The ENO twist endomorphism $h \mapsto S^{-2}((\gamma \rightharpoonup h) \leftharpoonup
\gamma^{-1})$, representing the $H$-action on $D \otimes {}^{\vee\vee} V \otimes D^{-1}$ for
$D = K_{\gamma^{-1}}$. -/
def enoTwist (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K) : H →ₗ[K] H :=
  B.antipodeInv.comp
    (B.antipodeInv.comp
      ((hitRight B (γ.comp B.antipode)).comp (hitLeft B γ)))

/-- A left $H$-module over $K$, given by a $K$-module $V$ and a $K$-algebra action
$H \to \mathrm{End}_K(V)$. -/
structure HMod (B : HopfAlgebraStruct K H) where
  /-- Underlying carrier type. -/
  V : Type
  /-- Additive group structure on $V$. -/
  addCommGroup : AddCommGroup V
  /-- $K$-module structure on $V$. -/
  moduleK : Module K V
  /-- Left $H$-action as a $K$-linear map $H \to \mathrm{End}_K(V)$. -/
  act : H →ₗ[K] (V →ₗ[K] V)
  /-- Unitality of the $H$-action. -/
  act_one : ∀ v : V, act 1 v = v
  /-- Associativity of the $H$-action. -/
  act_mul : ∀ (h₁ h₂ : H) (v : V), act (h₁ * h₂) v = act h₁ (act h₂ v)

instance (B : HopfAlgebraStruct K H) (M : HMod B) : AddCommGroup M.V := M.addCommGroup
instance (B : HopfAlgebraStruct K H) (M : HMod B) : Module K M.V := M.moduleK

/-- The regular left $H$-module $H$. -/
def regMod (B : HopfAlgebraStruct K H) : HMod B where
  V := H
  addCommGroup := inferInstance
  moduleK := inferInstance
  act :=
    { toFun := fun h =>
        { toFun := fun x => h * x
          map_add' := fun x₁ x₂ => mul_add h x₁ x₂
          map_smul' := fun r x => by simp [Algebra.mul_smul_comm] }
      map_add' := fun h₁ h₂ => by ext x; exact add_mul h₁ h₂ x
      map_smul' := fun r h => by ext x; simp [Algebra.smul_mul_assoc] }
  act_one := fun x => one_mul x
  act_mul := fun h₁ h₂ x => mul_assoc h₁ h₂ x

/-- The tensor unit left $H$-module $K$ with counit action $h \cdot r = \varepsilon(h) r$. -/
def unitMod (B : HopfAlgebraStruct K H) : HMod B where
  V := K
  addCommGroup := inferInstance
  moduleK := inferInstance
  act :=
    { toFun := fun h => B.counit h • LinearMap.id
      map_add' := fun h₁ h₂ => by ext; simp
      map_smul' := fun r h => by ext; simp }
  act_one := fun r => by simp [B.counit_one]
  act_mul := fun h₁ h₂ r => by simp [B.counit_mul, mul_assoc]

/-- Componentwise action of $H \otimes_K H$ on $M \otimes_K N$. -/
def tensorAct (B : HopfAlgebraStruct K H) (M N : HMod B) :
    TensorProduct K H H →ₗ[K] (TensorProduct K M.V N.V →ₗ[K] TensorProduct K M.V N.V) :=
  TensorProduct.lift
    { toFun := fun h₁ =>
        { toFun := fun h₂ => TensorProduct.map (M.act h₁) (N.act h₂)
          map_add' := fun a b => TensorProduct.ext' fun v w => by
            simp [TensorProduct.tmul_add]
          map_smul' := fun r a => TensorProduct.ext' fun v w => by
            simp [TensorProduct.tmul_smul] }
      map_add' := fun a b =>
        LinearMap.ext fun c => TensorProduct.ext' fun v w => by simp [TensorProduct.add_tmul]
      map_smul' := fun r a =>
        LinearMap.ext fun c => TensorProduct.ext' fun v w => by simp [TensorProduct.smul_tmul'] }

/-- The tensor product $M \otimes_K N$ of two left $H$-modules with diagonal action via $\Delta$. -/
def tensorMod (B : HopfAlgebraStruct K H) (M N : HMod B) : HMod B where
  V := TensorProduct K M.V N.V
  addCommGroup := inferInstance
  moduleK := inferInstance
  act := (tensorAct B M N).comp B.comul
  act_one := fun t => by
    change tensorAct B M N (B.comul 1) t = t
    rw [B.comul_one]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      change (M.act 1 v) ⊗ₜ[K] (N.act 1 w) = v ⊗ₜ[K] w
      rw [M.act_one, N.act_one]
    | add x y hx hy => simp [hx, hy]
  act_mul := fun h₁ h₂ t => by
    change tensorAct B M N (B.comul (h₁ * h₂)) t =
      tensorAct B M N (B.comul h₁) (tensorAct B M N (B.comul h₂) t)
    rw [B.comul_mul]
    induction B.comul h₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction B.comul h₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul v w =>
          change (M.act (a₁ * a₂) v) ⊗ₜ[K] (N.act (b₁ * b₂) w) =
            (M.act a₁ (M.act a₂ v)) ⊗ₜ[K] (N.act b₁ (N.act b₂ w))
          rw [M.act_mul, N.act_mul]
        | add x y hx hy => simp [hx, hy]
      | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]

/-- A monoidal natural transformation $\psi : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-)
\otimes D^{-1}$ on $H\text{-mod}$, where $V^{\vee\vee}$ carries the $S^2$-twisted $H$-action and
$D \otimes {}^{\vee\vee} V \otimes D^{-1}$ carries the `enoTwist B γ`-twisted $H$-action. -/
structure MonoidalNatTrans (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K) where
  /-- Component $K$-linear map $\psi_M : M \to M$ for each left $H$-module $M$. -/
  comp : ∀ M : HMod B, M.V →ₗ[K] M.V
  /-- Intertwining property $M^{\vee\vee} \to D \otimes {}^{\vee\vee} M \otimes D^{-1}$. -/
  intertwine : ∀ (M : HMod B) (h : H) (v : M.V),
    comp M (M.act (B.antipode (B.antipode h)) v) = M.act (enoTwist B γ h) (comp M v)
  /-- Naturality with respect to $H$-module homomorphisms. -/
  natural : ∀ (M N : HMod B) (φ : M.V →ₗ[K] N.V),
    (∀ h v, φ (M.act h v) = N.act h (φ v)) →
    ∀ v, comp N (φ v) = φ (comp M v)
  /-- Monoidality on tensor products $\psi_{M \otimes N} = \psi_M \otimes \psi_N$. -/
  monoidal_tensor : ∀ (M N : HMod B) (v : M.V) (w : N.V),
    comp (tensorMod B M N) (v ⊗ₜ[K] w) = (comp M v) ⊗ₜ[K] (comp N w)
  /-- Unitality on the tensor unit $\psi_K(1) = 1$. -/
  monoidal_unit : comp (unitMod B) (1 : K) = (1 : K)

/-- The Frobenius--cointegral contraction $x \mapsto c_{(1)} \lambda(x c_{(2)})$. -/
def frobContraction (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H) : H :=
  let mulL : H →ₗ[K] H :=
    { toFun := fun y => x * y
      map_add' := fun y₁ y₂ => mul_add x y₁ y₂
      map_smul' := fun r y => by simp [Algebra.mul_smul_comm] }
  (TensorProduct.rid K H) (((I.lam.comp mulL).lTensor H) (B.comul I.leftInt))

end HopfAlgebra

/--
Main theorem for MathOverflow 374401:
1. For any Hopf algebra with normalized right cointegral $(\lambda, a)$ and left integral
   $(c, \gamma)$, $a \in G(H)$ is grouplike, $\gamma \in G(H^*)$ is an algebra homomorphism,
   and the Frobenius pairing $(x, y) \mapsto \lambda(x y)$ is nondegenerate.
2. Both Nakayama automorphism formulas for $\lambda$, Radford's $S^4$-formula
   $S^4(h) = a (\gamma \rightharpoonup h \leftharpoonup \gamma^{-1}) a^{-1}$, and the ENO
   intertwining identity $a^{-1} S^2(h) = S^{-2}(\gamma \rightharpoonup h \leftharpoonup
   \gamma^{-1}) a^{-1}$ hold for all $h \in H$.
3. Categorical interpretation in $H\text{-mod}$: left multiplication by $a^{-1} = S(a)$ gives a
   canonical monoidal natural isomorphism
   $\psi : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-) \otimes D^{-1}$ recovering
   $a^{-1} = \psi_H(1)$ and $a = S(\psi_H(1))$. Every monoidal natural transformation
   $\psi : (-)^{\vee\vee} \Rightarrow D \otimes {}^{\vee\vee}(-) \otimes D^{-1}$ is given by
   left multiplication by a grouplike element $g = \psi_H(1)$ differing from $a^{-1}$ by a
   central grouplike element $z \in G(H) \cap Z(H)$. The Frobenius--cointegral contraction
   $(\mathrm{id} \otimes \lambda)\Delta(c)$ uniquely pins down $a$ as the unique element
   satisfying $(\mathrm{id} \otimes \lambda)\Delta(h) = \lambda(h) a$, and satisfies
   $c_{(1)} \lambda(x c_{(2)}) = S(x) a$ for all $x \in H$.
4. Non-uniqueness from $S^4$ and $\psi$ alone: there exists a Hopf algebra over $\mathbb{Z}$
   with `IntegralData` and a monoidal natural transformation $\psi'$ whose value $g' = \psi'_H(1)$
   is not $a^{-1}$ and whose inverse $S(g')$ violates $(\mathrm{id} \otimes \lambda)\Delta(h) =
   \lambda(h) S(g')$.
5. Non-unimodular, non-counimodular witness: there exists a Hopf algebra over $\mathbb{Z}$
   (Sweedler's 4-dimensional Hopf algebra $H_4$) with `IntegralData` such that $a \neq 1$,
   $\gamma \neq \varepsilon$, $S^2 \neq \mathrm{id}$, and $a$ is non-central.
-/
theorem main :
    (∀ (K H : Type) [CommRing K] [Ring H] [Algebra K H]
        (B : HopfAlgebraStruct K H) (I : IntegralData B),
      -- (1) Grouplikeness of a, algebra morphism property of gamma, Frobenius nondegeneracy
      (isGrouplike B I.comod ∧
       B.antipode I.comod * I.comod = 1 ∧
       I.comod * B.antipode I.comod = 1 ∧
       I.modChar 1 = 1 ∧
       (∀ x y : H, I.modChar (x * y) = I.modChar x * I.modChar y) ∧
       (∀ x : H, (∀ y : H, I.lam (y * x) = 0) → x = 0) ∧
       (∀ x : H, (∀ y : H, I.lam (x * y) = 0) → x = 0)) ∧
      -- (2) Both Nakayama formulas, Radford's S^4 formula, and ENO intertwining identity
      ((∀ u v : H,
          I.lam (u * v) =
            I.lam (v * B.antipodeInv (B.antipodeInv
              (hitRight B (I.modChar.comp B.antipode) u)))) ∧
       (∀ u v : H,
          I.lam (u * v) =
            I.lam (v * (B.antipode I.comod *
              B.antipode (B.antipode (hitLeft B (I.modChar.comp B.antipode) u)) * I.comod))) ∧
       (∀ h : H,
          B.antipode (B.antipode (B.antipode (B.antipode h))) =
            I.comod * hitRight B (I.modChar.comp B.antipode) (hitLeft B I.modChar h) *
              B.antipode I.comod) ∧
       (∀ h : H,
          B.antipode I.comod * B.antipode (B.antipode h) =
            enoTwist B I.modChar h * B.antipode I.comod)) ∧
      -- (3) Categorical interpretation in H-mod, classification up to G(H) cap Z(H), and pinning
      ((∃ ψ : MonoidalNatTrans B I.modChar,
          (∀ (M : HMod B) (v : M.V), ψ.comp M v = M.act (B.antipode I.comod) v) ∧
          ψ.comp (regMod B) (1 : H) = B.antipode I.comod ∧
          B.antipode (ψ.comp (regMod B) (1 : H)) = I.comod) ∧
       (∀ ψ : MonoidalNatTrans B I.modChar,
          let g : H := ψ.comp (regMod B) (1 : H)
          (∀ (M : HMod B) (v : M.V), ψ.comp M v = M.act g v) ∧
          isGrouplike B g ∧
          (∀ h : H, g * B.antipode (B.antipode h) = enoTwist B I.modChar h * g) ∧
          (∃ z : H, isGrouplike B z ∧ (∀ h : H, z * h = h * z) ∧ g = z * B.antipode I.comod)) ∧
       (hitLeft B I.lam I.leftInt = I.comod ∧
        (∀ x : H, (∀ h : H, hitLeft B I.lam h = I.lam h • x) → x = I.comod) ∧
        (∀ x : H, frobContraction B I x = B.antipode x * I.comod)))) ∧
    -- (4) Non-uniqueness from S^4 / monoidal natural isomorphism alone (Z[Z/2Z] witness)
    (∃ (H : Type) (_ : Ring H) (_ : Algebra ℤ H)
        (B : HopfAlgebraStruct ℤ H) (I : IntegralData B)
        (ψ' : MonoidalNatTrans B I.modChar),
      I.comod = 1 ∧
      ψ'.comp (regMod B) (1 : H) ≠ B.antipode I.comod ∧
      ∃ h : H, hitLeft B I.lam h ≠ I.lam h • B.antipode (ψ'.comp (regMod B) (1 : H))) ∧
    -- (5) Non-unimodular, non-counimodular witness (Sweedler's 4D Hopf algebra H_4 over Z)
    (∃ (H : Type) (_ : Ring H) (_ : Algebra ℤ H)
        (B : HopfAlgebraStruct ℤ H) (I : IntegralData B),
      I.comod ≠ 1 ∧
      (∃ h : H, I.modChar h ≠ B.counit h) ∧
      (∃ h : H, B.antipode (B.antipode h) ≠ h) ∧
      (∃ h : H, I.comod * h ≠ h * I.comod)) := by
  sorry

end OMA.S_mo_374401
