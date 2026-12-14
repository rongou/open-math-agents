import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 489912: Derivations of the algebra of differential operators

Reference: https://mathoverflow.net/questions/489912

For a smooth affine variety $X = \operatorname{Spec} A$ over a characteristic-zero ring $K$
with global etale coordinates $(x_1, \dots, x_n; \partial_1, \dots, \partial_n)$ and its
algebra of differential operators $\mathcal{D}(A)$, the explicit map
$c : \Omega^{1,\mathrm{cl}}_{A/K} \to \operatorname{Der}_K(\mathcal{D}(A))$ defined on
generators by $c(\omega)(f) = 0$ ($f \in A$) and $c(\omega)(\partial_i) = \omega_i \in A$
is well-defined precisely for closed $1$-forms, sends exact $1$-forms $df$ to inner
derivations $\operatorname{ad}(-f)$, and induces a canonical $K$-linear isomorphism
$H^1_{\mathrm{dR}}(A) \xrightarrow{\sim} \operatorname{HH}^1(\mathcal{D}(A))$.

We formalize:
1. Existence of a nontrivial characteristic-zero base ring $K$ and of the PBW algebra
   of differential operators $\mathcal{D}_n(A)$ for every $K$, dimension $n \in \mathbb{N}$,
   and smooth etale-coordinate $K$-algebra $A$.
2. For every such $\mathcal{D}_n(A)$: the explicit map $c$, uniqueness and closedness
   characterization, centralizer theorem $Z_{\mathcal{D}(A)}(A) = A$, exact-iff-inner
   kernel characterization, surjectivity modulo inner derivations, and the explicitly bound
   canonical isomorphism $H^1_{\mathrm{dR}}(A) \simeq \operatorname{HH}^1(\mathcal{D}_n(A))$.
3. Concrete non-degenerate witnesses over every nontrivial characteristic-zero ring $K$:
   - $\mathbb{G}_m = \operatorname{Spec} K[x, x^{-1}]$ ($n = 1$) with a closed non-exact
     $1$-form $x^{-1} dx$ whose image $c(x^{-1} dx)$ is a non-inner derivation;
   - $\mathbb{A}^1 = \operatorname{Spec} K[x]$ ($n = 1$) where every closed $1$-form is
     exact and every $K$-derivation of the first Weyl algebra is inner;
   - $\mathbb{A}^2 = \operatorname{Spec} K[x, y]$ ($n = 2$) with a non-closed $1$-form
     $y\,dx$ admitting no derivation $\delta$ with $\delta|_A = 0$ and $\delta(\partial_i) = \omega_i$.
-/

namespace OMA.S_mo_489912

def natCastRaw {α : Type} (z o : α) (add : α → α → α) : Nat → α
  | 0 => z
  | n + 1 => add (natCastRaw z o add n) o

structure CharZeroCommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  invNat : Nat → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_invNat : ∀ m : Nat, mul (natCastRaw zero one add (m + 1)) (invNat m) = one

structure KAlg (K : CharZeroCommRing) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ k a b, smul k (add a b) = add (smul k a) (smul k b)
  add_smul : ∀ k l a, smul (K.add k l) a = add (smul k a) (smul l a)
  mul_smul : ∀ k l a, smul (K.mul k l) a = smul k (smul l a)
  one_smul : ∀ a, smul K.one a = a
  smul_mul_left : ∀ k a b, mul (smul k a) b = smul k (mul a b)
  smul_mul_right : ∀ k a b, mul a (smul k b) = smul k (mul a b)

def KAlg.sub {K : CharZeroCommRing} (R : KAlg K) (a b : R.Carrier) : R.Carrier :=
  R.add a (R.neg b)

def KAlg.comm {K : CharZeroCommRing} (R : KAlg K) (a b : R.Carrier) : R.Carrier :=
  R.sub (R.mul a b) (R.mul b a)

structure KDer {K : CharZeroCommRing} (R : KAlg K) where
  fn : R.Carrier → R.Carrier
  map_add : ∀ a b, fn (R.add a b) = R.add (fn a) (fn b)
  map_smul : ∀ k a, fn (R.smul k a) = R.smul k (fn a)
  map_mul : ∀ a b, fn (R.mul a b) = R.add (R.mul (fn a) b) (R.mul a (fn b))

def IsInnerDer {K : CharZeroCommRing} (R : KAlg K) (δ : KDer R) : Prop :=
  ∃ P : R.Carrier, ∀ x : R.Carrier, δ.fn x = R.comm P x

def HH1Rel {K : CharZeroCommRing} (R : KAlg K) (δ₁ δ₂ : KDer R) : Prop :=
  ∃ P : R.Carrier, ∀ x : R.Carrier, R.sub (δ₁.fn x) (δ₂.fn x) = R.comm P x

def HH1 {K : CharZeroCommRing} (R : KAlg K) : Type :=
  Quot (HH1Rel R)

structure SmoothEtaleAlg (K : CharZeroCommRing) (n : Nat) where
  alg : KAlg K
  mul_comm : ∀ a b, alg.mul a b = alg.mul b a
  coord : Fin n → alg.Carrier
  der : Fin n → KDer alg
  der_coord : ∀ i j : Fin n, (der i).fn (coord j) = if i = j then alg.one else alg.zero
  der_comm : ∀ i j : Fin n, ∀ a, (der i).fn ((der j).fn a) = (der j).fn ((der i).fn a)
  etale_univ : ∀ (S : KAlg K) (ι : alg.Carrier → S.Carrier),
    (∀ a b, ι (alg.add a b) = S.add (ι a) (ι b)) →
    (∀ a b, ι (alg.mul a b) = S.mul (ι a) (ι b)) →
    (ι alg.one = S.one) →
    (∀ k a, ι (alg.smul k a) = S.smul k (ι a)) →
    ∀ (δ : KDer S), (∀ i : Fin n, δ.fn (ι (coord i)) = S.zero) →
    ∀ a : alg.Carrier, δ.fn (ι a) = S.zero

def IsClosed1Form {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n)
    (ω : Fin n → A.alg.Carrier) : Prop :=
  ∀ i j : Fin n, (A.der i).fn (ω j) = (A.der j).fn (ω i)

abbrev Closed1Form {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n) : Type :=
  { ω : Fin n → A.alg.Carrier // IsClosed1Form A ω }

def IsExact1Form {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n)
    (ω : Fin n → A.alg.Carrier) : Prop :=
  ∃ f : A.alg.Carrier, ∀ i : Fin n, ω i = (A.der i).fn f

def HdR1Rel {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n)
    (ω₁ ω₂ : Closed1Form A) : Prop :=
  ∃ f : A.alg.Carrier, ∀ i : Fin n, A.alg.sub (ω₁.val i) (ω₂.val i) = (A.der i).fn f

def HdR1 {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n) : Type :=
  Quot (HdR1Rel A)

def IterList (R : Type) : Nat → Type
  | 0 => R
  | n + 1 => List (IterList R n)

def iterZero {R : Type} (z : R) : (n : Nat) → IterList R n
  | 0 => z
  | _ + 1 => []

def iterEq {R : Type} (z : R) : (n : Nat) → IterList R n → IterList R n → Prop
  | 0, a, b => a = b
  | n + 1, p, q => ∀ k : Nat, iterEq z n (p.getD k (iterZero z n)) (q.getD k (iterZero z n))

def evalPolyList {K : CharZeroCommRing} {R : Type} (D : KAlg K)
    (ev : R → D.Carrier) (t : D.Carrier) : List R → D.Carrier
  | [] => D.zero
  | a :: ps => D.add (ev a) (D.mul (evalPolyList D ev t ps) t)

def evalIter {K : CharZeroCommRing} {A : Type} (D : KAlg K)
    (embed : A → D.Carrier) : {n : Nat} → (Fin n → D.Carrier) → IterList A n → D.Carrier
  | 0, _, a => embed a
  | n + 1, ops, ps =>
      evalPolyList D (evalIter D embed (fun i => ops i.castSucc)) (ops ⟨n, Nat.lt_succ_self n⟩) ps

structure DiffOpAlg {K : CharZeroCommRing} {n : Nat} (A : SmoothEtaleAlg K n) where
  alg : KAlg K
  embed : A.alg.Carrier → alg.Carrier
  embed_add : ∀ a b, embed (A.alg.add a b) = alg.add (embed a) (embed b)
  embed_mul : ∀ a b, embed (A.alg.mul a b) = alg.mul (embed a) (embed b)
  embed_one : embed A.alg.one = alg.one
  embed_smul : ∀ k a, embed (A.alg.smul k a) = alg.smul k (embed a)
  partialOp : Fin n → alg.Carrier
  comm_partial_embed : ∀ i a, alg.comm (partialOp i) (embed a) = embed ((A.der i).fn a)
  comm_partial_partial : ∀ i j, alg.comm (partialOp i) (partialOp j) = alg.zero
  pbw : Equiv alg.Carrier (Quot (iterEq A.alg.zero n))
  pbw_symm_eval : ∀ p : IterList A.alg.Carrier n,
    pbw.symm (Quot.mk (iterEq A.alg.zero n) p) = evalIter alg embed partialOp p

theorem main :
    (∃ K : CharZeroCommRing, K.one ≠ K.zero) ∧
    (∀ (K : CharZeroCommRing) (n : Nat) (A : SmoothEtaleAlg K n),
      Nonempty (DiffOpAlg A)) ∧
    (∀ (K : CharZeroCommRing) (n : Nat) (A : SmoothEtaleAlg K n) (D : DiffOpAlg A),
      ∃ c : Closed1Form A → KDer D.alg,
        (∀ ω f, (c ω).fn (D.embed f) = D.alg.zero) ∧
        (∀ ω i, (c ω).fn (D.partialOp i) = D.embed (ω.val i)) ∧
        (∀ ω₁ ω₂ ω₃ : Closed1Form A,
          (∀ i, ω₃.val i = A.alg.add (ω₁.val i) (ω₂.val i)) →
          ∀ Q, (c ω₃).fn Q = D.alg.add ((c ω₁).fn Q) ((c ω₂).fn Q)) ∧
        (∀ (k : K.Carrier) (ω₁ ω₂ : Closed1Form A),
          (∀ i, ω₂.val i = A.alg.smul k (ω₁.val i)) →
          ∀ Q, (c ω₂).fn Q = D.alg.smul k ((c ω₁).fn Q)) ∧
        (∀ (ω : Fin n → A.alg.Carrier) (δ : KDer D.alg),
          (∀ f, δ.fn (D.embed f) = D.alg.zero) →
          (∀ i, δ.fn (D.partialOp i) = D.embed (ω i)) →
          ∃ hcl : IsClosed1Form A ω, ∀ Q, δ.fn Q = (c ⟨ω, hcl⟩).fn Q) ∧
        (∀ Q : D.alg.Carrier,
          (∀ f : A.alg.Carrier, D.alg.comm Q (D.embed f) = D.alg.zero) →
          ∃ f : A.alg.Carrier, Q = D.embed f) ∧
        (∀ f : A.alg.Carrier, ∀ Q : D.alg.Carrier,
          (c ⟨fun i => (A.der i).fn f, fun i j => A.der_comm i j f⟩).fn Q =
            D.alg.comm (D.alg.neg (D.embed f)) Q) ∧
        (∀ ω : Closed1Form A, IsInnerDer D.alg (c ω) ↔ IsExact1Form A ω.val) ∧
        (∀ δ : KDer D.alg, ∃ (ω : Closed1Form A) (P : D.alg.Carrier),
          ∀ Q, δ.fn Q = D.alg.add ((c ω).fn Q) (D.alg.comm P Q)) ∧
        (∃ e : Equiv (HdR1 A) (HH1 D.alg),
          ∀ ω : Closed1Form A, e (Quot.mk (HdR1Rel A) ω) = Quot.mk (HH1Rel D.alg) (c ω))) ∧
    (∀ (K : CharZeroCommRing), K.one ≠ K.zero →
      (∃ A : SmoothEtaleAlg K 1,
        (∃ ω : Closed1Form A, ¬ IsExact1Form A ω.val) ∧
        (∀ (D : DiffOpAlg A) (c : Closed1Form A → KDer D.alg),
          (∀ ω f, (c ω).fn (D.embed f) = D.alg.zero) →
          (∀ ω i, (c ω).fn (D.partialOp i) = D.embed (ω.val i)) →
          ∃ ω : Closed1Form A, ¬ IsInnerDer D.alg (c ω))) ∧
      (∃ A : SmoothEtaleAlg K 1,
        (∀ ω : Closed1Form A, IsExact1Form A ω.val) ∧
        (∀ (D : DiffOpAlg A) (δ : KDer D.alg), IsInnerDer D.alg δ)) ∧
      (∃ A : SmoothEtaleAlg K 2,
        ∃ ω : Fin 2 → A.alg.Carrier,
          ¬ IsClosed1Form A ω ∧
          ∀ (D : DiffOpAlg A) (δ : KDer D.alg),
            (∀ f, δ.fn (D.embed f) = D.alg.zero) →
            (∀ i, δ.fn (D.partialOp i) = D.embed (ω i)) → False)) := by
  sorry

end OMA.S_mo_489912
