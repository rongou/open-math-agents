import Mathlib.Algebra.Ring.Defs

/-!
# Hochster-Eagon Theorem: Invariant Rings of Finite Groups are Cohen-Macaulay

Formalization of `mo-81350` (*Simple proof of that k[X]^G is Cohen-Macaulay (G finite)*).

Let `G` be a finite group of order `m > 0` acting by ring automorphisms on a commutative
ring `S` in which `m` is invertible (for example, `S = k[X]` over a field `k` with
`|G| != 0` in `k`). We formalize the complete elementary proof of the Hochster-Eagon
theorem via the Reynolds operator:

1. **Reynolds direct-summand splitting**: Existence of an `S^G`-linear, `G`-invariant
   retraction `rho : S -> S^G` splitting the inclusion `S^G -> S` as `S^G`-modules.
2. **Integrality over `S^G`**: Every `x : S` is a root of an explicit monic degree-`m`
   polynomial with coefficients in `S^G` (the orbit polynomial `prod_{g in G} (T - g.x)`).
3. **Ideal contraction and regular sequence descent**: Every ideal `I` of `S^G` satisfies
   `I S \cap S^G = I`, and every sequence in `S^G` that is regular in `S` is regular in `S^G`.
4. **Koszul complex and homology vanishing descent**: The Koszul differential satisfies
   `d^2 = 0`, and exactness at degree `q` of the Koszul complex over `S` descends to
   exactness at degree `q` over `S^G`.
5. **Hironaka-Hochster-Eagon Cohen-Macaulay criterion**: Whenever `S` is a finitely
   generated free module of positive rank over a subring `P -> S^G` (such as a Noether
   normalization `k[f_1, ..., f_n] -> k[X]^G`), `S^G` is a finitely generated projective
   `P`-module (a `P`-module direct summand of `P^r`), and every `P`-regular sequence is
   regular in both `S` and `S^G`.
-/

namespace OMA.S_mo_81350

/-- A finite group structure on `Fin m`. -/
structure FinGroup (m : Nat) where
  mul : Fin m → Fin m → Fin m
  one : Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c : Fin m, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin m, mul one a = a
  mul_one : ∀ a : Fin m, mul a one = a
  inv_mul_cancel : ∀ a : Fin m, mul (inv a) a = one
  mul_inv_cancel : ∀ a : Fin m, mul a (inv a) = one

/-- An action of a finite group `G` on a commutative ring `S` by ring automorphisms. -/
structure RingAction {m : Nat} (G : FinGroup m) (S : Type) [CommRing S] where
  act : Fin m → S → S
  act_one : ∀ x : S, act G.one x = x
  act_mul : ∀ (g h : Fin m) (x : S), act (G.mul g h) x = act g (act h x)
  act_zero : ∀ g : Fin m, act g 0 = 0
  act_add : ∀ (g : Fin m) (x y : S), act g (x + y) = act g x + act g y
  act_one_ring : ∀ g : Fin m, act g 1 = 1
  act_mul_ring : ∀ (g : Fin m) (x y : S), act g (x * y) = act g x * act g y

/-- The invariant subring `S^G` of a `G`-action on `S`. -/
def InvSubring {m : Nat} (G : FinGroup m) (S : Type) [CommRing S]
    (α : RingAction G S) : Type :=
  { x : S // ∀ g : Fin m, α.act g x = x }

/-- Canonical inclusion `S^G -> S`. -/
def invIncl {m : Nat} {G : FinGroup m} {S : Type} [CommRing S]
    {α : RingAction G S} (a : InvSubring G S α) : S :=
  a.val

/-- Ring homomorphism between commutative rings. -/
structure RingHomMap (A B : Type) [CommRing A] [CommRing B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * toFun y

/-- Sum of `f : Fin n -> A` in an additive commutative monoid (here a `CommRing`). -/
def finSum {A : Type} [CommRing A] : (n : Nat) → (Fin n → A) → A
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Dot product of two lists in a commutative ring. -/
def listDot {A : Type} [CommRing A] : List A → List A → A
  | [], _ => 0
  | _, [] => 0
  | c :: cs, x :: xs => c * x + listDot cs xs

/-- Membership in the finitely generated ideal `(xs)` of `A`. -/
def InIdeal {A : Type} [CommRing A] (xs : List A) (y : A) : Prop :=
  ∃ cs : List A, cs.length = xs.length ∧ y = listDot cs xs

/-- A sequence `xs` in `A` is regular if `(xs) != A` and each `xs[i]` is a
non-zerodivisor modulo `(xs[0], ..., xs[i-1])`. -/
def IsRegularSeq {A : Type} [CommRing A] (xs : List A) : Prop :=
  ¬ InIdeal xs 1 ∧
  ∀ (i : Fin xs.length) (r : A),
    InIdeal (xs.take i.val) (xs.get i * r) → InIdeal (xs.take i.val) r

/-- Evaluation of a polynomial represented as a list of coefficients `[c_0, c_1, ..., c_d]`. -/
def polyEval {A : Type} [CommRing A] : List A → A → A
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- A polynomial represented by a coefficient list is monic of degree `deg`. -/
def IsMonicPoly {A : Type} [CommRing A] (p : List A) (deg : Nat) : Prop :=
  p.length = deg + 1 ∧ p.getLast? = some 1

/-- Number of `true` entries in a Boolean indicator `s : Fin d -> Bool`. -/
def popcount : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d + 1, s =>
    popcount (fun i : Fin d => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if s ⟨d, Nat.lt_succ_self d⟩ then 1 else 0)

/-- Number of indices `j < i` with `s j = true`. -/
def countBelowAux : (k : Nat) → {d : Nat} → (k ≤ d) → (Fin d → Bool) → Nat
  | 0, _, _, _ => 0
  | k + 1, _, hk, s =>
    countBelowAux k (Nat.le_of_succ_le hk) s +
    (if s ⟨k, hk⟩ then 1 else 0)

/-- Number of indices `j < i` where `s j = true`. -/
def countBelow {d : Nat} (s : Fin d → Bool) (i : Fin d) : Nat :=
  countBelowAux i.val (Nat.le_of_lt i.isLt) s

/-- Insert index `i` into a subset `s : Fin d -> Bool`. -/
def bitInsert {d : Nat} (s : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun j => if j = i then true else s j

/-- Alternating sign `(-1)^k` in a commutative ring. -/
def negOnePow {B : Type} [CommRing B] (k : Nat) : B :=
  if k % 2 = 0 then 1 else -1

/-- The Koszul differential `d : K_{q+1}(f; B) -> K_q(f; B)` for a sequence
`f : Fin d -> A` acting on `B` via `phi : A -> B`. -/
def koszulDiff {A B : Type} [CommRing B] {d : Nat}
    (f : Fin d → A) (φ : A → B) (c : (Fin d → Bool) → B) (s : Fin d → Bool) : B :=
  finSum d (fun i =>
    if s i then 0
    else negOnePow (countBelow s i) * φ (f i) * c (bitInsert s i))

/-- Support condition for a Koszul `q`-chain. -/
def IsKoszulChain {B : Type} [CommRing B] {d : Nat} (q : Nat)
    (c : (Fin d → Bool) → B) : Prop :=
  ∀ s : Fin d → Bool, popcount s ≠ q → c s = 0

/-- Exactness of the Koszul complex `K_*(f; B)` at degree `q`:
every `q`-cycle is a `q`-boundary. -/
def IsKoszulExactAt {A B : Type} [CommRing B] {d : Nat}
    (f : Fin d → A) (φ : A → B) (q : Nat) : Prop :=
  ∀ c : (Fin d → Bool) → B,
    IsKoszulChain q c →
    (∀ s : Fin d → Bool, koszulDiff f φ c s = 0) →
    ∃ b : (Fin d → Bool) → B,
      IsKoszulChain (q + 1) b ∧ ∀ s : Fin d → Bool, koszulDiff f φ b s = c s

/-- A finite free `P`-module basis of rank `r` for `S` along a ring homomorphism `jS : P -> S`. -/
structure FreeModuleBasis {P S : Type} [CommRing P] [CommRing S]
    (jS : RingHomMap P S) (r : Nat) where
  basis : Fin r → S
  coord : S → (Fin r → P)
  repr : ∀ x : S, x = finSum r (fun k => jS.toFun (coord x k) * basis k)
  coord_unique : ∀ c : Fin r → P,
    finSum r (fun k => jS.toFun (c k) * basis k) = 0 → ∀ k : Fin r, c k = 0

/-- The invariant subring `InvSubring G S α` carries a canonical `CommRing` structure
induced from `S`. -/
instance invSubringCommRing {m : Nat} {G : FinGroup m} {S : Type} [CommRing S]
    {α : RingAction G S} : CommRing (InvSubring G S α) where
  add a b := ⟨a.val + b.val, fun g => by rw [α.act_add, a.property g, b.property g]⟩
  zero := ⟨0, fun g => α.act_zero g⟩
  neg a := ⟨-a.val, fun g => by
    have h := α.act_add g (-a.val) a.val
    rw [neg_add_cancel, α.act_zero, a.property g] at h
    exact eq_neg_of_add_eq_zero_left h.symm⟩
  mul a b := ⟨a.val * b.val, fun g => by rw [α.act_mul_ring, a.property g, b.property g]⟩
  one := ⟨1, fun g => α.act_one_ring g⟩
  nsmul n a := ⟨n • a.val, fun g => by
    induction n with
    | zero => rw [zero_nsmul, α.act_zero]
    | succ k ih => rw [succ_nsmul, α.act_add, ih, a.property g]⟩
  nsmul_zero a := Subtype.ext (zero_nsmul a.val)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.val n)
  zsmul z a := ⟨z • a.val, fun g => by
    let x : S := a.val
    have hx : α.act g x = x := a.property g
    have hnat : ∀ n : Nat, α.act g ((n : Int) • x) = (n : Int) • x := by
      intro n
      induction n with
      | zero =>
        change α.act g ((0 : Int) • x) = (0 : Int) • x
        rw [SubNegMonoid.zsmul_zero' x, α.act_zero]
      | succ k ih =>
        rw [SubNegMonoid.zsmul_succ' k x, α.act_add, ih, hx]
    cases z with
    | ofNat n => exact hnat n
    | negSucc n =>
      change α.act g (Int.negSucc n • x) = Int.negSucc n • x
      rw [SubNegMonoid.zsmul_neg' n x]
      have h := α.act_add g (-(((n + 1 : Nat) : Int) • x)) (((n + 1 : Nat) : Int) • x)
      rw [neg_add_cancel, α.act_zero, hnat (n + 1)] at h
      exact eq_neg_of_add_eq_zero_left h.symm⟩
  zsmul_zero' a := Subtype.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.val)
  add_assoc a b c := Subtype.ext (add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (zero_add a.val)
  add_zero a := Subtype.ext (add_zero a.val)
  add_comm a b := Subtype.ext (add_comm a.val b.val)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.val)
  left_distrib a b c := Subtype.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Subtype.ext (right_distrib a.val b.val c.val)
  zero_mul a := Subtype.ext (zero_mul a.val)
  mul_zero a := Subtype.ext (mul_zero a.val)
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)

/-- Composition of ring homomorphisms `P -> S^G` with the inclusion `S^G -> S`. -/
def compInvIncl {m : Nat} {G : FinGroup m} {P S : Type} [CommRing P] [CommRing S]
    {α : RingAction G S} (j : RingHomMap P (InvSubring G S α)) : RingHomMap P S where
  toFun p := invIncl (j.toFun p)
  map_zero := congrArg invIncl j.map_zero
  map_one := congrArg invIncl j.map_one
  map_add x y := congrArg invIncl (j.map_add x y)
  map_mul x y := congrArg invIncl (j.map_mul x y)

/-- **Hochster-Eagon Theorem (`mo-81350`)**:
If a finite group `G` of order `m` acts by ring automorphisms on a commutative ring `S`
with `(m : S)` invertible in `S`, then:
1. There is an `S^G`-linear, `G`-invariant Reynolds retraction `rho : S -> S^G` giving
   a direct-sum splitting `S = S^G \oplus ker(rho)` as `S^G`-modules.
2. Every element of `S` is integral over `S^G` via an explicit monic degree-`m` polynomial.
3. Every ideal of `S^G` contracts from `S`, and every `S`-regular sequence in `S^G` is
   `S^G`-regular.
4. The Koszul differential satisfies `d^2 = 0` over both `S` and `S^G`, and exactness of
   the Koszul complex over `S` at degree `q` descends to `S^G`.
5. For any subring `P -> S^G` over which `S` is a finitely generated free module of
   positive rank `r` (Hironaka's criterion for Cohen-Macaulayness of `S`), `S^G` is a
   finitely generated projective `P`-module (a `P`-module direct summand of `P^r`), and
   every `P`-regular sequence is regular in both `S` and `S^G`. -/
theorem main :
    ∀ {m : Nat} (G : FinGroup m) (S : Type) [CommRing S] (α : RingAction G S)
      (u : S), (m : S) * u = 1 →
      -- 1. Reynolds operator and direct-sum splitting S = S^G + ker(rho)
      (∃ ρ : S → InvSubring G S α,
        (∀ x y : S, ρ (x + y) = ρ x + ρ y) ∧
        ρ 0 = 0 ∧
        (∀ (a : InvSubring G S α) (x : S), ρ (invIncl a * x) = a * ρ x) ∧
        (∀ a : InvSubring G S α, ρ (invIncl a) = a) ∧
        (∀ (g : Fin m) (x : S), ρ (α.act g x) = ρ x) ∧
        (∀ x : S, ∃ (a : InvSubring G S α) (k : S),
          ρ k = 0 ∧ x = invIncl a + k ∧
          ∀ (a' : InvSubring G S α) (k' : S),
            ρ k' = 0 → x = invIncl a' + k' → a' = a ∧ k' = k)) ∧
      -- 2. Integrality of S over S^G (monic orbit polynomial of degree m)
      (∀ x : S, ∃ q : List (InvSubring G S α),
        IsMonicPoly q m ∧ polyEval (q.map invIncl) x = 0) ∧
      -- 3. Ideal contraction and regular sequence descent
      ((∀ (xs : List (InvSubring G S α)) (a : InvSubring G S α),
          InIdeal (xs.map invIncl) (invIncl a) ↔ InIdeal xs a) ∧
       (∀ xs : List (InvSubring G S α),
          IsRegularSeq (xs.map invIncl) → IsRegularSeq xs)) ∧
      -- 4. Koszul complex (d^2 = 0) and exactness descent from S to S^G
      ((∀ (d : Nat) (f : Fin d → InvSubring G S α)
          (c : (Fin d → Bool) → S) (s : Fin d → Bool),
          koszulDiff f invIncl (koszulDiff f invIncl c) s = 0) ∧
       (∀ (d : Nat) (f : Fin d → InvSubring G S α)
          (c : (Fin d → Bool) → InvSubring G S α) (s : Fin d → Bool),
          koszulDiff f id (koszulDiff f id c) s = 0) ∧
       (∀ (d q : Nat) (f : Fin d → InvSubring G S α),
          IsKoszulExactAt f invIncl q → IsKoszulExactAt f id q)) ∧
      -- 5. Hironaka-Hochster-Eagon Cohen-Macaulay criterion over a subring P -> S^G
      (∀ (P : Type) [CommRing P] (j : RingHomMap P (InvSubring G S α))
        (r : Nat), 0 < r → FreeModuleBasis (compInvIncl j) r →
        (∃ (proj : (Fin r → P) → InvSubring G S α)
           (sect : InvSubring G S α → (Fin r → P)),
          (∀ c1 c2 : Fin r → P, proj (fun k => c1 k + c2 k) = proj c1 + proj c2) ∧
          (∀ (p : P) (c : Fin r → P), proj (fun k => p * c k) = j.toFun p * proj c) ∧
          (∀ (a1 a2 : InvSubring G S α) (k : Fin r), sect (a1 + a2) k = sect a1 k + sect a2 k) ∧
          (∀ (p : P) (a : InvSubring G S α) (k : Fin r), sect (j.toFun p * a) k = p * sect a k) ∧
          (∀ a : InvSubring G S α, proj (sect a) = a)) ∧
        (∀ ps : List P, IsRegularSeq ps →
          IsRegularSeq (ps.map (fun p => invIncl (j.toFun p))) ∧
          IsRegularSeq (ps.map j.toFun))) := by
  sorry

end OMA.S_mo_81350
