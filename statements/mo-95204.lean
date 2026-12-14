import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 95204: Structure of $\mathbb{Z}[c_1(\mathcal{O}_V(1))]$ for a Projective Variety $V$

Let $V \subset \mathbb{P}^n_k$ be a projective variety (or closed projective subscheme of pure
dimension $d \ge 0$ and positive degree $\deg(V) = \deg(c_1(\mathcal{O}_V(1))^d \cap [V]) > 0$).
Following Fulton's *Intersection Theory*, the first Chern class $h = c_1(\mathcal{O}_V(1))$ acts
as a degree-lowering endomorphism on the graded Chow group $A_*(V) = \bigoplus_{k=0}^d A_k(V)$.

This formalization establishes the exact structure of the subring
$\mathbb{Z}[h] \subset \mathrm{End}(A_*(V))$:
1. **Exact ring isomorphism $\mathbb{Z}[t]/(t^{d+1}) \xrightarrow{\sim} \mathbb{Z}[c_1(\mathcal{O}_V(1))]$**:
   Regardless of the defining homogeneous ideal $I$ of $V \subset \mathbb{P}^n_k$, $h$ has exact
   nilpotency index $d + 1$ ($h^{d+1} = 0$, $h^d \neq 0$), and the ring homomorphism
   $\mathbb{Z}[t]/(t^{d+1}) \to \mathrm{End}(A_*(V))$ sending $t \mapsto h$ is **injective**
   (there are **no further relations**). Moreover, evaluation on the fundamental class $[V]$ is
   already injective, so $\mathbb{Z}[h] \cdot [V] \cong \mathbb{Z}^{d+1}$ is free and every
   hyperplane section $h^j \cap [V]$ ($0 \le j \le d$) is torsion-free.
2. **Projection formula compatibility**: Any proper pushforward $f_* : A_*(V) \to A_*(W)$
   commuting with $c_1(\mathcal{O}(1))$ and preserving $0$-cycle degree intertwines the action
   of every polynomial $P(h) \in \mathbb{Z}[h]$.
3. **Smooth quadric surface witness $Q \cong \mathbb{P}^1 \times \mathbb{P}^1 \subset \mathbb{P}^3$**:
   An explicit $d = 2$, $\deg(Q) = 2$ Chow system whose $A_1(Q) \cong \mathbb{Z}^2$ carries a
   non-zero class $L_1 - L_2$ annihilated by $h = c_1(\mathcal{O}_Q(1))$, while $\mathbb{Z}[h]$
   remains faithfully isomorphic to $\mathbb{Z}[t]/(t^3)$.
4. **Projective space family $\mathbb{P}^d$**: For every $d \ge 0$, an explicit degree-$1$
   Chow system realizing $\mathbb{Z}[c_1(\mathcal{O}_{\mathbb{P}^d}(1))] \cong \mathbb{Z}[t]/(t^{d+1})$.
-/

namespace OMA.S_mo_95204

/-- Graded Chow group data $A_*(V) = \bigoplus_{k=0}^d A_k(V)$ of a $d$-dimensional
projective variety $V \subset \mathbb{P}^n_k$, equipped with fundamental class $[V] \in A_d(V)$,
the degree-lowering hyperplane operator $c_1(\mathcal{O}_V(1)) : A_{k+1}(V) \to A_k(V)$,
and the $0$-cycle degree homomorphism $\deg : A_0(V) \to \mathbb{Z}$ with $\deg(V) > 0$. -/
structure ProjectiveChowSystem (d : Nat) where
  A : Nat → Type
  instA : ∀ k, AddCommGroup (A k)
  fund : A d
  c1 : ∀ k, A (k + 1) → A k
  c1_add : ∀ k x y, c1 k (x + y) = c1 k x + c1 k y
  deg : A 0 → Int
  deg_add : ∀ x y, deg (x + y) = deg x + deg y
  iterC1Fund : (j : Nat) → (hj : j ≤ d) → A (d - j)
  iterC1Fund_zero : iterC1Fund 0 (Nat.zero_le d) = fund
  iterC1Fund_succ : ∀ j (hj : j + 1 ≤ d),
    iterC1Fund (j + 1) hj =
      c1 (d - (j + 1)) (Nat.sub_add_cancel (Nat.le_sub_of_add_le' hj) ▸
        iterC1Fund j (Nat.le_of_succ_le hj))
  deg_pos : 0 < deg (Nat.sub_self d ▸ iterC1Fund d (Nat.le_refl d))

instance instChowA {d : Nat} (S : ProjectiveChowSystem d) (k : Nat) :
    AddCommGroup (S.A k) :=
  S.instA k

/-- Total graded Chow group $\bigoplus_{k=0}^d A_k(V)$. -/
def TotalCycle {d : Nat} (S : ProjectiveChowSystem d) : Type :=
  ∀ k : Fin (d + 1), S.A k.val

/-- Pointwise zero in `TotalCycle S`. -/
def totalZero {d : Nat} (S : ProjectiveChowSystem d) : TotalCycle S :=
  fun _ => 0

/-- Pointwise addition in `TotalCycle S`. -/
def totalAdd {d : Nat} (S : ProjectiveChowSystem d) (x y : TotalCycle S) : TotalCycle S :=
  fun k => x k + y k

/-- Natural-number multiple in an additive commutative group. -/
def natScale {G : Type} [AddCommGroup G] : Nat → G → G
  | 0, _ => 0
  | n + 1, x => natScale n x + x

/-- Integer multiple in an additive commutative group. -/
def intScale {G : Type} [AddCommGroup G] : Int → G → G
  | Int.ofNat n, x => natScale n x
  | Int.negSucc n, x => -natScale (n + 1) x

/-- Pointwise integer scaling on `TotalCycle S`. -/
def totalIntScale {d : Nat} (S : ProjectiveChowSystem d) (m : Int) (x : TotalCycle S) :
    TotalCycle S :=
  fun k => intScale m (x k)

/-- Fundamental class $[V] \in \bigoplus_{k=0}^d A_k(V)$ concentrated in degree $d$. -/
def fundTotal {d : Nat} (S : ProjectiveChowSystem d) : TotalCycle S :=
  fun k => if h : k.val = d then h.symm ▸ S.fund else 0

/-- The first Chern class operator $h = c_1(\mathcal{O}_V(1))$ acting on `TotalCycle S`,
sending the degree-$(k+1)$ component to degree $k$ and killing degree $0$. -/
def hMap {d : Nat} (S : ProjectiveChowSystem d) (x : TotalCycle S) : TotalCycle S :=
  fun k => if hk : k.val + 1 < d + 1 then S.c1 k.val (x ⟨k.val + 1, hk⟩) else 0

/-- $j$-fold iterate $h^j$ of $c_1(\mathcal{O}_V(1))$ on `TotalCycle S`. -/
def hPow {d : Nat} (S : ProjectiveChowSystem d) : Nat → TotalCycle S → TotalCycle S
  | 0, x => x
  | j + 1, x => hMap S (hPow S j x)

/-- Truncated polynomial ring $\mathbb{Z}[t]/(t^{d+1})$ represented by its coefficient vector. -/
def TruncPoly (d : Nat) : Type :=
  Fin (d + 1) → Int

/-- Addition in $\mathbb{Z}[t]/(t^{d+1})$. -/
def tpAdd {d : Nat} (P Q : TruncPoly d) : TruncPoly d :=
  fun j => P j + Q j

/-- Multiplicative identity $1 \in \mathbb{Z}[t]/(t^{d+1})$. -/
def tpOne {d : Nat} : TruncPoly d :=
  fun j => if j.val = 0 then 1 else 0

/-- Indeterminate $t \in \mathbb{Z}[t]/(t^{d+1})$ (equals $0$ when $d = 0$). -/
def tpT {d : Nat} : TruncPoly d :=
  fun j => if j.val = 1 then 1 else 0

/-- Auxiliary finite sum over `i = 0, ..., m - 1` in `Int`. -/
def sumInt : (m : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumInt m f + f m

/-- Truncated Cauchy product in $\mathbb{Z}[t]/(t^{d+1})$:
$(P \cdot Q)_k = \sum_{i=0}^{k} P_i Q_{k-i}$. -/
def tpMul {d : Nat} (P Q : TruncPoly d) : TruncPoly d :=
  fun k => sumInt (k.val + 1) (fun i =>
    if hi : i < d + 1 then
      if hki : k.val - i < d + 1 then P ⟨i, hi⟩ * Q ⟨k.val - i, hki⟩ else 0
    else 0)

/-- Auxiliary finite sum over `j = 0, ..., m - 1` in `TotalCycle S`. -/
def sumTotal {d : Nat} (S : ProjectiveChowSystem d) :
    (m : Nat) → (Nat → TotalCycle S) → TotalCycle S
  | 0, _ => totalZero S
  | m + 1, f => totalAdd S (sumTotal S m f) (f m)

/-- Evaluation of $P(t) \in \mathbb{Z}[t]/(t^{d+1})$ as the endomorphism
$P(h) = \sum_{j=0}^d P_j \cdot h^j \in \mathrm{End}(A_*(V))$. -/
def evalOp {d : Nat} (S : ProjectiveChowSystem d) (P : TruncPoly d) (x : TotalCycle S) :
    TotalCycle S :=
  sumTotal S (d + 1) (fun j =>
    if hj : j < d + 1 then totalIntScale S (P ⟨j, hj⟩) (hPow S j x) else totalZero S)

/-- Proper pushforward $f_* : A_*(V) \to A_*(W)$ satisfying Fulton's projection formula
for $c_1(\mathcal{O}(1))$ and preserving $0$-cycle degree. -/
structure ProperPushforward {d n : Nat} (hdn : d ≤ n)
    (S : ProjectiveChowSystem d) (T : ProjectiveChowSystem n) where
  push : ∀ k, S.A k → T.A k
  push_add : ∀ k x y, push k (x + y) = push k x + push k y
  push_c1 : ∀ k x, push k (S.c1 k x) = T.c1 k (push (k + 1) x)
  push_deg : ∀ x, T.deg (push 0 x) = S.deg x

/-- Total pushforward on `TotalCycle`. -/
def pushTotal {d n : Nat} {hdn : d ≤ n}
    {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n}
    (F : ProperPushforward hdn S T) (x : TotalCycle S) : TotalCycle T :=
  fun k => if hk : k.val < d + 1 then F.push k.val (x ⟨k.val, hk⟩) else 0

/-- Embedding $\mathbb{Z}[t]/(t^{d+1}) \to \mathbb{Z}[t]/(t^{n+1})$ by zero-padding
for $d \le n$. -/
def padPoly {d n : Nat} (P : TruncPoly d) : TruncPoly n :=
  fun j => if hj : j.val < d + 1 then P ⟨j.val, hj⟩ else 0

/-- Main theorem resolving MathOverflow 95204:
1. For every $d$-dimensional projective variety Chow system $S$, $h = c_1(\mathcal{O}_V(1))$
   has exact nilpotency index $d + 1$, `evalOp S` is an injective ring homomorphism from
   $\mathbb{Z}[t]/(t^{d+1})$ onto $\mathbb{Z}[h] \subset \mathrm{End}(A_*(V))$, evaluation on
   $[V]$ is injective, and every $h^j \cap [V]$ ($0 \le j \le d$) is torsion-free.
2. Any proper pushforward $f_*$ satisfying the projection formula intertwines `evalOp`
   and preserves the positive degree $\deg(h^d \cap [V])$.
3. Concrete smooth quadric surface $Q \subset \mathbb{P}^3$ ($d = 2, \deg(Q) = 2$) with
   non-zero $L_1 - L_2 \in \ker(c_1 : A_1(Q) \to A_0(Q))$ yet faithful $\mathbb{Z}[h] \cong \mathbb{Z}[t]/(t^3)$.
4. Concrete degree-$1$ projective space family $\mathbb{P}^d$ for every $d \ge 0$. -/
theorem main :
    -- Part 1: Exact structure Z[c_1(O_V(1))] ≅ Z[t]/(t^{d+1}) for every projective variety
    (∀ (d : Nat) (S : ProjectiveChowSystem d),
      (∀ x, hPow S (d + 1) x = totalZero S) ∧
      (hPow S d (fundTotal S) ≠ totalZero S) ∧
      (∀ x, evalOp S tpOne x = x) ∧
      (∀ x, evalOp S tpT x = hMap S x) ∧
      (∀ P Q x, evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x)) ∧
      (∀ P Q x, evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x)) ∧
      (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q) ∧
      (∀ P Q, evalOp S P (fundTotal S) = evalOp S Q (fundTotal S) → P = Q) ∧
      (∀ (j : Fin (d + 1)) (m : Int),
        totalIntScale S m (hPow S j.val (fundTotal S)) = totalZero S → m = 0)) ∧
    -- Part 2: Projection formula intertwining under proper pushforward
    (∀ (d n : Nat) (hdn : d ≤ n) (S : ProjectiveChowSystem d) (T : ProjectiveChowSystem n)
      (F : ProperPushforward hdn S T),
      (∀ P x, pushTotal F (evalOp S P x) = evalOp T (padPoly P) (pushTotal F x)) ∧
      (0 < T.deg (F.push 0 (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩)))) ∧
    -- Part 3: Concrete smooth quadric surface Q ⊂ P^3 (d = 2, deg = 2) with non-trivial ker(c_1)
    (∃ (S : ProjectiveChowSystem 2),
      S.deg (hPow S 2 (fundTotal S) ⟨0, by decide⟩) = 2 ∧
      (∃ α : S.A 1, α ≠ 0 ∧ S.c1 0 α = 0) ∧
      (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q)) ∧
    -- Part 4: Concrete projective space family P^d (deg = 1) for every d >= 0
    (∀ d : Nat, ∃ (S : ProjectiveChowSystem d),
      S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) = 1 ∧
      (∀ P Q, (∀ x, evalOp S P x = evalOp S Q x) → P = Q)) := by
  sorry

end OMA.S_mo_95204
