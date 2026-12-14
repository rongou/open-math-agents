import Mathlib.Algebra.Ring.Defs

/-!
# Zariski Descent and Reduction from Čech Nerves to Binary Cartesian Squares

Formalization of MathOverflow 445640 (*Proving Zariski descent*):
Why Zariski descent for a presheaf on affine schemes (equivalently, on the site of
distinguished opens $D(f) = \operatorname{Spec}(R[1/f])$ of a commutative ring $R$)
reduces from arbitrary finite Čech nerves to two generating conditions:
1. the empty covering of the empty scheme ($F(\emptyset)$ is terminal), and
2. cartesian (pullback / Mayer–Vietoris) squares for binary distinguished open covers
   $D(h) = D(hf) \cup D(hg)$.

We formalize:
- The poset of distinguished opens $D(g) \subseteq D(f)$ ($g \in \sqrt{(f)}$) and finite
  Zariski covers $D(h) \subseteq \bigcup_{i=1}^m D(f_i)$ ($h \in \sqrt{(f_1, \dots, f_m)}$).
- Inductive binary factorization of any finite Zariski cover of length $m + 1$ into a
  binary cover $\{u, v\}$ trivializing on $D(hu)$ and reducing to length $m$ on $D(hv)$.
- Exact 2-element Čech nerve collapse: for a binary cover $\{f, g\}$, Čech descent is
  equivalent to the pullback square condition.
- The main reduction theorem: for any commutative ring $R$ and any presheaf $F$ on the
  distinguished-open site of $\operatorname{Spec}(R)$, full finite Čech descent holds
  if and only if $F$ satisfies both the empty-cover condition and all binary pullback squares.
- Necessity of the empty-cover condition: for every commutative ring $R$, there exists a
  presheaf satisfying all binary pullback squares that fails the empty-cover condition and
  hence fails full Zariski descent.
- Concrete instantiation on the localization structure presheaf $D(f) \mapsto R[1/f]$:
  canonical localization maps, empty-open triviality, Mayer–Vietoris binary pullback
  squares, and full finite Čech descent.
-/

namespace OMA.S_mo_445640

/-- Sum of a finite list of elements in a commutative ring. -/
def listSum {R : Type} [CommRing R] : List R → R
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inclusion of distinguished opens $D(g) \subseteq D(f)$ in $\operatorname{Spec}(R)$,
expressed algebraically as $g \in \sqrt{(f)}$. -/
def DistLe {R : Type} [CommRing R] (g f : R) : Prop :=
  ∃ (k : ℕ) (c : R), g ^ k = c * f

/-- A finite family `fs` covers the distinguished open $D(h)$ in the Zariski topology,
expressed algebraically as $h \in \sqrt{(f_1, \dots, f_m)}$. -/
def IsZariskiCover {R : Type} [CommRing R] (h : R) (fs : List R) : Prop :=
  ∃ (k : ℕ) (cs : List R), cs.length = fs.length ∧ listSum (List.zipWith (· * ·) cs fs) = h ^ k

/-- A presheaf of types on the distinguished-open site of $\operatorname{Spec}(R)$. -/
structure ZariskiPresheaf (R : Type) [CommRing R] where
  sec : R → Type
  res : ∀ {g f : R}, DistLe g f → sec f → sec g
  res_id : ∀ (f : R) (h : DistLe f f) (x : sec f), res h x = x
  res_comp : ∀ {h g f : R} (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f) (x : sec f),
    res hg (res gf x) = res hf x

/-- A Čech descent datum for a presheaf `F` on a finite family `fs` over $D(h)$:
sections on each $D(h f_i)$ that agree on all pairwise overlaps $D(h f_i f_j)$. -/
def IsCechDatum {R : Type} [CommRing R] (F : ZariskiPresheaf R) (h : R) (fs : List R)
    (xs : ∀ i : Fin fs.length, F.sec (h * fs[i])) : Prop :=
  ∀ (i j : Fin fs.length)
    (hi : DistLe (h * (fs[i] * fs[j])) (h * fs[i]))
    (hj : DistLe (h * (fs[i] * fs[j])) (h * fs[j])),
    F.res hi (xs i) = F.res hj (xs j)

/-- The Čech descent condition (separation + gluing) for `F` on a single family `(h, fs)`. -/
def SatisfiesCechOn {R : Type} [CommRing R] (F : ZariskiPresheaf R) (h : R) (fs : List R) : Prop :=
  (∀ (x y : F.sec h),
    (∀ (i : Fin fs.length) (hi : DistLe (h * fs[i]) h), F.res hi x = F.res hi y) → x = y) ∧
  (∀ (xs : ∀ i : Fin fs.length, F.sec (h * fs[i])),
    IsCechDatum F h fs xs →
    ∃ x : F.sec h, ∀ (i : Fin fs.length) (hi : DistLe (h * fs[i]) h), F.res hi x = xs i)

/-- Full finite Čech descent on the distinguished-open site of $\operatorname{Spec}(R)$. -/
def SatisfiesCechDescent {R : Type} [CommRing R] (F : ZariskiPresheaf R) : Prop :=
  ∀ (h : R) (fs : List R), IsZariskiCover h fs → SatisfiesCechOn F h fs

/-- The binary pullback (Mayer–Vietoris / cartesian square) condition for `F` on
$D(h) = D(hf) \cup D(hg)$. -/
def IsBinaryPullbackSquare {R : Type} [CommRing R] (F : ZariskiPresheaf R) (h f g : R) : Prop :=
  (∀ (x y : F.sec h) (hf : DistLe (h * f) h) (hg : DistLe (h * g) h),
    F.res hf x = F.res hf y → F.res hg x = F.res hg y → x = y) ∧
  (∀ (xf : F.sec (h * f)) (xg : F.sec (h * g))
    (hfgf : DistLe (h * (f * g)) (h * f)) (hfgg : DistLe (h * (f * g)) (h * g)),
    F.res hfgf xf = F.res hfgg xg →
    ∃ x : F.sec h,
      (∀ (hf : DistLe (h * f) h), F.res hf x = xf) ∧
      (∀ (hg : DistLe (h * g) h), F.res hg x = xg))

/-- The empty-cover condition: on every empty distinguished open $D(h) = \emptyset$
($h$ nilpotent), $F(D(h))$ is a terminal (singleton) type. -/
def SatisfiesEmptyCover {R : Type} [CommRing R] (F : ZariskiPresheaf R) : Prop :=
  ∀ (h : R), (∃ k : ℕ, h ^ k = 0) → (∃ _ : F.sec h, True) ∧ (∀ x y : F.sec h, x = y)

/-- Binary Zariski descent: empty-cover condition plus binary pullback squares. -/
def SatisfiesBinaryZariskiDescent {R : Type} [CommRing R] (F : ZariskiPresheaf R) : Prop :=
  SatisfiesEmptyCover F ∧
  ∀ (h f g : R), IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g

/-- Equivalence relation defining the localization $R[1/f]$ as fractions $(a, m) \sim a / f^m$. -/
def RingLocRel (R : Type) [CommRing R] (f : R) (p q : R × ℕ) : Prop :=
  ∃ n : ℕ, f ^ n * (f ^ q.2 * p.1 - f ^ p.2 * q.1) = 0

/-- Concrete localization $R[1/f]$ of a commutative ring `R` at `f`. -/
def RingLoc (R : Type) [CommRing R] (f : R) : Type :=
  Quot (RingLocRel R f)

/-- Characterization of the canonical localization map $R[1/f] \to R[1/g]$ whenever
$g^k = c \cdot f$: it sends $a / f^m$ to $(c^m a) / g^{km}$. -/
def IsRingLocMap (R : Type) [CommRing R] (g f : R) (φ : RingLoc R f → RingLoc R g) : Prop :=
  ∀ (k : ℕ) (c : R), g ^ k = c * f → ∀ (a : R) (m : ℕ),
    φ (Quot.mk (RingLocRel R f) (a, m)) = Quot.mk (RingLocRel R g) (c ^ m * a, k * m)

/-- **Zariski Descent Reduction Theorem (MathOverflow 445640).**
For every commutative ring `R`:
1. (**Inductive binary factorization of Zariski covers**): Every finite Zariski cover
   $D(h) \subseteq D(f) \cup \bigcup_{i} D(f_i)$ admits $u, v \in R$ forming a binary cover
   of $D(h)$ such that $D(hu) \subseteq D(hf)$ and the remaining elements cover $D(hv)$.
2. (**2-element Čech nerve collapse**): For any presheaf $F$ and any $h, f, g \in R$,
   the 2-element Čech descent condition on $(h, [f, g])$ is equivalent to the binary
   pullback square condition.
3. (**Main reduction theorem**): For any presheaf $F$ on the distinguished-open site of
   $\operatorname{Spec}(R)$, full finite Čech descent holds if and only if $F$ satisfies
   the empty-cover condition and every binary Zariski cover yields a pullback square.
4. (**Necessity of the empty-cover condition**): There exists a presheaf $F$ on
   $\operatorname{Spec}(R)$ for which every binary Zariski cover yields a pullback square,
   yet $F$ fails the empty-cover condition and fails full finite Čech descent.
5. (**Concrete structure sheaf $\mathcal{O}_{\operatorname{Spec}(R)}$**): The concrete
   localizations `RingLoc R f` ($R[1/f]$) form a `ZariskiPresheaf R` with canonical
   localization maps satisfying `IsRingLocMap`, empty-open triviality, Mayer–Vietoris
   binary pullback squares, and full finite Čech descent. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ (h f : R) (fs : List R), IsZariskiCover h (f :: fs) →
        ∃ u v : R, IsZariskiCover h [u, v] ∧ DistLe (h * u) (h * f) ∧ IsZariskiCover (h * v) fs) ∧
      (∀ (F : ZariskiPresheaf R) (h f g : R),
        SatisfiesCechOn F h [f, g] ↔ IsBinaryPullbackSquare F h f g) ∧
      (∀ (F : ZariskiPresheaf R),
        SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F) ∧
      (∃ (F : ZariskiPresheaf R),
        (∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) ∧
        ¬ SatisfiesEmptyCover F ∧ ¬ SatisfiesCechDescent F) ∧
      (∃ (res : ∀ {g f : R}, DistLe g f → RingLoc R f → RingLoc R g)
         (res_id : ∀ (f : R) (h : DistLe f f) (x : RingLoc R f), res h x = x)
         (res_comp : ∀ {h g f : R} (hg : DistLe h g) (gf : DistLe g f) (hf : DistLe h f)
           (x : RingLoc R f), res hg (res gf x) = res hf x),
        let F : ZariskiPresheaf R := ⟨RingLoc R, res, res_id, res_comp⟩
        (∀ (g f : R) (hgf : DistLe g f), IsRingLocMap R g f (res hgf)) ∧
        SatisfiesBinaryZariskiDescent F ∧
        SatisfiesCechDescent F) := by
  sorry

end OMA.S_mo_445640
