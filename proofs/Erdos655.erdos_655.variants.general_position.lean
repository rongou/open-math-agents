import FormalConjectures.ErdosProblems.«655»

/-!
# A proportional gap in the general-position variant of Erdős 655

The polygon counterexample to the original question is excluded by the
no-four-concyclic hypothesis in this variant. The pointwise restriction
allows up to two points at each positive distance from a site.

The stability argument follows Pham, Tran and Shen (arXiv 2612.00068,
Lemma 2.6). The annulus and partial-motion strategy adapts Pham and
Shen (arXiv 2611.40303, Sections 3.2 and 3.4). The incidence step uses
the lines of Guth and Katz (arXiv 1011.4105). All estimates used in
the proof are established below.

Main intermediate results
* Nearby.GK.crossing_bound gives the polynomial crossing estimate.
* Nearby.DGap.Cloud.few_exceptional eliminates rich affine maps.
* Nearby.DGap.Cloud.superlinear proves the diffuse annulus result.
* Nearby.DGap.Regular.spread rules out finite atomic limits by rescaling twice.
* Nearby.DGap.gap applies these to nearly saturated pin multiplicities.
-/

section SourceDBase
/- # Planar data for distinct distances -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

abbrev Pair := ℂ × ℂ

/-- Pin multiplicities include the centre when the radius is zero. -/
def Pins (P : Finset ℂ) : Prop :=
  ∀ x ∈ P, ∀ r : ℝ, (P.filter (fun y => ‖y-x‖ = r)).card ≤ 2

/-- Three distinct points of P cannot satisfy one nontrivial
real-affine equation with complex values. -/
def General (P : Finset ℂ) : Prop :=
  ∀ S ⊆ P, 2 < S.card → ∀ a b c : ℂ, (∀ z ∈ S, a*z+b*conj z+c = 0) →
    a = 0 ∧ b = 0 ∧ c = 0

def SparseCircle (P : Finset ℂ) : Prop :=
  ∀ x : ℂ, ∀ r : ℝ, (P.filter (fun y => ‖y-x‖ = r)).card ≤ 3

structure Sites (P : Finset ℂ) : Prop where
  pins : Pins P
  general : General P
  sparse : SparseCircle P

/-- A real-affine map in complex coordinates. -/
structure Map2 where
  a : ℂ
  b : ℂ
  c : ℂ
  deriving DecidableEq

instance : CoeFun Map2 (fun _ => ℂ → ℂ) := ⟨fun f z => f.a*z+f.b*conj z+f.c⟩

namespace Map2

def graph (f : Map2) (P : Finset ℂ) : Finset ℂ := P.filter (fun z => f z ∈ P)

def atAnchor (f : Map2) (P : Finset ℂ) (o : Pair) : Finset ℂ :=
  P.filter (fun z => f z ∈ P ∧ ‖f z - o.2‖ = ‖z-o.1‖)

theorem graph_sub (f : Map2) (P : Finset ℂ) : f.graph P ⊆ P := filter_subset _ _

theorem anchor_sub (f : Map2) (P : Finset ℂ) (o : Pair) : f.atAnchor P o ⊆ f.graph P := by
  intro z hz
  obtain ⟨h,h',-⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h,h'⟩

theorem apply_eq (f : Map2) (z : ℂ) : f z = f.a*z+f.b*conj z+f.c := rfl

end Map2

/-- Pairs lying on an affine map which preserves distances to specified
anchors on a large set of points. -/
def covered (P : Finset ℂ) (m : ℕ) (x : Pair) : Prop :=
  ∃ (f : Map2) (o : Pair), m < (f.atAnchor P o).card ∧ f x.1 = x.2

def exceptional (P : Finset ℂ) (m : ℕ) : Finset Pair :=
  (P ×ˢ P).filter (covered P m)

def equalLengths (x y : Pair) : Prop := ‖x.1 - y.1‖ = ‖x.2 - y.2‖

theorem equalLengths.reverse {x y : Pair} (h : equalLengths x y) : equalLengths y x := by
  unfold equalLengths
  rwa [norm_sub_rev y.1, norm_sub_rev y.2]

variable {P : Finset ℂ}

theorem pins_fiber (hP : Pins P) {o : Pair} (ho : o ∈ P ×ˢ P)
    {α : Type*} (S : Finset α) (f : α → Pair)
    (hi : Set.InjOn f (S : Set α)) (hm : ∀ t ∈ S, f t ∈ P ×ˢ P)
    (he : ∀ t ∈ S, equalLengths (f t) o) :
    S.card ≤ 2 * (S.image (fun t => (f t).1)).card := by
  apply card_le_mul_card_image
  intro z _
  refine (card_le_card_of_injOn (fun t => (f t).2) ?_ ?_).trans
    (hP o.2 (mem_product.mp ho).2 ‖z-o.1‖)
  · intro t ht
    obtain ⟨ht',he'⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_product.mp (hm t ht')).2, ?_⟩
    rw [← he']
    exact (he t ht').symm
  · intro t ht s hs hh
    obtain ⟨ht',he'⟩ := mem_filter.mp ht
    obtain ⟨hs',he''⟩ := mem_filter.mp hs
    exact hi ht' hs' (Prod.ext (he'.trans he''.symm) hh)

theorem of_affine_family (hP : Pins P) {o : Pair} (ho : o ∈ P ×ˢ P)
    {α : Type*} {S : Finset α} {f : α → Pair}
    (hi : Set.InjOn f (S : Set α)) (hm : ∀ t ∈ S, f t ∈ P ×ˢ P)
    (he : ∀ t ∈ S, equalLengths (f t) o) (A : Map2)
    (ha : ∀ t ∈ S, A (f t).1 = (f t).2)
    {m : ℕ} (hs : 2*m < S.card) : ∀ t ∈ S, covered P m (f t) := by
  have hn := pins_fiber hP ho S f hi hm he
  have hsub : S.image (fun t => (f t).1) ⊆ A.atAnchor P o := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_product.mp (hm _ ht)
    refine mem_filter.mpr ⟨h1,?_⟩
    rw [ha t ht]
    exact ⟨h2,(he _ ht).symm⟩
  have hsize := card_le_card hsub
  exact fun t ht => ⟨A,o,by omega,ha _ ht⟩

end Nearby.DGap

end
end SourceDBase

section SourceGKBase
/- # Polynomial identities on intersecting lines in real three-space -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

abbrev V := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Uni := Polynomial ℝ

def d (v : V) : Derivation ℝ Poly Poly :=
  MvPolynomial.mkDerivation ℝ (fun i => C (v i))

@[simp] theorem d_X (v : V) (i : Fin 3) : d v (X i) = C (v i) :=
  MvPolynomial.mkDerivation_X _ _ _

@[simp] theorem d_C (v : V) (r : ℝ) : d v (C r) = 0 :=
  (d v).map_algebraMap r

theorem d_mul (v : V) (p q : Poly) : d v (p*q) = d v p * q + p * d v q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

@[simp] theorem d_nat (v : V) (n : ℕ) : d v n = 0 := by
  simpa only [map_natCast] using d_C v (n : ℝ)

theorem d_swap (v w : V) (p : Poly) : d v (d w p) = d w (d v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [d_mul, map_add, d_X, d_C, hp]; ring

theorem d_add (v w : V) (p : Poly) : d (v+w) p = d v p + d w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp => simp only [d_mul, d_X, hp, Pi.add_apply, map_add]; ring

theorem d_smul (a : ℝ) (v : V) (p : Poly) : d (a • v) p = C a * d v p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp => simp only [d_mul, d_X, hp, Pi.smul_apply, smul_eq_mul, map_mul]; ring

/-- A total degree bound carried by the construction of the polynomial. -/
inductive Bound : Poly → ℕ → Prop
  | const (a : ℝ) : Bound (C a) 0
  | coord (i : Fin 3) : Bound (X i) 1
  | add {p q : Poly} {k : ℕ} : Bound p k → Bound q k → Bound (p+q) k
  | mul {p q : Poly} {k l : ℕ} : Bound p k → Bound q l → Bound (p*q) (k+l)
  | mono {p : Poly} {k l : ℕ} : Bound p k → k ≤ l → Bound p l

variable {p q : Poly} {k l : ℕ}

theorem Bound.zero (k : ℕ) : Bound 0 k := by
  simpa using (Bound.const 0).mono (Nat.zero_le k)

theorem Bound.scale (hp : Bound p k) (a : ℝ) : Bound (C a * p) k := by
  simpa only [zero_add] using (Bound.const a).mul hp

theorem Bound.nmul (hp : Bound p k) (n : ℕ) : Bound ((n : Poly) * p) k := by
  simpa only [map_natCast] using hp.scale (n : ℝ)

theorem Bound.neg (hp : Bound p k) : Bound (-p) k := by
  simpa using hp.scale (-1)

theorem Bound.sub (hp : Bound p k) (hq : Bound q k) : Bound (p-q) k := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Bound.zero_degree (hp : Bound p 0) : ∃ a : ℝ, p = C a := by
  suffices ∀ {q : Poly} {k : ℕ}, Bound q k → k = 0 → ∃ a : ℝ, q = C a from this hp rfl
  intro q k h
  induction h with
  | const a => exact fun _ => ⟨a,rfl⟩
  | coord i => simp
  | add _ _ h₁ h₂ =>
    intro he
    obtain ⟨a, rfl⟩ := h₁ he
    obtain ⟨b, rfl⟩ := h₂ he
    exact ⟨a+b, (map_add _ _ _).symm⟩
  | mul _ _ h₁ h₂ =>
    intro he
    obtain ⟨a, rfl⟩ := h₁ (by omega)
    obtain ⟨b, rfl⟩ := h₂ (by omega)
    exact ⟨a*b, (map_mul _ _ _).symm⟩
  | mono _ _ h => exact fun _ => h (by omega)

theorem Bound.deriv (v : V) (hp : Bound p k) : Bound (d v p) (k-1) := by
  induction hp with
  | const a => rw [d_C]; exact .zero _
  | coord i => rw [d_X]; exact .const _
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | @mul p q k l hp hq h₁ h₂ =>
    rw [d_mul]
    apply Bound.add
    · by_cases he : k = 0
      · subst k
        obtain ⟨a,rfl⟩ := hp.zero_degree
        rw [d_C, zero_mul]
        exact .zero _
      exact (h₁.mul hq).mono (by omega)
    · by_cases he : l = 0
      · subst l
        obtain ⟨a,rfl⟩ := hq.zero_degree
        rw [d_C, mul_zero]
        exact .zero _
      exact (hp.mul h₂).mono (by omega)
  | mono _ _ h => exact h.mono (by omega)

theorem Bound.diff (hp : Bound p k) (v : V) : Bound (d v p) k :=
  (hp.deriv _).mono (Nat.sub_le ..)

def along (o v : V) : Poly →ₐ[ℝ] Uni :=
  MvPolynomial.aeval (fun i => Polynomial.C (o i) + Polynomial.X * Polynomial.C (v i))

@[simp] theorem along_X (o v : V) (i : Fin 3) :
    along o v (X i) = Polynomial.C (o i) + Polynomial.X * Polynomial.C (v i) :=
  MvPolynomial.aeval_X _ _

@[simp] theorem along_C (o v : V) (a : ℝ) : along o v (C a) = Polynomial.C a :=
  MvPolynomial.aeval_C _ _

theorem Bound.along_le (hp : Bound p k) (o v : V) : (along o v p).natDegree ≤ k := by
  induction hp with
  | const a => simp
  | coord i =>
    rw [along_X]
    exact Polynomial.natDegree_add_le_of_degree_le
      (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact Polynomial.natDegree_add_le_of_degree_le h₁ h₂
  | mul _ _ h₁ h₂ =>
    rw [map_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)
  | mono _ h h' => exact h'.trans h

theorem eval_along (o v : V) (p : Poly) (t : ℝ) :
    (along o v p).eval t = eval (o+t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]; exact Or.inl (mul_comm _ _)

theorem along_d (o v : V) (p : Poly) :
    along o v (d v p) = Polynomial.derivative (along o v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, Polynomial.derivative_mul]; ring

theorem along_zero {o v : V} : along o v p = 0 ↔ ∀ t : ℝ, eval (o+t • v) p = 0 := by
  simp only [← eval_along]
  exact ⟨fun h t => by rw [h]; simp, fun h => Polynomial.funext (fun t => by simp [h])⟩

theorem along_zero_d {o v : V} (h : along o v p = 0) : along o v (d v p) = 0 := by
  rw [along_d, h, map_zero]

theorem eval_at_start {o v : V} (h : along o v p = 0) : eval o p = 0 := by
  simpa using along_zero.mp h 0

theorem along_shift {o v : V} (h : along o v p = 0) (t : ℝ) :
    along (o+t • v) v p = 0 := by
  apply along_zero.mpr
  intro u
  rw [add_assoc, ← add_smul]
  exact along_zero.mp h _

theorem along_reverse {o v : V} (h : along o v p = 0) (a : ℝ) :
    along o (a • v) p = 0 := by
  apply along_zero.mpr
  intro u
  rw [smul_smul]
  exact along_zero.mp h _

end Nearby.GK

end
end SourceGKBase

section SourceGKJet
/- # Implicit derivatives with polynomial numerators -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

/-- The surface equation and a preferred direction transverse to its tangent plane. -/
structure Chart where
  F : Poly
  vert : V

namespace Chart

variable (J : Chart)

/-- Vertical derivative. The implicit graph is used where this is nonzero. -/
def H : Poly := d J.vert J.F

def tang (v : V) (p : Poly) : Poly :=
  J.H * d v p - d v J.F * d J.vert p

/-- If the rational function is p / H^k, its derivative along the implicit
graph in direction v has numerator step v k p and denominator H^(k+2). -/
def step (v : V) (k : ℕ) (p : Poly) : Poly :=
  J.H * J.tang v p - (k : Poly) * J.tang v J.H * p

theorem tang_add (v : V) (p q : Poly) :
    J.tang v (p + q) = J.tang v p + J.tang v q := by
  simp only [tang, map_add]; ring

theorem tang_sub (v : V) (p q : Poly) :
    J.tang v (p - q) = J.tang v p - J.tang v q := by
  simp only [tang, map_sub]; ring

theorem tang_mul (v : V) (p q : Poly) :
    J.tang v (p * q) = J.tang v p * q + p * J.tang v q := by
  simp only [tang, d_mul]; ring

theorem tang_nat (v : V) (k : ℕ) : J.tang v k = 0 := by
  simp only [tang, d_nat, mul_zero, sub_zero]

theorem tang_comm (v w : V) (p : Poly) :
    J.H * (J.tang v (J.tang w p) - J.tang w (J.tang v p)) =
      J.tang v J.H * J.tang w p - J.tang w J.H * J.tang v p := by
  simp only [tang, H, map_sub, d_mul, d_swap w v, d_swap J.vert v, d_swap J.vert w]
  ring

theorem step_comm (v w : V) (k : ℕ) (p : Poly) :
    J.step v (k+2) (J.step w k p) = J.step w (k+2) (J.step v k p) := by
  simp only [step, tang_sub, tang_mul, tang_nat, Nat.cast_add, Nat.cast_ofNat]
  linear_combination J.H * J.tang_comm v w p - (k : Poly) * p * J.tang_comm v w J.H

theorem step_add (v : V) (k : ℕ) (p q : Poly) :
    J.step v k (p + q) = J.step v k p + J.step v k q := by
  simp only [step, tang_add]; ring

theorem step_sub (v : V) (k : ℕ) (p q : Poly) :
    J.step v k (p - q) = J.step v k p - J.step v k q := by
  simp only [step, tang_sub]; ring

theorem step_mul (v : V) (k l : ℕ) (p q : Poly) :
    J.step v (k+l) (p * q) = J.step v k p * q + p * J.step v l q := by
  simp only [step, tang_mul, Nat.cast_add]; ring

theorem step_scale (v : V) (k : ℕ) (a : ℝ) (p : Poly) :
    J.step v k (C a * p) = C a * J.step v k p := by
  simp only [step, tang, d_mul, d_C]; ring

theorem step_nat (v : V) (k : ℕ) (n : ℕ) (p : Poly) :
    J.step v k ((n : Poly) * p) = (n : Poly) * J.step v k p := by
  simp only [step, tang, d_mul, d_nat]; ring

theorem step_dir_add (v w : V) (k : ℕ) (p : Poly) :
    J.step (v+w) k p = J.step v k p + J.step w k p := by
  simp only [step, tang, d_add]; ring

theorem step_dir_scale (v : V) (a : ℝ) (k : ℕ) (p : Poly) :
    J.step (a • v) k p = C a * J.step v k p := by
  simp only [step, tang, d_smul]; ring

theorem step_vert (k : ℕ) (p : Poly) : J.step J.vert k p = 0 := by
  simp only [step, tang, H]; ring

theorem step_self : ∀ (v : V), J.step v 1 J.H = 0 := by
  intro v
  simp only [step, Nat.cast_one]; ring

theorem step_zero (v : V) (k : ℕ) : J.step v k 0 = 0 := by
  simp only [step, tang, map_zero]; ring

theorem step_neg (v : V) (k : ℕ) (p : Poly) : J.step v k (-p) = -J.step v k p := by
  simpa only [zero_sub, step_zero] using J.step_sub v k 0 p

/-- Derivatives of the graph height of orders one, two, three. -/
def first (v : V) : Poly := -d v J.F

def snd (v w : V) : Poly := J.step v 1 (J.first w)

def third (u v w : V) : Poly := J.step u 3 (J.snd v w)

theorem snd_swap (v w : V) : J.snd v w = J.snd w v := by
  simp only [snd, step, first, tang, H, map_neg, Nat.cast_one, d_swap w v,
    d_swap J.vert v, d_swap J.vert w]
  ring

theorem third_swap (u v w : V) : J.third u v w = J.third v u w :=
  J.step_comm u v 1 _

theorem third_last (u v w : V) : J.third u v w = J.third u w v := by
  rw [third, J.snd_swap v w]; rfl

variable {D k : ℕ} {p : Poly} {o u v : V}

theorem H_bound (hF : Bound J.F D) : Bound J.H D := hF.diff _

theorem first_bound (hF : Bound J.F D) (v : V) :
    Bound (J.first v) (1*D) := by
  rw [one_mul]; exact (hF.diff v).neg

theorem tang_bound (hF : Bound J.F D) (v : V) (hp : Bound p k) :
    Bound (J.tang v p) (D+k) :=
  ((J.H_bound hF).mul (hp.diff v)).sub ((hF.diff v).mul (hp.diff _))

theorem step_bound (hF : Bound J.F D) (v : V) (hp : Bound p (k*D)) :
    Bound (J.step v k p) ((k+2)*D) := by
  apply Bound.sub
  · exact ((J.H_bound hF).mul (J.tang_bound hF v hp)).mono (by nlinarith)
  · exact (((J.tang_bound hF v (J.H_bound hF)).nmul k).mul hp).mono (by nlinarith)

theorem snd_bound (hF : Bound J.F D) (v w : V) : Bound (J.snd v w) (3*D) :=
  J.step_bound hF v (J.first_bound hF w)

theorem third_bound (hF : Bound J.F D) (u v w : V) : Bound (J.third u v w) (5*D) :=
  J.step_bound hF u (J.snd_bound hF v w)

theorem first_vert : J.first J.vert = -J.H := rfl

theorem first_add (u v : V) : J.first (u+v) = J.first u + J.first v := by
  simp only [first, d_add]; ring

theorem first_scale (u : V) (a : ℝ) : J.first (a • u) = C a * J.first u := by
  simp only [first, d_smul]; ring

theorem snd_add (u v w : V) : J.snd (u+v) w = J.snd u w + J.snd v w :=
  J.step_dir_add _ _ _ _

theorem snd_scale (u w : V) (a : ℝ) : J.snd (a • u) w = C a * J.snd u w :=
  J.step_dir_scale _ _ _ _

theorem snd_vert (w : V) : J.snd J.vert w = 0 := J.step_vert _ _

theorem third_add (u v w x : V) : J.third (u+v) w x = J.third u w x + J.third v w x :=
  J.step_dir_add _ _ _ _

theorem third_scale (u w x : V) (a : ℝ) : J.third (a • u) w x = C a * J.third u w x :=
  J.step_dir_scale _ _ _ _

theorem third_vert (v w : V) : J.third J.vert v w = 0 := J.step_vert _ _

theorem along_step_eq (h : along o v J.F = 0) (k : ℕ) (p : Poly) :
    along o v (J.step v k p) = (along o v J.H)^2 * Polynomial.derivative (along o v p)
      - (k : Uni) * along o v J.H * Polynomial.derivative (along o v J.H) * along o v p := by
  simp only [step, tang, map_sub, map_mul, map_natCast, along_zero_d h, along_d]
  ring

theorem along_step (h : along o v J.F = 0) (k : ℕ) (hp : along o v p = 0) :
    along o v (J.step v k p) = 0 := by
  rw [J.along_step_eq h, hp, map_zero]; ring

theorem along_first (h : along o v J.F = 0) : along o v (J.first v) = 0 := by
  rw [first, map_neg, along_zero_d h, neg_zero]

theorem along_snd (h : along o v J.F = 0) : along o v (J.snd v v) = 0 :=
  J.along_step h 1 (J.along_first h)

theorem along_third (h : along o v J.F = 0) : along o v (J.third v v v) = 0 :=
  J.along_step h 3 (J.along_snd h)

end Chart
end Nearby.GK

end
end SourceGKJet

section SourceGKFlex
/- # A polynomial identity along a line with many crossings -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

def Spans (u v w : V) : Prop :=
  ∀ x : V, ∃ a b c : ℝ, x = a • u + b • v + c • w

/-- Two selected supporting lines at the base point, with different directions. -/
def Cross (F : Poly) (x v w : V) : Prop :=
  along x w F = 0 ∧ ∀ a : ℝ, w ≠ a • v

/-- Enough crossing points for interpolation. -/
def Busy (F : Poly) (D : ℕ) (o v : V) : Prop :=
  along o v F = 0 ∧ ∀ p : Poly, Bound p (12*D) →
    (∀ (t : ℝ) (w : V), Cross F (o + t • v) v w → eval (o + t • v) p = 0) →
      along o v p = 0

namespace Chart

variable (J : Chart)

/-- Along the line in direction w, impose third-order contact in the other
asymptotic direction, using v as the second coordinate direction. -/
def flex (v w : V) : Poly :=
  4 * (J.third v v v * J.snd v w * J.snd v w)
    - 6 * (J.snd v v * J.third w v v * J.snd v w)
    + 3 * (J.snd v v * J.snd v v * J.third w w v)

theorem flex_bound {D : ℕ} (h : Bound J.F D) (v w : V) :
    Bound (J.flex v w) (11*D) := by
  apply Bound.add
  · apply Bound.sub
    · simpa only [Nat.cast_ofNat] using
        ((((J.third_bound h v v v).mul (J.snd_bound h v w)).mul
          (J.snd_bound h v w)).nmul 4).mono (show 5*D + 3*D + 3*D ≤ 11*D by omega)
    · simpa only [Nat.cast_ofNat] using
        ((((J.snd_bound h v v).mul (J.third_bound h w v v)).mul
          (J.snd_bound h v w)).nmul 6).mono (show 3*D + 5*D + 3*D ≤ 11*D by omega)
  · simpa only [Nat.cast_ofNat] using
      ((((J.snd_bound h v v).mul (J.snd_bound h v v)).mul
        (J.third_bound h w w v)).nmul 3).mono (show 3*D + 3*D + 5*D ≤ 11*D by omega)

theorem snd_mix (v w : V) (a b c : ℝ) :
    J.snd (a • v + b • w + c • J.vert) (a • v + b • w + c • J.vert) =
      C a ^ 2 * J.snd v v + 2 * C a * C b * J.snd v w + C b ^ 2 * J.snd w w := by
  simp only [snd_add, snd_scale, snd_vert]
  rw [J.snd_swap v (_+_), J.snd_swap w (_+_)]
  simp only [snd_add, snd_scale, snd_vert, J.snd_swap w v]
  ring

theorem third_mix (v w : V) (a b c : ℝ) :
    J.third (a • v + b • w + c • J.vert) (a • v + b • w + c • J.vert)
      (a • v + b • w + c • J.vert) =
      C a ^ 3 * J.third v v v + 3 * C a ^ 2 * C b * J.third w v v +
      3 * C a * C b ^ 2 * J.third w w v + C b ^ 3 * J.third w w w := by
  simp only [third_add, third_scale, third_vert]
  rw [J.third_swap v (_+_), J.third_swap w (_+_)]
  simp only [third_add, third_scale, third_vert]
  have h (u z : V) :
      J.third u z (a • v + b • w + c • J.vert) =
        C a * J.third v u z + C b * J.third w u z := by
    rw [J.third_last u z _, J.third_swap u (_+_)]
    simp only [third_add, third_scale, third_vert]
    ring
  simp only [h, J.third_swap v w, J.third_last w v w, J.third_last v v w]
  ring

theorem eval_flex {x v w z : V} (hs : Spans v w J.vert) (hh : eval x J.H ≠ 0)
    (hw : along x w J.F = 0) (hz : Cross J.F x w z) :
    eval x (J.flex v w) = 0 := by
  obtain ⟨a,b,c,he⟩ := hs z
  obtain ⟨h0,hne⟩ := hz
  have ha : a ≠ 0 := by
    rintro rfl
    have H := eval_at_start (J.along_first h0)
    rw [he, zero_smul, zero_add, J.first_add, J.first_scale, J.first_scale,
      J.first_vert, map_add, map_mul, map_mul, map_neg, eval_C, eval_C,
      eval_at_start (J.along_first hw), mul_zero, zero_add] at H
    have hc := (mul_eq_zero.mp H).resolve_right (neg_ne_zero.mpr hh)
    exact hne b (by rw [he, hc]; simp)
  have H2 := eval_at_start (J.along_snd h0)
  have H3 := eval_at_start (J.along_third h0)
  rw [he, J.snd_mix] at H2
  rw [he, J.third_mix] at H3
  simp only [map_add, map_mul, map_pow, map_ofNat, eval_C,
    eval_at_start (J.along_snd hw), eval_at_start (J.along_third hw),
    mul_zero, add_zero] at H2 H3
  have h2 : a * eval x (J.snd v v) + 2*b * eval x (J.snd v w) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination H2
  have h3 : a^2 * eval x (J.third v v v) + 3*a*b * eval x (J.third w v v) +
      3*b^2 * eval x (J.third w w v) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination H3
  simp only [flex, map_add, map_sub, map_mul, map_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination
    4 * (eval x (J.snd v w))^2 * h3 +
    (-6 * a * eval x (J.third w v v) * eval x (J.snd v w)
      + 3 * (a * eval x (J.snd v v) - 2*b * eval x (J.snd v w)) *
        eval x (J.third w w v)) * h2

theorem flex_zero {D : ℕ} (hF : Bound J.F D) {o v w : V}
    (hs : Spans v w J.vert) (hh : eval o J.H ≠ 0)
    (hb : Busy J.F D o w) : along o w (J.flex v w) = 0 := by
  have he : along o w (J.H * J.flex v w) = 0 := by
    refine hb.2 _ (((J.H_bound hF).mul (J.flex_bound hF v w)).mono (by omega)) ?_
    intro t z hz
    rw [map_mul]
    by_cases h : eval (o+t • w) J.H = 0
    · exact mul_eq_zero_of_left h _
    rw [J.eval_flex hs h (along_shift hb.1 t) hz, mul_zero]
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (fun h => hh (eval_at_start h))

end Chart
end Nearby.GK

end
end SourceGKFlex

section SourceGKFlexJet
/- # Derivatives of the crossing identity -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

namespace Chart

variable (J : Chart)

/-- Convenience rule for evaluating a weighted derivative at a zero of a factor. -/
theorem one_at {x : V} (w : V) {p : Poly} (k l : ℕ) (q : Poly) (h : eval x p = 0) :
    eval x (J.step w (k+l) (p*q)) = eval x (J.step w k p) * eval x q := by
  rw [J.step_mul, map_add, map_mul, map_mul, h]; ring

theorem two_at {x : V} (w : V) {p : Poly} (k l : ℕ) (q : Poly)
    (h : eval x p = 0) (h' : eval x (J.step w k p) = 0) :
    eval x (J.step w (k+l+2) (J.step w (k+l) (p*q))) =
      eval x (J.step w (k+2) (J.step w k p)) * eval x q := by
  rw [J.step_mul, J.step_add, map_add]
  conv_lhs =>
    lhs
    rw [show k+l+2 = k+2+l by omega, J.one_at w (k+2) l q h']
  rw [show k+l+2 = k+(l+2) by omega, J.one_at w k (l+2) _ h, h']
  ring

theorem step_num (w : V) (k : ℕ) (n : ℕ) [n.AtLeastTwo] (p : Poly) :
    J.step w k ((ofNat(n) : Poly) * p) = (ofNat(n) : Poly) * J.step w k p := by
  simpa only [Nat.cast_ofNat] using J.step_nat w k (ofNat(n) : ℕ) p

theorem flex_abbrev (v w : V) :
    J.flex v w =
      4 * (J.third v v v * (J.snd v w * J.snd v w))
      - 6 * (J.snd v v * (J.third w v v * J.snd v w))
      + 3 * (J.snd v v * (J.snd v v * J.third w w v)) := by
  simp only [flex, mul_assoc]

theorem flex_first {o v w : V} (hv : along o v J.F = 0) (hw : along o w J.F = 0)
    (e : along o w (J.flex v w) = 0) (hn : eval o (J.snd v w) ≠ 0) :
    2 * eval o (J.step w 5 (J.third v v v)) * eval o (J.snd v w) =
      3 * (eval o (J.third w v v))^2 := by
  have he := eval_at_start (J.along_step hw 11 e)
  have h2 := eval_at_start (J.along_snd hv)
  have h3 := eval_at_start (J.along_third hv)
  simp only [J.flex_abbrev, J.step_add, J.step_sub, J.step_num, map_add, map_sub,
    map_mul, map_ofNat] at he
  rw [J.one_at w 5 6 _ h3, J.one_at w 3 8 _ h2, J.one_at w 3 8 _ h2] at he
  simp only [map_mul, h2, show J.step w 3 (J.snd v v) = J.third w v v from rfl] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hn)
  linear_combination he

theorem flex_second {o v w : V} (hv : along o v J.F = 0) (hw : along o w J.F = 0)
    (e : along o w (J.flex v w) = 0) (hn : eval o (J.snd v w) ≠ 0)
    (hv2 : eval o (J.third w v v) = 0) :
    eval o (J.step w 7 (J.step w 5 (J.third v v v))) = 0 := by
  have he := eval_at_start (J.along_step hw 13 (J.along_step hw 11 e))
  have h2 := eval_at_start (J.along_snd hv)
  have h3 := eval_at_start (J.along_third hv)
  have h4 : eval o (J.step w 5 (J.third v v v)) = 0 := by
    have H := J.flex_first hv hw e hn
    rw [hv2, zero_pow (by decide : 2 ≠ 0), mul_zero] at H
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hn)).resolve_left (by norm_num)
  simp only [J.flex_abbrev, J.step_add, J.step_sub, J.step_num, map_add, map_sub,
    map_mul, map_ofNat] at he
  rw [J.two_at w 5 6 _ h3 h4, J.two_at w 3 8 _ h2 hv2, J.two_at w 3 8 _ h2 hv2] at he
  simp only [map_mul, h2, hv2] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (mul_ne_zero hn hn))
  linear_combination he

/-- Numerator of the Schwarzian equation. -/
def schwarz (v u : V) : Poly :=
  2 * (J.step v 5 (J.third v v u) * J.snd v u) - 3 * (J.third v v u * J.third v v u)

/-- Numerator of the third derivative of the transverse second derivative. -/
def bend (v u : V) : Poly := J.step v 7 (J.step v 5 (J.third v u u))

theorem schwarz_bound {D : ℕ} (h : Bound J.F D) (v u : V) :
    Bound (J.schwarz v u) (10*D) := by
  apply Bound.sub
  · simpa only [Nat.cast_ofNat] using
      (((J.step_bound h v (J.third_bound h v v u)).mul
        (J.snd_bound h v u)).nmul 2).mono (show (5+2)*D+3*D ≤ 10*D by omega)
  · simpa only [Nat.cast_ofNat] using
      (((J.third_bound h v v u).mul (J.third_bound h v v u)).nmul 3).mono
        (show 5*D + 5*D ≤ 10*D by omega)

theorem bend_bound {D : ℕ} (h : Bound J.F D) (v u : V) :
    Bound (J.bend v u) (9*D) :=
  J.step_bound h v (J.step_bound h v (J.third_bound h v u u))

theorem four_swap (w v u : V) :
    J.step w 5 (J.third v v u) = J.step v 5 (J.third v w u) := by
  rw [third, J.step_comm w v 3, J.third_swap v w u]
  rfl

theorem four_order (u v : V) :
    J.step u 5 (J.third v v v) = J.step v 5 (J.third v v u) := by
  rw [J.four_swap, J.third_last v u v]

theorem five_order (u v : V) :
    J.step u 7 (J.step u 5 (J.third v v v)) = J.bend v u := by
  rw [J.four_order, J.step_comm u v 5, J.four_swap]; rfl

variable {o v w u : V} {a b : ℝ}

theorem mixed_snd_at (hv : along o v J.F = 0) (he : w = u + a • v + b • J.vert) :
    eval o (J.snd v w) = eval o (J.snd v u) := by
  rw [J.snd_swap v w, he]
  simp only [snd_add, snd_scale, snd_vert, map_add, map_mul,
    eval_at_start (J.along_snd hv), J.snd_swap u v, mul_zero, add_zero]

theorem mixed_third_at (hv : along o v J.F = 0) (he : w = u + a • v + b • J.vert) :
    eval o (J.third w v v) = eval o (J.third v v u) := by
  rw [he]
  simp only [third_add, third_scale, third_vert, map_add, map_mul,
    eval_at_start (J.along_third hv), J.third_swap u v, J.third_last v u v, mul_zero, add_zero]

theorem mixed_four_at (hv : along o v J.F = 0) (he : w = u + a • v + b • J.vert) :
    eval o (J.step w 5 (J.third v v v)) = eval o (J.step v 5 (J.third v v u)) := by
  rw [he]
  simp only [step_dir_add, step_dir_scale, step_vert, map_add, map_mul,
    eval_at_start (J.along_step hv 5 (J.along_third hv)), J.four_order u v, mul_zero, add_zero]

theorem mixed_five_at (hv : along o v J.F = 0) (he : w = u + a • v + b • J.vert)
    (ht : along o v (J.third v v u) = 0) :
    eval o (J.step w 7 (J.step w 5 (J.third v v v))) = eval o (J.bend v u) := by
  have h4 := J.along_step hv 5 (J.along_third hv)
  have he1 : eval o (J.step v 7 (J.step u 5 (J.third v v v))) = 0 := by
    rw [J.four_order]
    exact eval_at_start (J.along_step hv 7 (J.along_step hv 5 ht))
  have he2 : eval o (J.step u 7 (J.step v 5 (J.third v v v))) = 0 := by
    rw [J.step_comm u v 5]
    exact he1
  rw [he]
  simp only [step_dir_add, step_dir_scale, step_vert, step_add, step_scale,
    map_add, map_mul, eval_at_start (J.along_step hv 7 h4), he1, he2,
    J.five_order u v, mul_zero, add_zero]

theorem schwarz_crossing {D : ℕ} (hF : Bound J.F D) (hv : along o v J.F = 0)
    (hb : Busy J.F D o w) (hs : Spans v w J.vert) (he : w = u + a • v + b • J.vert)
    (hh : eval o J.H ≠ 0) (hn : eval o (J.snd v u) ≠ 0) :
    eval o (J.schwarz v u) = 0 := by
  have h := J.flex_first hv hb.1 (J.flex_zero hF hs hh hb)
    ((J.mixed_snd_at hv he).trans_ne hn)
  rw [J.mixed_four_at hv he, J.mixed_snd_at hv he, J.mixed_third_at hv he] at h
  simp only [schwarz, map_sub, map_mul, map_ofNat]
  linear_combination h

theorem bend_crossing {D : ℕ} (hF : Bound J.F D) (hv : along o v J.F = 0)
    (hb : Busy J.F D o w) (hs : Spans v w J.vert) (he : w = u + a • v + b • J.vert)
    (hh : eval o J.H ≠ 0) (hn : eval o (J.snd v u) ≠ 0)
    (ht : along o v (J.third v v u) = 0) :
    eval o (J.bend v u) = 0 := by
  rw [← J.mixed_five_at hv he ht]
  exact J.flex_second hv hb.1 (J.flex_zero hF hs hh hb)
    ((J.mixed_snd_at hv he).trans_ne hn)
    ((J.mixed_third_at hv he).trans (eval_at_start ht))

end Chart
end Nearby.GK

end
end SourceGKFlexJet

section SourceGKRat
/- # Rational differential equations along a line -/

open Polynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

variable {p q H : Uni}

theorem ratio_constant (hq : q ≠ 0) (e : derivative p * q - p * derivative q = 0) :
    ∃ c : ℝ, p = C c * q := by
  let g := gcd p q
  let u := p/g
  let v := q/g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  have h₁ : g*u = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have h₂ : g*v = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  have hm : IsCoprime u v := isCoprime_div_gcd_div_gcd hq
  have hw : u.wronskian v = 0 := by
    rw [← h₁, ← h₂, derivative_mul, derivative_mul] at e
    unfold Polynomial.wronskian
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    linear_combination -e
  obtain ⟨hu,hv⟩ := hm.wronskian_eq_zero_iff.mp hw
  have hU := Polynomial.eq_C_of_derivative_eq_zero hu
  have hV := Polynomial.eq_C_of_derivative_eq_zero hv
  have hn : v.coeff 0 ≠ 0 := by
    intro h
    apply hq
    rw [← h₂,hV,h,map_zero,mul_zero]
  refine ⟨u.coeff 0 / v.coeff 0, ?_⟩
  rw [← h₁, ← h₂]
  conv_lhs => rw [hU]
  conv_rhs => rhs; rw [hV]
  rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hn]

/-- Numerator for the derivative of p / H^k, with denominator H^(k+2). -/
def dd (H : Uni) (k : ℕ) (p : Uni) : Uni :=
  H^2 * derivative p - (k : Uni) * H * derivative H * p

theorem dd_sub (H : Uni) (k : ℕ) (p q : Uni) :
    dd H k (p-q) = dd H k p - dd H k q := by
  simp only [dd, map_sub]; ring

theorem dd_pow (H : Uni) (k : ℕ) (p : Uni) :
    dd H k (p*H^k) = derivative p * H^(k+2) := by
  cases k with
  | zero => simp [dd, mul_comm]
  | succ k =>
    rw [dd, derivative_mul, derivative_pow, Nat.add_sub_cancel, map_natCast, pow_succ H k]
    ring

theorem dd_constant (hH : H ≠ 0) {k : ℕ} (e : dd H k p = 0) :
    ∃ c : ℝ, p = C c * H^k := by
  apply ratio_constant (pow_ne_zero k hH)
  apply mul_left_cancel₀ (pow_ne_zero 2 hH)
  have h := dd_pow H k 1
  simp only [one_mul, derivative_one, zero_mul, dd] at h e
  linear_combination (H^k) * e - p * h

theorem dd_linear (hH : H ≠ 0) {k : ℕ} (e : dd H (k+2) (dd H k p) = 0) :
    ∃ a b : ℝ, p = (C a * X + C b) * H^k := by
  obtain ⟨a, ha⟩ := dd_constant hH e
  have he : dd H k (p - C a * X * H^k) = 0 := by
    rw [dd_sub, ha, dd_pow, derivative_C_mul, derivative_X]
    ring
  obtain ⟨b,hb⟩ := dd_constant hH he
  exact ⟨a, b, by linear_combination hb⟩

theorem dd_quadratic (hH : H ≠ 0) {k : ℕ}
    (e : dd H (k+2+2) (dd H (k+2) (dd H k p)) = 0) :
    ∃ a b c : ℝ, p = (C a * X^2 + C b * X + C c) * H^k := by
  obtain ⟨a,b,ha⟩ := dd_linear hH e
  let Q : Uni := C (a/2) * X^2 + C b * X
  have hd : derivative Q = C a * X + C b := by
    have hc : (2 : Uni) * C (a/2) = C a := by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
    simp only [Q, map_add, derivative_C_mul, derivative_pow, derivative_X,
      Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]
    linear_combination X * hc
  have he : dd H k (p - Q * H^k) = 0 := by rw [dd_sub, ha, dd_pow, hd, sub_self]
  obtain ⟨c,hc⟩ := dd_constant hH he
  refine ⟨a/2,b,c,?_⟩
  unfold Q at hc
  linear_combination hc

theorem dd_riccati {u v : Uni} (hv : v ≠ 0)
    (huv : dd H 3 u = v) (he : 2 * dd H 5 v * u = 3 * v^2) :
    ∃ a : ℝ, (X-C a)*v + 2*u*H^2 = 0 := by
  let R := X*v + 2*u*H^2
  have hw : derivative R * v - R * derivative v = 0 := by
    simp only [R, derivative_mul, map_add, derivative_X, derivative_pow, Nat.reduceSub,
      pow_one, Nat.cast_ofNat, map_ofNat, derivative_ofNat]
    simp only [dd, Nat.cast_ofNat] at huv he
    linear_combination 2 * v * huv - he
  obtain ⟨a,ha⟩ := ratio_constant hv hw
  refine ⟨a, ?_⟩
  unfold R at ha
  linear_combination ha

theorem dd_Xsub (H p : Uni) (k : ℕ) (a : ℝ) :
    dd H k ((X-C a)*p) = (X-C a)*dd H k p + H^2 * p := by
  rw [dd, derivative_mul, map_sub, derivative_X, derivative_C, dd]; ring

theorem dd_raise (H p : Uni) (k : ℕ) :
    dd H (k+2) (H^2*p) = H^2 * dd H k p := by
  simp only [dd, derivative_mul, derivative_pow, Nat.reduceSub, pow_one, map_ofNat,
    Nat.cast_add, Nat.cast_ofNat]; ring

/-- A nonconstant rational function of zero Schwarzian derivative is
fractional linear. The conclusion also specifies a change of the two graph
coordinates which makes the slope the identity function. -/
theorem dd_schwarz (hH : H ≠ 0) (h1 : dd H 1 p ≠ 0)
    (he : 2 * dd H 5 (dd H 3 (dd H 1 p)) * dd H 1 p = 3 * (dd H 3 (dd H 1 p))^2) :
    ∃ a b c e : ℝ, a*e-b*c ≠ 0 ∧
      C e*p - C b*H = X * (C a*H - C c*p) ∧ C a*H - C c*p ≠ 0 := by
  by_cases hh : dd H 3 (dd H 1 p) = 0
  · obtain ⟨a,b,hp⟩ := dd_linear hH (k := 1) hh
    rw [pow_one] at hp
    have ha : a ≠ 0 := by
      intro h
      subst a
      simp only [map_zero, zero_mul, zero_add] at hp
      exact h1 (by rw [hp, dd, derivative_C_mul, Nat.cast_one]; ring)
    refine ⟨a,b,0,1,by simpa,?_,?_⟩
    · rw [hp, map_one, map_zero]; ring
    · simpa only [map_zero, zero_mul, sub_zero] using mul_ne_zero (C_ne_zero.mpr ha) hH
  obtain ⟨r, hr⟩ := dd_riccati hh rfl he
  have hz : dd H 3 (dd H 1 ((X - C r) * p)) = 0 := by
    rw [dd_Xsub, show 3 = 1+2 by decide]
    have hdd (a b : Uni) : dd H (1+2) (a+b) = dd H (1+2) a + dd H (1+2) b := by
      simp only [dd, map_add]; ring
    rw [hdd, dd_Xsub, dd_raise]
    linear_combination hr
  obtain ⟨a,b,hp⟩ := dd_linear hH (k := 1) hz
  rw [pow_one] at hp
  have hn : C a*H - C 1*p ≠ 0 := by
    intro h
    rw [map_one, one_mul, sub_eq_zero] at h
    apply h1
    rw [← h, dd, derivative_C_mul, Nat.cast_one]; ring
  refine ⟨a,b,1,-r,?_,?_,hn⟩
  · intro h
    have hb : b = -a*r := by linarith
    apply hn
    apply mul_left_cancel₀ (X_sub_C_ne_zero r)
    rw [hb, map_mul, map_neg] at hp
    rw [map_one]
    linear_combination -hp
  · rw [map_neg, map_one]
    linear_combination hp

end Nearby.GK

end
end SourceGKRat

section SourceGKFan
/- # Finite families of crossing lines -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

variable {D : ℕ} {F p : Poly} {o v w u h : V} {T : Finset ℝ} {W : ℝ → V}

theorem interpolate {p : Poly} (hp : Bound p D) (hT : D < T.card)
    (he : ∀ t ∈ T, eval (o+t • v) p = 0) : along o v p = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun t : T => (t : ℝ)) Subtype.val_injective
  · intro t
    rw [eval_along]; exact he _ t.property
  · rw [Fintype.card_coe]
    exact (hp.along_le o v).trans_lt hT

theorem many_regular (hp : Bound p D) (hh : along o v p ≠ 0) (T : Finset ℝ) :
    ∃ S ⊆ T, T.card ≤ S.card + D ∧ ∀ t ∈ S, eval (o+t • v) p ≠ 0 := by
  let S := T.filter (fun t => eval (o+t • v) p ≠ 0)
  have hs : S ⊆ T := filter_subset _ T
  have hcard : (T \ S).card ≤ D := by
    by_contra! h
    apply hh (interpolate hp h ?_)
    intro t ht
    obtain ⟨ht', hn⟩ := mem_sdiff.mp ht
    exact by_contra fun e => hn (mem_filter.mpr ⟨ht',e⟩)
  rw [card_sdiff_of_subset hs] at hcard
  exact ⟨S,hs,by omega,fun _ ht => (mem_filter.mp ht).2⟩

theorem Busy.scale (hb : Busy F D o v) {a : ℝ} (ha : a ≠ 0) :
    Busy F D o (a • v) := by
  refine ⟨along_reverse hb.1 a, fun p hp h => along_reverse (hb.2 p hp ?_) a⟩
  intro t z hz
  have he : o + t • v = o + (t/a) • a • v := by rw [smul_smul, div_mul_cancel₀ _ ha]
  rw [he] at hz ⊢
  exact h _ z ⟨hz.1, fun c hc => hz.2 (c*a) (by rwa [smul_smul] at hc)⟩

theorem Busy.shift (hb : Busy F D o v) (a : ℝ) :
    Busy F D (o+a • v) v := by
  refine ⟨along_shift hb.1 a, fun p hp h => along_shift (hb.2 p hp ?_) a⟩
  intro t z hz
  have he : o + t • v = o+a • v+(t-a) • v := by rw [add_assoc, ← add_smul]; ring_nf
  rw [he] at hz ⊢
  exact h _ z hz

theorem Spans.shift (hs : Spans v u h) {a b : ℝ}
    (he : w = u + a • v + b • h) : Spans v w h := by
  intro x
  obtain ⟨r,s,t,rfl⟩ := hs x
  exact ⟨r-s*a,s,t-s*b,by rw [he]; module⟩

theorem Spans.change (hs : Spans v u h) {a b c e : ℝ} (hn : a*e-b*c ≠ 0) :
    Spans v (e • u + b • h) (c • u + a • h) := by
  intro x
  obtain ⟨r,s,t,rfl⟩ := hs x
  let l := (s*a-t*c)/(a*e-b*c)
  let m := (t*e-s*b)/(a*e-b*c)
  have h1 : l*e+m*c = s := by 
    unfold l m
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn]
    ring
  have h2 : l*b+m*a = t := by 
    unfold l m
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn]
    ring
  refine ⟨r,l,m,?_⟩
  calc
    _ = r • v + (l*e+m*c) • u + (l*b+m*a) • h := by rw [h1,h2]
    _ = _ := by module

/-- Distinct crossings on a fixed line, with a busy neighbour at each. -/
structure Fan (F : Poly) (D : ℕ) (o v : V) (T : Finset ℝ) (W : ℝ → V) : Prop where
  base : along o v F = 0
  many : 14 * D < T.card
  busy : ∀ t ∈ T, Busy F D (o+t • v) (W t)
  other : ∀ t ∈ T, ∀ a : ℝ, W t ≠ a • v

namespace Chart

variable (J : Chart)

/-- Normalize the neighbouring direction using the two transverse coordinates. -/
theorem normalize_dir (hs : Spans v u J.vert) (hv : along o v J.F = 0)
    (hh : eval o J.H ≠ 0) (hw : Cross J.F o v w) :
    ∃ a b l : ℝ, l ≠ 0 ∧ l • w = u + a • v + b • J.vert := by
  obtain ⟨a,b,c,he⟩ := hs w
  have hb : b ≠ 0 := by
    rintro rfl
    have H := eval_at_start (J.along_first hw.1)
    rw [he, zero_smul, add_zero, J.first_add, J.first_scale, J.first_scale,
      J.first_vert, map_add, map_mul, map_mul, map_neg, eval_C, eval_C,
      eval_at_start (J.along_first hv), mul_zero, zero_add] at H
    have hc := (mul_eq_zero.mp H).resolve_right (neg_ne_zero.mpr hh)
    exact hw.2 a (by rw [he, hc]; simp)
  refine ⟨b⁻¹*a,b⁻¹*c,b⁻¹,inv_ne_zero hb,?_⟩
  rw [he, smul_add, smul_add, inv_smul_smul₀ hb, smul_smul, smul_smul]
  abel

theorem fan_interpolate {k : ℕ} (hF : Bound J.F D)
    (hs : Spans v u J.vert) (hf : Fan J.F D o v T W)
    (hh : along o v J.H ≠ 0) (hn : along o v (J.snd v u) ≠ 0)
    (hp : Bound p k) (hk : k ≤ 10*D)
    (test : ∀ (t a b : ℝ) (w : V), Busy J.F D (o+t • v) w → Spans v w J.vert →
      w = u + a • v + b • J.vert → eval (o+t • v) J.H ≠ 0 →
      eval (o+t • v) (J.snd v u) ≠ 0 → eval (o+t • v) p = 0) :
    along o v p = 0 := by
  have hg := hf.many
  have he : along o v (J.H * J.snd v u * p) = 0 := by
    refine interpolate (T := T) (((J.H_bound hF).mul (J.snd_bound hF v u)).mul hp) (by omega) ?_
    intro t ht
    rw [map_mul, map_mul]
    by_cases h1 : eval (o+t • v) J.H = 0
    · simp [h1]
    by_cases h2 : eval (o+t • v) (J.snd v u) = 0
    · simp [h2]
    obtain ⟨a,b,l,hl,he⟩ := J.normalize_dir hs (along_shift hf.base t)
      h1 (w := W t) ⟨(hf.busy t ht).1, hf.other t ht⟩
    rw [test _ _ _ _ ((hf.busy t ht).scale hl) (hs.shift he) he h1 h2, mul_zero]
  rw [map_mul, map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hh hn)

theorem step_dd (h : along o v J.F = 0) (k : ℕ) (p : Poly) :
    along o v (J.step v k p) = dd (along o v J.H) k (along o v p) :=
  J.along_step_eq h k p

theorem fan_schwarz (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hn : along o v (J.snd v u) ≠ 0) :
    ∃ a b c e : ℝ, a*e-b*c ≠ 0 ∧
      Polynomial.C e * along o v (J.first u) - Polynomial.C b * along o v J.H =
        Polynomial.X * (Polynomial.C a * along o v J.H - Polynomial.C c * along o v (J.first u))
      ∧ Polynomial.C a * along o v J.H - Polynomial.C c * along o v (J.first u) ≠ 0 := by
  have he : along o v (J.schwarz v u) = 0 :=
    J.fan_interpolate hF hs hf hh hn (J.schwarz_bound hF v u) le_rfl
      (fun t _ _ _ hb hsp hw h1 h2 =>
        J.schwarz_crossing hF (along_shift hf.base t) hb hsp hw h1 h2)
  rw [snd, J.step_dd hf.base] at hn
  apply dd_schwarz hh hn
  simp only [schwarz, third, snd, map_sub, map_mul, map_ofNat, J.step_dd hf.base] at he
  linear_combination he

theorem fan_bend (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hn : along o v (J.snd v u) ≠ 0) (ht : along o v (J.third v v u) = 0) :
    ∃ a b c : ℝ, along o v (J.snd u u) =
      (Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c) *
        (along o v J.H)^3 := by
  have he : along o v (J.bend v u) = 0 :=
    J.fan_interpolate hF hs hf hh hn (J.bend_bound hF v u) (by omega)
      (fun t _ _ _ hb hsp hw h1 h2 => J.bend_crossing hF (along_shift hf.base t)
        hb hsp hw h1 h2 (along_shift ht t))
  simp only [bend, third, J.step_dd hf.base] at he
  exact dd_quadratic hh (k := 3) he

/-- After a fixed invertible change of transverse coordinates, the first
derivative along the base line is t, in the nonconstant case. -/
theorem fan_normal (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hn : along o v (J.snd v u) ≠ 0) :
    ∃ a b c e : ℝ, a*e-b*c ≠ 0 ∧
      let K : Chart := ⟨J.F, c • u + a • J.vert⟩
      along o v K.H ≠ 0 ∧
      along o v (K.first (e • u + b • J.vert)) = Polynomial.X * along o v K.H := by
  obtain ⟨a,b,c,e,hdet,he,hne⟩ := J.fan_schwarz hF hs hf hh hn
  refine ⟨a,b,c,e,hdet,?_⟩
  let K : Chart := ⟨J.F, c • u + a • J.vert⟩
  have hK : along o v K.H =
      Polynomial.C a * along o v J.H - Polynomial.C c * along o v (J.first u) := by
    simp only [K, H, first, d_add, d_smul, map_mul, map_add, map_neg, along_C]
    ring
  change along o v K.H ≠ 0 ∧ _
  refine ⟨hK.trans_ne hne, ?_⟩
  change along o v (J.first (e • u + b • J.vert)) = Polynomial.X * along o v K.H
  rw [hK, ← he, J.first_add, J.first_scale, J.first_scale, J.first_vert,
    map_add, map_mul, map_mul, along_C, along_C, map_neg]
  ring

theorem normal_differentials (hv : along o v J.F = 0)
    (hi : along o v (J.first u) = Polynomial.X * along o v J.H) :
    along o v (J.snd v u) = (along o v J.H)^3 ∧ along o v (J.third v v u) = 0 := by
  have hs : along o v (J.snd v u) = (along o v J.H)^3 := by
    rw [snd, J.step_dd hv, hi, dd, Polynomial.derivative_mul, Polynomial.derivative_X,
      Nat.cast_one]; ring
  refine ⟨hs, ?_⟩
  rw [third, J.step_dd hv, hs]
  simpa only [one_mul, Polynomial.derivative_one, zero_mul] using
    dd_pow (along o v J.H) 3 1

end Chart
end Nearby.GK

end
end SourceGKFan

section SourceGKDetect
/- # Plane and quadric neighbours of a line -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

variable {D : ℕ} {o v w u h : V} {T : Finset ℝ} {W : ℝ → V}

/-- One line with many neighbours contained in a plane. The parameter of
the base line is coordinate zero. -/
def PlaneBlock (v : V) (S : Finset ℝ) (W : ℝ → V) : Prop :=
  ∃ x : V, x 0 = 0 ∧ ∀ t ∈ S, ∃ l a : ℝ, l ≠ 0 ∧ l • W t = x + a • v

/-- The neighbours have the parametrization of the opposite ruling of
z = xy + Ay² + Byz + Cz². The coefficients denote twice the transverse
quadratic term in descending order. -/
def QuadBlock (v : V) (S : Finset ℝ) (W : ℝ → V) : Prop :=
  ∃ x y : V, x 0 = 0 ∧ y 0 = 0 ∧ ∃ A B C : ℝ,
    ∀ t ∈ S, ∃ l : ℝ, l ≠ 0 ∧
      l • W t = x + (-(A*t^2+B*t+C)/2) • v + t • y

namespace Chart

variable (J : Chart)

theorem crossing_slope (hv : along o v J.F = 0) (hw : along o w J.F = 0)
    {a b : ℝ} (he : w = u + a • v + b • J.vert) :
    eval o (J.first u) = b * eval o J.H := by
  have H := eval_at_start (J.along_first hw)
  simp only [he, first_add, first_scale, first_vert, map_add, map_mul, map_neg, eval_C,
    eval_at_start (J.along_first hv)] at H
  linear_combination H

theorem crossing_shear (hv : along o v J.F = 0) (hw : along o w J.F = 0)
    {a b : ℝ} (he : w = u + a • v + b • J.vert) :
    eval o (J.snd u u) + 2 * a * eval o (J.snd v u) = 0 := by
  have H := eval_at_start (J.along_snd hw)
  rw [show w = (1:ℝ) • u + a • v + b • J.vert by simpa only [one_smul] using he,
    J.snd_mix, J.snd_swap u v] at H
  simp only [map_add, map_mul, map_pow, map_ofNat, eval_C, eval_at_start (J.along_snd hv)] at H
  linear_combination H

theorem plane_block (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hu : u 0 = 0) (hV : J.vert 0 = 0) (hn : along o v (J.snd v u) = 0) :
    ∃ S ⊆ T, T.card ≤ S.card + D ∧ PlaneBlock v S W := by
  rw [snd, J.step_dd hf.base] at hn
  obtain ⟨c,hc⟩ := dd_constant hh hn
  rw [pow_one] at hc
  obtain ⟨S, hsub, hsize, hg⟩ := many_regular (J.H_bound hF) hh T
  refine ⟨S,hsub,hsize, u+c • J.vert, by simp [hu,hV], ?_⟩
  intro t ht
  have hm := hsub ht
  have hv := along_shift hf.base t
  obtain ⟨a,b,l,hl,he⟩ := J.normalize_dir hs hv (hg t ht)
    (w := W t) ⟨(hf.busy t hm).1,hf.other t hm⟩
  have h := J.crossing_slope hv ((hf.busy t hm).scale hl).1 he
  rw [← eval_along, hc, Polynomial.eval_mul, Polynomial.eval_C, eval_along] at h
  have hbc : c = b := mul_right_cancel₀ (hg t ht) h
  exact ⟨l,a,hl,by rw [he,hbc]; abel⟩

theorem quad_block (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hu : u 0 = 0) (hV : J.vert 0 = 0)
    (hi : along o v (J.first u) = Polynomial.X * along o v J.H) :
    ∃ S ⊆ T, T.card ≤ S.card + D ∧ QuadBlock v S W := by
  obtain ⟨h1,h2⟩ := J.normal_differentials hf.base hi
  obtain ⟨a,b,c,hq⟩ := J.fan_bend hF hs hf hh (h1.trans_ne (pow_ne_zero 3 hh)) h2
  obtain ⟨S, hsub, hsize, hg⟩ := many_regular (J.H_bound hF) hh T
  refine ⟨S,hsub,hsize, u,J.vert,hu,hV,a,b,c, ?_⟩
  intro t ht
  have hm := hsub ht
  have hv := along_shift hf.base t
  obtain ⟨r,s,l,hl,he⟩ := J.normalize_dir hs hv (hg t ht)
    (w := W t) ⟨(hf.busy t hm).1,hf.other t hm⟩
  have hw := ((hf.busy t hm).scale hl).1
  have h := J.crossing_slope hv hw he
  rw [← eval_along, hi, Polynomial.eval_mul, Polynomial.eval_X, eval_along] at h
  have hs' : t = s := mul_right_cancel₀ (hg t ht) h
  have hh' := J.crossing_shear hv hw he
  simp only [← eval_along, hq, h1, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hh'
  have hr : r = -(a*t^2+b*t+c)/2 := by
    have H := hg t ht
    rw [← eval_along] at H
    apply mul_right_cancel₀ (pow_ne_zero 3 H)
    linear_combination hh'/2
  exact ⟨l,hl, by rw [he,← hs',hr]⟩

theorem detect (hF : Bound J.F D) (hs : Spans v u J.vert)
    (hf : Fan J.F D o v T W) (hh : along o v J.H ≠ 0)
    (hu : u 0 = 0) (hV : J.vert 0 = 0) :
    ∃ S ⊆ T, T.card ≤ S.card + D ∧ (PlaneBlock v S W ∨ QuadBlock v S W) := by
  by_cases hn : along o v (J.snd v u) = 0
  · obtain ⟨S,hsub,hcard,h⟩ := J.plane_block hF hs hf hh hu hV hn
    exact ⟨S,hsub,hcard,Or.inl h⟩
  obtain ⟨a,b,c,e,hd,hh',hi⟩ := J.fan_normal hF hs hf hh hn
  let K : Chart := ⟨J.F, c • u + a • J.vert⟩
  obtain ⟨S,hsub,hcard,h⟩ := K.quad_block hF (hs.change hd) hf hh'
    (by simp [hu,hV]) (by simp [K,hu,hV]) hi
  exact ⟨S,hsub,hcard,Or.inr h⟩

end Chart
end Nearby.GK

end
end SourceGKDetect

section SourceGKSurface
/- # A low-degree surface smooth on part of a chosen line -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

variable {m : ℕ}

abbrev Box (m : ℕ) := Fin 3 → Fin (m+1)

def exponent (a : Box m) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem exponent_inj : Function.Injective (exponent (m := m)) := by
  intro a b h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun i => Fin.ext (congrFun he i)

theorem coord_power (i : Fin 3) (n : ℕ) : Bound (X i ^ n) n := by
  induction n with
  | zero => simpa using Bound.const 1
  | succ n ih => rw [pow_succ]; exact ih.mul (.coord i)

theorem box_bound (a : Box m) (r : ℝ) : Bound (monomial (exponent a) r) (3*m) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [exponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact ((((coord_power 0 (a 0)).mul (coord_power 1 (a 1))).mul
    (coord_power 2 (a 2))).scale r).mono (by omega)

theorem Bound.sum {ι : Type*} (s : Finset ι) (f : ι → Poly)
    (h : ∀ i, Bound (f i) m) : Bound (∑ i ∈ s, f i) m := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

variable {ι : Type*} {L : Finset ι}

theorem graph_interpolation (P Q : ι → V) (size : L.card * (3*m+1) < (m+1)^3) :
    ∃ F : Poly, F ≠ 0 ∧ Bound F (3*m) ∧ ∀ i ∈ L, along (P i) (Q i) F = 0 := by
  let R := ↥L × Fin (3*m+1)
  let x : R → V := fun t => P t.1 + ((t.2.val : ℝ) • Q t.1)
  let f : Box m → R → ℝ := fun a t => eval (x t) (monomial (exponent a) 1)
  have hn : ¬ LinearIndependent ℝ f := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    simp only [Box, Fintype.card_fun, Fintype.card_fin, R, Fintype.card_prod,
      Fintype.card_coe] at hc
    exact size.not_ge hc
  obtain ⟨g, hg, a, ha⟩ := Fintype.not_linearIndependent_iff.mp hn
  let F : Poly := ∑ b : Box m, monomial (exponent b) (g b)
  have hB : Bound F (3*m) := Bound.sum _ _ (fun b => box_bound b (g b))
  have hne : F ≠ 0 := by
    intro h
    have he := congrArg (coeff (exponent a)) h
    simp only [F, coeff_sum, coeff_monomial, exponent_inj.eq_iff, coeff_zero] at he
    exact ha (by simpa using he)
  refine ⟨F,hne,hB,?_⟩
  intro i hi
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun t : Fin (3*m+1) => (t.val : ℝ)) ?_ ?_ ?_
  · intro j k he
    exact Fin.ext (Nat.cast_injective he)
  · intro t
    have h := congrFun hg (⟨i,hi⟩,t)
    rw [eval_along]
    simpa only [F, map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, f, x, one_mul] using h
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (hB.along_le _ _)

def e₁ : V := ![0,1,0]
def e₂ : V := ![0,0,1]

theorem spans₁ {v : V} (hv : v 0 = 1) : Spans v e₁ e₂ := by
  intro x
  refine ⟨x 0,x 1-x 0*v 1,x 2-x 0*v 2,?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change x 0 = x 0 * v 0 + _ * (0 : ℝ) + _ * (0 : ℝ)
    rw [hv]; ring
  · change x 1 = x 0 * v 1 + (x 1-x 0*v 1) * 1 + (x 2-x 0*v 2) * 0
    ring
  · change x 2 = x 0 * v 2 + (x 1-x 0*v 1) * 0 + (x 2-x 0*v 2) * 1
    ring

theorem spans₂ {v : V} (hv : v 0 = 1) : Spans v e₂ e₁ := by
  intro x
  obtain ⟨a,b,c,he⟩ := spans₁ hv x
  exact ⟨a,c,b,by rw [he]; abel⟩

theorem no_horizontal_derivative {o v : V} {F : Poly}
    (hv : v 0 = 1) (h : along o v F = 0) (h₁ : d e₁ F = 0) (h₂ : d e₂ F = 0) :
    F = 0 := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨a,b,c,hx⟩ := spans₁ hv (x-o)
  let y := o+a • v
  let w := b • e₁ + c • e₂
  have hw : d w F = 0 := by
    unfold w
    rw [d_add,d_smul,d_smul,h₁,h₂]; ring
  have hz : Polynomial.derivative (along y w F) = 0 := by
    rw [← along_d, hw, map_zero]
  have hc := Polynomial.eq_C_of_derivative_eq_zero hz
  have ht : x = y + (1:ℝ) • w := by
    unfold y w
    rw [one_smul, ← sub_add_cancel x o, hx]; abel
  have he : eval x F = eval (o+a • v) F := by
    change eval x F = eval y F
    have he := eval_along y w F 0
    rw [zero_smul, add_zero] at he
    rw [ht, ← eval_along, ← he, hc, Polynomial.eval_C, Polynomial.eval_C]
  rw [he, along_zero.mp h, map_zero]

theorem smooth_surface (P Q : ι → V) (hL : L.Nonempty)
    (hv : ∀ i ∈ L, Q i 0 = 1) (size : L.card * (3*m+1) < (m+1)^3) :
    ∃ (J : Chart) (D : ℕ) (u : V) (i : ι), i ∈ L ∧ D ≤ 3*m ∧ Bound J.F D ∧
      (∀ j ∈ L, along (P j) (Q j) J.F = 0) ∧
      Spans (Q i) u J.vert ∧ u 0 = 0 ∧ J.vert 0 = 0 ∧ along (P i) (Q i) J.H ≠ 0 := by
  let good := fun n => ∃ F : Poly, F ≠ 0 ∧ Bound F n ∧ ∀ j ∈ L, along (P j) (Q j) F = 0
  have hn : ∃ n, good n := ⟨3*m,graph_interpolation P Q size⟩
  let D := Nat.find hn
  have hD : D ≤ 3*m := Nat.find_min' hn (graph_interpolation P Q size)
  obtain ⟨F, hne, hb, hall⟩ := Nat.find_spec hn
  obtain ⟨i₀, hi₀⟩ := hL
  have hp : 0 < D := by
    by_contra! h
    have hb' : Bound F 0 := hb.mono h
    obtain ⟨c,rfl⟩ := hb'.zero_degree
    have he := hall i₀ hi₀
    rw [along_C, Polynomial.C_eq_zero] at he
    exact hne (by rw [he,map_zero])
  have hd : ∀ w, d w F ≠ 0 → ∃ j ∈ L, along (P j) (Q j) (d w F) ≠ 0 := by
    intro w hw
    by_contra! H
    exact Nat.find_min hn (show D - 1 < D by omega) ⟨_, hw, hb.deriv w, H⟩
  by_cases h : d e₂ F = 0
  · have hh : d e₁ F ≠ 0 := fun h' =>
      hne (no_horizontal_derivative (hv i₀ hi₀) (hall i₀ hi₀) h' h)
    obtain ⟨i,hi,he⟩ := hd _ hh
    exact ⟨⟨F,e₁⟩,D,e₂,i,hi,hD,hb,hall,spans₂ (hv i hi),rfl,rfl,he⟩
  · obtain ⟨i,hi,he⟩ := hd _ h
    exact ⟨⟨F,e₂⟩,D,e₁,i,hi,hD,hb,hall,spans₁ (hv i hi),rfl,rfl,he⟩

end Nearby.GK

end
end SourceGKSurface

section SourceGKLines
/- # The finite crossing estimate for lines in three-space -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Nearby.GK

variable {ι : Type*} {L : Finset ι} {m : ℕ}

def Meet (P Q : ι → V) (i j : ι) (t : ℝ) : Prop :=
  Q i ≠ Q j ∧ P i + t • Q i = P j + t • Q j

def Many (P Q : ι → V) (L : Finset ι) (m : ℕ) : Prop :=
  ∃ i ∈ L, ∃ (S : Finset ℝ) (j : ℝ → ι), m < S.card ∧
    (∀ t ∈ S, j t ∈ L ∧ Meet P Q i (j t) t) ∧
    (PlaneBlock (Q i) S (fun t => Q (j t)) ∨ QuadBlock (Q i) S (fun t => Q (j t)))

theorem many_of_fans (P Q : ι → V) (hL : L.Nonempty)
    (hv : ∀ i ∈ L, Q i 0 = 1) (size : L.card * (3*m+1) < (m+1)^3)
    (T : ι → Finset ℝ) (hT : ∀ i ∈ L, 42*m < (T i).card)
    (he : ∀ i ∈ L, ∀ t ∈ T i, ∃ j ∈ L, Meet P Q i j t) :
    Many P Q L m := by
  obtain ⟨J,D,u,i,hi,hD,hF,hall,hs,hu,hV,hh⟩ := smooth_surface P Q hL hv size
  have hb : ∀ j ∈ L, Busy J.F D (P j) (Q j) := by
    intro j hj
    refine ⟨hall _ hj, fun p hp h => interpolate (T := T j) hp ?_ ?_⟩
    · have hsize := hT j hj
      omega
    intro t ht
    obtain ⟨k,hk,hne,hme⟩ := he _ hj t ht
    apply h t (Q k)
    refine ⟨by rw [hme]; exact along_shift (hall k hk) _, ?_⟩
    intro a ha
    have hc := congrFun ha 0
    rw [Pi.smul_apply, smul_eq_mul, hv k hk, hv j hj, mul_one] at hc
    exact hne (by rw [ha, ← hc, one_smul])
  let j := fun t => if h : t ∈ T i then (he i hi t h).choose else i
  have hj (t : ℝ) (ht : t ∈ T i) : j t ∈ L ∧ Meet P Q i (j t) t := by
    simp only [j,dif_pos ht]
    exact (he i hi t ht).choose_spec
  have hfan : Fan J.F D (P i) (Q i) (T i) (fun t => Q (j t)) := by
    refine ⟨hall _ hi, by have := hT i hi; omega, ?_, ?_⟩
    · intro t ht
      obtain ⟨hj',-,ht'⟩ := hj _ ht
      rw [ht']
      exact (hb _ hj').shift _
    · intro t ht a ha
      obtain ⟨hj',hne,-⟩ := hj _ ht
      have hc := congrFun ha 0
      rw [Pi.smul_apply, smul_eq_mul, hv _ hj', hv i hi, mul_one] at hc
      exact hne (by rw [ha, ← hc, one_smul])
  obtain ⟨S,hsub,hcard,h⟩ := J.detect hF hs hfan hh hu hV
  exact ⟨i,hi,S,j,by have := hT i hi; omega,fun t ht => hj t (hsub ht),h⟩

/-- A graph in which distinct neighbours of each line give distinct
intersection points. The ambient lines themselves may have other incidences. -/
structure Crossings (L : Finset ι) (P Q : ι → V) (E : ι → ι → Prop) (a : ι → ι → ℝ)
    : Prop where
  unit : ∀ i ∈ L, Q i 0 = 1
  symm : ∀ i ∈ L, ∀ j ∈ L, E i j → E j i
  meet : ∀ i ∈ L, ∀ j ∈ L, E i j → Meet P Q i j (a i j)
  inj : ∀ i ∈ L, ∀ j ∈ L, E i j → ∀ k ∈ L, E i k → a i j = a i k → j = k

def edgeCount (L : Finset ι) (E : ι → ι → Prop) : ℕ :=
  ∑ i ∈ L, (L.filter (E i)).card

variable {P Q : ι → V} {E : ι → ι → Prop} {a : ι → ι → ℝ}

theorem Crossings.subset {K : Finset ι} (h : Crossings L P Q E a) (hs : K ⊆ L) :
    Crossings K P Q E a :=
  ⟨fun i hi => h.unit i (hs hi),
   fun i hi j hj => h.symm i (hs hi) j (hs hj),
   fun i hi j hj => h.meet i (hs hi) j (hs hj),
   fun i hi j hj hij k hk => h.inj i (hs hi) j (hs hj) hij k (hs hk)⟩

theorem Crossings.low (h : Crossings L P Q E a) (hL : L.Nonempty)
    (size : L.card * (3*m+1) < (m+1)^3) (few : ¬ Many P Q L m) :
    ∃ i ∈ L, (L.filter (E i)).card ≤ 42*m := by
  by_contra! hdeg
  apply few
  apply many_of_fans P Q hL h.unit size (fun i => (L.filter (E i)).image (a i))
  · intro i hi
    have hin : Set.InjOn (a i) (L.filter (E i) : Set ι) := by
      intro j hj k hk
      obtain ⟨hj',hej⟩ := mem_filter.mp hj
      obtain ⟨hk',hek⟩ := mem_filter.mp hk
      exact h.inj _ hi _ hj' hej _ hk' hek
    rw [card_image_of_injOn hin]; exact hdeg i hi
  · intro i hi t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    exact ⟨j,hj',h.meet i hi j hj' he⟩

theorem Crossings.erase (h : Crossings L P Q E a) {i : ι} (hi : i ∈ L) :
    edgeCount L E ≤ edgeCount (L.erase i) E + 2 * (L.filter (E i)).card := by
  let S := L.erase i
  have hs : S ⊆ L := erase_subset i L
  have hc : ∀ j ∈ S, (L.filter (E j)).card =
      (S.filter (E j)).card + if E i j then 1 else 0 := by
    intro j hj
    have ehe : E j i ↔ E i j := ⟨h.symm j (hs hj) i hi, h.symm i hi j (hs hj)⟩
    have he : L = insert i S := (insert_erase hi).symm
    rw [he, filter_insert]
    by_cases e : E i j
    · rw [if_pos (ehe.mpr e), if_pos e, card_insert_of_notMem]
      intro h'
      exact notMem_erase i L (mem_filter.mp h').1
    rw [if_neg (mt ehe.mp e), if_neg e, add_zero]
  have hi' : (S.filter (E i)).card ≤ (L.filter (E i)).card :=
    card_le_card (filter_subset_filter _ hs)
  unfold edgeCount
  rw [← add_sum_erase L _ hi]
  change (L.filter (E i)).card + (∑ j ∈ S, (L.filter (E j)).card) ≤
    (∑ j ∈ S, (S.filter (E j)).card) + 2 * (L.filter (E i)).card
  rw [sum_congr rfl hc, sum_add_distrib]
  have hsc : (∑ j ∈ S, if E i j then 1 else 0) ≤ (L.filter (E i)).card := by
    simpa only [card_filter] using hi'
  omega

/-- The two-rich-point estimate in graph form. A collection of at most
m² / 4 lines has at most 84m times its size in ordered simple incidences,
unless there is a large block of neighbours on a plane or a quadric. -/
theorem crossing_bound (h : Crossings L P Q E a) (size : 4*L.card ≤ m^2)
    (few : ¬ Many P Q L m) : edgeCount L E ≤ 84*m*L.card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases hn : L.Nonempty
    · have hsize : L.card*(3*m+1) < (m+1)^3 := by
        nlinarith [Nat.mul_le_mul_right (3*m+1) size, Nat.zero_le (m^3)]
      obtain ⟨i,hi,hd⟩ := h.low hn hsize few
      have hsub := erase_ssubset hi
      have he := h.subset hsub.1
      have hf : ¬ Many P Q (L.erase i) m := by
        rintro ⟨j,hj,S,g,hs,hg,hb⟩
        exact few ⟨j,hsub.1 hj,S,g,hs,fun t ht =>
          ⟨hsub.1 (hg _ ht).1,(hg _ ht).2⟩,hb⟩
      have hsmall := ih _ hsub he
        ((Nat.mul_le_mul_left 4 (card_le_card hsub.1)).trans size) hf
      have hh : L.card = (L.erase i).card + 1 := (card_erase_add_one hi).symm
      have ha := h.erase hi
      rw [hh, mul_add, mul_one]
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn,edgeCount]


end Nearby.GK

end
end SourceGKLines

section SourceDLine
/- # Lines encoding rotations -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
open Complex (I)
noncomputable section
namespace Nearby.DGap

def mid (x : Pair) : ℂ := (x.1+x.2)/2

def turn (x : Pair) : ℂ := I*(x.2-x.1)/2

def pos (x : Pair) : GK.V := ![0,(mid x).re,(mid x).im]

def vel (x : Pair) : GK.V := ![1,(turn x).re,(turn x).im]

def flat (x : GK.V) : ℂ := ⟨x 1,x 2⟩

@[simp] theorem pos_zero (x : Pair) : pos x 0 = 0 := rfl
@[simp] theorem vel_zero (x : Pair) : vel x 0 = 1 := rfl
@[simp] theorem flat_pos (x : Pair) : flat (pos x) = mid x := rfl
@[simp] theorem flat_vel (x : Pair) : flat (vel x) = turn x := rfl

theorem flat_add (x y : GK.V) : flat (x+y) = flat x + flat y := rfl

theorem flat_scale (a : ℝ) (x : GK.V) : flat (a • x) = (a : ℂ) * flat x := by
  apply Complex.ext <;> simp [flat]

theorem flat_ext {x y : GK.V} (h : x 0 = y 0) (e : flat x = flat y) : x = y := by
  ext i
  fin_cases i
  · exact h
  · exact congrArg Complex.re e
  · exact congrArg Complex.im e

theorem left_of_pair (x : Pair) : x.1 = mid x + I * turn x := by
  unfold mid turn
  linear_combination ((x.1-x.2)/2) * Complex.I_sq

theorem right_of_pair (x : Pair) : x.2 = mid x - I * turn x := by
  unfold mid turn
  linear_combination ((x.2-x.1)/2) * Complex.I_sq

abbrev Meets := GK.Meet pos vel

variable {x y : Pair} {s t : ℝ}

theorem meet_equation (h : Meets x y t) :
    mid x + (t : ℂ)*turn x = mid y + (t : ℂ)*turn y := by
  have he := congrArg flat h.2
  simpa only [flat_add, flat_scale, flat_pos, flat_vel] using he

theorem meet_turn (h : Meets x y t) : turn y - turn x ≠ 0 := by
  intro e
  exact h.1 (flat_ext rfl (sub_eq_zero.mp e).symm)

theorem meet_param (h : Meets x y t) (h' : Meets x y s) : t = s := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (meet_turn h)
  linear_combination -(meet_equation h) + (meet_equation h')

theorem endpoint_equations (h : Meets x y t) :
    y.1-x.1 = (-(t : ℂ)+I)*(turn y-turn x) ∧
    y.2-x.2 = (-(t : ℂ)-I)*(turn y-turn x) := by
  constructor
  · rw [left_of_pair y, left_of_pair x]
    linear_combination -(meet_equation h)
  · rw [right_of_pair y, right_of_pair x]
    linear_combination -(meet_equation h)

theorem meet_distance (h : Meets x y t) : equalLengths y x := by
  obtain ⟨h₁,h₂⟩ := endpoint_equations h
  have hI : conj (-(t:ℂ)+I) = -(t:ℂ)-I := by simp [sub_eq_add_neg]
  unfold equalLengths
  rw [h₁,h₂,norm_mul,norm_mul,← hI,Complex.norm_conj]

theorem of_meet_equation (h : mid x + (t : ℂ)*turn x = mid y + (t : ℂ)*turn y)
    (hne : x ≠ y) : Meets x y t := by
  refine ⟨?_,flat_ext (by simp) (by simpa only
    [flat_add,flat_scale,flat_pos,flat_vel] using h)⟩
  intro he
  have hv : turn x = turn y := congrArg flat he
  rw [hv] at h
  have hm := add_right_cancel h
  exact hne (Prod.ext (by rw [left_of_pair x,left_of_pair y,hv,hm])
    (by rw [right_of_pair x,right_of_pair y,hv,hm]))

theorem inj_meet {S : Finset ℝ} {j : ℝ → Pair} (h : ∀ t ∈ S, Meets x (j t) t) :
    Set.InjOn j (S : Set ℝ) := by
  intro t ht u hu e
  exact meet_param (h t ht) (e.symm ▸ h u hu)

theorem scale_turn {u : GK.V} {l a : ℝ} (hu : u 0 = 0)
    (h : l • vel y = u + a • vel x) :
    (l : ℂ)*(turn y-turn x) = flat u := by
  have he := congrFun h 0
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, vel_zero, mul_one, hu, zero_add] at he
  subst a
  have he' := congrArg flat h
  simp only [flat_add,flat_scale,flat_vel] at he'
  linear_combination he'

theorem plane_affine {S : Finset ℝ} (hne : S.Nonempty) {j : ℝ → Pair}
    (h : ∀ t ∈ S, Meets x (j t) t)
    (hb : GK.PlaneBlock (vel x) S (fun t => vel (j t))) :
    ∃ f : Map2, ∀ t ∈ S, f (j t).1 = (j t).2 := by
  obtain ⟨u,hu,hs⟩ := hb
  have hU : flat u ≠ 0 := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨l,a,hl,he⟩ := hs t ht
    rw [← scale_turn hu he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hl) (meet_turn (h t ht))
  let b := flat u / conj (flat u)
  have hc : b * conj (flat u) = flat u :=
    div_mul_cancel₀ _ (by simpa using hU)
  refine ⟨⟨0,b,x.2-b*conj x.1⟩,?_⟩
  intro t ht
  obtain ⟨l,a,hl,he⟩ := hs t ht
  have hturn := scale_turn hu he
  obtain ⟨h₁,h₂⟩ := endpoint_equations (h t ht)
  have h1 : (l:ℂ)*((j t).1-x.1) = (-(t:ℂ)+I)*flat u := by rw [h₁,← hturn]; ring
  have h2 : (l:ℂ)*((j t).2-x.2) = (-(t:ℂ)-I)*flat u := by rw [h₂,← hturn]; ring
  have h1' := congrArg (conj : ℂ → ℂ) h1
  simp only [map_mul,map_sub,map_add,map_neg,Complex.conj_ofReal,Complex.conj_I] at h1'
  change 0 * (j t).1 + b * conj (j t).1 + (x.2-b*conj x.1) = (j t).2
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hl)
  linear_combination b * h1' - h2 + (-(t:ℂ)-I) * hc

end Nearby.DGap

end
end SourceDLine

section SourceDQuad
/- # Affine matching on a quadric ruling -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open Complex (I)

def Fits (S : Finset ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ A B C : ℂ, ∀ t ∈ S, f t = A*(t:ℂ)^2+B*t+C

theorem Fits.conjugate {S : Finset ℝ} {f : ℝ → ℂ} (h : Fits S f) :
    Fits S (fun t => conj (f t)) := by
  obtain ⟨A,B,C,he⟩ := h
  exact ⟨conj A,conj B,conj C,fun t ht => by simp [he _ ht]⟩

theorem four_dependent (p q r s : Fin 3 → ℂ) :
    ∃ a b c e : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0) ∧
      ∀ i, a*p i + b*q i + c*r i + e*s i = 0 := by
  let f : Fin 4 → Fin 3 → ℂ := ![p,q,r,s]
  have h : ¬ LinearIndependent ℂ f := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    simp at hc
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨g 0,g 1,g 2,g 3,?_,?_⟩
  · by_contra! h
    apply hi
    obtain ⟨h0,h1,h2,h3⟩ := h
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro j
    have he := congrFun hg j
    rw [Fin.sum_univ_four] at he
    simpa [f,add_assoc] using he

theorem fits_dependent {S : Finset ℝ} {p q r s : ℝ → ℂ} (hp : Fits S p)
    (hq : Fits S q) (hr : Fits S r) (hs : Fits S s) :
    ∃ a b c e : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0) ∧
      ∀ t ∈ S, a*p t + b*q t + c*r t + e*s t = 0 := by
  obtain ⟨A,B,C,hp⟩ := hp
  obtain ⟨D,E,F,hq⟩ := hq
  obtain ⟨G,H,K,hr⟩ := hr
  obtain ⟨L,M,N,hs⟩ := hs
  obtain ⟨a,b,c,e,hn,he⟩ := four_dependent ![A,B,C] ![D,E,F] ![G,H,K] ![L,M,N]
  have h₀ : a*A+b*D+c*G+e*L = 0 := he 0
  have h₁ : a*B+b*E+c*H+e*M = 0 := he 1
  have h₂ : a*C+b*F+c*K+e*N = 0 := he 2
  refine ⟨a,b,c,e,hn,fun t ht => ?_⟩
  rw [hp t ht,hq t ht,hr t ht,hs t ht]
  linear_combination (t:ℂ)^2 * h₀ + (t:ℂ) * h₁ + h₂

variable {P : Finset ℂ} {S : Finset ℝ} {j : ℝ → Pair} {x : Pair}

theorem fits_affine (hP : General P)
    (hsub : ∀ t ∈ S, (j t).1 ∈ P) (hs : 2 < (S.image (fun t => (j t).1)).card)
    (l : ℝ → ℝ) (hl : ∀ t ∈ S, l t ≠ 0) (h0 : Fits S (fun t => l t))
    (h1 : Fits S (fun t => (l t:ℂ)*(j t).1)) (h2 : Fits S (fun t => (l t:ℂ)*(j t).2)) :
    ∃ f : Map2, ∀ t ∈ S, f (j t).1 = (j t).2 := by
  obtain ⟨a,b,c,e,hn,he⟩ := fits_dependent h1 h1.conjugate h0 h2
  have hh : ∀ t ∈ S, a*(j t).1 + b*conj (j t).1 + c + e*(j t).2 = 0 := by
    intro t ht
    have h := he _ ht
    simp only [map_mul, Complex.conj_ofReal] at h
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hl t ht))
    linear_combination h
  have he' : e ≠ 0 := by
    rintro rfl
    have hsub' := Finset.image_subset_iff.mpr hsub
    obtain ⟨rfl,rfl,rfl⟩ := hP _ hsub' hs a b c (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      simpa using hh _ ht)
    simp at hn
  refine ⟨⟨-a/e,-b/e,-c/e⟩,fun t ht => ?_⟩
  change -a/e*(j t).1 + -b/e*conj (j t).1 + -c/e = (j t).2
  field_simp
  linear_combination -(hh t ht)

theorem quad_affine (hP : General P) (hsub : ∀ t ∈ S, (j t).1 ∈ P)
    (hs : 2 < (S.image (fun t => (j t).1)).card)
    (h : ∀ t ∈ S, Meets x (j t) t)
    (hb : GK.QuadBlock (vel x) S (fun t => vel (j t))) :
    ∃ f : Map2, ∀ t ∈ S, f (j t).1 = (j t).2 := by
  obtain ⟨u,v,hu,hv,A,B,C,hg⟩ := hb
  let l := fun t : ℝ => -(A*t^2+B*t+C)/2
  have hall : ∀ t ∈ S, l t ≠ 0 ∧
      (l t : ℂ)*(turn (j t)-turn x) = flat u + (t:ℂ)*flat v := by
    intro t ht
    obtain ⟨z,hz,he⟩ := hg t ht
    have hf := congrFun he 0
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, vel_zero, hu,hv, zero_add,
      add_zero, mul_one, mul_zero] at hf
    change z = l t at hf
    subst z
    refine ⟨hz, ?_⟩
    have h' := congrArg flat he
    simp only [flat_add, flat_scale,flat_vel] at h'
    change (l t:ℂ)*turn (j t) = flat u+(l t:ℂ)*turn x+(t:ℂ)*flat v at h'
    linear_combination h'
  have h0 : Fits S (fun t => l t) := by
    refine ⟨-(A:ℂ)/2,-(B:ℂ)/2,-(C:ℂ)/2,fun t _ => ?_⟩
    unfold l
    push_cast
    ring
  obtain ⟨a,b,c,he⟩ := h0
  refine fits_affine hP hsub hs l (fun t ht => (hall t ht).1) ⟨a,b,c,he⟩ ?_ ?_
  · refine ⟨a*x.1-flat v,b*x.1-flat u+I*flat v,c*x.1+I*flat u,fun t ht => ?_⟩
    linear_combination (l t:ℂ) * (endpoint_equations (h t ht)).1 +
      (-(t:ℂ)+I) * (hall t ht).2 + x.1 * (he t ht)
  · refine ⟨a*x.2-flat v,b*x.2-flat u-I*flat v,c*x.2-I*flat u,fun t ht => ?_⟩
    linear_combination (l t:ℂ) * (endpoint_equations (h t ht)).2 +
      (-(t:ℂ)-I) * (hall t ht).2 + x.2 * (he t ht)

/-- Planes and reguli rich in the line set can be discarded together by
removing the pairs which lie on large distance-preserving affine matches. -/
theorem crossing_estimate {L : Finset Pair} {m : ℕ} (hm : 2 ≤ m)
    (hP : Sites P) (hL : L ⊆ P ×ˢ P) (clean : ∀ i ∈ L, ¬ covered P m i)
    {E : Pair → Pair → Prop} {a : Pair → Pair → ℝ}
    (h : GK.Crossings L pos vel E a) (hsize : L.card ≤ m^2) :
    GK.edgeCount L E ≤ 168*m*L.card := by
  rw [show 168*m = 84*(2*m) by omega]
  apply GK.crossing_bound h (by nlinarith)
  rintro ⟨i,hi,S,g,hs,hg,hshape⟩
  have he : ∀ t ∈ S, Meets i (g t) t := fun t ht => (hg t ht).2
  have hsub : ∀ t ∈ S, g t ∈ P ×ˢ P := fun t ht => hL (hg t ht).1
  have hlen : ∀ t ∈ S, equalLengths (g t) i := fun t ht => meet_distance (he t ht)
  have hin := inj_meet he
  have hfib := pins_fiber hP.pins (hL hi) S g hin hsub hlen
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hmap : ∃ f : Map2, ∀ t ∈ S, f (g t).1 = (g t).2 := by
    rcases hshape with hpl | hq
    · exact plane_affine hne he hpl
    exact quad_affine hP.general (fun t ht => (mem_product.mp (hsub t ht)).1)
      (by omega) he hq
  obtain ⟨f,hf⟩ := hmap
  obtain ⟨t,ht⟩ := hne
  exact clean _ (hg t ht).1 (of_affine_family hP.pins (hL hi) hin hsub hlen f hf hs t ht)


end Nearby.DGap

end
end SourceDQuad

section SourceDUltra
/- # Asymptotic counting along one free ultrafilter -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem U_le : U ≤ atTop := Ultrafilter.of_le _

theorem u_not {p : ℕ → Prop} : (¬ ∀ᶠ n in U, p n) ↔ ∀ᶠ n in U, ¬p n := by
  rw [Filter.not_eventually]
  exact Ultrafilter.frequently_iff_eventually

theorem u_or {p q : ℕ → Prop} :
    (∀ᶠ n in U, p n ∨ q n) ↔ (∀ᶠ n in U, p n) ∨ ∀ᶠ n in U, q n :=
  Ultrafilter.eventually_or

theorem u_split (p : ℕ → Prop) : (∀ᶠ n in U, p n) ∨ ∀ᶠ n in U, ¬p n :=
  u_or.mp (Eventually.of_forall fun _ => em _)

theorem u_choose {α : Type*} [Nonempty α] {R : ℕ → α → Prop}
    (h : ∀ᶠ n in U, ∃ x, R n x) : ∃ f : ℕ → α, ∀ᶠ n in U, R n (f n) := by
  exact ⟨fun n => Classical.epsilon (R n),h.mono fun _ e => Classical.epsilon_spec e⟩

theorem u_all {α : Type*} [Nonempty α] {R : ℕ → α → Prop}
    (h : ∀ f : ℕ → α, ∀ᶠ n in U, R n (f n)) : ∀ᶠ n in U, ∀ x, R n x := by
  by_contra hn
  obtain ⟨f,hf⟩ := u_choose (R := fun n x => ¬ R n x)
    ((u_not.mp hn).mono (fun _ he => not_forall.mp he))
  exact (u_not.mpr hf) (h f)

theorem u_exists_lt {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {f : ℕ → α} (h : ∀ᶠ n in U, f n ∈ s) : ∃ x ∈ s, Tendsto f U (𝓝 x) := by
  apply hs.ultrafilter_le_nhds ((Ultrafilter.of (atTop : Filter ℕ)).map f)
  exact le_principal_iff.mpr h

theorem u_bounded {α : Type*} [NormedAddCommGroup α] [ProperSpace α]
    {f : ℕ → α} {B : ℝ} (h : ∀ᶠ n in U, ‖f n‖ ≤ B) :
    ∃ x, Tendsto f U (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := u_exists_lt (isCompact_closedBall (0 : α) B)
    (f := f) (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)
  exact ⟨x,hx⟩

theorem at_conj {f : ℕ → ℂ} {x : ℂ} (h : Tendsto f U (𝓝 x)) :
    Tendsto (fun n => conj (f n)) U (𝓝 (conj x)) :=
  (Complex.continuous_conj.tendsto _).comp h

theorem u_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    {f g : ℕ → α} {x y : α} (hx : Tendsto f U (𝓝 x)) (hy : Tendsto g U (𝓝 y))
    (h : ∀ᶠ n in U, f n = g n) : x = y :=
  tendsto_nhds_unique (hx.congr' h) hy

/-- Proportional size, with a fixed positive lower bound on the ratio. -/
def Large (a b : ℕ → ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in U, c * (b n : ℝ) < a n

def Small (a b : ℕ → ℕ) : Prop := ¬ Large a b

variable {a b d e : ℕ → ℕ}

theorem Small.le (h : Small a b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in U, (a n : ℝ) ≤ c * b n := by
  have H := u_not.mp (show ¬ ∀ᶠ n in U, c * (b n : ℝ) < a n from
    fun t => h ⟨c,hc,t⟩)
  exact H.mono fun _ t => le_of_not_gt t

theorem small_of_le (h : ∀ c : ℝ, 0 < c → ∀ᶠ n in U, (a n : ℝ) ≤ c * b n) :
    Small a b := by
  rintro ⟨c,hc,he⟩
  obtain ⟨_,h₁,h₂⟩ := (he.and (h c hc)).exists
  exact h₁.not_ge h₂

theorem Large.pos (h : Large a b) : ∀ᶠ n in U, 0 < a n := by
  obtain ⟨c,hc,he⟩ := h
  filter_upwards [he] with n hn
  exact_mod_cast (show (0:ℝ) < a n from lt_of_le_of_lt (by positivity) hn)

theorem Large.mono (h : Large a b) (he : ∀ᶠ n in U, a n ≤ d n) : Large d b := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,he] with n hn h'
  exact hn.trans_le (by exact_mod_cast h')

theorem Large.trans (h : Large a b) (h' : Large b d) : Large a d := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨r,hr,hg⟩ := h'
  refine ⟨c*r,by positivity,?_⟩
  filter_upwards [hh,hg] with n hn h'
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left h' hc).trans hn

theorem Large.of_mul_bound (h : Large a b) {C : ℝ} (hc : 0 < C)
    (he : ∀ᶠ n in U, (a n : ℝ) ≤ C * d n) : Large d b := by
  obtain ⟨c,hc',hg⟩ := h
  refine ⟨c/C,by positivity,?_⟩
  filter_upwards [he,hg] with n hn h'
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm _ C]
  exact h'.trans_le hn

theorem Small.mono (h : Small d b) (he : ∀ᶠ n in U, a n ≤ d n) : Small a b :=
  fun H => h (H.mono he)

theorem Small.add (h : Small a b) (h' : Small d b) :
    Small (fun n => a n + d n) b := by
  apply small_of_le
  intro c hc
  filter_upwards [h.le (half_pos hc),h'.le (half_pos hc)] with n hn hm
  push_cast
  linarith

theorem Small.mul (h : Small a b) (d : ℕ → ℕ) :
    Small (fun n => a n * d n) (fun n => b n * d n) := by
  apply small_of_le
  intro c hc
  filter_upwards [h.le hc] with n hn
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

theorem Large.of_not_small (h : ¬Small a b) : Large a b := not_not.mp h

end Nearby.DGap

end
end SourceDUltra

section SourceDFiber
/- # Macroscopic subsets and their limit points -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {α β : Type*}

abbrev num (X : ℕ → Finset α) : ℕ → ℕ := fun n => (X n).card

def fiber (Y : Finset β) (S : Finset (α × β)) (x : α) : Finset β :=
  Y.filter fun y => (x,y) ∈ S

theorem mem_fiber {Y : Finset β} {S : Finset (α × β)} {x : α} {y : β} :
    y ∈ fiber Y S x ↔ y ∈ Y ∧ (x,y) ∈ S := mem_filter

theorem fiber_sub (Y : Finset β) (S : Finset (α × β)) (x : α) : fiber Y S x ⊆ Y :=
  filter_subset _ _

theorem fiber_card {X : Finset α} {Y : Finset β} {S : Finset (α × β)}
    (hs : S ⊆ X ×ˢ Y) : S.card = ∑ x ∈ X, (fiber Y S x).card := by
  calc
    _ = ((X ×ˢ Y).filter (fun x => x ∈ S)).card := by
      rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
    _ = _ := by simp only [fiber,card_filter,sum_product]

theorem many_fibers {X : Finset α} {Y : Finset β} {S : Finset (α × β)}
    (hs : S ⊆ X ×ˢ Y) {c : ℝ} (hc : 0 < c)
    (he : c * (X.card : ℝ) * Y.card < S.card) :
    c/2 * (X.card : ℝ) <
      (X.filter (fun x => c/2 * Y.card < (fiber Y S x).card)).card := by
  let T := X.filter (fun x => c/2 * Y.card < (fiber Y S x).card)
  have hc' : (S.card : ℝ) = ∑ x ∈ X, ((fiber Y S x).card : ℝ) := by
    rw [fiber_card hs, Nat.cast_sum]
  have h : (S.card : ℝ) ≤
      X.card * (c/2 * Y.card) + T.card * (Y.card : ℝ) := by
    rw [hc']
    calc
      _ ≤ ∑ x ∈ X, (c/2 * Y.card +
          if c/2 * Y.card < (fiber Y S x).card then (Y.card : ℝ) else 0) := by
        refine sum_le_sum fun x _ => ?_
        split
        · exact le_add_of_nonneg_of_le (by positivity)
            (by exact_mod_cast (card_filter_le Y (fun y => (x,y) ∈ S)))
        · rename_i h'
          rw [add_zero]
          exact le_of_not_gt h'
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [T]
  change c / 2 * (X.card : ℝ) < (T.card : ℝ)
  by_contra! hsmall
  have hh := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) Y.card)
  linarith

theorem Large.fibers {X : ℕ → Finset α} {Y : ℕ → Finset β} {S : ℕ → Finset (α × β)}
    (h : Large (num S) (fun n => num X n * num Y n))
    (hs : ∀ᶠ n in U, S n ⊆ X n ×ˢ Y n) :
    ∃ T : ℕ → Finset α, (∀ᶠ n in U, T n ⊆ X n) ∧ Large (num T) (num X) ∧
      ∀ x : ℕ → α, (∀ᶠ n in U, x n ∈ T n) →
        Large (fun n => (fiber (Y n) (S n) (x n)).card) (num Y) := by
  obtain ⟨c,hc,he⟩ := h
  let T := fun n => (X n).filter
    (fun x => c/2 * (Y n).card < (fiber (Y n) (S n) x).card)
  refine ⟨T,Eventually.of_forall (fun n => filter_subset _ _),⟨c/2,half_pos hc,?_⟩,?_⟩
  · filter_upwards [he,hs] with n hn hsub
    rw [Nat.cast_mul, ← mul_assoc] at hn
    exact many_fibers hsub hc hn
  · intro x hx
    exact ⟨c/2,half_pos hc,hx.mono fun _ h' => (mem_filter.mp h').2⟩

/-- Limit points obtained by choosing one element from each set. -/
def Acc (S : ℕ → Finset ℂ) : Set ℂ :=
  {z | ∃ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ S n) ∧ Tendsto x U (𝓝 z)}

structure Cloud (P : ℕ → Finset ℂ) : Prop where
  sites : ∀ᶠ n in U, Sites (P n)
  grows : Tendsto (num P) U atTop
  radial : ∀ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ P n) → Tendsto (fun n => ‖x n‖) U (𝓝 1)
  spread : ∀ S : ℕ → Finset ℂ, (∀ᶠ n in U, S n ⊆ P n) → Large (num S) (num P) →
    (Acc S).Infinite

variable {P S : ℕ → Finset ℂ} {x : ℕ → ℂ} {z : ℂ}

theorem Cloud.limit (h : Cloud P) (hx : ∀ᶠ n in U, x n ∈ P n) :
    ∃ a : ℂ, Tendsto x U (𝓝 a) ∧ ‖a‖ = 1 := by
  have he := h.radial x hx
  obtain ⟨a,ha⟩ := u_bounded ((he.eventually_lt_const (show (1:ℝ) < 2 by norm_num)).mono
    (fun _ hy => hy.le))
  exact ⟨a,ha,tendsto_nhds_unique ha.norm he⟩

theorem Cloud.unit (h : Cloud P) (hx : ∀ᶠ n in U, x n ∈ P n) (he : Tendsto x U (𝓝 z)) :
    ‖z‖ = 1 := tendsto_nhds_unique he.norm (h.radial x hx)

theorem Cloud.grows_real (h : Cloud P) : Tendsto (fun n => (num P n : ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp h.grows

theorem Cloud.pos (h : Cloud P) : ∀ᶠ n in U, 0 < (P n).card :=
  h.grows.eventually (eventually_gt_atTop 0)

theorem Cloud.choose (h : Cloud P) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hg : Large (num S) (num P)) (t : Set ℂ) (ht : t.Finite) :
    ∃ (y : ℕ → ℂ) (a : ℂ), (∀ᶠ n in U, y n ∈ S n) ∧
      Tendsto y U (𝓝 a) ∧ ‖a‖ = 1 ∧ a ∉ t := by
  obtain ⟨a,⟨y,hy,he⟩,ha⟩ := (h.spread S hs hg).exists_notMem_finite ht
  exact ⟨y,a,hy,he,h.unit ((hy.and hs).mono fun _ hz => hz.2 hz.1) he,ha⟩

theorem Cloud.grow_subset (h : Cloud P) (hg : Large (num S) (num P)) :
    Tendsto (num S) U atTop := by
  obtain ⟨c,hc,he⟩ := hg
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [he,h.grows_real.eventually (eventually_ge_atTop ((k:ℝ)/c))] with n hn ht
  have hl := (div_le_iff₀ hc).mp ht
  rw [mul_comm] at hl
  exact_mod_cast (hl.trans hn.le)

end Nearby.DGap

end
end SourceDFiber

section SourceDHarmonic
/- # Quadratic identities on shrinking annuli -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {P S : ℕ → Finset ℂ}

theorem unit_mul {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

theorem unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; simp [h] at hz

theorem u_normed {n : ℕ} (a : ℕ → (Fin n → ℂ)) (ha : ∀ᶠ i in U, a i ≠ 0) :
    ∃ (l : ℕ → ℂ) (A : Fin n → ℂ), ‖A‖ = 1 ∧
      (∀ j, Tendsto (fun i => l i * a i j) U (𝓝 (A j))) ∧ (∀ᶠ i in U, l i ≠ 0) := by
  let l := fun i => (↑‖a i‖ : ℂ)⁻¹
  let f := fun i => l i • a i
  have he : ∀ᶠ i in U, ‖f i‖ = 1 := ha.mono fun _ h => norm_smul_inv_norm (𝕜 := ℂ) h
  obtain ⟨A,hA⟩ := u_bounded (f := f) (B := 1) (he.mono fun i h => h.le)
  exact ⟨l,A,u_eq hA.norm tendsto_const_nhds he,tendsto_pi_nhds.mp hA,
    ha.mono (fun _ h => inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)))⟩

def harmonic (a : Fin 5 → ℂ) (z : ℂ) : ℂ :=
  a 0*z^2 + a 1 * conj z ^ 2 + a 2 * z + a 3 * conj z + a 4

open Polynomial in
theorem harmonic_zero {a : Fin 5 → ℂ} {S : Set ℂ} (hs : S.Infinite)
    (hu : ∀ z ∈ S, ‖z‖ = 1) (h : ∀ z ∈ S, harmonic a z = 0) : a = 0 := by
  let p : Polynomial ℂ := C (a 0)*X^4 + C (a 2)*X^3 + C (a 4)*X^2 + C (a 3)*X + C (a 1)
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro z hz
    change p.eval z = Polynomial.eval z 0
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X,eval_zero]
    have hh := h z hz
    unfold harmonic at hh
    linear_combination z^2 * hh - (a 1*(z*conj z+1)+a 3*z) * unit_mul (hu z hz)
  have H (i : ℕ) := congrArg (fun q : Polynomial ℂ => q.coeff i) he
  have h0 := H 4
  have h1 := H 0
  have h2 := H 3
  have h3 := H 1
  have h4 := H 2
  norm_num only [p,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,
    if_true,if_false,zero_add,add_zero,reduceCtorEq] at h0 h1 h2 h3 h4
  exact funext fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

theorem Cloud.harmonic_rigid (h : Cloud P) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hg : Large (num S) (num P)) :
    ∀ᶠ n in U, ∀ a : Fin 5 → ℂ, (∀ z ∈ S n, harmonic a z = 0) → a = 0 := by
  by_contra ht
  have hb : ∀ᶠ n in U, ∃ a : Fin 5 → ℂ, a ≠ 0 ∧ ∀ z ∈ S n, harmonic a z = 0 := by
    filter_upwards [u_not.mp ht] with i hi
    push Not at hi
    obtain ⟨a,ha,hn⟩ := hi
    exact ⟨a,hn,ha⟩
  obtain ⟨a,ha⟩ := u_choose hb
  obtain ⟨l,A,hA,hl,-⟩ := u_normed a (ha.mono fun _ e => e.1)
  have hz : A = 0 := by
    apply harmonic_zero (h.spread S hs hg)
    · rintro z ⟨x,hx,he⟩
      exact h.unit ((hx.and hs).mono fun _ hz => hz.2 hz.1) he
    · rintro z ⟨x,hx,he⟩
      have hh := ((((hl 0).mul (he.pow 2)).add ((hl 1).mul ((at_conj he).pow 2))).add
        ((hl 2).mul he)).add ((hl 3).mul (at_conj he))
      apply u_eq (hh.add (hl 4)) tendsto_const_nhds
      filter_upwards [hx,ha] with i hi ha'
      have H := ha'.2 (x i) hi
      unfold harmonic at H
      linear_combination l i * H
  simp [hz] at hA

/-- Independence of the five nonradial monomials on any positive fraction. -/
theorem Cloud.coeff_rigid (h : Cloud P) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hg : Large (num S) (num P)) :
    ∀ᶠ n in U, ∀ a b c d e : ℂ,
      (∀ z ∈ S n, a*z^2+b*conj z^2+c*z+d*conj z+e = 0) → a = 0 ∧ b = 0 := by
  filter_upwards [h.harmonic_rigid hs hg] with n hn
  intro a b c d e hab
  have hh := hn ![a,b,c,d,e] hab
  exact ⟨congrFun hh 0, congrFun hh 1⟩

end Nearby.DGap

end
end SourceDHarmonic

section SourceDMotion
/- # Direct motions of the plane -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

structure Motion where
  z : ℂ
  b : ℂ
  unit : ‖z‖ = 1
  deriving DecidableEq

namespace Motion

theorem ext {g h : Motion} (hz : g.z = h.z) (hb : g.b = h.b) : g = h := by
  cases g
  cases h
  congr

instance : CoeFun Motion (fun _ => ℂ → ℂ) := ⟨fun g x => g.z*x+g.b⟩

theorem app (g : Motion) (x : ℂ) : g x = g.z*x+g.b := rfl

instance : One Motion := ⟨⟨1,0,norm_one⟩⟩
instance : Mul Motion := ⟨fun g h => ⟨g.z*h.z,g.z*h.b+g.b,by simp [g.unit,h.unit]⟩⟩
instance : Inv Motion :=
  ⟨fun g => ⟨conj g.z,-(conj g.z*g.b),by simp [g.unit]⟩⟩

@[simp] theorem one_z : (1:Motion).z = 1 := rfl
@[simp] theorem one_b : (1:Motion).b = 0 := rfl
@[simp] theorem mul_z (g h : Motion) : (g*h).z = g.z*h.z := rfl
@[simp] theorem mul_b (g h : Motion) : (g*h).b = g.z*h.b+g.b := rfl
@[simp] theorem inv_z (g : Motion) : g⁻¹.z = conj g.z := rfl
@[simp] theorem inv_b (g : Motion) : g⁻¹.b = -(conj g.z*g.b) := rfl

@[simp] theorem z_conj (g : Motion) : g.z * conj g.z = 1 := unit_mul g.unit
@[simp] theorem conj_z (g : Motion) : conj g.z * g.z = 1 := by rw [mul_comm,z_conj]

instance : Group Motion where
  mul_assoc g h k := by apply Motion.ext <;> simp only [mul_b,mul_z] <;> ring
  one_mul g := by apply Motion.ext <;> simp
  mul_one g := by apply Motion.ext <;> simp
  inv_mul_cancel g := by apply Motion.ext <;> simp

instance : Inhabited Motion := ⟨1⟩

@[simp] theorem one_app (x : ℂ) : (1:Motion) x = x := by simp
theorem mul_app (g h : Motion) (x : ℂ) : (g*h) x = g (h x) := by
  simp only [mul_z,mul_b]
  ring

@[simp] theorem inv_app (g : Motion) (x : ℂ) : g⁻¹ (g x) = x := by
  rw [← mul_app,inv_mul_cancel,one_app]

@[simp] theorem app_inv (g : Motion) (x : ℂ) : g (g⁻¹ x) = x := by
  rw [← mul_app,mul_inv_cancel,one_app]

theorem inj (g : Motion) : Function.Injective g := fun x y h => by
  rw [← inv_app g x,h,inv_app]

theorem sub (g : Motion) (x y : ℂ) : g x - g y = g.z*(x-y) := by
  rw [app,app]
  ring

@[simp] theorem dist (g : Motion) (x y : ℂ) : ‖g x - g y‖ = ‖x-y‖ := by
  rw [sub,norm_mul,g.unit,one_mul]

theorem unique {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g x = h x) (hy : g y = h y) : g = h := by
  have he : g.z = h.z := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← sub,← sub,hx,hy]
  refine Motion.ext he ?_
  rw [app,app,he] at hx
  exact add_left_cancel hx

def trans (b : ℂ) : Motion := ⟨1,b,norm_one⟩

@[simp] theorem trans_z (b : ℂ) : (trans b).z = 1 := rfl
@[simp] theorem trans_b (b : ℂ) : (trans b).b = b := rfl
@[simp] theorem trans_app (b x : ℂ) : trans b x = x + b := by simp

theorem eq_trans {g : Motion} (h : g.z = 1) : g = trans g.b := Motion.ext h rfl

def moved (g : Motion) (P : Finset ℂ) := P.image g
def hits (g : Motion) (P Q : Finset ℂ) := P.filter (fun x => g x ∈ Q)

@[simp] theorem moved_card (g : Motion) (P : Finset ℂ) : (g.moved P).card = P.card :=
  card_image_of_injective _ g.inj

@[simp] theorem one_moved (P : Finset ℂ) : (1:Motion).moved P = P := by
  ext x
  simp [moved]

theorem mul_moved (g h : Motion) (P : Finset ℂ) :
    (g*h).moved P = g.moved (h.moved P) := by
  simp only [moved,image_image]
  exact image_congr (fun _ _ => mul_app _ _ _)

theorem moved_inter (g : Motion) (P Q : Finset ℂ) :
    g.moved P ∩ g.moved Q = g.moved (P ∩ Q) :=
  (image_inter _ _ g.inj).symm

theorem moved_hits (g : Motion) (P Q : Finset ℂ) :
    g.moved (g.hits P Q) = g.moved P ∩ Q := by
  ext y
  simp only [moved,hits,mem_image,mem_filter,mem_inter]
  grind

theorem hit_card (g : Motion) (P Q : Finset ℂ) :
    (g.hits P Q).card = (g.moved P ∩ Q).card := by
  rw [← moved_hits,moved_card]

theorem quotient_hits (g h : Motion) (P : Finset ℂ) :
    ((g⁻¹*h).hits P P).card = (g.moved P ∩ h.moved P).card := by
  rw [hit_card,← moved_card g,← moved_inter,← mul_moved,mul_inv_cancel_left,inter_comm]

end Motion
end Nearby.DGap

end
end SourceDMotion

section SourceDCount
/- # Counting partial isometries by equal segments -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def segments (P Q : Finset ℂ) : Finset (Pair × Pair) :=
  ((P ×ˢ Q) ×ˢ (P ×ˢ Q)).filter fun e => e.1.1 ≠ e.2.1 ∧ equalLengths e.1 e.2

theorem mem_segments {P Q : Finset ℂ} {x y : Pair} :
    (x,y) ∈ segments P Q ↔ x ∈ P ×ˢ Q ∧ y ∈ P ×ˢ Q ∧
      x.1 ≠ y.1 ∧ equalLengths x y := by
  simp only [segments,mem_filter,mem_product,and_assoc]

theorem segments_le {P Q : Finset ℂ} (hq : Pins Q) :
    (segments P Q).card ≤ P.card*Q.card*(P.card*2) := by
  have hh : segments P Q ⊆ (P ×ˢ Q) ×ˢ (P ×ˢ Q) := filter_subset _ _
  rw [fiber_card hh,← card_product]
  have h : ∀ x ∈ P ×ˢ Q, (fiber (P ×ˢ Q) (segments P Q) x).card ≤ P.card*2 := by
    intro x hx
    let T := fiber (P ×ˢ Q) (segments P Q) x
    have ht : T ⊆ P ×ˢ Q := fiber_sub _ _ _
    change T.card ≤ _
    rw [fiber_card ht]
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul P _ 2 (fun p _ => ?_)
    refine (card_le_card ?_).trans (hq _ (mem_product.mp hx).2 ‖p-x.1‖)
    intro q hq'
    obtain ⟨hq'',ht'⟩ := mem_fiber.mp hq'
    have h' := (mem_segments.mp (mem_fiber.mp ht').2).2.2.2
    exact mem_filter.mpr ⟨hq'',h'.reverse.symm⟩
  simpa only [smul_eq_mul] using sum_le_card_nsmul (P ×ˢ Q) _ _ h

namespace Motion

def fit (x y : Pair) : Motion :=
  if h : x.1 ≠ y.1 ∧ equalLengths x y then
    ⟨(x.2-y.2)/(x.1-y.1), x.2 - (x.2-y.2)/(x.1-y.1)*x.1,by
      rw [norm_div,← h.2,div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.1))]⟩
  else 1

theorem fit_app {x y : Pair} (h : x.1 ≠ y.1) (he : equalLengths x y) :
    fit x y x.1 = x.2 ∧ fit x y y.1 = y.2 := by
  rw [fit,dif_pos ⟨h,he⟩]
  change ((x.2-y.2)/(x.1-y.1))*x.1 + (x.2 - (x.2-y.2)/(x.1-y.1)*x.1) = x.2 ∧
    ((x.2-y.2)/(x.1-y.1))*y.1 + (x.2 - (x.2-y.2)/(x.1-y.1)*x.1) = y.2
  have hn := sub_ne_zero.mpr h
  constructor
  · ring
  · field_simp
    ring

theorem fit_eq {x y : Pair} (h : x.1 ≠ y.1) {g : Motion}
    (hx : g x.1 = x.2) (hy : g y.1 = y.2) : fit x y = g := by
  have he : equalLengths x y := by
    unfold equalLengths
    rw [← hx,← hy,dist]
  obtain ⟨h₁,h₂⟩ := fit_app h he
  exact unique h (h₁.trans hx.symm) (h₂.trans hy.symm)

def realize (a : (_g : Motion) × Pair) : Pair × Pair :=
  ((a.2.1,a.1 a.2.1),(a.2.2,a.1 a.2.2))

theorem off_inj (P Q : Finset ℂ) (S : Finset Motion) :
    Set.InjOn realize (↑(S.sigma fun g => (g.hits P Q).offDiag)) := by
  rintro ⟨g,x,y⟩ ha ⟨g',x',y'⟩ _ hh
  have hx : x = x' := congrArg (fun t => t.1.1) hh
  have hy : y = y' := congrArg (fun t => t.2.1) hh
  subst x' y'
  have hn : x ≠ y := (mem_offDiag.mp (mem_sigma.mp ha).2).2.2
  have he := unique (g := g) (h := g') hn (congrArg (fun t => t.1.2) hh)
    (congrArg (fun t => t.2.2) hh)
  subst g'
  rfl

theorem off_maps (P Q : Finset ℂ) (S : Finset Motion) :
    Set.MapsTo realize (↑(S.sigma fun g => (g.hits P Q).offDiag)) (↑(segments P Q)) := by
  rintro ⟨g,x,y⟩ ha
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp (mem_sigma.mp ha).2
  exact mem_segments.mpr ⟨mem_product.mpr (mem_filter.mp hx),mem_product.mpr
    (mem_filter.mp hy),hn,(dist g x y).symm⟩

theorem off_card {P Q : Finset ℂ} (h : Pins Q) (S : Finset Motion) :
    (∑ g ∈ S, (g.hits P Q).offDiag.card) ≤ P.card * Q.card * (P.card * 2) := by
  rw [← card_sigma]
  exact (card_le_card_of_injOn realize (off_maps P Q S) (off_inj P Q S)).trans
    (segments_le h)

def choices (P Q : Finset ℂ) : Finset Motion :=
  (segments P Q).image fun t => fit t.1 t.2

theorem mem_choices {P Q : Finset ℂ} {g : Motion} (h : 1 < (g.hits P Q).card) :
    g ∈ choices P Q := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp h
  refine mem_image.mpr ⟨((x,g x),(y,g y)),mem_segments.mpr
    ⟨mem_product.mpr (mem_filter.mp hx),mem_product.mpr (mem_filter.mp hy),hn,
      (dist g x y).symm⟩,?_⟩
  exact fit_eq hn rfl rfl

def rich (P Q : Finset ℂ) (c : ℝ) : Finset Motion :=
  (choices P Q).filter fun g => c*P.card ≤ ((g.hits P Q).card : ℝ)

theorem mem_rich {P Q : Finset ℂ} {g : Motion} {c : ℝ} (hn : 2 ≤ c*P.card) :
    g ∈ rich P Q c ↔ c*P.card ≤ ((g.hits P Q).card : ℝ) := by
  rw [rich,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_choices (by exact_mod_cast
    ((show (1:ℝ) < 2 by norm_num).trans_le (hn.trans h))),h⟩⟩

theorem rich_bound {P Q : Finset ℂ} (hq : Pins Q) (hQ : Q.card = P.card)
    {c : ℝ} (hc : 0 < c) (hn : 2 ≤ c*P.card)
    {S : Finset Motion} (h : ∀ g ∈ S, c * P.card ≤ ((g.hits P Q).card : ℝ)) :
    (S.card:ℝ) ≤ (4/c^2) * P.card := by
  have hp : (0:ℝ) < P.card := pos_of_mul_pos_right (by linarith : 0 < c*P.card) hc.le
  have hu : (S.card:ℝ) * ((c * P.card)^2 / 2) ≤
      (P.card:ℝ) * P.card * (P.card * 2) := by
    calc
      _ = ∑ _ ∈ S, (c*P.card)^2 / 2 := by simp
      _ ≤ ∑ g ∈ S, ((g.hits P Q).offDiag.card:ℝ) := by
        refine sum_le_sum fun g hg => ?_
        have h₁ := h g hg
        have h₂ := hn.trans h₁
        have h₃ : (g.hits P Q).card ≤ (g.hits P Q).card * (g.hits P Q).card :=
          Nat.le_mul_of_pos_left _ (by exact_mod_cast (show (0:ℝ) < (g.hits P Q).card by
            linarith))
        rw [offDiag_card,Nat.cast_sub h₃,Nat.cast_mul]
        nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr h₁]
      _ ≤ _ := by
        have hu := off_card (P := P) hq S
        rw [hQ] at hu
        exact_mod_cast hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (c * P.card)^2 / 2 by positivity)
  have he : 4/c^2 * P.card * ((c * P.card)^2 / 2) =
      (P.card:ℝ) * P.card * (P.card * 2) := by field_simp; ring
  rwa [he]

theorem rich_card {P Q : Finset ℂ} (hq : Pins Q) (hQ : Q.card = P.card)
    {c : ℝ} (hc : 0 < c) (hn : 2 ≤ c*P.card) :
    ((rich P Q c).card:ℝ) ≤ (4/c^2) * P.card :=
  rich_bound hq hQ hc hn (fun _ hg => (mem_filter.mp hg).2)

end Motion
end Nearby.DGap

end
end SourceDCount

section SourceDSimple
/- # Simple rotations give a crossing graph -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open Complex (I)
open Motion (fit)
abbrev Edge := Pair × Pair

def tag (x : Pair) : ℂ := x.1*x.2

def aligned (x y : Pair) : Prop :=
  ‖tag x-tag y‖ ≤ ‖x.1*y.2-y.1*x.2‖

def simple (P : Finset ℂ) (x y : Pair) : Prop :=
  x.1 ≠ y.1 ∧ equalLengths x y ∧ aligned x y ∧
  (fit x y).z ≠ 1 ∧ ((fit x y).hits P P).card ≤ 2

def cayley (z : ℂ) := I*(z+1)/(z-1)
def param (x y : Pair) : ℝ := (cayley (fit x y).z).re

variable {x y t : Pair} {P : Finset ℂ} {z : ℂ}

theorem cayley_real (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ((cayley z).re:ℂ) = cayley z := by
  apply Complex.conj_eq_iff_re.mp
  rw [cayley,map_div₀,map_mul,map_add,map_sub,map_one,Complex.conj_I]
  have hc : conj z ≠ 1 := by
    intro h
    exact hne (by simpa [h] using unit_mul hz)
  rw [div_eq_div_iff (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hne)]
  linear_combination (-2*I) * unit_mul hz

theorem cayley_inj {w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (h : cayley z = cayley w) :
    z = w := by
  rw [cayley,cayley,div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw)] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (-1/2:ℂ)*h

theorem fit_reverse (h : x.1 ≠ y.1) (he : equalLengths x y) :
    fit y x = fit x y := by
  obtain ⟨hx,hy⟩ := Motion.fit_app h he
  exact Motion.fit_eq (Ne.symm h) hy hx

theorem aligned.reverse (h : aligned x y) : aligned y x := by
  unfold aligned
  rw [norm_sub_rev,norm_sub_rev (y.1*x.2)]
  exact h

theorem simple.reverse (h : simple P x y) : simple P y x := by
  obtain ⟨hne,he,ha,hh⟩ := h
  exact ⟨Ne.symm hne,he.reverse,ha.reverse,by rw [fit_reverse hne he]; exact hh⟩

theorem rotation_crossing (h : x.1 ≠ y.1) (he : equalLengths x y) (hn : (fit x y).z ≠ 1) :
    Meets x y (param x y) := by
  apply of_meet_equation _ (fun e => h (congrArg Prod.fst e))
  let g := fit x y
  obtain ⟨hx,hy⟩ := Motion.fit_app h he
  have hh : x.2-y.2 = g.z*(x.1-y.1) := by rw [← hx,← hy,Motion.sub]
  rw [param,cayley_real (fit x y).unit hn,cayley]
  unfold mid turn
  change _ + I*(g.z+1)/(g.z-1) * _ = _ + I*(g.z+1)/(g.z-1)*_
  have hne : g.z - 1 ≠ 0 := sub_ne_zero.mpr hn
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -2 * hh

theorem simple.same_motion (h : simple P x y) (h' : simple P x t)
    (he : param x y = param x t) : fit x y = fit x t := by
  obtain ⟨hx,-⟩ := Motion.fit_app h.1 h.2.1
  obtain ⟨hx',-⟩ := Motion.fit_app h'.1 h'.2.1
  have hz : (fit x y).z = (fit x t).z := by
    apply cayley_inj h.2.2.2.1 h'.2.2.2.1
    have hc := congrArg Complex.ofReal he
    rwa [param,param,cayley_real (fit x y).unit h.2.2.2.1,
      cayley_real (fit x t).unit h'.2.2.2.1] at hc
  refine Motion.ext hz ?_
  have ha := hx.trans hx'.symm
  rw [Motion.app,Motion.app,hz] at ha
  exact add_left_cancel ha

theorem simple.inj (hx : x ∈ P ×ˢ P) (hy : y ∈ P ×ˢ P) (ht : t ∈ P ×ˢ P)
    (h : simple P x y) (h' : simple P x t) (he : param x y = param x t) : y = t := by
  obtain ⟨hx',hy'⟩ := Motion.fit_app h.1 h.2.1
  have ht' := (Motion.fit_app h'.1 h'.2.1).2
  rw [← h.same_motion h' he] at ht'
  have hm {u : Pair} (hu : u ∈ P ×ˢ P) (he : fit x y u.1 = u.2) :
      u.1 ∈ (fit x y).hits P P :=
    mem_filter.mpr ⟨(mem_product.mp hu).1,by rw [he]; exact (mem_product.mp hu).2⟩
  have hf : ({x.1,y.1} : Finset ℂ) = (fit x y).hits P P := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (hm hx hx') (singleton_subset_iff.mpr (hm hy hy'))
    · rw [card_pair h.1]
      exact h.2.2.2.2
  have hh := hm ht ht'
  rw [← hf,mem_insert,mem_singleton] at hh
  have h₁ := (hh.resolve_left (Ne.symm h'.1)).symm
  exact Prod.ext h₁ (hy'.symm.trans (by rw [h₁,ht']))

theorem simple_crossings {L : Finset Pair} (hl : L ⊆ P ×ˢ P) :
    GK.Crossings L pos vel (simple P) param :=
  ⟨fun _ _ => rfl,fun _ _ _ _ h => h.reverse,
    fun _ _ _ _ h => rotation_crossing h.1 h.2.1 h.2.2.2.1,
    fun _ hx _ hy h _ ht h' he => simple.inj (hl hx) (hl hy) (hl ht) h h' he⟩

end Nearby.DGap

end
end SourceDSimple

section SourceDChord
/- # Degeneracies of aligned chords of the unit circle -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {p q r s u v z : ℂ}

theorem chord (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (he : ‖p-r‖ = ‖q-s‖) : p*q = r*s ∨ p*s = r*q := by
  have hh : (p-r)*conj (p-r) = (q-s)*conj (q-s) := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,he]
  rw [map_sub,map_sub,← Complex.inv_eq_conj hp,← Complex.inv_eq_conj hq,
    ← Complex.inv_eq_conj hr,← Complex.inv_eq_conj hs] at hh
  have hp' := unit_ne hp
  have hq' := unit_ne hq
  have hr' := unit_ne hr
  have hs' := unit_ne hs
  field_simp at hh
  rw [← sub_eq_zero,← sub_eq_zero (a := p*s),← mul_eq_zero]
  linear_combination -hh

theorem unit_sum (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+v = p+r) (hn : p+r ≠ 0) : u = p ∨ u = r := by
  have hh := congrArg (fun x : ℂ => conj x) he
  simp only [map_add,← Complex.inv_eq_conj hp,← Complex.inv_eq_conj hr,
    ← Complex.inv_eq_conj hu,← Complex.inv_eq_conj hv] at hh
  have hp' := unit_ne hp
  have hr' := unit_ne hr
  have hu' := unit_ne hu
  have hv' := unit_ne hv
  field_simp at hh
  have hpr : p*r = u*v := by
    apply mul_left_cancel₀ hn
    linear_combination hh - p*r*he
  rw [← sub_eq_zero,← sub_eq_zero (a := u) (b := r),← mul_eq_zero]
  linear_combination hpr + u*he

theorem opposite_images (hne : p ≠ r) (ha : p*q = r*s) (he : q-s = z*(p-r)) :
    q = -z*r ∧ s = -z*p := by
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha - r * he
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha - p * he

theorem third_image (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (hne : p ≠ r) (hn : p+r ≠ 0) (ha : p*q = r*s)
    (he : q-s = z*(p-r)) (he' : q-v = z*(p-u)) :
    u = p ∨ u = r := by
  have hh : v = -z*(p+r-u) := by
    linear_combination (opposite_images hne ha he).1 - he'
  rw [hh,norm_mul,norm_neg,hz,one_mul] at hv
  exact unit_sum hp hr hu hv (by ring) hn

variable {P : ℕ → Finset ℂ} {x y : ℕ → Pair}

structure PairLimit (x : ℕ → Pair) (p q : ℂ) : Prop where
  left : Tendsto (fun n => (x n).1) U (𝓝 p)
  right : Tendsto (fun n => (x n).2) U (𝓝 q)
  left_unit : ‖p‖ = 1
  right_unit : ‖q‖ = 1

theorem Cloud.limit_pair (h : Cloud P) (hx : ∀ᶠ n in U, x n ∈ P n ×ˢ P n) :
    ∃ p q, PairLimit x p q := by
  obtain ⟨p,hp,hp'⟩ := h.limit (x := fun n => (x n).1) (hx.mono
    fun _ e => (mem_product.mp e).1)
  obtain ⟨q,hq,hq'⟩ := h.limit (x := fun n => (x n).2) (hx.mono
    fun _ e => (mem_product.mp e).2)
  exact ⟨p,q,hp,hq,hp',hq'⟩

theorem PairLimit.tag (hx : PairLimit x p q) :
    Tendsto (fun n => DGap.tag (x n)) U (𝓝 (p*q)) := hx.left.mul hx.right

theorem PairLimit.aligned (hx : PairLimit x p q) (hy : PairLimit y r s)
    (he : ∀ᶠ n in U, equalLengths (x n) (y n))
    (ha : ∀ᶠ n in U, DGap.aligned (x n) (y n)) : p*q = r*s := by
  have hd := u_eq (hx.left.sub hy.left).norm (hx.right.sub hy.right).norm he
  rcases chord hx.left_unit hx.right_unit hy.left_unit hy.right_unit hd with h|h
  · exact h
  have hi := le_of_tendsto_of_tendsto (hx.tag.sub hy.tag).norm
    ((hx.left.mul hy.right).sub (hy.left.mul hx.right)).norm ha
  simpa [h,sub_eq_zero] using hi

end Nearby.DGap

end
end SourceDChord

section SourceDScale
/- # Uniform bounds at a vanishing scale -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open Motion (fit)

/-- Uniformize a pointwise statement for all choices from a finite family. -/
theorem u_upper {α : Type*} [Nonempty α] (S : ℕ → Finset α) (f : ℕ → α → ℝ)
    (h : ∀ x : ℕ → α, (∀ᶠ n in U, x n ∈ S n) →
      ∃ a : ℝ, a ≤ 0 ∧ Tendsto (fun n => f n (x n)) U (𝓝 a)) :
    ∃ r : ℕ → ℝ, Tendsto r U (𝓝 0) ∧ (∀ n, 0 < r n) ∧
      ∀ᶠ n in U, ∀ x ∈ S n, f n x ≤ r n := by
  let d := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hd : Tendsto d U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U_le
  have hp : ∀ n, 0 < d n := by intro n; unfold d; positivity
  rcases u_split (fun n => (S n).Nonempty) with h₁|h₁
  · obtain ⟨x,hx⟩ := u_choose (R := fun n x => x ∈ S n ∧ ∀ y ∈ S n, f n y ≤ f n x)
      (h₁.mono fun n hn => (S n).exists_max_image _ hn)
    obtain ⟨a,ha,hl⟩ := h x (hx.mono fun _ e => e.1)
    refine ⟨fun n => max (f n (x n)) (d n),?_,fun n => (hp n).trans_le (le_max_right _ _),?_⟩
    · simpa only [max_eq_right ha] using hl.max hd
    exact hx.mono fun n e y hy => (e.2 y hy).trans (le_max_left _ _)
  · exact ⟨d,hd,hp,h₁.mono fun n hn x hx => (hn ⟨x,hx⟩).elim⟩

def ordered (P : Finset ℂ) : Finset Edge :=
  (segments P P).filter (fun e => aligned e.1 e.2)

theorem mem_ordered {P : Finset ℂ} {x y : Pair} :
    (x,y) ∈ ordered P ↔ x ∈ P ×ˢ P ∧ y ∈ P ×ˢ P ∧ x.1 ≠ y.1 ∧
      equalLengths x y ∧ aligned x y := by
  simp only [ordered,mem_filter,mem_segments,and_assoc]

def sep (x y : Pair) : ℝ := min ‖x.1-y.1‖ (min ‖x.1+y.1‖ ‖x.1+y.2‖)

def cost (x y : Pair) (a : ℂ) : ℝ :=
  if (fit x y).z = 1 then sep x y else min (sep x y) (min ‖a-x.1‖ ‖a-y.1‖)

def trials (P : Finset ℂ) :=
  (ordered P ×ˢ P).filter (fun t => (fit t.1.1 t.1.2) t.2 ∈ P)

variable {P : ℕ → Finset ℂ} {x y : ℕ → Pair} {a : ℕ → ℂ}

theorem Cloud.limit_ordered (h : Cloud P) (he : ∀ᶠ n in U, (x n,y n) ∈ ordered (P n)) :
    ∃ p q r s, PairLimit x p q ∧ PairLimit y r s ∧ p*q = r*s := by
  have H := he.mono (fun _ e => mem_ordered.mp e)
  obtain ⟨p,q,hx⟩ := h.limit_pair (x := x) (H.mono fun _ e => e.1)
  obtain ⟨r,s,hy⟩ := h.limit_pair (x := y) (H.mono fun _ e => e.2.1)
  exact ⟨p,q,r,s,hx,hy,hx.aligned hy (H.mono fun _ e => e.2.2.2.1)
    (H.mono fun _ e => e.2.2.2.2)⟩

theorem Cloud.tag_scale (h : Cloud P) :
    ∃ r : ℕ → ℝ, Tendsto r U (𝓝 0) ∧ (∀ n, 0 < r n) ∧
    ∀ᶠ n in U, ∀ e ∈ ordered (P n), ‖tag e.1 - tag e.2‖ ≤ r n := by
  apply u_upper
  intro t ht
  obtain ⟨p,q,r,s,hx,hy,he⟩ := h.limit_ordered (x := fun n => (t n).1)
    (y := fun n => (t n).2) ht
  exact ⟨_,by simp [he],(hx.tag.sub hy.tag).norm⟩

theorem Cloud.cost_limit (h : Cloud P)
    (he : ∀ᶠ n in U, (x n,y n) ∈ ordered (P n))
    (ha : ∀ᶠ n in U, a n ∈ (fit (x n) (y n)).hits (P n) (P n)) :
    ∃ b : ℝ, b ≤ 0 ∧ Tendsto (fun n => cost (x n) (y n) (a n)) U (𝓝 b) := by
  obtain ⟨p,q,r,s,hx,hy,hxy⟩ := h.limit_ordered he
  let g := fun n => fit (x n) (y n)
  obtain ⟨z,hz⟩ := u_bounded (f := fun n => (g n).z) (B := 1)
    (Eventually.of_forall fun _ => (Motion.unit _).le)
  have hz' : ‖z‖ = 1 := u_eq hz.norm tendsto_const_nhds
    (Eventually.of_forall fun _ => Motion.unit _)
  have hg : ∀ᶠ n in U, g n (x n).1 = (x n).2 ∧ g n (y n).1 = (y n).2 := by
    filter_upwards [he] with n hn
    obtain ⟨_,_,hn',hd,_⟩ := mem_ordered.mp hn
    exact Motion.fit_app hn' hd
  have heq : q-s = z*(p-r) := by
    apply u_eq (hx.right.sub hy.right) (hz.mul (hx.left.sub hy.left))
    filter_upwards [hg] with n hn
    rw [← hn.1,← hn.2,Motion.sub]
  let d := min ‖p-r‖ (min ‖p+r‖ ‖p+s‖)
  have hd : Tendsto (fun n => sep (x n) (y n)) U (𝓝 d) :=
    (hx.left.sub hy.left).norm.min ((hx.left.add hy.left).norm.min (hx.left.add hy.right).norm)
  have hn : 0 < d → p ≠ r ∧ p+r ≠ 0 ∧ p+s ≠ 0 := by
    intro ht
    simpa only [d,lt_min_iff,norm_pos_iff,sub_ne_zero] using ht
  rcases u_split (fun n => (g n).z = 1) with ht|ht
  · refine ⟨d,?_,hd.congr' (ht.mono fun n e => (if_pos e).symm)⟩
    by_contra! hne
    obtain ⟨h₁,_,h₃⟩ := hn hne
    have hu : z = 1 := u_eq hz tendsto_const_nhds ht
    have hh := (opposite_images h₁ hxy heq).2
    exact h₃ (by rw [hh,hu]; ring)
  obtain ⟨u,hu,hu'⟩ := h.limit (x := a) (ha.mono fun _ e => (mem_filter.mp e).1)
  obtain ⟨v,hv,hv'⟩ := h.limit (x := fun n => g n (a n))
    (ha.mono fun _ e => (mem_filter.mp e).2)
  have he' : q-v = z*(p-u) := by
    apply u_eq (hx.right.sub hv) (hz.mul (hx.left.sub hu))
    filter_upwards [hg] with n hn
    rw [← hn.1,Motion.sub]
  refine ⟨min d (min ‖u-p‖ ‖u-r‖),?_,(hd.min
    ((hu.sub hx.left).norm.min (hu.sub hy.left).norm)).congr'
      (ht.mono fun n e => (if_neg e).symm)⟩
  by_contra! hne
  obtain ⟨hd',h₁,h₂⟩ := (show 0 < d ∧ 0 < ‖u-p‖ ∧ 0 < ‖u-r‖ by
    simpa only [lt_min_iff] using hne)
  obtain ⟨hn₁,hn₂,_⟩ := hn hd'
  rcases third_image hx.left_unit hy.left_unit hu' hv' hz' hn₁ hn₂ hxy heq he' with h|h
  · simp [h] at h₁
  · simp [h] at h₂

theorem Cloud.cost_scale (h : Cloud P) :
    ∃ r : ℕ → ℝ, Tendsto r U (𝓝 0) ∧ (∀ n, 0 < r n) ∧
    ∀ᶠ n in U, ∀ t ∈ trials (P n), cost t.1.1 t.1.2 t.2 ≤ r n := by
  apply u_upper
  intro t ht
  apply h.cost_limit (x := fun n => (t n).1.1) (y := fun n => (t n).1.2)
    (a := fun n => (t n).2)
  · exact ht.mono fun _ e => (mem_product.mp (mem_filter.mp e).1).1
  · exact ht.mono fun _ e => mem_filter.mpr
      ⟨(mem_product.mp (mem_filter.mp e).1).2,(mem_filter.mp e).2⟩

end Nearby.DGap

end
end SourceDScale

section SourceDLight
/- # Small sets of labels on a shrinking annulus -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def closePairs (P : Finset ℂ) (r : ℝ) :=
  (P ×ˢ P).filter (fun x => ‖x.1-x.2‖ ≤ r ∨ ‖x.1+x.2‖ ≤ r)

def bin (P : Finset ℂ) (c : ℂ) (r : ℝ) :=
  (P ×ˢ P).filter (fun x => ‖tag x-c‖ ≤ r)

variable {P : ℕ → Finset ℂ} {r : ℕ → ℝ} {S : ℕ → Finset Pair}

theorem Cloud.thin (h : Cloud P) (hs : ∀ᶠ n in U, S n ⊆ P n ×ˢ P n)
    (hf : ∀ (x : ℕ → ℂ) (p : ℂ), (∀ᶠ n in U, x n ∈ P n) →
      Tendsto x U (𝓝 p) → ‖p‖ = 1 →
      (Acc (fun n => fiber (P n) (S n) (x n))).Finite) :
    Small (num S) (fun n => num P n * num P n) := by
  intro hl
  obtain ⟨T,ht,hg,ht'⟩ := Large.fibers hl hs
  obtain ⟨x,p,hx,hp,hu,-⟩ := h.choose ht hg ∅ Set.finite_empty
  exact h.spread _ (Eventually.of_forall fun _ => fiber_sub _ _ _) (ht' _ hx)
    (hf x p ((hx.and ht).mono fun _ e => e.2 e.1) hp hu)

theorem Cloud.few_close (h : Cloud P) (hr : Tendsto r U (𝓝 0)) :
    Small (fun n => (closePairs (P n) (r n)).card) (fun n => num P n * num P n) := by
  apply h.thin (S := fun n => closePairs (P n) (r n))
    (Eventually.of_forall fun _ => filter_subset _ _)
  intro x p _ hp _
  apply (Set.finite_singleton p |>.insert (-p)).subset
  rintro q ⟨y,hy,hq⟩
  have he : ∀ᶠ n in U, ‖x n-y n‖ ≤ r n ∨ ‖x n+y n‖ ≤ r n :=
    hy.mono fun _ e => (mem_filter.mp (mem_fiber.mp e).2).2
  rcases u_or.mp he with h₁|h₂
  · have hh := le_of_tendsto_of_tendsto (hp.sub hq).norm hr h₁
    exact Or.inr (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm
  · have hh := le_of_tendsto_of_tendsto (hp.add hq).norm hr h₂
    exact Or.inl (eq_neg_of_add_eq_zero_right (norm_le_zero_iff.mp hh))

theorem Cloud.few_bin (h : Cloud P) (hr : Tendsto r U (𝓝 0)) (c : ℕ → ℂ) :
    Small (fun n => (bin (P n) (c n) (r n)).card) (fun n => num P n * num P n) := by
  apply h.thin (S := fun n => bin (P n) (c n) (r n))
    (Eventually.of_forall fun _ => filter_subset _ _)
  intro x p _ hp hu
  apply Set.Subsingleton.finite
  rintro q ⟨y,hy,hq⟩ s ⟨t,ht,hs⟩
  have he : ∀ᶠ n in U, ‖x n*y n-x n*t n‖ ≤ r n+r n := by
    filter_upwards [hy,ht] with n hn hm
    have h₁ : ‖x n*y n-c n‖ ≤ r n := (mem_filter.mp (mem_fiber.mp hn).2).2
    have h₂ : ‖x n*t n-c n‖ ≤ r n := (mem_filter.mp (mem_fiber.mp hm).2).2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c n) _).trans
      (add_le_add h₁ (by rwa [norm_sub_rev]))
  have hi := le_of_tendsto_of_tendsto ((hp.mul hq).sub (hp.mul hs)).norm (hr.add hr) he
  rw [zero_add,norm_le_zero_iff,sub_eq_zero] at hi
  exact mul_left_cancel₀ (unit_ne hu) hi

theorem Cloud.bin_bound (h : Cloud P) (hr : Tendsto r U (𝓝 0))
    {m : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hm : ∀ᶠ n in U, a*(num P n:ℝ) ≤ m n) :
    ∀ᶠ n in U, ∀ c : ℂ, (bin (P n) c (r n)).card ≤ m n ^ 2 := by
  apply u_all
  intro c
  filter_upwards [(h.few_bin hr c).le (show 0 < a^2 by positivity),hm] with n hn hm'
  rw [Nat.cast_mul,← sq,← mul_pow] at hn
  exact_mod_cast (hn.trans (pow_le_pow_left₀ (by positivity) hm' 2))

end Nearby.DGap

end
end SourceDLight

section SourceDNet
/- # Uniform covering for subset sums in Hilbert space -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace
variable {α β E : Type*}

theorem finite_net {F : Type*} [PseudoMetricSpace F] {s : Set F} (hs : IsCompact s)
    {r : ℝ} (hr : 0 < r) : ∃ T : Finset F, ∀ x ∈ s, ∃ t ∈ T, dist x t < r := by
  obtain ⟨T,_,ht,h⟩ := hs.finite_cover_balls hr
  refine ⟨ht.toFinset,fun x hx => ?_⟩
  obtain ⟨t,htt,hh⟩ := Set.mem_iUnion₂.mp (h hx)
  exact ⟨t,ht.mem_toFinset.mpr htt,hh⟩

theorem small_diameter {F : Type*} [PseudoMetricSpace F] {s : Set F}
    (hs : IsCompact s) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℕ, 0 < C ∧ ∀ (A : Finset α) (f : α → F), (∀ i ∈ A, f i ∈ s) →
      ∃ B ⊆ A, A.card ≤ C*B.card ∧ ∀ i ∈ B, ∀ j ∈ B, dist (f i) (f j) ≤ r := by
  obtain ⟨T,ht⟩ := finite_net hs (half_pos hr)
  refine ⟨T.card+1,by omega,?_⟩
  intro A f hf
  by_cases h : T.Nonempty
  · let Q := fun t => A.filter (fun i => dist (f i) t < r/2)
    obtain ⟨a,ha,hm⟩ := T.exists_max_image (fun t => (Q t).card) h
    refine ⟨Q a,filter_subset _ _,?_,?_⟩
    · have hsub : A ⊆ T.biUnion Q := by
        intro i hi
        obtain ⟨t,hit,hd⟩ := ht _ (hf i hi)
        exact mem_biUnion.mpr ⟨t,hit,mem_filter.mpr ⟨hi,hd⟩⟩
      have hh := sum_le_card_nsmul T (fun t => (Q t).card) (Q a).card hm
      rw [smul_eq_mul] at hh
      exact (card_le_card hsub).trans (card_biUnion_le.trans
        (hh.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
    · intro i hi j hj
      have h₁ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hj).2
      linarith [dist_triangle_right (f i) (f j) a]
  · have hh : A = ∅ := by
      by_contra ht'
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht'
      obtain ⟨t,hit,-⟩ := ht _ (hf i hi)
      exact h ⟨t,hit⟩
    exact ⟨∅,by simp [hh]⟩

theorem square_sum_le (A : Finset α) (f : α → ℝ) :
    (∑ i ∈ A, f i)^2 ≤ (A.card : ℝ) * ∑ i ∈ A, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def projOff (u x : E) := x - ⟪x,u⟫ • u

theorem proj_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖projOff u x‖^2 = ‖x‖^2 - ⟪x,u⟫^2 := by
  rw [projOff,norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem proj_norm {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖projOff u x‖ ≤ ‖x‖ := by
  nlinarith [proj_sq hu x, sq_nonneg ⟪x,u⟫, norm_nonneg x]

theorem proj_drop {X A : Finset α} (ha : A ⊆ X) {f : α → E} {t : ℝ} (ht : 0 < t)
    (hh : t * X.card < ‖∑ i ∈ A, f i‖) :
    ∃ u : E, ‖u‖ = 1 ∧
      (∑ i ∈ X, ‖projOff u (f i)‖^2) + t^2 * X.card < ∑ i ∈ X, ‖f i‖^2 := by
  let v := ∑ i ∈ A, f i
  have hn : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hh
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u,norm_smul,hn.ne']
  have he : ⟪v,u⟫ = ‖v‖ := by
    rw [show u = ‖v‖⁻¹ • v from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hb : (∑ i ∈ A, ⟪f i,u⟫)^2 ≤ (X.card : ℝ) * ∑ i ∈ X, ⟪f i,u⟫^2 := by
    refine (square_sum_le A _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast card_le_card ha
    · exact sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)
  rw [← sum_inner,he] at hb
  have hl : t^2 * X.card < ∑ i ∈ X, ⟪f i,u⟫^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) X.card)
    calc
      _ = (t * X.card)^2 := by ring
      _ < ‖v‖^2 := by gcongr
      _ ≤ _ := hb
  refine ⟨u,hu,?_⟩
  simp only [proj_sq hu,sum_sub_distrib]
  linarith

theorem proj_lift {u : E} (hu : ‖u‖ = 1) (f : α → E) (A B : Finset α) :
    ‖(∑ i ∈ A, f i) - ∑ i ∈ B, f i‖ ≤
      ‖(∑ i ∈ A, projOff u (f i)) - ∑ i ∈ B, projOff u (f i)‖ +
      dist ⟪∑ i ∈ A, f i,u⟫ ⟪∑ i ∈ B, f i,u⟫ := by
  let a := (∑ i ∈ A, f i) - ∑ i ∈ B, f i
  have he : a = ((∑ i ∈ A, projOff u (f i)) - ∑ i ∈ B, projOff u (f i)) +
      (⟪∑ i ∈ A, f i,u⟫ - ⟪∑ i ∈ B, f i,u⟫) • u := by
    simp only [a,projOff,sum_sub_distrib,← sum_smul,← sum_inner,sub_smul]
    abel
  change ‖a‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,hu,mul_one,dist_eq_norm]

theorem sum_net_aux {t : ℝ} (ht : 0 < t) (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, 0 < C ∧ ∀ (X : Finset α) (f : α → E) (A : Finset β)
      (S : β → Finset α), (∀ i ∈ X, ‖f i‖ ≤ 1) →
      (∑ i ∈ X, ‖f i‖^2) ≤ k * t^2 * (X.card:ℝ) →
      (∀ j ∈ A, S j ⊆ X) →
      ∃ B ⊆ A, A.card ≤ C*B.card ∧ ∀ i ∈ B, ∀ j ∈ B,
        ‖(∑ a ∈ S i, f a) - ∑ b ∈ S j, f b‖ ≤ (2*t+e) * X.card := by
  have easy {e : ℝ} (he : 0 < e) (X : Finset α) (f : α → E) (A : Finset β) (S : β → Finset α)
      (C : ℕ) (hc : 0 < C) (h : ∀ i ∈ A, ‖∑ a ∈ S i, f a‖ ≤ t * X.card) :
      ∃ B ⊆ A, A.card ≤ C*B.card ∧ ∀ i ∈ B, ∀ j ∈ B,
        ‖(∑ a ∈ S i, f a) - ∑ b ∈ S j, f b‖ ≤ (2*t+e) * X.card := by
    refine ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ hc,fun i hi j hj => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    nlinarith [h i hi, h j hj, Nat.cast_nonneg (α := ℝ) X.card]
  induction k generalizing e with
  | zero =>
    refine ⟨1,by omega,fun X f A S _ h hS => easy he X f A S 1 (by omega) ?_⟩
    intro i hi
    by_contra! h'
    obtain ⟨u,_,hh⟩ := proj_drop (hS i hi) ht h'
    simp only [Nat.cast_zero,zero_mul] at h
    exact (not_lt_of_ge (le_trans h (by positivity))) hh
  | succ k ih =>
    obtain ⟨C,hC,hh⟩ := ih (half_pos he)
    obtain ⟨D,hD,hd⟩ := small_diameter (α := β) (isCompact_closedBall (0:ℝ) 1)
      (half_pos he)
    refine ⟨C*D,by positivity,?_⟩
    intro X f A S hf h hS
    by_cases hz : ∀ i ∈ A, ‖∑ a ∈ S i, f a‖ ≤ t * X.card
    · exact easy he _ _ _ _ _ (by positivity) hz
    push Not at hz
    obtain ⟨i,hi,hi'⟩ := hz
    obtain ⟨u,hu,hu'⟩ := proj_drop (hS i hi) ht hi'
    have hX : (0:ℝ) < X.card := by
      by_contra! hn
      have hy : X = ∅ := card_eq_zero.mp (by exact_mod_cast (le_antisymm hn
        (Nat.cast_nonneg _)))
      have hs := hS i hi
      simp [hy] at hs
      simp [hy,hs] at hi'
    have hv : (∑ i ∈ X, ‖projOff u (f i)‖^2) ≤ k * t^2 * X.card := by
      push_cast at h
      linarith
    obtain ⟨B,hB,hc,hb⟩ := hh X (fun i => projOff u (f i)) A S
      (fun i h' => (proj_norm hu _).trans (hf i h')) hv hS
    let l := fun j => ⟪∑ i ∈ S j, f i,u⟫ / X.card
    have hl : ∀ i ∈ B, l i ∈ Metric.closedBall (0:ℝ) 1 := by
      intro j hj
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      unfold l
      rw [abs_div,abs_of_pos hX,div_le_iff₀ hX,one_mul]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hu,mul_one]
      calc
        _ ≤ ∑ i ∈ S j, ‖f i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ S j, (1:ℝ) := sum_le_sum (fun i h' => hf i (hS _ (hB hj) h'))
        _ = ((S j).card:ℝ) := by simp
        _ ≤ _ := by exact_mod_cast card_le_card (hS _ (hB hj))
    obtain ⟨R,hr,hr',hd'⟩ := hd B l hl
    refine ⟨R,Subset.trans hr hB,?_,?_⟩
    · rw [mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hr')
    intro a ha b hb'
    have hdist := hd' a ha b hb'
    unfold l at hdist
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hX,div_le_iff₀ hX] at hdist
    refine (proj_lift hu f (S a) (S b)).trans ?_
    rw [Real.dist_eq]
    linarith [hb a (hr ha) b (hr hb')]

/-- A fixed fraction of a family of subset sums has small diameter.
The constant is uniform in the size of the underlying set and the vectors. -/
theorem sum_net {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, 0 < C ∧ ∀ (X : Finset α) (f : α → E) (A : Finset β)
      (S : β → Finset α), (∀ i ∈ X, ‖f i‖ ≤ 1) → (∀ j ∈ A, S j ⊆ X) →
      ∃ B ⊆ A, A.card ≤ C*B.card ∧ ∀ i ∈ B, ∀ j ∈ B,
        ‖(∑ a ∈ S i, f a) - ∑ b ∈ S j, f b‖ ≤ e * X.card := by
  let t := e/4
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/t^2)
  obtain ⟨C,hC,hh⟩ := sum_net_aux (α := α) (β := β) (E := E) ht k (half_pos he)
  refine ⟨C,hC,?_⟩
  intro X f A S hf hS
  have h : (∑ i ∈ X, ‖f i‖^2) ≤ k * t^2 * X.card := by
    calc
      _ ≤ ∑ _ ∈ X, (1:ℝ) := sum_le_sum fun i hi => by
        nlinarith [hf i hi, norm_nonneg (f i)]
      _ = 1 * X.card := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_lt_iff₀ (by positivity : 0 < t^2)).mp hk).le (by positivity)
  have he' : 2*t+e/2 = e := by unfold t; ring
  simpa only [he'] using hh X f A S hf h hS

end Nearby.DGap

end
end SourceDNet

section SourceDSeparation
/- # Maximal separated sets of labels -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def separatedBy {α : Type*} (tag : α → ℂ) (T : Finset α) (r : ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r < ‖tag i-tag j‖

theorem maximal_separated {α : Type*} (tag : α → ℂ) (L : Finset α) (r : ℝ) (hr : 0 < r) :
    ∃ T ⊆ L, separatedBy tag T r ∧ ∀ x ∈ L, ∃ t ∈ T, ‖tag x-tag t‖ ≤ r := by
  let A := L.powerset.filter (fun T => separatedBy tag T r)
  have he : A.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun i hi => (notMem_empty _ hi).elim⟩⟩
  obtain ⟨T,ht,hm⟩ := A.exists_max_image Finset.card he
  obtain ⟨ht',hs⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp ht',hs,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ T := by
    intro ht
    simpa [not_lt.mpr hr.le] using h x ht
  have h' : separatedBy tag (insert x T) r := by
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hi'
    · rcases mem_insert.mp hj with h'|hj'
      · exact (hne h'.symm).elim
      exact h _ hj'
    rcases mem_insert.mp hj with rfl|hj'
    · rw [norm_sub_rev]
      exact h _ hi'
    exact hs _ hi' _ hj' hne
  have hc := hm (insert x T) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp ht')),h'⟩)
  rw [card_insert_of_notMem hn] at hc
  omega


end Nearby.DGap

end
end SourceDSeparation

section SourceDBins
/- # A bounded-overlap cover of the angular labels -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def patch (L : Finset Pair) (r : ℝ) (i : Pair) :=
  L.filter (fun j => ‖tag j-tag i‖ ≤ 2*r)

theorem overlap_bound :
    ∃ K : ℕ, 0 < K ∧ ∀ (T : Finset Pair) (r : ℝ), 0 < r → separatedBy tag T r →
      ∀ L : Finset Pair, ∑ i ∈ T, (patch L r i).card ≤ K * L.card := by
  obtain ⟨K,hK,hh⟩ := small_diameter (α := Pair)
    (isCompact_closedBall (0:ℂ) 2) (show (0:ℝ) < 1 by norm_num)
  refine ⟨K,hK,?_⟩
  intro T r hr hs L
  have hi : ∀ j ∈ L, (T.filter fun i => ‖tag j-tag i‖ ≤ 2*r).card ≤ K := by
    intro j _
    let A := T.filter fun i => ‖tag j-tag i‖ ≤ 2*r
    let f := fun i => (tag j-tag i)/(r:ℂ)
    have hm : ∀ i ∈ A, f i ∈ Metric.closedBall (0:ℂ) 2 := by
      intro i hi
      rw [Metric.mem_closedBall,dist_zero_right,show f i = _ from rfl,norm_div,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
      exact (mem_filter.mp hi).2
    obtain ⟨B,hB,hb,hd⟩ := hh A f hm
    have hc : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi k hk
      by_contra hn
      have h' := hs i (mem_filter.mp (hB hi)).1 k (mem_filter.mp (hB hk)).1 hn
      have h'' := hd k hk i hi
      unfold f at h''
      rw [dist_eq_norm,← sub_div,show tag j-tag k-(tag j-tag i) = tag i-tag k by ring,
        norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr,one_mul] at h''
      exact h'.not_ge h''
    exact hb.trans ((Nat.mul_le_mul_left K hc).trans_eq (mul_one _))
  simp only [patch,card_filter]
  rw [sum_comm,mul_comm K]
  simpa only [card_filter,smul_eq_mul] using sum_le_card_nsmul L _ K hi

def simpleEdges (P : Finset ℂ) (L : Finset Pair) :=
  (L ×ˢ L).filter (fun e => simple P e.1 e.2)

theorem simple_count (P : Finset ℂ) (L : Finset Pair) :
    (simpleEdges P L).card = GK.edgeCount L (simple P) := by
  simp only [simpleEdges,card_filter,sum_product,GK.edgeCount]

theorem simple_cover {P : Finset ℂ} {L T : Finset Pair} {r : ℝ}
    (hr : 0 < r) (hL : L ⊆ P ×ˢ P)
    (hT : ∀ x ∈ L, ∃ t ∈ T, ‖tag x-tag t‖ ≤ r)
    (he : ∀ e ∈ ordered P, ‖tag e.1 - tag e.2‖ ≤ r) :
    simpleEdges P L ⊆ T.biUnion (fun i => simpleEdges P (patch L r i)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨h',hs⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h'
  obtain ⟨i,hi,ht⟩ := hT x hx
  have hd : ‖tag x-tag y‖ ≤ r :=
    he (x,y) (mem_ordered.mpr ⟨hL hx,hL hy,hs.1,hs.2.1,hs.2.2.1⟩)
  have hy' : ‖tag y-tag i‖ ≤ 2*r := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (tag x) _).trans
      (add_le_add (by rwa [norm_sub_rev]) ht)
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,by change ‖tag x-tag i‖ ≤ 2*r; linarith⟩,
      mem_filter.mpr ⟨hy,hy'⟩⟩,hs⟩⟩

theorem bin_crossings :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {m : ℕ} {r : ℝ} {L : Finset Pair},
      Sites P → 2 ≤ m → 0 < r → L ⊆ P ×ˢ P → (∀ i ∈ L, ¬ covered P m i) →
      (∀ e ∈ ordered P, ‖tag e.1 - tag e.2‖ ≤ r) →
      (∀ c, (bin P c (2*r)).card ≤ m^2) →
      (simpleEdges P L).card ≤ C*m*(P.card*P.card) := by
  obtain ⟨K,hK,hh⟩ := overlap_bound
  refine ⟨168*K,by positivity,?_⟩
  intro P m r L hp hm hr hl hc he hb
  obtain ⟨T,_,ht,hT⟩ := maximal_separated tag L r hr
  have hu : ∀ i ∈ T, (simpleEdges P (patch L r i)).card ≤
      168*m*(patch L r i).card := by
    intro i hi
    have hs : patch L r i ⊆ L := filter_subset _ _
    have hs' := Subset.trans hs hl
    have ht' : patch L r i ⊆ bin P (tag i) (2*r) := by
      intro j hj
      exact mem_filter.mpr ⟨hs' hj,(mem_filter.mp hj).2⟩
    rw [simple_count]
    exact crossing_estimate hm hp hs' (fun j hj => hc j (hs hj))
      (simple_crossings hs') ((card_le_card ht').trans (hb _))
  calc
    _ ≤ (T.biUnion (fun i => simpleEdges P (patch L r i))).card :=
      card_le_card (simple_cover hr hl hT he)
    _ ≤ ∑ i ∈ T, (simpleEdges P (patch L r i)).card := card_biUnion_le
    _ ≤ ∑ i ∈ T, 168*m*(patch L r i).card := sum_le_sum hu
    _ = 168*m * ∑ i ∈ T, (patch L r i).card := (mul_sum _ _ _).symm
    _ ≤ 168*m*(K*L.card) := Nat.mul_le_mul_left _ (hh T r hr ht L)
    _ ≤ 168*m*(K*(P.card*P.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((card_le_card hl).trans_eq (card_product _ _)))
    _ = _ := by ring

end Nearby.DGap

end
end SourceDBins

section SourceDPrune
/- # Counting degenerate ordered segment pairs -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def other (e : Edge) : Edge := ((e.1.1,e.2.2),(e.2.1,e.1.2))
@[simp] theorem other_other (e : Edge) : other (other e) = e := rfl

variable {P : Finset ℂ} {e : Edge} {L : Finset Pair} {r : ℝ} {S : Finset Edge}

theorem mem_other (he : e ∈ segments P P) : other e ∈ segments P P := by
  obtain ⟨hx,hy,hn,hh⟩ := mem_segments.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨h₃,h₄⟩ := mem_product.mp hy
  exact mem_segments.mpr ⟨mem_product.mpr ⟨h₁,h₄⟩,mem_product.mpr ⟨h₃,h₂⟩,
    hn,hh.trans (norm_sub_rev _ _)⟩

theorem mem_reversed (he : e ∈ segments P P) : e.swap ∈ segments P P := by
  obtain ⟨hx,hy,hn,hh⟩ := mem_segments.mp he
  exact mem_segments.mpr ⟨hy,hx,Ne.symm hn,hh.reverse⟩

theorem segments_order (P : Finset ℂ) : (segments P P).card ≤ 2*(ordered P).card := by
  have hs : segments P P ⊆ ordered P ∪ (ordered P).image other := by
    intro e he
    by_cases h : aligned e.1 e.2
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨he,h⟩))
    exact mem_union.mpr (Or.inr (mem_image.mpr
      ⟨other e,mem_filter.mpr ⟨mem_other he,(lt_of_not_ge h).le⟩,rfl⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

def byFirst (P : Finset ℂ) (L : Finset Pair) :=
  (segments P P).filter (fun e => e.1 ∈ L)

def bySource (P : Finset ℂ) (L : Finset Pair) :=
  (segments P P).filter (fun e => (e.1.1,e.2.1) ∈ L)

theorem byFirst_le (hp : Pins P) (hL : L ⊆ P ×ˢ P) :
    (byFirst P L).card ≤ L.card*P.card*2 := by
  let T := byFirst P L
  have ht : T ⊆ L ×ˢ (P ×ˢ P) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨h₂,(mem_segments.mp h₁).2.1⟩
  have h (x : Pair) (hx : x ∈ L) : (fiber (P ×ˢ P) T x).card ≤ P.card*2 := by
    rw [fiber_card (fiber_sub _ _ _),← smul_eq_mul]
    refine sum_le_card_nsmul P _ 2 (fun p _ => ?_)
    refine (card_le_card ?_).trans (hp _ (mem_product.mp (hL hx)).2 ‖p-x.1‖)
    intro q hq
    obtain ⟨hq',he⟩ := mem_fiber.mp hq
    have hh := (mem_segments.mp (mem_filter.mp (mem_fiber.mp he).2).1).2.2.2
    exact mem_filter.mpr ⟨hq',hh.reverse.symm⟩
  rw [fiber_card ht,mul_assoc]
  simpa only [smul_eq_mul] using sum_le_card_nsmul L _ _ h

theorem bySource_le (hp : Pins P) (L : Finset Pair) :
    (bySource P L).card ≤ L.card*P.card*2 := by
  let T := bySource P L
  let f := fun e : Edge => ((e.1.1,e.2.1),e.1.2)
  have ht : T.image f ⊆ L ×ˢ P := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨h₂,(mem_product.mp (mem_segments.mp h₁).1).2⟩
  rw [mul_comm _ 2,← card_product]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (card_le_card ht))
  apply card_le_mul_card_image
  rintro ⟨⟨p,t⟩,q⟩ hx
  have hq : q ∈ P := (mem_product.mp (ht hx)).2
  refine (card_le_card_of_injOn (fun e => e.2.2) ?_ ?_).trans (hp q hq ‖t-p‖)
  · rintro ⟨⟨u,v⟩,a,b⟩ he
    obtain ⟨he₁,he₂⟩ := mem_filter.mp he
    simp only [f,Prod.mk.injEq] at he₂
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he₂
    obtain ⟨_,hy,_,hh⟩ := mem_segments.mp (mem_filter.mp he₁).1
    exact mem_filter.mpr ⟨(mem_product.mp hy).2,hh.reverse.symm⟩
  · rintro ⟨⟨x,y⟩,a,b⟩ hx ⟨⟨x',y'⟩,a',b'⟩ hy he
    have he' := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    simp only [f,Prod.mk.injEq] at he' ⊢
    exact ⟨⟨he'.1.1,he'.2⟩,he'.1.2,he⟩

def noise (P : Finset ℂ) (r : ℝ) :=
  (ordered P).filter (fun e => sep e.1 e.2 ≤ r)

theorem noise_le (hp : Pins P) (r : ℝ) :
    (noise P r).card ≤ 4*((closePairs P r).card*P.card) := by
  let L := closePairs P r
  have hs : noise P r ⊆ bySource P L ∪ (byFirst P L).image other := by
    intro e he
    obtain ⟨he',hd⟩ := mem_filter.mp he
    have ht := (mem_filter.mp he').1
    obtain ⟨hx,hy,-⟩ := mem_segments.mp ht
    have ha := (mem_product.mp hx).1
    have hb := mem_product.mp hy
    simp only [sep,min_le_iff] at hd
    rw [mem_union]
    rcases hd with h|(h|h)
    · exact Or.inl (mem_filter.mpr ⟨ht,mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,hb.1⟩,Or.inl h⟩⟩)
    · exact Or.inl (mem_filter.mpr ⟨ht,mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,hb.1⟩,Or.inr h⟩⟩)
    · exact Or.inr (mem_image.mpr ⟨other e,mem_filter.mpr ⟨mem_other ht,mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,hb.2⟩,Or.inr h⟩⟩,rfl⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (bySource_le hp L) (card_image_le.trans (byFirst_le hp
    (show L ⊆ P ×ˢ P from filter_subset _ _)))).trans ?_
  unfold L
  omega

end Nearby.DGap

end
end SourceDPrune

section SourceDTriple
/- # A third match forces many short source pairs -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open Motion (fit)
variable {P : Finset ℂ} {r : ℝ} {x y : Pair}

def controlled (P : Finset ℂ) (r : ℝ) :=
  ∀ t ∈ trials P, cost t.1.1 t.1.2 t.2 ≤ r

def multiple (P : Finset ℂ) (r : ℝ) : Finset Edge :=
  (ordered P).filter (fun e => r < sep e.1 e.2 ∧ ¬simple P e.1 e.2)

theorem multiple_data (hc : controlled P r) (he : (x,y) ∈ multiple P r) :
    2 < ((fit x y).hits P P).card ∧
    ∀ a ∈ (fit x y).hits P P, ‖a-x.1‖ ≤ r ∨ ‖a-y.1‖ ≤ r := by
  obtain ⟨he',hd,hs⟩ := mem_filter.mp he
  obtain ⟨hx,hy,hh,hl,ha⟩ := mem_ordered.mp he'
  have hu : ∀ a ∈ (fit x y).hits P P, cost x y a ≤ r := by
    intro a ht
    obtain ⟨ha',ha''⟩ := mem_filter.mp ht
    exact hc ((x,y),a) (mem_filter.mpr ⟨mem_product.mpr ⟨he',ha'⟩,ha''⟩)
  have hn : (fit x y).z ≠ 1 := by
    intro h
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    have hu' := hu x.1 (mem_filter.mpr ⟨hx₁,by rw [(Motion.fit_app hh hl).1]; exact hx₂⟩)
    rw [cost,if_pos h] at hu'
    exact hd.not_ge hu'
  refine ⟨lt_of_not_ge (fun e => hs ⟨hh,hl,ha,hn,e⟩),?_⟩
  intro a ht
  have he'' := hu a ht
  rw [cost,if_neg hn,min_le_iff,min_le_iff] at he''
  exact he''.resolve_left hd.not_ge

theorem two_clusters {H : Finset ℂ} {p q : ℂ}
    (hh : 2 < H.card) (hs : ∀ a ∈ H, ‖a-p‖ ≤ r ∨ ‖a-q‖ ≤ r) :
    ∃ B ⊆ H, H.offDiag.card ≤ 8*B.offDiag.card ∧
      ∀ a ∈ B, ∀ b ∈ B, ‖a-b‖ ≤ 2*r := by
  let T := fun x => H.filter (fun a => ‖a-x‖ ≤ r)
  have ht : H ⊆ T p ∪ T q := by
    intro a ha
    exact mem_union.mpr ((hs a ha).imp (fun h => mem_filter.mpr ⟨ha,h⟩)
      (fun h => mem_filter.mpr ⟨ha,h⟩))
  have hl := (card_le_card ht).trans (card_union_le _ _)
  have he : ∃ t, H.card ≤ 2*(T t).card := by
    rcases le_total (T p).card (T q).card with h|h
    · exact ⟨q,by omega⟩
    exact ⟨p,by omega⟩
  obtain ⟨t,hk⟩ := he
  refine ⟨T t,filter_subset _ _,?_,?_⟩
  · rw [offDiag_card,offDiag_card]
    have hn : 2 ≤ (T t).card := by omega
    have hu : H.card*H.card ≤ 4*((T t).card*(T t).card) :=
      (Nat.mul_le_mul hk hk).trans_eq (by ring)
    have h₁ := Nat.mul_le_mul_right (T t).card hn
    omega
  · intro a ha b hb
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ t _).trans
      (add_le_add h₁ (by rwa [norm_sub_rev]))

theorem multiple_bound (hc : controlled P r) (hp : Pins P) :
    (multiple P r).card ≤ 16*((closePairs P (2*r)).card * P.card) := by
  let S := (multiple P r).image (fun t => fit t.1 t.2)
  have he : ∀ g : Motion, ∃ B ⊆ g.hits P P, g ∈ S →
      (g.hits P P).offDiag.card ≤ 8*B.offDiag.card ∧
      ∀ a ∈ B, ∀ b ∈ B, ‖a-b‖ ≤ 2*r := by
    intro g
    by_cases h : g ∈ S
    · obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp h
      obtain ⟨hh,hs⟩ := multiple_data hc he
      obtain ⟨B,hb,hb'⟩ := two_clusters hh hs
      exact ⟨B,hb,fun _ => hb'⟩
    exact ⟨∅,empty_subset _,fun hh => (h hh).elim⟩
  choose B hB hb using he
  let T := S.sigma (fun g => (g.hits P P).offDiag)
  let R := S.sigma (fun g => (B g).offDiag)
  have hsub : multiple P r ⊆ T.image Motion.realize := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hn,hl,_⟩ := mem_ordered.mp (mem_filter.mp h).1
    obtain ⟨hx',hy'⟩ := Motion.fit_app hn hl
    have hm {u : Pair} (hu : u ∈ P ×ˢ P) (he : fit x y u.1 = u.2) :
        u.1 ∈ (fit x y).hits P P :=
      mem_filter.mpr ⟨(mem_product.mp hu).1,by rw [he]; exact (mem_product.mp hu).2⟩
    refine mem_image.mpr ⟨⟨fit x y,x.1,y.1⟩,
      mem_sigma.mpr ⟨mem_image.mpr ⟨(x,y),h,rfl⟩,mem_offDiag.mpr
        ⟨hm (u := x) hx hx',hm (u := y) hy hy',hn⟩⟩,?_⟩
    exact Prod.ext (Prod.ext rfl hx') (Prod.ext rfl hy')
  have hR : R ⊆ T := by
    rintro ⟨g,x,y⟩ ht
    obtain ⟨hg,ht'⟩ := mem_sigma.mp ht
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht'
    exact mem_sigma.mpr ⟨hg,mem_offDiag.mpr ⟨hB _ hx,hB _ hy,hn⟩⟩
  let L := closePairs P (2*r)
  have hm : Set.MapsTo Motion.realize (↑R) (↑(bySource P L)) := by
    rintro ⟨g,x,y⟩ ht
    obtain ⟨hg,ht'⟩ := mem_sigma.mp ht
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht'
    exact mem_filter.mpr ⟨Motion.off_maps P P S (hR ht),mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_filter.mp (hB _ hx)).1,(mem_filter.mp (hB _ hy)).1⟩,
        Or.inl ((hb g hg).2 x hx y hy)⟩⟩
  calc
    _ ≤ T.card := (card_le_card hsub).trans card_image_le
    _ ≤ 8*R.card := by
      unfold T R
      rw [card_sigma,card_sigma,mul_sum]
      exact sum_le_sum (fun g hg => (hb g hg).1)
    _ ≤ 8*(L.card*P.card*2) := Nat.mul_le_mul_left _
      ((card_le_card_of_injOn _ hm ((Motion.off_inj P P S).mono hR)).trans
        (bySource_le hp L))
    _ = _ := by unfold L; ring

end Nearby.DGap

end
end SourceDTriple

section SourceDMean
/- # Inner products of translated indicators -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace
namespace Motion

abbrev Hil := lp (fun _ : ℂ => ℝ) 2

def raw (P : Finset ℂ) : Hil := ∑ x ∈ P, lp.single 2 x 1

theorem raw_inner (P Q : Finset ℂ) : ⟪raw P,raw Q⟫ = ((P ∩ Q).card : ℝ) := by
  have he : P ∩ Q = P.filter (fun x => x ∈ Q) := filter_mem_eq_inter.symm
  rw [he,card_filter,Nat.cast_sum,raw,raw,sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  have hs : ∀ y, ⟪(lp.single 2 x 1 : Hil),lp.single 2 y 1⟫ =
      if y = x then (1:ℝ) else 0 := by
    intro y
    rw [lp.inner_single_left,lp.single_apply]
    by_cases h : y = x
    · simp [h]
    · simp [h,Ne.symm h]
  simp only [hs]
  simp

def ind (P : Finset ℂ) : Hil := (Real.sqrt P.card)⁻¹ • raw P

theorem ind_inner {P Q : Finset ℂ} (h : Q.card = P.card) :
    ⟪ind P,ind Q⟫ = ((P ∩ Q).card:ℝ) / P.card := by
  rw [ind,ind,real_inner_smul_left,real_inner_smul_right,h,raw_inner,
    ← mul_assoc,← mul_inv,Real.mul_self_sqrt (by positivity),div_eq_inv_mul]

theorem ind_le (P : Finset ℂ) : ‖ind P‖ ≤ 1 := by
  have h : ‖ind P‖^2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq,ind_inner rfl,inter_self]
    exact div_self_le_one _
  nlinarith [norm_nonneg (ind P)]

def vec (P : Finset ℂ) (A : Finset Motion) (g : Motion) : Hil :=
  ∑ f ∈ A, ind ((g*f).moved P)

theorem vec_one (P : Finset ℂ) (A : Finset Motion) :
    vec P A 1 = ∑ f ∈ A, ind (f.moved P) := by simp [vec]

theorem inner_shift (P : Finset ℂ) (A B : Finset Motion) (k g h : Motion) :
    ⟪vec P A (k*g),vec P B (k*h)⟫ = ⟪vec P A g,vec P B h⟫ := by
  simp only [vec,sum_inner,inner_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ind_inner (by simp),ind_inner (by simp),mul_assoc k,mul_assoc k,
    mul_moved k,mul_moved k,moved_inter,moved_card,moved_card]

theorem shift (P : Finset ℂ) (A B : Finset Motion) (k g h : Motion) :
    ‖vec P A (k*g)-vec P B (k*h)‖ = ‖vec P A g - vec P B h‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,inner_shift]

theorem vec_hits (P Q : Finset ℂ) (hQ : Q.card = P.card)
    (A : Finset Motion) (g : Motion) :
    ⟪vec P A g,ind Q⟫ =
      ∑ f ∈ A, (((g*f).hits P Q).card:ℝ) / P.card := by
  rw [vec,sum_inner]
  refine sum_congr rfl fun f _ => ?_
  rw [ind_inner (by simp [hQ]),hit_card,moved_card]

theorem vec_pair (P : Finset ℂ) (A : Finset Motion) :
    ‖vec P A 1‖^2 = ∑ g ∈ A, ∑ h ∈ A,
      (((g⁻¹*h).hits P P).card:ℝ)/P.card := by
  rw [← real_inner_self_eq_norm_sq,vec_one]
  simp only [sum_inner,inner_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  rw [ind_inner (by simp),quotient_hits,moved_card,inter_comm]

theorem vec_hit_le (P Q : Finset ℂ) (hQ : Q.card = P.card)
    (A : Finset Motion) (g : Motion) :
    (∑ f ∈ A, (((g*f).hits P Q).card:ℝ) / P.card) ≤ ‖vec P A g‖ := by
  rw [← vec_hits P Q hQ]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ind_le _)))

theorem vec_loss (P : Finset ℂ) (A : Finset Motion) (g : Motion) :
    ⟪vec P A 1,ind P⟫ - ⟪vec P A g,ind P⟫ ≤ ‖vec P A g - vec P A 1‖ := by
  rw [← inner_sub_left,norm_sub_rev]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ind_le _)))

end Motion
end Nearby.DGap

end
end SourceDMean

section SourceDNeighbor
/- # Overlapping motions and macroscopic subfamilies -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace

theorem upper_cut {α : Type*} (A : Finset α) (f : α → ℝ) {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ A, f i ≤ b) :
    (∑ i ∈ A, f i) ≤ c*A.card + b*(A.filter (fun i => c ≤ f i)).card := by
  calc
    _ ≤ ∑ i ∈ A, (c + if c ≤ f i then b else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · exact le_add_of_nonneg_of_le hc (h i hi)
      · rename_i h'
        rw [add_zero]
        exact (lt_of_not_ge h').le
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      ring

namespace Motion

variable {P Q : Finset ℂ} {S : Finset Motion} {e r : ℝ}

theorem hit_le (g : Motion) (P Q : Finset ℂ) : (g.hits P Q).card ≤ P.card :=
  card_filter_le _ _

def share (g : Motion) (P : Finset ℂ) := ((g.hits P P).card:ℝ) / P.card

theorem share_le (g : Motion) (P : Finset ℂ) : g.share P ≤ 1 :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hit_le _ _ _)) (Nat.cast_nonneg _)).trans
    (div_self_le_one _)

def near (P : Finset ℂ) (S : Finset Motion) (r : ℝ) (g : Motion) :=
  S.filter (fun h => r ≤ (g⁻¹*h).share P)

def qset (P : Finset ℂ) (S : Finset Motion) (r : ℝ) (g : Motion) :=
  (near P S r g).image (fun h => g⁻¹*h)

@[simp] theorem qset_card (P : Finset ℂ) (S : Finset Motion) (r : ℝ) (g : Motion) :
    (qset P S r g).card = (near P S r g).card :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

theorem qset_share {g f : Motion} (h : f ∈ qset P S r g) : r ≤ f.share P := by
  obtain ⟨_,hh,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hh).2

theorem qset_sub (hn : 2 ≤ r * P.card) (hp : (0:ℝ) < P.card) (S : Finset Motion)
    (g : Motion) : qset P S r g ⊆ rich P P r := by
  intro f hf
  rw [mem_rich hn]
  exact (le_div_iff₀ hp).mp (qset_share hf)

theorem qset_vec (P : Finset ℂ) (S : Finset Motion) (r : ℝ) (g : Motion) :
    vec P (qset P S r g) g = vec P (near P S r g) 1 := by
  rw [vec,qset,sum_image (fun _ _ _ _ h => mul_left_cancel h),vec_one]
  simp

def core (P : Finset ℂ) (S : Finset Motion) (r : ℝ) :=
  S.filter (fun g => r * S.card ≤ ((near P S r g).card:ℝ))

theorem core_card (hQ : Q.card = P.card) (hp : (0:ℝ) < P.card) (he : 0 < e)
    (hr : 0 < r) (hre : 3*r ≤ e^2)
    (hs : 0 < S.card) (h : ∀ g ∈ S, e * P.card ≤ ((g.hits P Q).card:ℝ)) :
    r * S.card ≤ ((core P S r).card:ℝ) := by
  have he' : e*S.card ≤ ‖vec P S 1‖ := by
    refine le_trans ?_ (vec_hit_le P Q hQ S 1)
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro g hg
    rw [one_mul,le_div_iff₀ hp]
    exact h g hg
  have hl : 3*r * (S.card:ℝ)^2 ≤ ‖vec P S 1‖^2 := by
    refine (mul_le_mul_of_nonneg_right hre (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    gcongr
  rw [vec_pair] at hl
  have h₁ : 3*r * (S.card:ℝ)^2 ≤ ∑ g ∈ S,
      (r * S.card + ((near P S r g).card:ℝ)) := by
    refine hl.trans (sum_le_sum fun g hg => ?_)
    have hx := upper_cut S (fun h => (g⁻¹*h).share P) hr.le
      (fun h _ => share_le (g⁻¹*h) P)
    rw [one_mul] at hx
    exact hx
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (∑ g ∈ S, ((near P S r g).card:ℝ)) ≤
      r * S.card * S.card + S.card * ((core P S r).card:ℝ) :=
    upper_cut S (fun g => ((near P S r g).card:ℝ))
      (show 0 ≤ r * (S.card:ℝ) by positivity)
      (fun g _ => Nat.cast_le.mpr (card_filter_le _ _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast hs)
  linarith

end Motion
end Nearby.DGap

end
end SourceDNeighbor

section SourceDCluster
/- # A common approximately invariant vector -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

namespace Motion

open scoped RealInnerProductSpace
variable {P Q : Finset ℂ} {S A F : Finset Motion} {e s r : ℝ}

theorem vec_close (P : Finset ℂ) (S : Finset Motion) (r : ℝ) (g h : Motion) :
    ‖vec P (qset P S r g) g - vec P (qset P S r g) h‖ ≤
      ‖vec P (near P S r g) 1 - vec P (near P S r h) 1‖ +
      ‖vec P (qset P S r g) 1 - vec P (qset P S r h) 1‖ := by
  have he := shift P (qset P S r g) (qset P S r h) h 1 1
  rw [mul_one] at he
  rw [← he,norm_sub_rev (vec P (qset P S r g) h) _,qset_vec,qset_vec]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem clustered {e s r : ℝ} (he : 0 < e) (hs : 0 < s) (hr : 0 < r)
    (hre : 3*r ≤ e^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : Finset ℂ) (S : Finset Motion),
      Pins P → Pins Q → Q.card = P.card → (0:ℝ) < P.card →
      2 ≤ e * P.card → 2 ≤ r * P.card → s * P.card ≤ (S.card:ℝ) →
      (∀ g ∈ S, e * P.card ≤ ((g.hits P Q).card:ℝ)) →
      ∃ (F A : Finset Motion) (g : Motion), g ∈ F ∧ A.Nonempty ∧
        (P.card:ℝ) ≤ C*F.card ∧ (∀ f ∈ A, r ≤ f.share P) ∧
        ∀ h ∈ F, ‖vec P A g - vec P A h‖ ≤ r * A.card / 20 := by
  let L := 4/e^2 + 4/r^2
  have hL : 0 < L := by unfold L; positivity
  let t := (r*r*s/20) / L
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,hh⟩ := sum_net (E := Hil) (α := Motion) (β := Motion) ht
  refine ⟨((K:ℝ)*K)/(r*s),by positivity,?_⟩
  intro P Q S hp hq hQ hP hn hn' hS hS'
  have hSc : 0 < S.card := by
    exact_mod_cast (show (0:ℝ) < S.card from lt_of_lt_of_le (by positivity) hS)
  have hc := core_card hQ hP he hr hre hSc hS'
  have h₁ := rich_bound hq hQ he hn hS'
  have h₂ := rich_card hp rfl hr hn'
  let u := fun f : Motion => ind (f.moved P)
  obtain ⟨B,hb,hb',hB⟩ := hh S u (core P S r) (near P S r)
    (fun _ _ => ind_le _) (fun _ _ => filter_subset _ _)
  obtain ⟨F,hf,hf',hF⟩ := hh (rich P P r) u B (qset P S r)
    (fun _ _ => ind_le _) (fun g _ => qset_sub hn' hP S g)
  have hsize : r*s*P.card ≤ ((K:ℝ)*K) * F.card := by
    calc
      _ = r*(s*P.card) := by ring
      _ ≤ r*S.card := mul_le_mul_of_nonneg_left hS hr.le
      _ ≤ ((core P S r).card:ℝ) := hc
      _ ≤ _ := by
        rw [mul_assoc]
        exact_mod_cast (hb'.trans (Nat.mul_le_mul_left K hf'))
  have hfc : (0:ℝ) < F.card := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hsize) (by positivity)
  obtain ⟨g,hg⟩ := card_pos.mp (by exact_mod_cast hfc)
  let A := qset P S r g
  have hA : r * S.card ≤ (A.card:ℝ) := by
    rw [show A = qset P S r g from rfl,qset_card]
    exact (mem_filter.mp (hb (hf hg))).2
  have hAp : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) hA
  refine ⟨F,A,g,hg,card_pos.mp (by exact_mod_cast hAp),?_,fun _ ha => qset_share ha,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hsize
  intro h hm
  refine (vec_close P S r g h).trans ?_
  rw [vec_one,vec_one,vec_one,vec_one]
  refine (add_le_add (hB g (hf hg) h (hf hm)) (hF g hg h hm)).trans ?_
  have hA' := (mul_le_mul_of_nonneg_left hS hr.le).trans hA
  calc
    _ = t * (S.card + ((rich P P r).card:ℝ)) := by ring
    _ ≤ t * (L * P.card) := mul_le_mul_of_nonneg_left (by
      unfold L
      rw [add_mul]
      exact add_le_add h₁ h₂) ht.le
    _ = r * (r*(s*P.card)) / 20 := by
      unfold t
      field_simp
    _ ≤ _ := by gcongr

end Motion
end Nearby.DGap

end
end SourceDCluster

section SourceDStable
/- # Short products of approximately stabilizing motions -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped Pointwise RealInnerProductSpace
namespace Motion

variable {P : Finset ℂ} {A F H T : Finset Motion} {r : ℝ} {g h : Motion}

def loss (P : Finset ℂ) (A : Finset Motion) (g : Motion) :=
  ‖vec P A 1 - vec P A g‖

theorem loss_inv (P : Finset ℂ) (A : Finset Motion) (g : Motion) :
    loss P A g⁻¹ = loss P A g := by
  have he := shift P A A g 1 g⁻¹
  rw [mul_one,mul_inv_cancel,norm_sub_rev (vec P A g) _] at he
  exact he.symm

theorem loss_mul (P : Finset ℂ) (A : Finset Motion) (g h : Motion) :
    loss P A (g*h) ≤ loss P A g + loss P A h := by
  have he := shift P A A g 1 h
  rw [mul_one] at he
  unfold loss
  rw [← he]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem loss_pow (hl : ∀ h ∈ H, loss P A h ≤ r) {k : ℕ} (hg : g ∈ H^k) :
    loss P A g ≤ k*r := by
  induction k generalizing g with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hg
    simp [loss,hg]
  | succ k ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hg
    exact (loss_mul P A x y).trans ((add_le_add (ih hx) (hl y hy)).trans_eq
      (by push_cast; ring))

def sym (F : Finset Motion) (g : Motion) : Finset Motion :=
  let B := F.image (fun h => g⁻¹*h)
  B ∪ B⁻¹

theorem sym_card (F : Finset Motion) (g : Motion) : F.card ≤ (sym F g).card := by
  refine (le_of_eq (card_image_of_injective F
    (show Function.Injective (fun h => g⁻¹*h) from fun _ _ he => mul_left_cancel he)).symm).trans
    (card_le_card subset_union_left)

theorem sym_one (hg : g ∈ F) : 1 ∈ sym F g :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨g,hg,inv_mul_cancel g⟩))

theorem sym_inv (hh : h ∈ sym F g) : h⁻¹ ∈ sym F g := by
  rw [sym] at *
  simp only [mem_union,mem_inv',inv_inv] at *
  exact hh.symm

theorem sym_loss (hf : ∀ h ∈ F, ‖vec P A g - vec P A h‖ ≤ r)
    (x : Motion) (hx : x ∈ sym F g) : loss P A x ≤ r := by
  have hs : ∀ y ∈ F.image (fun h => g⁻¹*h), loss P A y ≤ r := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have he := shift P A A g 1 (g⁻¹*z)
    rw [mul_one,mul_inv_cancel_left] at he
    exact he.ge.trans (hf z hz)
  rcases mem_union.mp hx with h₁ | h₂
  · exact hs _ h₁
  · rw [← loss_inv]
    exact hs _ (mem_inv'.mp h₂)

structure Family (P : Finset ℂ) (H : Finset Motion) (r : ℝ) : Prop where
  id_mem : 1 ∈ H
  symm : ∀ g ∈ H, g⁻¹ ∈ H
  avg : ∀ T ⊆ H^10, ∃ f : Motion,
    r * T.card ≤ ∑ h ∈ T, (h*f).share P

theorem family_of_close (hg : g ∈ F) (ha : A.Nonempty)
    (hs : ∀ f ∈ A, r ≤ f.share P)
    (hf : ∀ h ∈ F, ‖vec P A g - vec P A h‖ ≤ r*A.card/20) :
    Family P (sym F g) (r/2) := by
  refine ⟨sym_one hg,fun _ e => sym_inv e,?_⟩
  intro T ht
  have hl : ∀ h ∈ T, r/2 * A.card ≤ ∑ f ∈ A, (h*f).share P := by
    intro h hh
    have h₁ : r * A.card ≤ ⟪vec P A 1,ind P⟫ := by
      rw [vec_hits P P rfl,mul_comm,← nsmul_eq_mul,← sum_const]
      simp only [one_mul]
      exact sum_le_sum hs
    have h₂ := loss_pow (sym_loss hf) (ht hh)
    unfold loss at h₂
    norm_num only [Nat.cast_ofNat] at h₂
    have h₃ := vec_loss P A h
    rw [norm_sub_rev] at h₃
    rw [vec_hits P P rfl A h] at h₃
    unfold share
    linarith
  obtain ⟨f,hf',hm⟩ := A.exists_max_image (fun f => ∑ h ∈ T, (h*f).share P) ha
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast card_pos.mpr ha)
  calc
    _ = ∑ _ ∈ T, r/2 * A.card := by simp; ring
    _ ≤ ∑ h ∈ T, ∑ k ∈ A, (h*k).share P := sum_le_sum hl
    _ = _ := sum_comm
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum hm

theorem Family.rich_subset (d : Family P H r) (hr : 0 < r) (hT : T ⊆ H^10) :
    ∃ (f : Motion) (B : Finset Motion), B ⊆ T ∧
      r/2 * T.card ≤ (B.card:ℝ) ∧ ∀ g ∈ B, r/2 ≤ (g*f).share P := by
  obtain ⟨f,hf⟩ := d.avg T hT
  let B := T.filter (fun g => r/2 ≤ (g*f).share P)
  refine ⟨f,B,filter_subset _ _,?_,fun _ hg => (mem_filter.mp hg).2⟩
  have he : (∑ g ∈ T, (g*f).share P) ≤ r/2 * T.card + 1 * (B.card:ℝ) :=
    upper_cut T _ (half_pos hr).le (fun g _ => share_le (g*f) P)
  linarith

theorem Family.bound (d : Family P H r) (hr : 0 < r) (hp : Pins P)
    (hn : 2 ≤ r/2 * P.card) :
    ((H^10).card:ℝ) ≤ (4/(r/2)^2/(r/2))*P.card := by
  obtain ⟨f,B,_,hb,he⟩ := d.rich_subset hr (T := H^10) Subset.rfl
  have hu : (0:ℝ) < P.card := pos_of_mul_pos_right (by linarith :
    0 < r/2 * P.card) (half_pos hr).le
  have hs : B.image (fun g => g*f) ⊆ rich P P (r/2) := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hg
    rw [mem_rich hn]
    exact (le_div_iff₀ hu).mp (he _ hh)
  have hc := card_le_card hs
  rw [card_image_of_injective _ (fun _ _ h => mul_right_cancel h)] at hc
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hr),mul_comm]
  exact hb.trans ((Nat.cast_le.mpr hc).trans (rich_card hp rfl (half_pos hr) hn))

end Motion
end Nearby.DGap

end
end SourceDStable

section SourceDPack
/- # Packing in the group of direct motions -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped Pointwise
namespace Motion

variable {P : Finset ℂ} {H : Finset Motion} {r : ℝ} {g h : Motion} {j k : ℕ}

def angles (H : Finset Motion) := H.image z
def translations (H : Finset Motion) (k : ℕ) := (H^k).filter (fun g => g.z = 1)

theorem mem_translations : g ∈ translations H k ↔ g ∈ H^k ∧ g.z = 1 := mem_filter

theorem pow_mul {x y : Motion} (hx : x ∈ H^j) (hy : y ∈ H^k) :
    x*y ∈ H^(j+k) := by
  rw [pow_add]
  exact mul_mem_mul hx hy

theorem pow_one_mem (hg : g ∈ H) : g ∈ H^1 := by rwa [pow_one]
theorem Family.inv_pow (d : Family P H r) (hg : g ∈ H^j) : g⁻¹ ∈ H^j := by
  induction j generalizing g with
  | zero =>
    rw [pow_zero,Finset.mem_one] at *
    simp [hg]
  | succ k ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hg
    rw [mul_inv_rev,pow_succ']
    exact mul_mem_mul (d.symm _ hy) (ih hx)

theorem Family.angles_lower (d : Family P H r) :
    H.card ≤ (translations H 2).card * (angles H).card := by
  apply card_le_mul_card_image
  intro a ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  refine card_le_card_of_injOn (fun h => h*g⁻¹) ?_
    (fun _ _ _ _ hh => mul_right_cancel hh)
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  rw [mem_coe,mem_translations,show (2:ℕ) = 1+1 from rfl,pow_succ,pow_one]
  exact ⟨mul_mem_mul hx' (d.symm _ hg),by simp [he]⟩

theorem angles_upper (H : Finset Motion) (j : ℕ) :
    (translations H j).card * (angles H).card ≤ (H^(j+1)).card := by
  let f := fun a => Classical.epsilon (fun g : Motion => g ∈ H ∧ g.z = a)
  have hf (a : ℂ) (ha : a ∈ angles H) : f a ∈ H ∧ (f a).z = a :=
    Classical.epsilon_spec (mem_image.mp ha)
  rw [← card_product,pow_succ]
  refine card_le_card_of_injOn (fun x => x.1*f x.2) ?_ ?_
  · rintro ⟨g,a⟩ hx
    obtain ⟨hg,ha⟩ := mem_product.mp hx
    exact mul_mem_mul (mem_translations.mp hg).1 (hf a ha).1
  · rintro ⟨g,a⟩ hx ⟨h,b⟩ hy he
    obtain ⟨hg,ha⟩ := mem_product.mp hx
    obtain ⟨hh,hb⟩ := mem_product.mp hy
    change g*f a = h*f b at he
    have hz := congrArg Motion.z he
    rw [mul_z,mul_z,(mem_translations.mp hg).2,(mem_translations.mp hh).2,
      one_mul,one_mul,(hf a ha).2,(hf b hb).2] at hz
    subst b
    exact Prod.ext (mul_right_cancel he) rfl

theorem Family.conj_trans (d : Family P H r) {u : Motion}
    (hu : u ∈ translations H 4) {a : ℂ} (ha : a ∈ angles H) :
    trans (a*u.b) ∈ translations H 6 := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  obtain ⟨hu₁,hu₂⟩ := mem_translations.mp hu
  have he : g*u*g⁻¹ = trans (g.z*u.b) := by
    apply Motion.ext
    · simp [hu₂]
    · simp only [mul_b,mul_z,inv_b,trans_b,hu₂,mul_one,mul_neg,← mul_assoc,z_conj]
      ring
  rw [← he,mem_translations]
  exact ⟨pow_mul (pow_mul (pow_one_mem hg) hu₁) (pow_one_mem (d.symm _ hg)),
    by simp [hu₂]⟩

theorem Family.sep (d : Family P H r) {u : Motion}
    (hm : ∀ x ∈ translations H 4, x.b ≠ 0 → ‖u.b‖ ≤ ‖x.b‖)
    (hg : g ∈ translations H 2) (hh : h ∈ translations H 2) (hne : g ≠ h) :
    ‖u.b‖ ≤ ‖g.b - h.b‖ := by
  obtain ⟨hg₁,hg₂⟩ := mem_translations.mp hg
  obtain ⟨hh₁,hh₂⟩ := mem_translations.mp hh
  have hz : g*h⁻¹ ∈ translations H 4 :=
    mem_translations.mpr ⟨pow_mul hg₁ (d.inv_pow hh₁),by simp [hg₂,hh₂]⟩
  have he : (g*h⁻¹).b = g.b - h.b := by simp [hg₂,hh₂]; ring
  have h' : (g*h⁻¹).b ≠ 0 := by
    rw [he]
    exact sub_ne_zero.mpr (fun e => hne (Motion.ext (hg₂.trans hh₂.symm) e))
  rw [← he]
  exact hm _ hz h'

theorem packing :
    ∃ C : ℕ, 0 < C ∧ ∀ {P H r}, Family P H r →
      (∃ u ∈ translations H 4, u.b ≠ 0) →
      H.card * (angles H).card ≤ C*(H^10).card := by
  obtain ⟨C,hC,h⟩ := small_diameter (α := Motion × ℂ)
    (isCompact_closedBall (0:ℂ) 1) (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨C,hC,?_⟩
  intro P H r d he
  let V := (translations H 4).filter (fun u => u.b ≠ 0)
  have hv : V.Nonempty := by
    obtain ⟨u,hu,hu'⟩ := he
    exact ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩
  obtain ⟨u,hu,hm⟩ := V.exists_min_image (fun u => ‖u.b‖) hv
  obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
  have hm' : ∀ x ∈ translations H 4, x.b ≠ 0 → ‖u.b‖ ≤ ‖x.b‖ :=
    fun x hx hb => hm x (mem_filter.mpr ⟨hx,hb⟩)
  let A := translations H 2 ×ˢ angles H
  let f := fun x : Motion × ℂ => x.1*trans (x.2*u.b)
  have hs : A.image f ⊆ translations H 8 := by
    intro x hx
    obtain ⟨⟨g,a⟩,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hg
    have hg' := mem_translations.mp h₁
    have ha' := mem_translations.mp (d.conj_trans hu₁ h₂)
    exact mem_translations.mpr ⟨pow_mul hg'.1 ha'.1,by simp [f]; exact hg'.2⟩
  have hb : ∀ b ∈ A.image f, (A.filter (fun x => f x = b)).card ≤ C := by
    intro b _
    let B := A.filter (fun x => f x = b)
    have hB : ∀ i ∈ B, i.2 ∈ Metric.closedBall (0:ℂ) 1 := by
      intro i hi
      obtain ⟨g,_,hz⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hi).1).2
      rw [Metric.mem_closedBall,dist_zero_right,← hz,g.unit]
    obtain ⟨R,hr,hr',hd⟩ := h B Prod.snd hB
    have hR : R.card ≤ 1 := by
      apply card_le_one.mpr
      rintro ⟨g,a⟩ hg ⟨k,c⟩ hk
      obtain ⟨hg',hgb⟩ := mem_filter.mp (hr hg)
      obtain ⟨hk',hkb⟩ := mem_filter.mp (hr hk)
      have hg₁ : g ∈ translations H 2 := (mem_product.mp hg').1
      have hk₁ : k ∈ translations H 2 := (mem_product.mp hk').1
      have heq : g*trans (a*u.b) = k*trans (c*u.b) := hgb.trans hkb.symm
      have hb' := congrArg Motion.b heq
      simp only [mul_b,trans_b,(mem_translations.mp hg₁).2,
        (mem_translations.mp hk₁).2,one_mul] at hb'
      by_cases hgk : g = k
      · subst k
        exact Prod.ext rfl (mul_right_cancel₀ hu₂ (add_right_cancel hb'))
      have hh := d.sep hm' hg₁ hk₁ hgk
      have he' : g.b - k.b = (c-a)*u.b := by linear_combination hb'
      rw [he',norm_mul] at hh
      have h₃ : (1:ℝ) ≤ ‖c-a‖ :=
        le_of_mul_le_mul_right (by rw [one_mul]; exact hh) (norm_pos_iff.mpr hu₂)
      have h₄ : Dist.dist c a ≤ (1:ℝ)/2 := hd _ hk _ hg
      rw [dist_eq_norm] at h₄
      linarith
    exact hr'.trans ((Nat.mul_le_mul_left C hR).trans_eq (mul_one _))
  have hl : H.card ≤ C*(translations H 8).card := by
    refine d.angles_lower.trans ?_
    rw [← card_product]
    exact (card_le_mul_card_image A C hb).trans (Nat.mul_le_mul_left _ (card_le_card hs))
  calc
    _ ≤ (C*(translations H 8).card) * (angles H).card := Nat.mul_le_mul_right _ hl
    _ ≤ C*(H^9).card := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (angles_upper H 8)
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (pow_subset_pow_right d.id_mem (by decide)))

end Motion
end Nearby.DGap

end
end SourceDPack

section SourceDFixed
/- # The case of a common fixed point -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped Pointwise
namespace Motion
variable {P : Finset ℂ} {H : Finset Motion} {r : ℝ}

theorem Family.fixed (d : Family P H r) (ht : ¬∃ g ∈ translations H 4, g.b ≠ 0) :
    ∃ a : ℂ, ∀ h ∈ H, h a = a := by
  have he : ∀ g ∈ H^4, g.z = 1 → g = 1 := by
    intro g hg hz
    exact Motion.ext hz (by_contra fun hn => ht ⟨g,mem_translations.mpr ⟨hg,hz⟩,hn⟩)
  by_cases hn : ∀ g ∈ H, g.z = 1
  · refine ⟨0,fun h hh => ?_⟩
    rw [he h (pow_subset_pow_right d.id_mem (show 1 ≤ 4 by decide) (pow_one_mem hh))
      (hn _ hh),one_app]
  push Not at hn
  obtain ⟨g,hg,hz⟩ := hn
  let a := g.b/(1-g.z)
  have hne : 1 - g.z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have ha : g a = a := by
    rw [app]
    unfold a
    field_simp
    ring
  refine ⟨a,?_⟩
  intro h hh
  have ham : g*h*(h*g)⁻¹ = 1 := by
    apply he
    · exact pow_mul (pow_mul (pow_one_mem hg) (pow_one_mem hh))
        (d.inv_pow (pow_mul (pow_one_mem hh) (pow_one_mem hg)))
    · rw [mul_z,inv_z,mul_z g h,mul_comm g.z,← mul_z h g,z_conj]
  have hc : g*h = h*g := mul_inv_eq_one.mp ham
  have hx : g (h a) = h a := by rw [← mul_app,hc,mul_app,ha]
  have hd := g.sub (h a) a
  rw [hx,ha] at hd
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hne
  linear_combination hd

theorem fixed_hits {a : ℂ} (ha : ∀ h ∈ H, h a = a) (hp : SparseCircle P)
    (f : Motion) :
    ∑ h ∈ H, ((h*f).hits P P).card ≤ H.card + P.card*3 := by
  let T := P.filter (fun x => f x ≠ a)
  have hu (x : ℂ) (hx : x ∈ T) : (H.filter (fun h => (h*f) x ∈ P)).card ≤ 3 := by
    have hn := (mem_filter.mp hx).2
    refine (card_le_card_of_injOn (fun h => h (f x)) ?_ ?_).trans (hp a ‖f x - a‖)
    · intro h hh
      obtain ⟨hm,he⟩ := mem_filter.mp hh
      rw [mul_app] at he
      exact mem_filter.mpr ⟨he,by simpa only [ha h hm] using h.dist (f x) a⟩
    · intro g hg k hk he
      exact unique hn he ((ha _ (mem_filter.mp hg).1).trans (ha _ (mem_filter.mp hk).1).symm)
  have hb (h : Motion) : ((h*f).hits P P).card ≤
      1 + (T.filter (fun x => (h*f) x ∈ P)).card := by
    have hs : (h*f).hits P P ⊆ insert (f⁻¹ a) (T.filter (fun x => (h*f) x ∈ P)) := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
      by_cases h' : f x = a
      · exact mem_insert.mpr (Or.inl (by rw [← h',inv_app]))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hx₁,h'⟩,hx₂⟩)
    rw [add_comm]
    exact (card_le_card hs).trans (card_insert_le _ _)
  have he := sum_le_sum (s := H) (fun h _ => hb h)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at he
  refine he.trans (Nat.add_le_add_left ?_ _)
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  exact (sum_le_card_nsmul _ _ 3 hu).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))

theorem Family.base (d : Family P H r) : H ⊆ H^10 :=
  fun _ hg => pow_subset_pow_right d.id_mem (show 1 ≤ 10 by decide) (pow_one_mem hg)

theorem Family.small_fixed (d : Family P H r) (hp : SparseCircle P)
    (ht : ¬∃ g ∈ translations H 4, g.b ≠ 0)
    (hP : (0:ℝ) < P.card) (hn : 2 ≤ r * P.card) :
    r * H.card ≤ (6:ℝ) := by
  obtain ⟨a,ha⟩ := d.fixed ht
  obtain ⟨f,hf⟩ := d.avg H d.base
  unfold share at hf
  rw [← sum_div,le_div_iff₀ hP] at hf
  have h : (∑ h ∈ H, (((h*f).hits P P).card:ℝ)) ≤ H.card + (P.card:ℝ)*3 := by
    exact_mod_cast fixed_hits ha hp f
  apply le_of_mul_le_mul_right _ hP
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) H.card)]

end Motion
end Nearby.DGap

end
end SourceDFixed

section SourceDParallel
/- # Many partial motions force many with one rotational part -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped Pointwise
namespace Motion

theorem parallel {e s : ℝ} (he : 0 < e) (hs : 0 < s) :
    ∃ (C N a : ℝ), 0 < C ∧ 0 < a ∧ ∀ (P Q : Finset ℂ) (S : Finset Motion),
    Sites P → Pins Q → Q.card = P.card → N < P.card → s * P.card ≤ (S.card:ℝ) →
    (∀ g ∈ S, e * P.card ≤ ((g.hits P Q).card:ℝ)) →
    ∃ B : Finset Motion, ∃ z : ℂ, ‖z‖ = 1 ∧ (P.card:ℝ) ≤ C*B.card ∧
      ∀ g ∈ B, g.z = z ∧ a ≤ g.share P := by
  let r := e^2/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK,hh⟩ := clustered he hs hr (by unfold r; nlinarith)
  obtain ⟨L,hL,hpack⟩ := packing
  let a := r/2/2
  have ha : 0 < a := by unfold a; positivity
  let D := 4/a^2/a
  have hD : 0 < D := by unfold D; positivity
  refine ⟨K*(K*L*D)/a, max (2/e) (max (2/a) (6*K/(r/2))),a,by positivity,ha,?_⟩
  intro P Q S hp hq hQ hN hS hs'
  obtain ⟨hn₁,hn⟩ := max_lt_iff.mp hN
  obtain ⟨hn₂,hn₃⟩ := max_lt_iff.mp hn
  have hP : (0:ℝ) < P.card := lt_of_lt_of_le (by positivity) hn₁.le
  have hn' : 2 ≤ e * P.card := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hn₁).le
  have hn'' : 2 ≤ a * P.card := by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hn₂).le
  have hn₄ : 2 ≤ r * P.card := by unfold a at hn''; linarith
  obtain ⟨F,A,g,hg,hA,hsz,hf,hc⟩ := hh P Q S hp.pins hq hQ hP hn' hn₄ hS hs'
  let H := sym F g
  have d : Family P H (r/2) := family_of_close hg hA hf hc
  have hl : (P.card:ℝ) ≤ K * H.card := hsz.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (sym_card F g)) hK.le)
  have ht : ∃ g ∈ translations H 4, g.b ≠ 0 := by
    by_contra ht
    have hu := d.small_fixed hp.sparse ht hP (by unfold a at hn''; linarith)
    have hv := (div_lt_iff₀ (half_pos hr)).mp hn₃
    linarith [mul_le_mul_of_nonneg_left hu hK.le,mul_le_mul_of_nonneg_left hl hr.le]
  have hb : (H.card:ℝ) * (angles H).card ≤ L * (D * P.card) := by
    refine le_trans (b := (L:ℝ)*((H^10).card:ℝ)) ?_
      (mul_le_mul_of_nonneg_left (d.bound (half_pos hr) hp.pins hn'') (by positivity))
    exact_mod_cast hpack d ht
  have hm : ((angles H).card:ℝ) ≤ K*L*D := by
    apply le_of_mul_le_mul_left _ hP
    calc
      _ ≤ K*H.card * (angles H).card := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = K*(H.card*(angles H).card) := by ring
      _ ≤ K*(L*(D*P.card)) := mul_le_mul_of_nonneg_left hb hK.le
      _ = _ := by ring
  let T := translations H 2
  have hsub : T ⊆ H^10 := fun x hx => pow_subset_pow_right d.id_mem (show 2 ≤ 10 by decide)
    (mem_translations.mp hx).1
  obtain ⟨f,B,hB,hb',hB'⟩ := d.rich_subset (half_pos hr) hsub
  refine ⟨B.image (fun g => g*f),f.z,f.unit,?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => mul_right_cancel h),
      div_mul_eq_mul_div,le_div_iff₀ ha]
    have hn' : (H.card:ℝ) ≤ T.card * (K*L*D) :=
      (show (H.card:ℝ) ≤ T.card * ((angles H).card:ℝ) by
        exact_mod_cast d.angles_lower).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    calc
      _ ≤ K*(T.card*(K*L*D))*a := by gcongr; exact hl.trans (mul_le_mul_of_nonneg_left hn' hK.le)
      _ = K*(K*L*D)*(a*T.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)
  · intro h h'
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h'
    exact ⟨by rw [mul_z,(mem_translations.mp (hB hg)).2,one_mul],hB' _ hg⟩

def imagesAt (P : Finset ℂ) (B : Finset Motion) (x : ℂ) : Finset ℂ :=
  (B.filter (fun g => g x ∈ P)).image (fun g => g x)

theorem one_pin {a : ℝ} {P : Finset ℂ} {B : Finset Motion} {z : ℂ}
    (hP : (0:ℝ) < P.card) (h : ∀ g ∈ B, g.z = z ∧ a ≤ g.share P) :
    ∃ x ∈ P, a * B.card ≤ ((imagesAt P B x).card:ℝ) := by
  let T := fun x => B.filter (fun g => g x ∈ P)
  obtain ⟨x,hx,hm⟩ := P.exists_max_image (fun x => (T x).card)
    (card_pos.mp (by exact_mod_cast hP))
  have hi : Set.InjOn (fun g : Motion => g x) (↑(T x)) := by
    intro g hg k hk he
    have hz := (h g (mem_filter.mp hg).1).1.trans (h k (mem_filter.mp hk).1).1.symm
    change g.z*x+g.b = k.z*x+k.b at he
    rw [hz] at he
    exact Motion.ext hz (add_left_cancel he)
  refine ⟨x,hx,?_⟩
  rw [show imagesAt P B x = (T x).image (fun g => g x) from rfl,card_image_of_injOn hi]
  apply le_of_mul_le_mul_left _ hP
  calc
    _ = ∑ _ ∈ B, a * P.card := by simp; ring
    _ ≤ ∑ g ∈ B, ((g.hits P P).card:ℝ) := sum_le_sum fun g hg =>
      (le_div_iff₀ hP).mp (h g hg).2
    _ = ∑ x ∈ P, ((T x).card:ℝ) := by
      simp only [hits,T,card_filter,Nat.cast_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun y hy => Nat.cast_le.mpr (hm y hy)

end Motion
end Nearby.DGap

end
end SourceDParallel

section SourceDOverlap
/- # Packing large sets with small pairwise intersections -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {α β : Type*} {b : ℕ → ℕ}

theorem Small.bi (I : Finset α) (S : α → ℕ → Finset β)
    (h : ∀ i ∈ I, Small (num (S i)) b) :
    Small (fun n => (I.biUnion fun i => S i n).card) b := by
  induction I using Finset.induction_on with
  | empty =>
    apply small_of_le
    intro c hc
    exact Eventually.of_forall fun _ => by simp; positivity
  | @insert a I ha ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun i hi => h i (mem_insert_of_mem hi))
    apply (h₁.add h₂).mono
    exact Eventually.of_forall fun n => by rw [biUnion_insert]; exact card_union_le _ _

def Proportion (a b : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n in U, c * (b n : ℝ) < (a n : ℝ)

theorem union_proportion (I : Finset α) (S : α → ℕ → Finset β)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ I, Proportion (num (S i)) b c)
    (h₂ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Small (fun n => (S i n ∩ S j n).card) b) :
    ∀ᶠ n in U, (I.card:ℝ)*(c/2)*b n ≤ ((I.biUnion fun i => S i n).card:ℝ) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have ht := ih (fun i hi => h i (mem_insert_of_mem hi))
      (fun i hi j hj => h₂ i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hsmall := Small.bi (b := b) I (fun i n => S a n ∩ S i n)
      (fun i hi => h₂ a (by simp) i (mem_insert_of_mem hi) (by rintro rfl; contradiction))
    filter_upwards [ht,h a (by simp),hsmall.le (half_pos hc)] with n hn hm hh
    have hs : S a n ∩ (I.biUnion fun i => S i n) =
        I.biUnion (fun i => S a n ∩ S i n) := by
      ext x
      simp only [mem_biUnion,mem_inter]
      grind
    have hh' := congrArg (Nat.cast : ℕ → ℝ)
      (card_union_add_card_inter (S a n) (I.biUnion fun i => S i n))
    rw [hs] at hh'
    push_cast at hh'
    rw [card_insert_of_notMem ha, biUnion_insert, Nat.cast_add, Nat.cast_one]
    change c*(b n:ℝ) < ((S a n).card:ℝ) at hm
    linarith

theorem finite_proportions {X : ℕ → Finset β} {s : Set α}
    (S : α → ℕ → Finset β) {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in U, 0 < (X n).card)
    (hb : ∀ i ∈ s, ∀ᶠ n in U, S i n ⊆ X n)
    (h : ∀ i ∈ s, Proportion (num (S i)) (num X) c)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Small (fun n => (S i n ∩ S j n).card) (num X)) : s.Finite := by
  by_contra hf
  obtain ⟨k,hk⟩ := exists_nat_gt (2/c)
  obtain ⟨I,hI,hk'⟩ := Set.Infinite.exists_subset_card_eq hf k
  have he := union_proportion I S hc (fun i hi => h _ (hI hi))
    (fun i hi j hj => h₂ _ (hI hi) _ (hI hj))
  have hs : ∀ᶠ n in U, ∀ i ∈ I, S i n ⊆ X n :=
    (eventually_all_finset I).mpr (fun i hi => hb i (hI hi))
  obtain ⟨n,hpos,hu,hl⟩ := (hn.and (hs.and he)).exists
  have hsub : (I.biUnion fun i => S i n) ⊆ X n := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    exact hu _ hi hx'
  rw [hk'] at hl
  have hx : (0:ℝ) < (X n).card := by exact_mod_cast hpos
  have hle : (k : ℝ)*(c/2)*(X n).card ≤ ((X n).card:ℝ) :=
    hl.trans (by exact_mod_cast card_le_card hsub)
  have he' : (1:ℝ) < k*(c/2) := by linarith [(div_lt_iff₀ hc).mp hk]
  exact hle.not_gt (by simpa using mul_lt_mul_of_pos_right he' hx)

/-- Every value of the fourth power has a finite preimage. -/
theorem finite_fourth (x : ℂ) : {z : ℂ | z^4 = x}.Finite := by
  let p : Polynomial ℂ := Polynomial.X^4-Polynomial.C x
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : Polynomial ℂ => q.coeff 4) h
    norm_num [p,Polynomial.coeff_X_pow,Polynomial.coeff_C] at he
  exact (Polynomial.finite_setOfPred_isRoot hp).subset fun z hz => by
    change z^4 = x at hz
    simp [Polynomial.IsRoot,p,hz]

theorem finite_of_fourth {s : Set ℂ} (h : ((fun z => z^4) '' s).Finite) : s.Finite := by
  apply (h.biUnion (fun x _ => finite_fourth x)).subset
  intro z hz
  exact Set.mem_biUnion (x := z^4) ⟨z,hz,rfl⟩ rfl

end Nearby.DGap

end
end SourceDOverlap

section SourceDAffine
/- # Limits of real-affine partial matches -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

namespace Map2

def straight (f : Map2) : Prop :=
  (f.b = 0 ∧ ‖f.a‖ = 1) ∨ (f.a = 0 ∧ ‖f.b‖ = 1)

def mixed (f : Map2) : Prop := f.a ≠ 0 ∧ f.b ≠ 0

def targets (f : Map2) (P : Finset ℂ) (o : Pair) : Finset ℂ :=
  (f.atAnchor P o).image f

theorem targets_sub (f : Map2) (P : Finset ℂ) (o : Pair) :
    f.targets P o ⊆ P := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hx).2.1

theorem anchor_targets {P : Finset ℂ} (h : SparseCircle P) (f : Map2) (o : Pair) :
    (f.atAnchor P o).card ≤ 3 * (f.targets P o).card := by
  apply card_le_mul_card_image
  intro y _
  refine (card_le_card ?_).trans (h o.1 ‖y-o.2‖)
  intro x hx
  obtain ⟨hm,rfl⟩ := mem_filter.mp hx
  obtain ⟨hp,-,he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hp,he.symm⟩

end Map2

variable {P S : ℕ → Finset ℂ} {f : ℕ → Map2} {o : ℕ → Pair}

def dom (P : ℕ → Finset ℂ) (f : ℕ → Map2) (o : ℕ → Pair) :=
  fun n => (f n).atAnchor (P n) (o n)

def ran (P : ℕ → Finset ℂ) (f : ℕ → Map2) (o : ℕ → Pair) :=
  fun n => (f n).targets (P n) (o n)

theorem dom_sub (P : ℕ → Finset ℂ) (f : ℕ → Map2) (o : ℕ → Pair) :
    ∀ᶠ n in U, dom P f o n ⊆ P n :=
  Eventually.of_forall fun _ => filter_subset _ _

theorem ran_sub (P : ℕ → Finset ℂ) (f : ℕ → Map2) (o : ℕ → Pair) :
    ∀ᶠ n in U, ran P f o n ⊆ P n :=
  Eventually.of_forall fun _ => Map2.targets_sub _ _ _

theorem Large.targets (hg : Large (num (dom P f o)) (num P)) (h : Cloud P) :
    Large (num (ran P f o)) (num P) := by
  apply hg.of_mul_bound (C := 3) (by norm_num)
  filter_upwards [h.sites] with n hn
  exact_mod_cast (Map2.anchor_targets hn.sparse (f n) (o n))

structure CoeffLimit (f : ℕ → Map2) (A B C : ℂ) : Prop where
  left : Tendsto (fun n => (f n).a) U (𝓝 A)
  right : Tendsto (fun n => (f n).b) U (𝓝 B)
  offset : Tendsto (fun n => (f n).c) U (𝓝 C)

theorem CoeffLimit.apply {A B C : ℂ} (h : CoeffLimit f A B C)
    {x : ℕ → ℂ} {z : ℂ} (he : Tendsto x U (𝓝 z)) :
    Tendsto (fun n => f n (x n)) U (𝓝 (A*z+B*conj z+C)) :=
  ((h.left.mul he).add (h.right.mul (at_conj he))).add h.offset

theorem Cloud.affine_limit (h : Cloud P) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hg : Large (num S) (num P)) (hf : ∀ᶠ n in U, ∀ z ∈ S n, f n z ∈ P n) :
    ∃ A B C : ℂ, CoeffLimit f A B C := by
  let a := fun n => (![(f n).a,(f n).b,(f n).c,(1:ℂ)] : Fin 4 → ℂ)
  have hn : ∀ᶠ n in U, a n ≠ 0 := by
    refine Eventually.of_forall fun n he => ?_
    have he' : (1:ℂ) = 0 := congrFun he 3
    exact one_ne_zero he'
  obtain ⟨l,T,hT,ht,hl⟩ := u_normed a hn
  have h0 : Tendsto (fun i => l i * (f i).a) U (𝓝 (T 0)) := ht 0
  have h1 : Tendsto (fun i => l i * (f i).b) U (𝓝 (T 1)) := ht 1
  have h2 : Tendsto (fun i => l i * (f i).c) U (𝓝 (T 2)) := ht 2
  have h3 : Tendsto l U (𝓝 (T 3)) := by
    have H : Tendsto (fun i => l i * 1) U (𝓝 (T 3)) := ht 3
    simpa using H
  have hne : T 3 ≠ 0 := by
    intro he
    have hz : (![0,0,T 0,T 1,T 2] : Fin 5 → ℂ) = 0 := by
      apply harmonic_zero (h.spread S hs hg)
      · rintro z ⟨x,hx,hx'⟩
        exact h.unit ((hx.and hs).mono fun _ e => e.2 e.1) hx'
      · rintro z ⟨x,hx,hx'⟩
        obtain ⟨y,hy,_⟩ := h.limit (x := fun i => f i (x i))
          ((hx.and hf).mono fun _ e => e.2 _ e.1)
        have hh := u_eq (((h0.mul hx').add (h1.mul (at_conj hx'))).add h2)
          (h3.mul hy) (Eventually.of_forall fun i => by ring)
        change 0*z^2+0*conj z^2+T 0*z+T 1*conj z+T 2 = 0
        simpa [he] using hh
    have hh : T = 0 := by
      ext i
      fin_cases i
      · exact congrFun hz 2
      · exact congrFun hz 3
      · exact congrFun hz 4
      · exact he
    simp [hh] at hT
  refine ⟨T 0/T 3,T 1/T 3,T 2/T 3,?_,?_,?_⟩
  · exact (h0.div h3 hne).congr' (hl.mono fun _ h' => mul_div_cancel_left₀ _ h')
  · exact (h1.div h3 hne).congr' (hl.mono fun _ h' => mul_div_cancel_left₀ _ h')
  · exact (h2.div h3 hne).congr' (hl.mono fun _ h' => mul_div_cancel_left₀ _ h')

theorem maps_circle {A B C : ℂ} {X : Set ℂ} (hi : X.Infinite)
    (hu : ∀ z ∈ X, ‖z‖ = 1) (hm : ∀ z ∈ X, ‖A*z+B*conj z+C‖ = 1)
    (hn : A ≠ 0 ∨ B ≠ 0) : C = 0 ∧ ((B = 0 ∧ ‖A‖ = 1) ∨ (A = 0 ∧ ‖B‖ = 1)) := by
  let v : Fin 5 → ℂ := ![A*conj B,B*conj A,A*conj C+C*conj B,
    B*conj C+C*conj A,A*conj A+B*conj B+C*conj C-1]
  have hv : v = 0 := by
    apply harmonic_zero hi hu
    intro z hz
    have H := unit_mul (hm z hz)
    simp only [map_add,map_mul,starRingEnd_self_apply] at H
    change A*conj B*z^2+B*conj A*conj z^2+(A*conj C+C*conj B)*z+
      (B*conj C+C*conj A)*conj z+(A*conj A+B*conj B+C*conj C-1) = 0
    linear_combination H - (A*conj A+B*conj B) * unit_mul (hu z hz)
  have he : A*conj B = 0 := congrFun hv 0
  have he' : A*conj C+C*conj B = 0 := congrFun hv 2
  obtain ⟨z,hz⟩ := hi.nonempty
  have ht := hm z hz
  rcases hn with ha | hb
  · have hb : B = 0 := by simpa using (mul_eq_zero.mp he).resolve_left ha
    have hc : C = 0 := by simpa [ha,hb] using he'
    exact ⟨hc,Or.inl ⟨hb,by simpa [hb,hc,norm_mul,hu z hz] using ht⟩⟩
  · have ha : A = 0 := (mul_eq_zero.mp he).resolve_right (by simpa)
    have hc : C = 0 := by simpa [ha,hb] using he'
    exact ⟨hc,Or.inr ⟨ha,by simpa [ha,hc,norm_mul,hu z hz] using ht⟩⟩

theorem Cloud.limit_shape (h : Cloud P) (hg : Large (num (dom P f o)) (num P)) :
    ∃ A B : ℂ, CoeffLimit f A B 0 ∧ ((B = 0 ∧ ‖A‖ = 1) ∨ (A = 0 ∧ ‖B‖ = 1)) := by
  have hs := dom_sub P f o
  have hf : ∀ᶠ n in U, ∀ z ∈ dom P f o n, f n z ∈ P n :=
    Eventually.of_forall fun _ _ ht => (mem_filter.mp ht).2.1
  obtain ⟨A,B,C,he⟩ := h.affine_limit hs hg hf
  have hn : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h0
    obtain ⟨y,c,hy,hy',_,hc⟩ := h.choose (ran_sub P f o) (hg.targets h)
      {C} (Set.finite_singleton _)
    have hm : ∀ᶠ n in U, ∃ z ∈ dom P f o n, f n z = y n :=
      hy.mono fun _ hy' => mem_image.mp hy'
    obtain ⟨x,hx⟩ := u_choose hm
    obtain ⟨z,hz,_⟩ := h.limit (x := x) ((hx.and hs).mono fun _ e => e.2 e.1.1)
    have H := u_eq (he.apply hz) hy' (hx.mono fun _ e => e.2)
    exact hc (by simpa [h0.1,h0.2] using H.symm)
  have hu : ∀ z ∈ Acc (dom P f o), ‖z‖ = 1 := by
    rintro z ⟨x,hx,ht⟩
    exact h.unit ((hx.and hs).mono fun _ e => e.2 e.1) ht
  have hm : ∀ z ∈ Acc (dom P f o), ‖A*z+B*conj z+C‖ = 1 := by
    rintro z ⟨x,hx,ht⟩
    exact h.unit ((hx.and hf).mono fun _ e => e.2 _ e.1) (he.apply ht)
  obtain ⟨rfl,hst⟩ := maps_circle (h.spread _ hs hg) hu hm hn
  exact ⟨A,B,he,hst⟩

end Nearby.DGap

end
end SourceDAffine

section SourceDConic
/- # Exact phase constraints for affine matches -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

/-- The nonradial quadratic coefficient of a real conic equation on S. -/
def QuadOn (S : Finset ℂ) (a : ℂ) : Prop :=
  ∃ r c d e : ℂ, ∀ z ∈ S,
    a*z^2+conj a*conj z^2+c*z+d*conj z+e + r*z*conj z = 0

def Rigid (S : Finset ℂ) : Prop :=
  ∀ a b c d e : ℂ, (∀ z ∈ S, a*z^2+b*conj z^2+c*z+d*conj z+e = 0) →
    a = 0 ∧ b = 0

variable {T S P : Finset ℂ} {a b : ℂ}

theorem QuadOn.subset (h : QuadOn S a) (hs : T ⊆ S) : QuadOn T a := by
  obtain ⟨r,c,d,e,H⟩ := h
  exact ⟨r,c,d,e,fun z hz => H _ (hs hz)⟩

theorem Rigid.phase (hr : Rigid S) (h : QuadOn S a) (h' : QuadOn S b) :
    a * conj b = b * conj a := by
  obtain ⟨r,c,d,e,H⟩ := h
  obtain ⟨s,u,v,w,K⟩ := h'
  by_cases hn : r = 0
  · have ha := hr a (conj a) c d e (fun z hz => by simpa [hn] using H z hz)
    simp [ha.1]
  obtain ⟨h1,h2⟩ := hr (s*a-r*b) (s*conj a-r*conj b) (s*c-r*u)
    (s*d-r*v) (s*e-r*w) (by intro z hz; linear_combination s * H z hz - r * K z hz)
  apply mul_left_cancel₀ hn
  linear_combination conj a * h1 - a * h2

theorem quad_norm {A B C D E : ℂ}
    (h : ∀ z ∈ S, ‖A*z+B*conj z+C‖ = ‖D*z+E‖) : QuadOn S (A*conj B) := by
  refine ⟨A*conj A+B*conj B-D*conj D,
    A*conj C+C*conj B-D*conj E,B*conj C+C*conj A-E*conj D,
    C*conj C-E*conj E,fun z hz => ?_⟩
  have he : (A*z+B*conj z+C)*conj (A*z+B*conj z+C) =
      (D*z+E)*conj (D*z+E) := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,h z hz]
  simp only [map_add,map_mul,starRingEnd_self_apply] at he ⊢
  linear_combination he

theorem Map2.source_quad (f : Map2) (P : Finset ℂ) (o : Pair) :
    QuadOn (f.atAnchor P o) (f.a * conj f.b) := by
  apply quad_norm (C := f.c-o.2) (D := 1) (E := -o.1)
  intro z hz
  have h := (mem_filter.mp hz).2.2
  change ‖f.a*z+f.b*conj z+f.c-o.2‖ = ‖z-o.1‖ at h
  simpa only [one_mul,sub_eq_add_neg,add_assoc] using h

theorem Map2.target_quad (f : Map2) (P : Finset ℂ) (o : Pair) :
    QuadOn (f.targets P o) (conj f.a * conj (-f.b)) := by
  let d := conj f.a*f.a - f.b*conj f.b
  apply quad_norm (C := -(conj f.a*f.c) + f.b*conj f.c - d*o.1)
    (D := d) (E := -d*o.2)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hl : conj f.a*f x + -f.b*conj (f x) +
      (-(conj f.a*f.c) + f.b*conj f.c - d*o.1) = d*(x-o.1) := by
    change conj f.a*(f.a*x+f.b*conj x+f.c) + -f.b*conj (f.a*x+f.b*conj x+f.c) + _ = _
    simp only [d,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [hl,show d*f x + -d*o.2 = d*(f x-o.2) by ring,norm_mul,norm_mul,
    (mem_filter.mp hx).2.2]

theorem sparse_radial (hP : SparseCircle P) (hs : S ⊆ P) (hn : 3 < S.card)
    (r c e : ℂ) (hr : conj r = r)
    (he : ∀ z ∈ S, r*z*conj z+c*z+conj c*conj z+e = 0) :
    r = 0 := by
  by_contra h
  let u := -conj c/r
  have hu : r*u = -conj c := mul_div_cancel₀ _ h
  have hu' : r*conj u = -c := by
    have H := congrArg (conj : ℂ → ℂ) hu
    simpa only [map_mul,map_neg,starRingEnd_self_apply,hr] using H
  have hit : ∀ z ∈ S, r*((z-u)*conj (z-u)) = r*u*conj u-e := by
    intro z hz
    rw [map_sub]
    linear_combination he z hz - conj z * hu - z * hu'
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have hh : S ⊆ P.filter (fun z => ‖z-u‖ = ‖x-u‖) := by
    intro z hz
    refine mem_filter.mpr ⟨hs hz,?_⟩
    have heq := mul_left_cancel₀ h ((hit z hz).trans (hit x hx).symm)
    rw [Complex.mul_conj,Complex.mul_conj,Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at heq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  exact hn.not_ge ((card_le_card hh).trans (hP _ _))

theorem Map2.straight_or_mixed (f : Map2) (hP : SparseCircle P) (o : Pair)
    (hn : 3 < (f.atAnchor P o).card) : f.straight ∨ f.mixed := by
  by_cases hm : f.mixed
  · exact Or.inr hm
  left
  let A := f.a
  let B := f.b
  let C := f.c-o.2
  have he : A*conj B = 0 := by
    by_cases h : f.a = 0
    · simp [A,h]
    have h' : f.b = 0 := by_contra (fun he' => hm ⟨h,he'⟩)
    simp [B,h']
  have he' : B*conj A = 0 := by
    simpa [mul_comm] using congrArg (conj : ℂ → ℂ) he
  have hr : A*conj A+B*conj B-1 = 0 := by
    apply sparse_radial hP (S := f.atAnchor P o) (filter_subset _ _) hn _
      (A*conj C+C*conj B+conj o.1) (C*conj C-o.1*conj o.1)
    · simp [mul_comm]
    intro z hz
    have H : ‖A*z+B*conj z+C‖ = ‖z-o.1‖ := by
      change ‖f.a*z+f.b*conj z+(f.c-o.2)‖ = _
      rw [← add_sub_assoc]
      exact (mem_filter.mp hz).2.2
    have hh : (A*z+B*conj z+C)*conj (A*z+B*conj z+C) =
        (z-o.1)*conj (z-o.1) := by
      rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,H]
    simp only [map_add,map_sub,map_mul,starRingEnd_self_apply] at hh ⊢
    linear_combination hh - z^2*he - (conj z)^2*he'
  have hu (z : ℂ) (h : z * conj z = 1) : ‖z‖ = 1 := by
    rw [Complex.mul_conj,← Complex.ofReal_one,Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg z]
  by_cases h : A = 0
  · exact Or.inr ⟨h, hu B (by simpa [h,sub_eq_zero] using hr)⟩
  have h' : B = 0 := by simpa using (mul_eq_zero.mp he).resolve_left h
  exact Or.inl ⟨h',hu A (by simpa [h',sub_eq_zero] using hr)⟩

theorem common_phase {f g : Map2} {x y : Pair} (hf : f.mixed) (hg : g.mixed)
    (hs : Rigid (f.atAnchor P x ∩ g.atAnchor P y))
    (ht : Rigid (f.targets P x ∩ g.targets P y)) :
    f.a^2 * conj g.a^2 = g.a^2 * conj f.a^2 ∧
    f.b^2 * conj g.b^2 = g.b^2 * conj f.b^2 := by
  have h1 := hs.phase ((f.source_quad P x).subset inter_subset_left)
    ((g.source_quad P y).subset inter_subset_right)
  have h2 := ht.phase ((f.target_quad P x).subset inter_subset_left)
    ((g.target_quad P y).subset inter_subset_right)
  simp only [map_mul,map_neg,starRingEnd_self_apply] at h1 h2
  have hh {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
      a * conj a * b * conj b ≠ 0 := by simp [ha,hb]
  constructor
  · apply mul_left_cancel₀ (hh hf.2 hg.2)
    linear_combination (conj g.a*conj g.b*f.a*f.b) * h1 -
      (g.a*conj g.b*conj f.a*f.b) * h2
  · apply mul_left_cancel₀ (hh hf.1 hg.1)
    linear_combination -(conj f.a*conj f.b*g.a*g.b) * h1 -
      (g.a*conj g.b*conj f.a*f.b) * h2

theorem fourth_of_phase {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : a^2*conj b^2 = b^2*conj a^2) : a^4 = b^4 := by
  linear_combination (a^2*b^2)*he - a^4*(b*conj b+1)*unit_mul hb
    + b^4*(a*conj a+1)*unit_mul ha

end Nearby.DGap

end
end SourceDConic

section SourceDTile
/- # Finitely many limiting phases for mixed affine maps -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {P : ℕ → Finset ℂ} {c : ℝ} {s : Bool} {a b : ℂ}

def oriented (s : Bool) (a : ℂ) (f : ℕ → Map2) : Prop :=
  if s then CoeffLimit f a 0 0 else CoeffLimit f 0 a 0

def phases (P : ℕ → Finset ℂ) (c : ℝ) (s : Bool) : Set ℂ :=
  {z | ∃ (f : ℕ → Map2) (o : ℕ → Pair) (a : ℂ), z = a^4 ∧ ‖a‖ = 1 ∧
    oriented s a f ∧ (∀ᶠ n in U, (f n).mixed) ∧ Proportion (num (dom P f o)) (num P) c}

def tiles (P : ℕ → Finset ℂ) (f : ℕ → Map2) (o : ℕ → Pair) :=
  fun n => dom P f o n ×ˢ ran P f o n

variable {f g : ℕ → Map2} {x y : ℕ → Pair}

theorem tiles_sub (P : ℕ → Finset ℂ) (f : ℕ → Map2) (x : ℕ → Pair) :
    ∀ᶠ n in U, tiles P f x n ⊆ P n ×ˢ P n := by
  filter_upwards [dom_sub P f x, ran_sub P f x] with n hd hr
  exact product_subset_product hd hr

theorem tiles_prop (h : Cloud P) (hc : 0 < c)
    (hp : Proportion (num (dom P f x)) (num P) c) :
    Proportion (num (tiles P f x)) (fun n => num P n * num P n) (c^2/3) := by
  filter_upwards [h.sites,hp] with n hs he
  have hh : ((dom P f x n).card : ℝ) ≤ 3 * ((ran P f x n).card:ℝ) := by
    exact_mod_cast Map2.anchor_targets hs.sparse (f n) (x n)
  change c * ((P n).card:ℝ) < ((dom P f x n).card:ℝ) at he
  simp only [tiles, num, card_product, Nat.cast_mul]
  have hr : c * ((P n).card:ℝ)/3 < ((ran P f x n).card:ℝ) := by linarith
  have hd : (0:ℝ) < (dom P f x n).card := lt_of_le_of_lt (by positivity) he
  have h' := (mul_le_mul_of_nonneg_right he.le (show 0 ≤ c * ((P n).card:ℝ)/3 by
    positivity)).trans_lt (mul_lt_mul_of_pos_left hr hd)
  linarith

theorem tile_overlap (h : Cloud P)
    (ht : Large (fun n => (tiles P f x n ∩ tiles P g y n).card)
      (fun n => num P n * num P n)) :
    Large (fun n => (dom P f x n ∩ dom P g y n).card) (num P) ∧
    Large (fun n => (ran P f x n ∩ ran P g y n).card) (num P) := by
  obtain ⟨r,hr,he⟩ := ht
  have hall : ∀ᶠ n in U,
      r * ((P n).card : ℝ) < ((dom P f x n ∩ dom P g y n).card:ℝ) ∧
      r * ((P n).card : ℝ) < ((ran P f x n ∩ ran P g y n).card:ℝ) := by
    filter_upwards [h.pos,he,dom_sub P f x,ran_sub P f x] with n hn h' hd hu
    have H : tiles P f x n ∩ tiles P g y n =
        (dom P f x n ∩ dom P g y n) ×ˢ (ran P f x n ∩ ran P g y n) := by
      ext t
      simp only [tiles,mem_inter,mem_product]
      tauto
    rw [H,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc] at h'
    have h1 := card_le_card (show dom P f x n ∩ dom P g y n ⊆ P n from
      Subset.trans inter_subset_left hd)
    have h2 := card_le_card (show ran P f x n ∩ ran P g y n ⊆ P n from
      Subset.trans inter_subset_left hu)
    have hp : (0:ℝ) < (P n).card := by exact_mod_cast hn
    constructor
    · apply lt_of_mul_lt_mul_right _ hp.le
      exact h'.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) (by positivity))
    · apply lt_of_mul_lt_mul_right _ hp.le
      rw [mul_comm _ ((P n).card:ℝ)]
      have hh := h'.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1)
        (Nat.cast_nonneg _))
      simpa only [num,mul_comm] using hh
  exact ⟨⟨r,hr,hall.mono (fun _ e => e.1)⟩,⟨r,hr,hall.mono (fun _ e => e.2)⟩⟩

theorem equal_phases (h : Cloud P) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hf : oriented s a f) (hg : oriented s b g)
    (hmf : ∀ᶠ n in U, (f n).mixed) (hmg : ∀ᶠ n in U, (g n).mixed)
    (ht : Large (fun n => (tiles P f x n ∩ tiles P g y n).card)
      (fun n => num P n * num P n)) : a^4 = b^4 := by
  obtain ⟨h₁,h₂⟩ := tile_overlap h ht
  have hr₁ : ∀ᶠ n in U, Rigid (dom P f x n ∩ dom P g y n) :=
    h.coeff_rigid (S := fun n => dom P f x n ∩ dom P g y n)
      ((dom_sub P f x).mono fun _ e => Subset.trans inter_subset_left e) h₁
  have hr₂ : ∀ᶠ n in U, Rigid (ran P f x n ∩ ran P g y n) :=
    h.coeff_rigid (S := fun n => ran P f x n ∩ ran P g y n)
      ((ran_sub P f x).mono fun _ e => Subset.trans inter_subset_left e) h₂
  apply fourth_of_phase ha hb
  cases s
  · change CoeffLimit f 0 a 0 at hf
    change CoeffLimit g 0 b 0 at hg
    apply u_eq ((hf.right.pow 2).mul ((at_conj hg.right).pow 2))
      ((hg.right.pow 2).mul ((at_conj hf.right).pow 2))
    filter_upwards [hr₁,hr₂,hmf,hmg] with n h3 h4 h5 h6
    exact (common_phase h5 h6 (x := x n) (y := y n) (P := P n) h3 h4).2
  · change CoeffLimit f a 0 0 at hf
    change CoeffLimit g b 0 0 at hg
    apply u_eq ((hf.left.pow 2).mul ((at_conj hg.left).pow 2))
      ((hg.left.pow 2).mul ((at_conj hf.left).pow 2))
    filter_upwards [hr₁,hr₂,hmf,hmg] with n h3 h4 h5 h6
    exact (common_phase h5 h6 (x := x n) (y := y n) (P := P n) h3 h4).1

theorem Cloud.finite_phases (h : Cloud P) (hc : 0 < c) (s : Bool) :
    (phases P c s).Finite := by
  let I := ↥(phases P c s)
  have he : ∀ z : I, ∃ (f : ℕ → Map2) (o : ℕ → Pair) (a : ℂ), z.val = a^4 ∧ ‖a‖ = 1 ∧
      oriented s a f ∧ (∀ᶠ n in U, (f n).mixed) ∧ Proportion (num (dom P f o)) (num P) c :=
    fun z => z.property
  choose f o a hz ha hf hm hp using he
  have hi : (Set.univ : Set I).Finite := by
    apply finite_proportions (X := fun n => P n ×ˢ P n)
      (fun z => tiles P (f z) (o z)) (c := c^2/3) (by positivity)
    · filter_upwards [h.pos] with n hn
      rw [card_product]
      exact Nat.mul_pos hn hn
    · exact fun z _ => tiles_sub _ _ _
    · intro z _
      simpa only [Proportion,Large,num,card_product] using tiles_prop h hc (hp z)
    · intro z _ w _ hne ht
      apply hne
      apply Subtype.ext
      rw [hz z,hz w]
      apply equal_phases h (ha z) (ha w) (hf z) (hf w) (hm z) (hm w)
        (x := o z) (y := o w)
      have hb : num (fun n => P n ×ˢ P n) = (fun n => num P n * num P n) := by
        funext n
        exact card_product _ _
      rw [hb] at ht
      convert ht using 1
      funext n
      congr 1
      ext t
      simp only [mem_inter]
  exact (hi.image (Subtype.val : I → ℂ)).subset fun z hz' => ⟨⟨z,hz'⟩,Set.mem_univ _,rfl⟩

end Nearby.DGap

end
end SourceDTile

section SourceDMixed
/- # Few pairs on mixed affine maps -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

instance : Inhabited Map2 := ⟨⟨0,0,0⟩⟩

def mixedPairs (P : Finset ℂ) (m : ℕ) :=
  (P ×ˢ P).filter (fun x => ∃ f : Map2, ∃ o : Pair,
    f.mixed ∧ m < (f.atAnchor P o).card ∧ f x.1 = x.2)

variable {P : ℕ → Finset ℂ} {m : ℕ → ℕ} {c : ℝ}

theorem Cloud.few_mixed (h : Cloud P) (hc : 0 < c)
    (hm : ∀ᶠ n in U, c * (num P n : ℝ) ≤ m n) :
    Small (fun n => (mixedPairs (P n) (m n)).card) (fun n => num P n * num P n) := by
  intro hl
  let S := fun n => mixedPairs (P n) (m n)
  obtain ⟨T,ht,hg,ht'⟩ := Large.fibers (X := P) (Y := P) (S := S) hl
    (Eventually.of_forall (fun n => filter_subset _ _))
  obtain ⟨x,p,hx,hp,_,_⟩ := h.choose ht hg ∅ Set.finite_empty
  let Y := fun n => fiber (P n) (S n) (x n)
  have hi := h.spread Y (Eventually.of_forall fun _ => filter_subset _ _) (ht' _ hx)
  apply hi
  apply finite_of_fourth
  apply (((h.finite_phases hc true).image (fun z => z*p^4)).union
    ((h.finite_phases hc false).image (fun z => z*(conj p)^4))).subset
  rintro _ ⟨q,⟨y,hy,hq⟩,rfl⟩
  have he : ∀ᶠ n in U, ∃ a : Map2 × Pair,
      a.1.mixed ∧ m n < (a.1.atAnchor (P n) a.2).card ∧ a.1 (x n) = y n := by
    filter_upwards [hy] with n hn
    obtain ⟨f,o,hf⟩ := (mem_filter.mp (mem_filter.mp hn).2).2
    exact ⟨⟨f,o⟩,hf⟩
  obtain ⟨v,hv⟩ := u_choose he
  let f := fun n => (v n).1
  let o := fun n => (v n).2
  have hd : Proportion (num (dom P f o)) (num P) c := by
    filter_upwards [hv,hm] with n hn hm'
    exact hm'.trans_lt (by exact_mod_cast hn.2.1)
  obtain ⟨A,B,hf,hs⟩ := h.limit_shape (f := f) (o := o) ⟨c,hc,hd⟩
  have heq := u_eq (hf.apply hp) hq (hv.mono (fun _ e => e.2.2))
  rcases hs with ⟨rfl,hA⟩ | ⟨rfl,hB⟩
  · left
    exact ⟨A^4,⟨f,o,A,rfl,hA,hf,hv.mono (fun _ e => e.1),hd⟩,by simp [← heq,mul_pow]⟩
  · right
    exact ⟨B^4,⟨f,o,B,rfl,hB,hf,hv.mono (fun _ e => e.1),hd⟩,by simp [← heq,mul_pow]⟩

end Nearby.DGap

end
end SourceDMixed

section SourceDFew
/- # Rich partial isometries on a diffuse shrinking annulus -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {P Q : ℕ → Finset ℂ} {e : ℝ} {S : ℕ → Finset Motion}

theorem Cloud.offset (h : Cloud P) {g : ℕ → Motion}
    (hh : Large (fun n => ((g n).hits (P n) (P n)).card) (num P)) :
    Tendsto (fun n => (g n).b) U (𝓝 0) := by
  let f := fun n => (⟨(g n).z,0,(g n).b⟩ : Map2)
  let o := fun n => ((0,(g n).b) : Pair)
  have he : ∀ᶠ n in U, ((g n).hits (P n) (P n)).card ≤ num (dom P f o) n := by
    refine Eventually.of_forall fun n => card_le_card ?_
    intro x hx
    obtain ⟨hp,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hp,?_⟩
    have hfx : f n x = g n x := by simp [f]
    rw [hfx]
    exact ⟨hx',by simp [o,(g n).unit]⟩
  obtain ⟨_,_,hf,_⟩ := h.limit_shape (f := f) (o := o) (hh.mono he)
  exact hf.offset

theorem Cloud.few_motion (h : Cloud P) (he : 0 < e)
    (hq : ∀ᶠ n in U, Pins (Q n) ∧ (Q n).card = (P n).card)
    (hm : ∀ᶠ n in U, ∀ g ∈ S n, e * (P n).card ≤ ((g.hits (P n) (Q n)).card:ℝ)) :
    Small (num S) (num P) := by
  rintro ⟨s,hs,hS⟩
  obtain ⟨C,N,a,hC,ha,hh⟩ := Motion.parallel he hs
  have hex : ∀ᶠ n in U, ∃ t : Finset Motion × ℂ × ℂ,
      ‖t.2.1‖ = 1 ∧ t.2.2 ∈ P n ∧ ((P n).card:ℝ) ≤ C*t.1.card ∧
      (∀ g ∈ t.1, g.z = t.2.1 ∧ a ≤ g.share (P n)) ∧
      a*t.1.card ≤ ((Motion.imagesAt (P n) t.1 t.2.2).card:ℝ) := by
    filter_upwards [h.sites,hq,hm,hS,h.pos,h.grows_real.eventually (eventually_gt_atTop N)]
      with n hp hq' hm' hs' hn hn'
    obtain ⟨B,z,hz,hb,hb'⟩ := hh _ _ _ hp hq'.1 hq'.2 hn' hs'.le hm'
    obtain ⟨x,hx,hx'⟩ := Motion.one_pin (by exact_mod_cast hn) hb'
    exact ⟨⟨B,z,x⟩,hz,hx,hb,hb',hx'⟩
  obtain ⟨t,ht⟩ := u_choose hex
  let z := fun n => (t n).2.1
  let x := fun n => (t n).2.2
  let Y := fun n => Motion.imagesAt (P n) (t n).1 (x n)
  obtain ⟨p,hp,_⟩ := h.limit (x := x) (ht.mono (fun _ e => e.2.1))
  obtain ⟨u,hu⟩ := u_bounded (f := z) (B := 1) (ht.mono (fun _ e => e.1.le))
  have hy : ∀ᶠ n in U, Y n ⊆ P n := by
    refine Eventually.of_forall fun n y hy => ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hg).2
  have hl : Large (num Y) (num P) := by
    refine ⟨a/C/2,by positivity,?_⟩
    filter_upwards [ht,h.pos] with n hn hn'
    have h₁ := hn.2.2.1
    have h₂ : a*(t n).1.card ≤ ((Y n).card:ℝ) := hn.2.2.2.2
    have h₃ : (0:ℝ) < (P n).card := by exact_mod_cast hn'
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    refine lt_of_lt_of_le ?_ h₂
    field_simp
    linarith
  obtain ⟨y,q,hy',hq',_,hne⟩ := h.choose hy hl {u*p} (Set.finite_singleton _)
  have hex' : ∀ᶠ n in U, ∃ g : Motion,
      g.z = z n ∧ a ≤ g.share (P n) ∧ g (x n) = y n := by
    filter_upwards [ht,hy'] with n hn hm'
    obtain ⟨g,hg,he⟩ := mem_image.mp hm'
    have hg' := hn.2.2.2.1 g (mem_filter.mp hg).1
    exact ⟨g,hg'.1,hg'.2,he⟩
  obtain ⟨g,hg⟩ := u_choose hex'
  have hl' : Large (fun n => ((g n).hits (P n) (P n)).card) (num P) := by
    refine ⟨a/2,half_pos ha,?_⟩
    filter_upwards [hg,h.pos] with n hn hn'
    have hn'' : (0:ℝ) < (P n).card := by exact_mod_cast hn'
    exact (mul_lt_mul_of_pos_right (half_lt_self ha) hn'').trans_le
      ((le_div_iff₀ hn'').mp hn.2.1)
  have h₄ := u_eq ((hu.mul hp).add (h.offset hl')) hq' (hg.mono (fun n hn => by
    rw [← hn.1]
    exact hn.2.2))
  exact hne (by simpa using h₄.symm)

theorem Cloud.few_rich (h : Cloud P) (he : 0 < e)
    (hq : ∀ᶠ n in U, Pins (Q n) ∧ (Q n).card = (P n).card) :
    Small (fun n => (Motion.rich (P n) (Q n) e).card) (num P) :=
  h.few_motion (S := fun n => Motion.rich (P n) (Q n) e) he hq
    (Eventually.of_forall (fun _ _ hg => (mem_filter.mp hg).2))

end Nearby.DGap

end
end SourceDFew

section SourceDExcept
/- # The negligible set of exceptional line labels -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def mirror (P : Finset ℂ) := P.image (fun z => conj z)

theorem mirror_card (P : Finset ℂ) : (mirror P).card = P.card :=
  card_image_of_injective _ (fun x y h => by simpa using congrArg (fun z : ℂ => conj z) h)

theorem Pins.mirror {P : Finset ℂ} (h : Pins P) : Pins (DGap.mirror P) := by
  intro x hx r
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine (card_le_card_of_injOn (fun z => conj z) ?_ ?_).trans (h p hp r)
  · intro y hy
    obtain ⟨hy',hr⟩ := mem_filter.mp hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy'
    rw [← map_sub,Complex.norm_conj] at hr
    simpa using (show q ∈ P ∧ ‖q - p‖ = r from ⟨hq,hr⟩)
  · intro a _ b _ he
    simpa using congrArg (fun z : ℂ => conj z) he

def labels (P : Finset ℂ) (S : Finset Motion) (u : ℂ → ℂ) : Finset Pair :=
  (S ×ˢ P).image (fun t => (t.2,u (t.1 t.2)))

theorem labels_le (P : Finset ℂ) (S : Finset Motion) (u : ℂ → ℂ) :
    (labels P S u).card ≤ S.card*P.card := by
  rw [← card_product]
  exact card_image_le

variable {P : Finset ℂ} {m : ℕ} {c : ℝ}

theorem exceptional_sub (hp : Sites P) (hm : 3 ≤ m) (hc : 2 ≤ c * P.card)
    (ht : c * P.card ≤ (m : ℝ)) :
    exceptional P m ⊆ mixedPairs P m ∪ labels P (Motion.rich P P c) id ∪
      labels P (Motion.rich P (mirror P) c) (fun z => conj z) := by
  intro x hx
  obtain ⟨hx',f,o,ho,hf⟩ := mem_filter.mp hx
  have hh : c*P.card ≤ ((f.atAnchor P o).card:ℝ) :=
    ht.trans (Nat.cast_le.mpr ho.le)
  rw [mem_union,mem_union]
  rcases f.straight_or_mixed hp.sparse o (by omega) with (⟨hb,ha⟩|⟨ha,hb⟩) | hm'
  · let g : Motion := ⟨f.a,f.c,ha⟩
    have hg : ∀ z, g z = f z := by intro z; simp [g,hb]
    have hs : f.atAnchor P o ⊆ g.hits P P := by
      intro z hz
      obtain ⟨hz',hg',-⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz',by rwa [hg]⟩
    have hr := (Motion.mem_rich (g := g) (Q := P) hc).mpr
      (hh.trans (Nat.cast_le.mpr (card_le_card hs)))
    exact Or.inl (Or.inr (mem_image.mpr ⟨(g,x.1),
      mem_product.mpr ⟨hr,(mem_product.mp hx').1⟩,Prod.ext rfl ((hg _).trans hf)⟩))
  · let g : Motion := ⟨conj f.b,conj f.c,by simpa using hb⟩
    have hg : ∀ z, g z = conj (f z) := by intro z; simp [g,ha]
    have hs : f.atAnchor P o ⊆ g.hits P (mirror P) := by
      intro z hz
      obtain ⟨hz',hg',-⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz',mem_image.mpr ⟨f z,hg',(hg _).symm⟩⟩
    have hr := (Motion.mem_rich (g := g) (Q := mirror P) hc).mpr
      (hh.trans (Nat.cast_le.mpr (card_le_card hs)))
    have he : conj (g x.1) = x.2 := by rw [hg,hf,starRingEnd_self_apply]
    exact Or.inr (mem_image.mpr ⟨(g,x.1),
      mem_product.mpr ⟨hr,(mem_product.mp hx').1⟩,Prod.ext rfl he⟩)
  · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx',f,o,hm',ho,hf⟩))

theorem Cloud.few_exceptional {P : ℕ → Finset ℂ} {m : ℕ → ℕ} (h : Cloud P)
    (hc : 0 < c) (hm : ∀ᶠ n in U, c * (num P n : ℝ) ≤ m n) :
    Small (fun n => (exceptional (P n) (m n)).card) (fun n => num P n * num P n) := by
  have h₁ := h.few_rich (Q := P) hc (h.sites.mono (fun _ e => ⟨e.pins,rfl⟩))
  have h₂ := h.few_rich (Q := fun n => mirror (P n)) hc
    (h.sites.mono (fun _ e => ⟨e.pins.mirror,mirror_card _⟩))
  refine (((h.few_mixed hc hm).add (h₁.mul (num P))).add (h₂.mul (num P))).mono ?_
  filter_upwards [h.sites,hm,h.grows_real.eventually (eventually_ge_atTop (3/c))]
    with n hp hn hn'
  have hl := (div_le_iff₀ hc).mp hn'
  rw [mul_comm] at hl
  have hsub := exceptional_sub hp (by exact_mod_cast hl.trans hn)
    ((show (2:ℝ) ≤ 3 by norm_num).trans hl) hn
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ (labels_le _ _ _)))
  exact (card_union_le _ _).trans (Nat.add_le_add_left (labels_le _ _ _) _)


end Nearby.DGap

end
end SourceDExcept

section SourceDEnergy
/- # Equal-length energy on a shrinking annulus -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def simpleAll (P : Finset ℂ) := simpleEdges P (P ×ˢ P)

theorem simple_loss (P : Finset ℂ) (hp : Pins P) (m : ℕ) :
    (simpleAll P).card ≤ (simpleEdges P ((P ×ˢ P) \ exceptional P m)).card +
      4*((exceptional P m).card * P.card) := by
  let L := (P ×ˢ P) \ exceptional P m
  let B := byFirst P (exceptional P m)
  have he : simpleAll P ⊆ simpleEdges P L ∪ (B ∪ B.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨h',hs⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h'
    have hseg : (x,y) ∈ segments P P := mem_segments.mpr ⟨hx,hy,hs.1,hs.2.1⟩
    rw [mem_union,mem_union]
    by_cases h₁ : x ∈ exceptional P m
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hseg,h₁⟩))
    by_cases h₂ : y ∈ exceptional P m
    · exact Or.inr (Or.inr (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_reversed hseg,h₂⟩,rfl⟩))
    exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,h₁⟩,
      mem_sdiff.mpr ⟨hy,h₂⟩⟩,hs⟩)
  have hb : B.card ≤ (exceptional P m).card * P.card * 2 :=
    byFirst_le hp (filter_subset _ _)
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (card_union_le _ _).trans
    ((Nat.add_le_add hb (card_image_le.trans hb)).trans_eq (by ring))

theorem ordered_bound (P : Finset ℂ) (r : ℝ) :
    (ordered P).card ≤ (noise P r).card + (multiple P r).card + (simpleAll P).card := by
  have hs : ordered P ⊆ noise P r ∪ multiple P r ∪ simpleAll P := by
    rintro ⟨x,y⟩ h
    rw [mem_union,mem_union]
    rcases le_or_gt (sep x y) r with h₁|h₁
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨h,h₁⟩))
    by_cases h₂ : simple P x y
    · obtain ⟨hx,hy,-⟩ := mem_ordered.mp h
      exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h₂⟩)
    exact Or.inl (Or.inr (mem_filter.mpr ⟨h,h₁,h₂⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

theorem Small.times {a b d : ℕ → ℕ} (h : Small a b) (C : ℕ) (hc : 0 < C)
    (he : ∀ᶠ n in U, d n ≤ C*a n) : Small d b := by
  intro hl
  exact h (hl.of_mul_bound (C := (C:ℝ)) (by positivity) (he.mono fun _ e => by exact_mod_cast e))

variable {P : ℕ → Finset ℂ}

abbrev cubes (P : ℕ → Finset ℂ) := fun n => num P n * num P n * num P n

theorem Cloud.simple_small (h : Cloud P) :
    Small (fun n => (simpleAll (P n)).card) (cubes P) := by
  obtain ⟨r,hr,hpos,hord⟩ := h.tag_scale
  obtain ⟨K,hK,hh⟩ := bin_crossings
  apply small_of_le
  intro c hc
  let a := c / (4*K)
  have ha : 0 < a := by unfold a; positivity
  let m := fun n => ⌈a*(num P n:ℝ)⌉₊
  have hm : ∀ᶠ n in U, a * (num P n:ℝ) ≤ m n := Eventually.of_forall fun _ => Nat.le_ceil _
  have ht := h.bin_bound (r := fun n => 2*r n)
    (by simpa using hr.const_mul 2) ha hm
  have he := (h.few_exceptional ha hm).mul (num P)
  filter_upwards [h.sites,ht,hord,hm,he.le (show 0 < c/8 by positivity),
    h.grows_real.eventually (eventually_ge_atTop (2/a))] with n hp ht' ho hm' hsmall hn
  have hl := (div_le_iff₀ ha).mp hn
  rw [mul_comm] at hl
  have hm'' : 2 ≤ m n := by exact_mod_cast hl.trans hm'
  have hu : (m n:ℝ) ≤ 2*(a * num P n) := by
    have hw : (m n:ℝ) < a*(num P n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let L := ((P n ×ˢ P n) \ exceptional (P n) (m n))
  have hs : L ⊆ P n ×ˢ P n := sdiff_subset
  have hc' : ∀ i ∈ L, ¬ covered (P n) (m n) i := by
    intro i hi he'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hs hi,he'⟩)
  have hb := hh hp hm'' (hpos n) hs hc' ho ht'
  have hsize := (simple_loss _ hp.pins (m n)).trans (Nat.add_le_add_right hb _)
  refine (Nat.cast_le.mpr hsize).trans ?_
  unfold cubes
  push_cast at hsmall ⊢
  have hk : (K:ℝ) * (2*a) = c/2 := by unfold a; field_simp; norm_num
  have hku : (K:ℝ) * m n ≤ c/2 * (num P n) := by
    rw [← hk]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (K:ℝ))).trans_eq (by ring)
  have hh' := mul_le_mul_of_nonneg_right hku (show 0 ≤ (num P n:ℝ)*num P n by positivity)
  simp only [num] at hsmall hh' ⊢
  linarith

theorem Cloud.energy (h : Cloud P) :
    Small (fun n => (segments (P n) (P n)).card) (cubes P) := by
  obtain ⟨r,hr,_,hcost⟩ := h.cost_scale
  have h₁ : Small (fun n => (noise (P n) (r n)).card) (cubes P) :=
    ((h.few_close hr).mul (num P)).times 4 (by decide)
      (h.sites.mono (fun _ e => noise_le e.pins _))
  have h₂ : Small (fun n => (multiple (P n) (r n)).card) (cubes P) := by
    apply ((h.few_close (r := fun n => 2*r n) (by simpa using hr.const_mul 2)).mul
      (num P)).times 16 (by decide)
    filter_upwards [h.sites,hcost] with n hn hc
    exact multiple_bound hc hn.pins
  refine ((h₁.add h₂).add h.simple_small).times 2 (by decide) ?_
  exact Eventually.of_forall fun n => (segments_order _).trans
    (Nat.mul_le_mul_left _ (ordered_bound _ (r n)))


end Nearby.DGap

end
end SourceDEnergy

section SourceDLengths
/- # Distinct distances on a shrinking annulus -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def lengthOf (x : Pair) : ℝ := ‖x.1-x.2‖
def lengths (P : Finset ℂ) := P.offDiag.image lengthOf
def atLength (P : Finset ℂ) (d : ℝ) :=
  P.offDiag.filter (fun x => lengthOf x = d)

theorem energy_lower (P : Finset ℂ) :
    (P.offDiag.card:ℝ)^2 ≤ (lengths P).card * ((segments P P).card:ℝ) := by
  let L := lengths P
  let D := L.sigma (fun d => atLength P d ×ˢ atLength P d)
  let f := fun t : (_d : ℝ) × Pair × Pair =>
    ((t.2.1.1,t.2.2.1),(t.2.1.2,t.2.2.2))
  have hs : D.card ≤ (segments P P).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨d,⟨x,y⟩,q,s⟩ ht
      obtain ⟨hx,hq⟩ := mem_product.mp (mem_sigma.mp ht).2
      obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp (mem_filter.mp hx).1
      obtain ⟨h₃,h₄,-⟩ := mem_offDiag.mp (mem_filter.mp hq).1
      exact mem_segments.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,mem_product.mpr ⟨h₂,h₄⟩,hn,
        (mem_filter.mp hx).2.trans (mem_filter.mp hq).2.symm⟩
    · rintro ⟨d,⟨x,y⟩,q,s⟩ ht ⟨d',⟨x',y'⟩,q',s'⟩ ht' he
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
      have hh : d = d' :=
        (mem_filter.mp (mem_product.mp (mem_sigma.mp ht).2).1).2.symm.trans
        (mem_filter.mp (mem_product.mp (mem_sigma.mp ht').2).1).2
      subst d'
      rfl
  have he : P.offDiag.card = ∑ i ∈ L, (atLength P i).card :=
    card_eq_sum_card_image lengthOf P.offDiag
  rw [he,Nat.cast_sum]
  refine (square_sum_le L (fun i => ((atLength P i).card:ℝ))).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hd : (D.card:ℝ) ≤ ((segments P P).card:ℝ) := Nat.cast_le.mpr hs
  simpa only [D,card_sigma,card_product,Nat.cast_sum,Nat.cast_mul,sq] using hd

variable {P : ℕ → Finset ℂ}

theorem Cloud.superlinear (h : Cloud P) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n in U, C * (num P n:ℝ) < ((lengths (P n)).card:ℝ) := by
  filter_upwards [h.energy.le (show 0 < 1/(8*C) by positivity),
    h.grows.eventually (eventually_ge_atTop 2)] with n he hn
  let N := (P n).card
  change 2 ≤ N at hn
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hcard : (N:ℝ)^2 / 2 ≤ ((P n).offDiag.card:ℝ) := by
    have hu : N ≤ N * N := Nat.le_mul_of_pos_right _ (by omega)
    rw [offDiag_card,Nat.cast_sub hu,Nat.cast_mul]
    change (N:ℝ)^2 / 2 ≤ (N:ℝ)*N-N
    nlinarith
  have hl := (pow_le_pow_left₀ (by positivity) hcard 2).trans (energy_lower (P n))
  simp only [cubes,num,Nat.cast_mul] at he
  by_contra! hsmall
  have hh := hl.trans (mul_le_mul hsmall he (by positivity) (by positivity))
  change ((N:ℝ)^2 / 2)^2 ≤ C * N * (1/(8*C) * ((N:ℝ)*N*N)) at hh
  have hh' : C * N * (1/(8*C) * ((N:ℝ)*N*N)) = (N:ℝ)^4 / 8 := by field_simp
  rw [hh'] at hh
  linarith [show (0:ℝ) < (N:ℝ)^4 by positivity]


end Nearby.DGap

end
end SourceDLengths

section SourceDBalance
/- # Deficits in the pinned distance distributions -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def response (P : Finset ℂ) (x : ℂ) (f : ℝ → ℝ) :=
  ∑ z ∈ P, f (‖z-x‖^2)

def Balanced (P : Finset ℂ) (k : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ (f : ℝ → ℝ) (b : ℝ),
    (∀ t, 0 ≤ f t ∧ f t ≤ b) → response P x f - response P y f ≤ k*b

def deficit (P : Finset ℂ) : ℕ := 2*(lengths P).card + 1 - P.card

variable {P A : Finset ℂ} {x y : ℂ} {k : ℕ} {d : ℝ}

theorem Pins.response_le (hp : Pins P) (hx : x ∈ P) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    response P x f ≤ f 0 + ∑ d ∈ lengths P, 2 * f (d^2) := by
  have hm : ∀ y ∈ P.erase x, ‖y-x‖ ∈ lengths P := by
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨hy',hx,hne⟩,rfl⟩
  unfold response
  rw [← add_sum_erase _ _ hx,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  refine add_le_add le_rfl ?_
  have hh := sum_fiberwise_of_maps_to' (g := fun y => ‖y-x‖) hm (fun d => f (d^2))
  rw [← hh]
  refine sum_le_sum fun d hd => ?_
  have hu : ((P.erase x).filter (fun y => ‖y-x‖ = d)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hp x hx d)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (hf _)

theorem Pins.balanced (hp : Pins P) : Balanced P (deficit P) := by
  intro x hx y hy f b h
  have h₁ := hp.response_le hx f (fun t => (h t).1)
  have h₂ := hp.response_le hy (fun t => b-f t) (fun t => sub_nonneg.mpr (h t).2)
  have hb : 0 ≤ b := (h 0).1.trans (h 0).2
  have hd : (2:ℝ)*(lengths P).card + 1 ≤ (deficit P:ℝ) + P.card := by
    have hu : 2*(lengths P).card + 1 ≤ deficit P + P.card := by unfold deficit; omega
    exact_mod_cast hu
  unfold response at h₁ h₂ ⊢
  simp only [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul] at h₂
  linarith [mul_le_mul_of_nonneg_right hd hb]

theorem Balanced.disks (h : Balanced P k) (hx : x ∈ P) (hy : y ∈ P)
    (hd : 0 ≤ d) :
    (P.filter (fun z => ‖z-x‖ ≤ d)).card ≤ (P.filter (fun z => ‖z-y‖ ≤ d)).card + k := by
  let f := fun t => if t ≤ d^2 then (1:ℝ) else 0
  have hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1 := by intro t; unfold f; split <;> norm_num
  have he (x : ℂ) : response P x f = ((P.filter (fun z => ‖z-x‖ ≤ d)).card:ℝ) := by
    simp only [response,f,card_filter,Nat.cast_sum]
    exact sum_congr rfl fun z _ => by
      simp only [sq_le_sq₀ (norm_nonneg _) hd]
      split <;> simp
  have hh := h x hx y hy f 1 hf
  rw [he,he,mul_one] at hh
  exact_mod_cast (sub_le_iff_le_add'.mp hh)

/-- Separation by a gap in the set of distances preserves the same absolute error. -/
def Isolated (P A : Finset ℂ) : Prop :=
  A ⊆ P ∧ ∃ d : ℝ, 0 ≤ d ∧ ∀ x ∈ A, ∀ y ∈ P, y ∈ A ↔ ‖y-x‖ ≤ d

theorem Balanced.isolated (h : Balanced P k) (ha : Isolated P A) : Balanced A k := by
  obtain ⟨hs,d,hd,hh⟩ := ha
  intro x hx y hy f b hf
  let g := fun t => if t ≤ d^2 then f t else 0
  have hg : ∀ t, 0 ≤ g t ∧ g t ≤ b := by
    intro t
    unfold g
    split
    · exact hf t
    · exact ⟨le_rfl,(hf t).1.trans (hf t).2⟩
  have he (x : ℂ) (hx : x ∈ A) : response P x g = response A x f := by
    have h' : (P.filter (fun y => ‖y-x‖^2 ≤ d^2)) = A := by
      ext y
      rw [mem_filter,sq_le_sq₀ (norm_nonneg _) hd]
      exact ⟨fun h => (hh x hx y h.1).mpr h.2,fun e => ⟨hs e,(hh x hx y (hs e)).mp e⟩⟩
    unfold response g
    rw [← sum_filter,h']
  rw [← he x hx,← he y hy]
  exact h x (hs hx) y (hs hy) g b hg

end Nearby.DGap

end
end SourceDBalance

section SourceDNormalize
/- # Centre and normalize a finite configuration -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def expand (a : ℂ) (b : ℝ) (x : ℂ) := a + (b:ℂ)*x

structure Frame (P : Finset ℂ) : Prop where
  centered : (∑ z ∈ P, z) = 0
  bounded : ∀ z ∈ P, ‖z‖ ≤ 1
  unit : ∃ z ∈ P, ‖z‖ = 1

variable {P Q : Finset ℂ} {a : ℂ} {b : ℝ} {k : ℕ}

theorem expand_inj (a : ℂ) (hb : 0 < b) : Function.Injective (expand a b) :=
  fun _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') (add_left_cancel h)

theorem expand_sub (a : ℂ) (b : ℝ) (x y : ℂ) :
    expand a b x - expand a b y = (b:ℂ)*(x-y) := by
  unfold expand
  ring

theorem expand_dist (a : ℂ) (hb : 0 < b) (x y : ℂ) :
    ‖expand a b x - expand a b y‖ = b*‖x-y‖ := by
  rw [expand_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]

theorem expand_mem (he : Q.image (expand a b) = P) {x : ℂ} (hx : x ∈ Q) :
    expand a b x ∈ P := he ▸ mem_image_of_mem _ hx

theorem expand_card (hb : 0 < b) (he : Q.image (expand a b) = P) :
    Q.card = P.card := by rw [← he,card_image_of_injective _ (expand_inj a hb)]

theorem normalize (P : Finset ℂ) (hn : 1 < P.card) :
    ∃ (Q : Finset ℂ) (a : ℂ) (b : ℝ), 0 < b ∧ Q.image (expand a b) = P ∧ Frame Q := by
  have hp : (P.card:ℂ) ≠ 0 := by exact_mod_cast (show P.card ≠ 0 by omega)
  let a := (∑ x ∈ P, x) / (P.card:ℂ)
  obtain ⟨y,hy,hm⟩ := P.exists_max_image (fun z => ‖z-a‖) (card_pos.mp (by omega))
  let b := ‖y-a‖
  have hb : 0 < b := by
    by_contra! h
    have H (z : ℂ) (hz : z ∈ P) : z = a := sub_eq_zero.mp
      (norm_le_zero_iff.mp ((hm z hz).trans h))
    exact hn.not_ge (card_le_one.mpr (fun x hx z hz => (H x hx).trans (H z hz).symm))
  let f := fun z : ℂ => (z-a) / (b:ℂ)
  have he (z : ℂ) : expand a b (f z) = z := by
    rw [expand,show f z = _ from rfl,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]
    abel
  have hi : Function.Injective f := Function.LeftInverse.injective (g := expand a b) he
  refine ⟨P.image f,a,b,hb,?_,?_⟩
  · rw [image_image]
    simp [Function.comp_def,he]
  refine ⟨?_,?_,?_⟩
  · rw [sum_image hi.injOn]
    unfold f
    rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold a
    rw [mul_div_cancel₀ _ hp,sub_self,zero_div]
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    exact hm z hz
  · refine ⟨f y,mem_image_of_mem _ hy,?_⟩
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact div_self hb.ne'

theorem Balanced.expand (hp : Balanced P k) (hb : 0 < b)
    (he : Q.image (DGap.expand a b) = P) : Balanced Q k := by
  intro x hx y hy f d hf
  let g := fun t => f (t / b^2)
  have hh (x : ℂ) : response P (DGap.expand a b x) g = response Q x f := by
    unfold response
    rw [← he,sum_image (expand_inj a hb).injOn]
    refine sum_congr rfl fun z _ => ?_
    unfold g
    rw [expand_dist a hb,mul_pow,mul_div_cancel_left₀ _ (by positivity)]
  rw [← hh x,← hh y]
  exact hp _ (expand_mem he hx) _ (expand_mem he hy) g d (fun _ => hf _)

theorem expand_lengths (hb : 0 < b) (he : Q.image (expand a b) = P) :
    (lengths Q).card ≤ (lengths P).card := by
  refine card_le_card_of_injOn (fun t => b*t) ?_
    (fun _ _ _ _ e => mul_left_cancel₀ hb.ne' e)
  intro t ht
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hx
  exact mem_image.mpr ⟨(expand a b x,expand a b y),
    mem_offDiag.mpr ⟨expand_mem he h₁,expand_mem he h₂,(expand_inj a hb).ne hne⟩,
    expand_dist a hb x y⟩

theorem expand_sphere (hb : 0 < b) (he : Q.image (expand a b) = P)
    (x : ℂ) (d : ℝ) :
    (Q.filter (fun y => ‖y-x‖ = d)).card ≤
      (P.filter (fun y => ‖y-expand a b x‖ = b*d)).card := by
  refine card_le_card_of_injOn (expand a b) ?_ (expand_inj a hb).injOn
  intro y hy
  obtain ⟨hy',hd⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨expand_mem he hy',by rw [expand_dist a hb,hd]⟩

theorem Sites.normalize (hp : Sites P) (hb : 0 < b)
    (he : Q.image (expand a b) = P) : Sites Q := by
  refine ⟨fun x hx d => (expand_sphere hb he x d).trans (hp.pins _ (expand_mem he hx) _),
    ?_,fun x d => (expand_sphere hb he x d).trans (hp.sparse _ _)⟩
  intro S hs hn A B C hf
  have hsub : S.image (expand a b) ⊆ P := by
    rw [← he]
    exact image_mono _ hs
  have hsize : 2 < (S.image (expand a b)).card := by
    rwa [card_image_of_injective _ (expand_inj a hb)]
  obtain ⟨ha,hb',hc⟩ := hp.general _ hsub hsize A B (b*C-A*a-B*conj a)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      simp only [expand,map_add,map_mul,Complex.conj_ofReal]
      linear_combination (b:ℂ)*hf _ hz)
  rw [ha,hb',zero_mul,zero_mul,sub_zero,sub_zero] at hc
  exact ⟨ha,hb',(mul_eq_zero.mp hc).resolve_left (Complex.ofReal_ne_zero.mpr hb.ne')⟩

end Nearby.DGap

end
end SourceDNormalize

section SourceDRegular
/- # Consequences of an asymptotically common distance distribution -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace
variable {P : Finset ℂ} {k : ℕ}

theorem Frame.squared_sum (h : Frame P) (x : ℂ) :
    (∑ z ∈ P, ‖z-x‖^2) = (∑ z ∈ P, ‖z‖^2) + P.card*‖x‖^2 := by
  simp only [norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← sum_inner,h.centered,inner_zero_left,mul_zero,sub_zero,sum_const,nsmul_eq_mul]

theorem Frame.diameter (h : Frame P) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) :
    ‖x-y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h.bounded x hx,h.bounded y hy])

theorem Frame.far (h : Frame P) : ∃ t ∈ P ×ˢ P, 1 ≤ ‖t.1-t.2‖ := by
  obtain ⟨x,hx,hx'⟩ := h.unit
  obtain ⟨y,hy,hm⟩ := P.exists_max_image (fun z => ‖z-x‖) ⟨x,hx⟩
  refine ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩
  have hh : (P.card:ℝ) ≤ P.card*‖y-x‖^2 := by
    calc
      _ ≤ ∑ z ∈ P, ‖z-x‖^2 := by
        rw [h.squared_sum,hx',one_pow,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      _ ≤ ∑ _ ∈ P, ‖y-x‖^2 := sum_le_sum fun z hz => by
        exact pow_le_pow_left₀ (norm_nonneg _) (hm z hz) 2
      _ = _ := by simp
  have hp : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have he : 1 ≤ ‖y-x‖^2 := le_of_mul_le_mul_left (by rwa [mul_one]) hp
  change 1 ≤ ‖y-x‖
  nlinarith [norm_nonneg (y-x)]

theorem Frame.pin_difference (h : Frame P) (hk : Balanced P k)
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (f : ℝ → ℝ) (b : ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ b)
    (he : ∀ z ∈ P, f (‖z-x‖^2) - f (‖z-y‖^2) = ‖z-x‖^2 - ‖z-y‖^2) :
    P.card * (‖x‖^2-‖y‖^2) ≤ k*b := by
  have hh := hk x hx y hy f b hf
  unfold response at hh
  rw [← sum_sub_distrib,sum_congr rfl he,sum_sub_distrib,h.squared_sum,h.squared_sum] at hh
  linarith

theorem Frame.radial (h : Frame P) (hk : Balanced P k)
    {x : ℂ} (hx : x ∈ P) :
    P.card * (1-‖x‖) ≤ (k:ℝ)*4 := by
  obtain ⟨y,hy,hy'⟩ := h.unit
  let f := fun t : ℝ => max 0 (min t 4)
  have hh (u z : ℂ) (hu : u ∈ P) (hz : z ∈ P) : f (‖z-u‖^2) = ‖z-u‖^2 := by
    have hl := h.diameter hz hu
    unfold f
    rw [min_eq_left (by nlinarith [norm_nonneg (z-u)]),max_eq_right (sq_nonneg _)]
  have he := h.pin_difference hk hy hx f 4
    (fun t => ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩)
    (fun z hz => by rw [hh y z hy hz,hh x z hx hz])
  rw [hy',one_pow] at he
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans he
  nlinarith [h.bounded x hx,norm_nonneg x]

/-- At each index the centre is zero, the largest radius is one, and
any two pins have bounded discrepancy against all bounded test functions. -/
structure Regular (P : ℕ → Finset ℂ) (k : ℕ → ℕ) : Prop where
  frame : ∀ᶠ n in U, Frame (P n)
  balanced : ∀ᶠ n in U, Balanced (P n) (k n)
  grows : Tendsto (num P) U atTop
  error : Small k (num P)

namespace Regular
variable {P : ℕ → Finset ℂ} {k : ℕ → ℕ}

theorem pos (h : Regular P k) : ∀ᶠ n in U, 0 < (P n).card :=
  h.grows.eventually (eventually_gt_atTop 0)

theorem grows_real (h : Regular P k) : Tendsto (fun n => (num P n:ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp h.grows

theorem radial (h : Regular P k) (x : ℕ → ℂ) (hx : ∀ᶠ n in U, x n ∈ P n) :
    Tendsto (fun n => ‖x n‖) U (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : 0 < (1-a)/8 := by linarith
    filter_upwards [h.frame,h.balanced,h.pos,h.error.le hc,hx] with n hf hk hp he hx'
    have hh := hf.radial hk hx'
    have hu : (0:ℝ) < (P n).card := by exact_mod_cast hp
    change (k n:ℝ) ≤ (1-a)/8 * (P n).card at he
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith [mul_lt_mul_of_pos_right ha hu]
  · intro a ha
    filter_upwards [h.frame,hx] with n hf hx'
    exact (hf.bounded _ hx').trans_lt ha

theorem limit (h : Regular P k) {x : ℕ → ℂ} (hx : ∀ᶠ n in U, x n ∈ P n) :
    ∃ p, Tendsto x U (𝓝 p) ∧ ‖p‖ = 1 := by
  obtain ⟨p,hp⟩ := u_bounded (f := x) (B := 1)
    ((h.frame.and hx).mono fun _ e => e.1.bounded _ e.2)
  exact ⟨p,hp,tendsto_nhds_unique hp.norm (h.radial x hx)⟩

theorem unit (h : Regular P k) {p : ℂ} (hp : p ∈ Acc P) : ‖p‖ = 1 := by
  obtain ⟨x,hx,he⟩ := hp
  exact tendsto_nhds_unique he.norm (h.radial x hx)

theorem two (h : Regular P k) : ∃ p ∈ Acc P, ∃ q ∈ Acc P, p ≠ q := by
  obtain ⟨t,ht⟩ := u_choose (h.frame.mono (fun _ f => f.far))
  have hx := ht.mono fun _ e => (mem_product.mp e.1).1
  have hy := ht.mono fun _ e => (mem_product.mp e.1).2
  obtain ⟨p,hp,_⟩ := h.limit (x := fun n => (t n).1) hx
  obtain ⟨q,hq,_⟩ := h.limit (x := fun n => (t n).2) hy
  refine ⟨p,⟨_,hx,hp⟩,q,⟨_,hy,hq⟩,?_⟩
  have he := ge_of_tendsto (hp.sub hq).norm (ht.mono fun _ e => e.2)
  intro h'
  norm_num [h'] at he

end Regular

end Nearby.DGap

end
end SourceDRegular

section SourceDClip
/- # Compressing the gaps in a finite union of intervals -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open MeasureTheory

/-- Collapse all gaps between intervals. Distances inside each original
interval are preserved and the range is at most the sum of the lengths. -/
theorem compress (T : Finset ℂ) (c : ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ f : ℝ → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ T.card*(2*r)) ∧ ∀ i ∈ T,
      ∀ x y, |x-c i| ≤ r → |y-c i| ≤ r → f x - f y = x-y := by
  let I := fun i => Set.Icc (c i-r) (c i+r)
  let A := ⋃ i ∈ T, I i
  have hc : IsCompact A := T.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have hc' (t : ℝ) : IsCompact (A ∩ Set.Iic t) := hc.inter_right isClosed_Iic
  let f := fun t => volume.real (A ∩ Set.Iic t)
  refine ⟨f,?_,?_⟩
  · intro t
    refine ⟨measureReal_nonneg,?_⟩
    calc
      _ ≤ volume.real A := measureReal_mono Set.inter_subset_left hc.measure_lt_top.ne
      _ ≤ ∑ i ∈ T, volume.real (I i) := measureReal_biUnion_finset_le _ _
      _ = T.card*(2*r) := by
        have h (i : ℂ) : volume.real (I i) = 2*r := by
          rw [show I i = _ from rfl,Real.volume_real_Icc,max_eq_left (by linarith)]
          ring
        simp [h]
  intro i hi
  have he : ∀ x y, |x-c i| ≤ r → |y-c i| ≤ r → y ≤ x → f x - f y = x-y := by
    intro x y hx hy hyx
    have hs : A ∩ Set.Iic y ⊆ A ∩ Set.Iic x := Set.inter_subset_inter_right _
      (Set.Iic_subset_Iic.mpr hyx)
    have hh : (A ∩ Set.Iic x) \ (A ∩ Set.Iic y) = Set.Ioc y x := by
      ext t
      simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
      constructor
      · rintro ⟨⟨ht,hle⟩,hne⟩
        exact ⟨lt_of_not_ge (fun e => hne ⟨ht,e⟩),hle⟩
      · rintro ⟨hl,hu⟩
        have hh : t ∈ I i := by
          rw [abs_le] at hx hy
          exact ⟨by linarith,by linarith⟩
        exact ⟨⟨Set.mem_iUnion₂.mpr ⟨i,hi,hh⟩,hu⟩,fun e => hl.not_ge e.2⟩
    unfold f
    rw [← measureReal_sdiff hs (hc' y).measurableSet (hc' x).measure_lt_top.ne,hh,
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hyx)]
  intro x y hx hy
  rcases le_total y x with h|h
  · exact he _ _ hx hy h
  linarith [he _ _ hy hx h]

variable {P : Finset ℂ} {b : ℝ} {k : ℕ}

theorem Frame.nearby_squared (h : Frame P) {x y u v : ℂ}
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (h₁ : ‖x-y‖ ≤ 4*b) (h₂ : ‖u-v‖ ≤ 2*b) :
    |‖x-u‖^2 - ‖y-v‖^2| ≤ 24*b := by
  have ha : |‖x-u‖-‖y-v‖| ≤ 6*b := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show x-u-(y-v) = (x-y)-(u-v) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x-u‖+‖y-v‖)]
  have he : ‖x-u‖+‖y-v‖ ≤ 4 := by linarith [h.diameter hx hu,h.diameter hy hv]
  rw [mul_comm _ |‖x-u‖-‖y-v‖|]
  exact (mul_le_mul ha he (by positivity) ((abs_nonneg _).trans ha)).trans_eq (show 6*b*4 = 24*b by ring)

theorem Frame.amplified (h : Frame P) (hk : Balanced P k)
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (hb : 0 < b) (hd : ‖x-y‖ ≤ 2*b)
    {T : Finset ℂ} (ht : T ⊆ P) (hc : ∀ z ∈ P, ∃ t ∈ T, ‖z-t‖ ≤ 4*b) :
    P.card * (‖x‖^2 - ‖y‖^2) ≤ k * (T.card * (48*b)) := by
  obtain ⟨f,hf,he⟩ := compress T (fun t => ‖t-x‖^2)
    (show 0 ≤ 24*b by positivity)
  have hf' : ∀ t, 0 ≤ f t ∧ f t ≤ T.card * (48*b) := by
    rw [show 48*b = 2*(24*b) by ring]
    exact hf
  apply h.pin_difference hk hx hy f _ hf'
  intro z hz
  obtain ⟨t,htt,hz'⟩ := hc z hz
  exact he _ htt _ _ (h.nearby_squared hz (ht htt) hx hx hz' (by simp; positivity))
    (h.nearby_squared hz (ht htt) hy hx hz' (by rwa [norm_sub_rev]))

end Nearby.DGap

end
end SourceDClip

section SourceDCover
/- # From a dense cluster to an amplified pin estimate -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace
variable {P Q : Finset ℂ} {a : ℂ} {b : ℝ} {k : ℕ}

theorem cover_disks (h : Balanced P k) (hf : Frame Q)
    (he : Q.image (expand a b) ⊆ P) (hb : 0 < b) :
    ∃ T ⊆ P, T.card * (Q.card - k) ≤ P.card ∧
      ∀ z ∈ P, ∃ t ∈ T, ‖z-t‖ ≤ 4*b := by
  obtain ⟨T,ht,hs,hc⟩ := maximal_separated id P (4*b) (by positivity)
  refine ⟨T,ht,?_,hc⟩
  let D := fun x => P.filter (fun y => ‖y-x‖ ≤ 2*b)
  have hl : ∀ t ∈ T, Q.card - k ≤ (D t).card := by
    intro t htt
    obtain ⟨x,hx,-⟩ := hf.unit
    have hu : Q.image (expand a b) ⊆ D (expand a b x) := by
      intro y hy
      refine mem_filter.mpr ⟨he hy,?_⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [expand_dist a hb,mul_comm b]
      exact mul_le_mul_of_nonneg_right (hf.diameter hz hx) hb.le
    have hh := h.disks (he (mem_image_of_mem _ hx)) (ht htt) (by positivity : 0 ≤ 2*b)
    have hcard := card_le_card hu
    rw [card_image_of_injective _ (expand_inj a hb)] at hcard
    exact Nat.sub_le_iff_le_add.mpr (hcard.trans hh)
  have hi : Set.InjOn (fun i : (_t : ℂ) × ℂ => i.2) (↑(T.sigma D)) := by
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he'
    change u = v at he'
    subst v
    obtain ⟨hx',hu⟩ := mem_sigma.mp hx
    obtain ⟨hy',hv⟩ := mem_sigma.mp hy
    have heq : x = y := by
      by_contra hn
      have hh : 4*b < ‖x-y‖ := hs x hx' y hy' hn
      have h₁ : ‖u-x‖ ≤ 2*b := (mem_filter.mp hu).2
      have h₂ : ‖u-y‖ ≤ 2*b := (mem_filter.mp hv).2
      rw [norm_sub_rev] at h₁
      linarith [norm_sub_le_norm_sub_add_norm_sub x u y]
    subst y
    rfl
  calc
    _ = ∑ _ ∈ T, (Q.card-k) := by simp
    _ ≤ ∑ t ∈ T, (D t).card := sum_le_sum hl
    _ = (T.sigma D).card := (card_sigma _ _).symm
    _ ≤ _ := card_le_card_of_injOn _ (fun _ hx => (mem_filter.mp (mem_sigma.mp hx).2).1) hi

theorem inner_diff_norm (x y : ℂ) : ⟪x-y,x+y⟫ = ‖x‖^2 - ‖y‖^2 := by
  rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y]
  ring

theorem amplified_inner (hp : Frame P) (hk : Balanced P k) (hf : Frame Q)
    (he : Q.image (expand a b) ⊆ P) (hb : 0 < b)
    {x y : ℂ} (hx : x ∈ Q) (hy : y ∈ Q) :
    ((Q.card-k : ℕ):ℝ) * ⟪x-y,expand a b x+expand a b y⟫ ≤ (k:ℝ)*48 := by
  obtain ⟨T,ht,hcard,hc⟩ := cover_disks hk hf he hb
  have hx' := he (mem_image_of_mem _ hx)
  have hy' := he (mem_image_of_mem _ hy)
  have hd : ‖expand a b x - expand a b y‖ ≤ 2*b := by
    rw [expand_dist a hb,mul_comm b]
    exact mul_le_mul_of_nonneg_right (hf.diameter hx hy) hb.le
  have h := hp.amplified hk hx' hy' hb hd ht hc
  rw [← inner_diff_norm,expand_sub,← Complex.real_smul,real_inner_smul_left] at h
  have hu : (0:ℝ) < P.card := by
    exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨_,hx'⟩)
  have hl : (T.card:ℝ)*((Q.card-k : ℕ):ℝ) ≤ P.card := by exact_mod_cast hcard
  apply le_of_mul_le_mul_left _ (mul_pos hu hb)
  have h₁ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Q.card-k))
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (k:ℝ)*(48*b) by positivity)
  linarith

end Nearby.DGap

end
end SourceDCover

section SourceDView
/- # The directions left after rescaling a dense cluster -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

open scoped RealInnerProductSpace

/-- Q is obtained by rescaling a positive fraction of P near p. -/
def View (P Q : ℕ → Finset ℂ) (p : ℂ) : Prop :=
  ‖p‖ = 1 ∧ ∃ (a : ℕ → ℂ) (b : ℕ → ℝ),
    (∀ᶠ n in U, 0 < b n ∧ (Q n).image (expand (a n) (b n)) ⊆ P n) ∧
    ∀ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ Q n) →
      Tendsto (fun n => expand (a n) (b n) (x n)) U (𝓝 p)

variable {P Q R : ℕ → Finset ℂ} {p q x y : ℂ} {k : ℕ → ℕ}

theorem View.comp (h : View P Q p) (h' : View Q R q) : View P R p := by
  obtain ⟨hp,a,b,he,ht⟩ := h
  obtain ⟨_,u,v,he',_⟩ := h'
  let c := fun n => expand (a n) (b n) (u n)
  let d := fun n => b n * v n
  have hh (n : ℕ) (z : ℂ) :
      expand (c n) (d n) z = expand (a n) (b n) (expand (u n) (v n) z) := by
    simp only [c,d,expand,Complex.ofReal_mul]
    ring
  refine ⟨hp,c,d,?_,?_⟩
  · filter_upwards [he,he'] with n hn hn'
    refine ⟨mul_pos hn.1 hn'.1,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [hh]
    exact hn.2 (mem_image_of_mem _ (hn'.2 (mem_image_of_mem _ hz)))
  intro z hz
  have hm := ht (fun n => expand (u n) (v n) (z n))
    ((he'.and hz).mono fun _ e => e.1.2 (mem_image_of_mem _ e.2))
  exact hm.congr' (Eventually.of_forall fun _ => (hh _ _).symm)

theorem weighted_nonpos {a : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ} (hk : Small k a)
    (hp : ∀ᶠ n in U, 0 < a n) (ht : Tendsto u U (𝓝 t))
    (he : ∀ᶠ n in U, ((a n-k n:ℕ):ℝ)*u n ≤ (k n:ℝ)*48) : t ≤ 0 := by
  by_contra! h
  have hc : 0 < min (1/2) (t/200) := by positivity
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hp.and (he.and ((hk.le hc).and
    (ht.eventually_const_lt (half_lt_self h))))).exists
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h₆ := h₃.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have h₇ : (0:ℝ) < a n := by exact_mod_cast h₁
  have h₈ : k n ≤ a n := Nat.cast_le.mp (show (k n:ℝ) ≤ a n by linarith)
  rw [Nat.cast_sub h₈] at h₂
  have h₉ : (a n:ℝ)/2 ≤ (a n:ℝ)-k n := by linarith
  have hl := mul_le_mul h₉ h₄.le (half_pos h).le (by linarith)
  linarith [mul_pos h h₇]

theorem View.perp_le (v : View P Q p) (hp : Regular P k) (hq : Regular Q k)
    (hx : x ∈ Acc Q) (hy : y ∈ Acc Q) : ⟪x-y,p+p⟫ ≤ 0 := by
  obtain ⟨_,a,b,he,ht⟩ := v
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨w,hw,hw'⟩ := hy
  apply weighted_nonpos hq.error hq.pos
    ((hu'.sub hw').inner ((ht u hu).add (ht w hw)))
  filter_upwards [hp.frame,hp.balanced,hq.frame,he,hu,hw] with n h₁ h₂ h₃ h₄ h₅ h₆
  exact amplified_inner h₁ h₂ h₃ h₄.2 h₄.1 h₅ h₆

theorem View.product (v : View P Q p) (hp : Regular P k) (hq : Regular Q k)
    (hx : x ∈ Acc Q) (hy : y ∈ Acc Q) (hn : x ≠ y) : p*p = x*y := by
  have h₁ := v.perp_le hp hq hx hy
  have h₂ := v.perp_le hp hq hy hx
  rw [inner_sub_left,inner_add_right,inner_add_right] at h₁ h₂
  have he : ‖p-x‖ = ‖p-y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,norm_sub_sq_real,hq.unit hx,hq.unit hy,
      real_inner_comm x p,real_inner_comm y p]
    linarith
  rcases chord v.1 v.1 (hq.unit hx) (hq.unit hy) he with h|h
  · exact h
  exact (hn (mul_left_cancel₀ (unit_ne v.1) (by rw [mul_comm x] at h; exact h.symm))).elim

theorem View.finite (v : View P Q p) (hp : Regular P k) (hq : Regular Q k) :
    (Acc Q).Finite := by
  obtain ⟨x,hx,y,hy,hn⟩ := hq.two
  apply ((Set.finite_singleton y).insert x).subset
  intro z hz
  by_cases h : x = z
  · exact Or.inl h.symm
  exact Or.inr (mul_left_cancel₀ (unit_ne (hq.unit hx))
    ((v.product hp hq hx hz h).symm.trans (v.product hp hq hx hy hn)))

theorem View.no_chain (v : View P Q p) (v' : View Q R q)
    (hp : Regular P k) (hq : Regular Q k) (hr : Regular R k) (h : q ∈ Acc Q) :
    False := by
  obtain ⟨x,hx,y,hy,hn⟩ := hr.two
  have he : p*p = q*q :=
    ((v.comp v').product hp hr hx hy hn).trans (v'.product hq hr hx hy hn).symm
  have hall (z : ℂ) (hz : z ∈ Acc Q) : q = z := by
    by_contra hne
    exact hne (mul_left_cancel₀ (unit_ne v'.1) (he.symm.trans (v.product hp hq h hz hne)))
  obtain ⟨s,hs,t,ht,hst⟩ := hq.two
  exact hst ((hall _ hs).symm.trans (hall _ ht))

end Nearby.DGap

end
end SourceDView

section SourceDAtom
/- # A concentration point forces a finite limiting set -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

namespace Regular

variable {P S : ℕ → Finset ℂ} {k : ℕ → ℕ}

theorem atom (h : Regular P k) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hl : Large (num S) (num P)) (hf : (Acc S).Finite) :
    ∃ (a : ℂ) (r : ℕ → ℝ) (T : ℕ → Finset ℂ), Tendsto r U (𝓝 0) ∧ (∀ n, 0 < r n) ∧
      Large (num T) (num P) ∧ (∀ᶠ n in U, T n ⊆ P n) ∧
      ∀ᶠ n in U, ∀ x ∈ T n, ‖x-a‖ ≤ r n := by
  let F := hf.toFinset
  have hm : ∀ z : ℂ, z ∈ F ↔ z ∈ Acc S := fun _ => hf.mem_toFinset
  have hn : F.Nonempty := by
    obtain ⟨x,hx⟩ := u_choose (R := fun n x => x ∈ S n)
      (hl.pos.mono (fun _ e => card_pos.mp e))
    obtain ⟨a,ha,_⟩ := h.limit (x := x) ((hx.and hs).mono fun _ e => e.2 e.1)
    exact ⟨a,(hm a).mpr ⟨x,hx,ha⟩⟩
  have he (z : ℂ) : ∃ a ∈ F, ∀ b ∈ F, ‖z-a‖ ≤ ‖z-b‖ :=
    F.exists_min_image _ hn
  choose f hF hmin using he
  have he' : ∀ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ S n) →
      ∃ l : ℝ, l ≤ 0 ∧ Tendsto (fun n => ‖x n-f (x n)‖) U (𝓝 l) := by
    intro x hx
    obtain ⟨a,ha,_⟩ := h.limit (x := x) ((hx.and hs).mono fun _ e => e.2 e.1)
    have ht : a ∈ F := (hm a).mpr ⟨x,hx,ha⟩
    have hu : Tendsto (fun n => ‖x n-a‖) U (𝓝 0) := by
      simpa using (ha.sub_const a).norm
    exact ⟨0,le_rfl,tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hu (fun _ => norm_nonneg _) (fun _ => hmin _ a ht)⟩
  obtain ⟨r,hr,hpos,hb⟩ := u_upper S (fun _ z => ‖z-f z‖) he'
  let A := fun a n => (S n).filter (fun z => ‖z-a‖ ≤ r n)
  have hg : ∃ a ∈ F, Large (num (A a)) (num P) := by
    by_contra! hsmall
    have hu := Small.bi (b := num P) F A hsmall
    apply hu
    refine hl.mono ?_
    filter_upwards [hb] with n hh
    exact card_le_card (fun z hz => mem_biUnion.mpr
      ⟨f z,hF z,mem_filter.mpr ⟨hz,hh z hz⟩⟩)
  obtain ⟨a,_,ha⟩ := hg
  exact ⟨a,r,A a,hr,hpos,ha,hs.mono (fun _ e => Subset.trans (filter_subset _ _) e),
    Eventually.of_forall (fun _ _ hz => (mem_filter.mp hz).2)⟩

theorem finite_acc (h : Regular P k) (hs : ∀ᶠ n in U, S n ⊆ P n)
    (hl : Large (num S) (num P)) (hf : (Acc S).Finite) : (Acc P).Finite := by
  obtain ⟨a,r,T,hr,hpos,ht,hsub,hnear⟩ := h.atom hs hl hf
  let I := ↥(Acc P)
  have he (p : I) : ∃ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ P n) ∧ Tendsto x U (𝓝 p.val) :=
    p.property
  choose x hx hd using he
  let B := fun p n => (P n).filter (fun z => ‖z-x p n‖ ≤ 2*r n)
  have hn := ht.pos
  obtain ⟨c,hc,hc'⟩ := ht
  have hi : (Set.univ : Set I).Finite := by
    apply finite_proportions B (half_pos hc) h.pos (fun _ _ => Eventually.of_forall
      (fun _ => filter_subset _ _))
    · intro p _
      filter_upwards [hx p,hsub,hnear,h.balanced,hn,hc',h.error.le (half_pos hc)]
        with n hp ht' hne hk hn' h₁ h₂
      obtain ⟨z,hz⟩ := card_pos.mp hn'
      have hs : T n ⊆ (P n).filter (fun y => ‖y-z‖ ≤ 2*r n) := by
        intro y hy
        refine mem_filter.mpr ⟨ht' hy,?_⟩
        have ha := hne y hy
        have hb := hne z hz
        rw [norm_sub_rev] at hb
        linarith [norm_sub_le_norm_sub_add_norm_sub y a z]
      have hB : num T n ≤ num (B p) n + k n :=
        (card_le_card hs).trans (hk.disks (ht' hz) hp (by have := hpos n; positivity))
      have h₃ : (num T n:ℝ) ≤ num (B p) n + (k n:ℝ) := by exact_mod_cast hB
      linarith
    · intro p _ q _ hne hlarge
      have hh : ∀ᶠ n in U, ‖x p n-x q n‖ ≤ 4*r n := by
        filter_upwards [hlarge.pos] with n hn'
        obtain ⟨z,hz⟩ := card_pos.mp hn'
        obtain ⟨hp,hq⟩ := mem_inter.mp hz
        have h₁ := (mem_filter.mp hp).2
        have h₂ := (mem_filter.mp hq).2
        rw [norm_sub_rev] at h₁
        linarith [norm_sub_le_norm_sub_add_norm_sub (x p n) z (x q n)]
      have h' := le_of_tendsto_of_tendsto ((hd p).sub (hd q)).norm (hr.const_mul 4) hh
      rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at h'
      exact hne (Subtype.ext h')
  exact (hi.image (Subtype.val : I → ℂ)).subset fun p hp => ⟨⟨p,hp⟩,Set.mem_univ _,rfl⟩

end Regular

end Nearby.DGap

end
end SourceDAtom

section SourceDStability
/- # Qualitative circular stability for bounded pin discrepancy -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

variable {P A : ℕ → Finset ℂ} {k : ℕ → ℕ} {p : ℂ}

theorem finite_gap {S : Set ℂ} (hf : S.Finite) (p : ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, ‖z-p‖ ≤ d → z = p := by
  let T := hf.toFinset.erase p
  by_cases hn : T.Nonempty
  · obtain ⟨x,hx,hm⟩ := T.exists_min_image (fun z => ‖z-p‖) hn
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hx).1)
    refine ⟨‖x-p‖/2,half_pos hh,?_⟩
    intro z hz hr
    by_contra he
    have hu := hm z (mem_erase.mpr ⟨he,hf.mem_toFinset.mpr hz⟩)
    linarith
  exact ⟨1,by norm_num,fun z hz _ => by_contra (fun he =>
    hn ⟨z,mem_erase.mpr ⟨he,hf.mem_toFinset.mpr hz⟩⟩)⟩

theorem Large.grows {a b : ℕ → ℕ} (h : Large a b) (hb : Tendsto b U atTop) :
    Tendsto a U atTop := by
  obtain ⟨c,hc,he⟩ := h
  have ht : Tendsto (fun n => (b n:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hb
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [he,ht.eventually (eventually_ge_atTop ((k:ℝ)/c))] with n hn hm
  have hl := (div_le_iff₀ hc).mp hm
  rw [mul_comm] at hl
  exact_mod_cast hl.trans hn.le

theorem Regular.self_large (h : Regular P k) : Large (num P) (num P) := by
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [h.pos] with n hn
  have hu : (0:ℝ) < num P n := by exact_mod_cast hn
  linarith

theorem Regular.isolated_cluster (h : Regular P k) (hf : (Acc P).Finite) :
    ∃ (A : ℕ → Finset ℂ) (p : ℂ), p ∈ Acc P ∧ Large (num A) (num P) ∧
      (∀ᶠ n in U, Isolated (P n) (A n)) ∧
      ∀ x : ℕ → ℂ, (∀ᶠ n in U, x n ∈ A n) → Tendsto x U (𝓝 p) := by
  obtain ⟨p,r,T,hr,_,hl,ht,hnear⟩ := h.atom (S := P)
    (Eventually.of_forall fun _ => Subset.rfl) h.self_large hf
  obtain ⟨d,hd,hgap⟩ := finite_gap hf p
  let A := fun n => (P n).filter (fun x => ‖x-p‖ ≤ d)
  have ha : Large (num A) (num P) := by
    refine hl.mono ?_
    filter_upwards [ht,hnear,hr.eventually_lt_const hd] with n ht' hh hr'
    exact card_le_card (fun z hz => mem_filter.mpr ⟨ht' hz,(hh _ hz).trans hr'.le⟩)
  have hal (x : ℕ → ℂ) (hx : ∀ᶠ n in U, x n ∈ A n) : Tendsto x U (𝓝 p) := by
    have hx' := hx.mono (fun _ e => (mem_filter.mp e).1)
    obtain ⟨q,hq,_⟩ := h.limit (x := x) hx'
    have he := hgap q ⟨x,hx',hq⟩ (le_of_tendsto (hq.sub_const p).norm
      (hx.mono fun _ e => (mem_filter.mp e).2))
    rwa [← he]
  obtain ⟨x,hx⟩ := u_choose (R := fun n x => x ∈ A n)
    (ha.pos.mono (fun _ e => card_pos.mp e))
  refine ⟨A,p,⟨x,hx.mono (fun _ e => (mem_filter.mp e).1),hal x hx⟩,ha,?_,hal⟩
  have hh : ∀ᶠ n in U, ∀ z ∈ A n, ‖z-p‖ ≤ d/4 := by
    by_contra hn
    obtain ⟨y,hy⟩ := u_choose (R := fun n z => z ∈ A n ∧ d/4 < ‖z-p‖)
      ((u_not.mp hn).mono (by intro n h'; push Not at h'; exact h'))
    have hl := ge_of_tendsto ((hal y (hy.mono (fun _ e => e.1))).sub_const p).norm
      (hy.mono (fun _ e => e.2.le))
    rw [sub_self,norm_zero] at hl
    linarith
  filter_upwards [hh] with n hn
  refine ⟨filter_subset _ _,d/2,(half_pos hd).le,?_⟩
  intro u hu v hv
  have h₁ := hn u hu
  constructor
  · intro ht
    have h₂ := hn v ht
    rw [norm_sub_rev] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub v p u]
  intro h₂
  exact mem_filter.mpr ⟨hv,by linarith [norm_sub_le_norm_sub_add_norm_sub v u p]⟩

theorem Regular.zoom (h : Regular P k) (hf : (Acc P).Finite) :
    ∃ (Q : ℕ → Finset ℂ) (p : ℂ), p ∈ Acc P ∧ Regular Q k ∧ View P Q p := by
  obtain ⟨A,p,hp,ha,hi,ht⟩ := h.isolated_cluster hf
  have hG := ha.grows h.grows
  have he : ∀ᶠ n in U, ∃ t : Finset ℂ × ℂ × ℝ,
      0 < t.2.2 ∧ t.1.image (expand t.2.1 t.2.2) = A n ∧ Frame t.1 := by
    filter_upwards [hG.eventually (eventually_gt_atTop 1)] with n hn
    obtain ⟨Q,a,b,he⟩ := normalize (A n) hn
    exact ⟨(Q,a,b),he⟩
  obtain ⟨t,hv⟩ := u_choose he
  let Q := fun n => (t n).1
  let a := fun n => (t n).2.1
  let b := fun n => (t n).2.2
  have hl : Large (num Q) (num P) := ha.mono (hv.mono
    (fun _ e => (expand_card e.1 e.2.1).ge))
  refine ⟨Q,p,hp,⟨hv.mono (fun _ e => e.2.2),?_,hl.grows h.grows,
    fun hk => h.error (hk.trans hl)⟩,h.unit hp,a,b,?_,?_⟩
  · filter_upwards [hv,h.balanced,hi] with n hn hk hi'
    exact (hk.isolated hi').expand hn.1 hn.2.1
  · filter_upwards [hv,hi] with n hn hi'
    exact ⟨hn.1,Subset.trans (subset_of_eq hn.2.1) hi'.1⟩
  · intro x hx
    apply ht
    filter_upwards [hv,hx] with n hn hx'
    exact expand_mem hn.2.1 hx'

theorem Regular.spread (h : Regular P k) (S : ℕ → Finset ℂ)
    (hs : ∀ᶠ n in U, S n ⊆ P n) (hl : Large (num S) (num P)) : (Acc S).Infinite := by
  intro hf
  obtain ⟨Q,p,_,hq,v⟩ := h.zoom (h.finite_acc hs hl hf)
  obtain ⟨R,q,hq',hr,v'⟩ := hq.zoom (v.finite h hq)
  exact v.no_chain v' h hq hr hq'

theorem Regular.cloud (h : Regular P k) (hs : ∀ᶠ n in U, Sites (P n)) :
    Cloud P := ⟨hs,h.grows,h.radial,h.spread⟩


end Nearby.DGap

end
end SourceDStability

section SourceDGap
/- # A proportional gap for distinct distances in general position -/

open Finset Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

theorem deficit_bound (P : Finset ℂ) {c : ℝ} (hc : 0 < c)
    (h : ((lengths P).card:ℝ) < (1+c)*P.card/2) :
    (deficit P:ℝ) ≤ c*P.card+1 := by
  by_cases hn : P.card ≤ 2*(lengths P).card + 1
  · rw [deficit,Nat.cast_sub hn,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    norm_num
    linarith
  rw [deficit,Nat.sub_eq_zero_of_le (le_of_not_ge hn),Nat.cast_zero]
  positivity

theorem no_sequence {P : ℕ → Finset ℂ} (hg : Tendsto (num P) U atTop)
    (hf : ∀ᶠ n in U, Frame (P n)) (hs : ∀ᶠ n in U, Sites (P n))
    (hl : ∀ᶠ n in U, ((lengths (P n)).card:ℝ) <
      (1+1/((n:ℝ)+1))*(P n).card/2) : False := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left U_le
  have hgr : Tendsto (fun n => (num P n:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have he : Small (fun n => deficit (P n)) (num P) := by
    apply small_of_le
    intro c hc
    filter_upwards [ht.eventually_lt_const (half_pos hc),
      hgr.eventually (eventually_ge_atTop (2/c)),hl] with n hn hm hl'
    have h₁ := (div_le_iff₀ hc).mp hm
    have h₂ := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) (P n).card)
    refine (deficit_bound _ (by positivity) hl').trans ?_
    simp only [num] at h₁ ⊢
    linarith
  have hr : Regular P (fun n => deficit (P n)) :=
    ⟨hf,hs.mono (fun _ e => e.pins.balanced),hg,he⟩
  have hu := (hr.cloud hs).superlinear 1 (by norm_num)
  obtain ⟨n,h₁,h₂,h₃⟩ := (hu.and (hl.and
    (ht.eventually_lt_const (show (0:ℝ) < 1 by norm_num)))).exists
  have hh := mul_le_mul_of_nonneg_right h₃.le (Nat.cast_nonneg (α := ℝ) (P n).card)
  simp only [num] at h₁
  linarith

theorem gap : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ,
    P.card = n → Sites P → (1+c)*n/2 ≤ ((lengths P).card:ℝ) := by
  by_contra hn
  have he : ∀ j : ℕ, ∃ P : Finset ℂ, j ≤ P.card ∧ Frame P ∧ Sites P ∧
      ((lengths P).card:ℝ) < (1+1/((j:ℝ)+1))*P.card/2 := by
    intro j
    let c := 1/((j:ℝ)+1)
    have hc : 0 < c := by unfold c; positivity
    have hh : ¬∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → Sites P →
        (1+c)*n/2 ≤ ((lengths P).card:ℝ) := fun h => hn ⟨c,hc,h⟩
    rw [eventually_atTop] at hh
    push Not at hh
    obtain ⟨n,hj,P,hP,hs,hl⟩ := hh (j+2)
    obtain ⟨Q,a,b,hb,he,hf⟩ := normalize P (by omega)
    have hm := expand_card hb he
    refine ⟨Q,by omega,hf,hs.normalize hb he,?_⟩
    rw [hm,hP]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (expand_lengths hb he)) hl
  choose P hp hf hs hl using he
  apply no_sequence (P := P) _ (Eventually.of_forall hf) (Eventually.of_forall hs)
    (Eventually.of_forall hl)
  exact (tendsto_atTop_mono hp tendsto_id).mono_left U_le


end Nearby.DGap

end
end SourceDGap

section SourceD655
/- # The general-position variant of Erdős problem 655 -/

open Finset Filter EuclideanGeometry Erdos655
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Nearby.DGap

def coord : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def plane (X : Finset ℝ²) : Finset ℂ := X.image coord

theorem plane_card (X : Finset ℝ²) : (plane X).card = X.card :=
  card_image_of_injective X coord.injective

theorem mem_plane {X : Finset ℝ²} {z : ℂ} (h : z ∈ plane X) : coord.symm z ∈ X := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rwa [LinearIsometryEquiv.symm_apply_apply]

theorem coord_dist (x y : ℂ) : dist (coord.symm x) (coord.symm y) = ‖x-y‖ := by
  rw [coord.symm.isometry.dist_eq,dist_eq_norm]

theorem plane_lengths (X : Finset ℝ²) :
    (lengths (plane X)).card ≤ distinctDistances X := by
  apply card_le_card
  intro t ht
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hm
  exact mem_image.mpr ⟨(coord.symm x,coord.symm y),mem_offDiag.mpr
    ⟨mem_plane hx,mem_plane hy,coord.symm.injective.ne hn⟩,coord_dist _ _⟩

theorem plane_pins {X : Finset ℝ²} (hv : IsValid X) : Pins (plane X) := by
  intro x hx r
  let S := (plane X).filter (fun y => ‖y-x‖ = r)
  by_cases hr : 0 < r
  · have hh : (↑(S.image coord.symm) : Set ℝ²) ⊆ Metric.sphere (coord.symm x) r ∩ X := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
      exact ⟨Metric.mem_sphere.mpr ((coord_dist u x).trans hu₂),mem_plane hu₁⟩
    have hu := Set.ncard_le_ncard hh ((finite_toSet X).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset,card_image_of_injective _ coord.symm.injective] at hu
    have ht := hv _ (mem_plane hx) _ hr
    change S.card ≤ 2
    omega
  · have h (y : ℂ) (hy : y ∈ S) : y = x := sub_eq_zero.mp (norm_le_zero_iff.mp
      ((mem_filter.mp hy).2.le.trans (le_of_not_gt hr)))
    exact (card_le_one.mpr (fun z hz y hy => (h _ hz).trans (h _ hy).symm)).trans
      (by decide)

theorem plane_sparse {X : Finset ℝ²} (hg : InGeneralPosition (X : Set ℝ²)) :
    SparseCircle (plane X) := by
  intro x r
  by_contra! h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show 4 ≤
    ((plane X).filter (fun y => ‖y-x‖ = r)).card from h)
  let A := T.image coord.symm
  have ha : (A : Set ℝ²) ⊆ X := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_plane (mem_filter.mp (ht hy)).1
  have hh : (A : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset,show A = _ from rfl,card_image_of_injective _
      coord.symm.injective,hc]
  apply hg.2 _ ha hh
  refine ⟨coord.symm x,r,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact (coord_dist y x).trans (mem_filter.mp (ht hy)).2

theorem plane_general {X : Finset ℝ²} (hg : InGeneralPosition (X : Set ℝ²)) :
    General (plane X) := by
  intro S hs hn a b c hf
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  have h₁ : a*(y-x)+b*conj (y-x) = 0 := by
    rw [map_sub]
    linear_combination hf y hy - hf x hx
  have h₂ : a*(z-x)+b*conj (z-x) = 0 := by
    rw [map_sub]
    linear_combination hf z hz - hf x hx
  have hu : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hc : conj (y-x) ≠ 0 := (map_ne_zero _).mpr hu
  have he : b = 0 := by
    by_contra hb
    have hr : conj ((z-x)/(y-x)) = (z-x)/(y-x) := by
      rw [map_div₀,div_eq_div_iff hc hu]
      apply mul_left_cancel₀ hb
      linear_combination (y-x)*h₂ - (z-x)*h₁
    obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hr
    have hline : coord.symm z = t • coord.symm (y-x) + coord.symm x := by
      rw [← map_smul,← map_add,Complex.real_smul,← (div_eq_iff hu).mp ht,sub_add_cancel]
    refine hg.1 (mem_plane (hs hx)) (mem_plane (hs hy)) (mem_plane (hs hz))
      (coord.symm.injective.ne hxy) (coord.symm.injective.ne hyz)
      (coord.symm.injective.ne hxz) ?_
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨coord.symm x,coord.symm (y-x),?_⟩
    intro u hu'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu'
    rcases hu' with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    exact ⟨t,hline⟩
  rw [he,zero_mul,add_zero] at h₁
  have ha := (mul_eq_zero.mp h₁).resolve_right hu
  exact ⟨ha,he,by simpa [ha,he] using hf x hx⟩

theorem plane_sites {X : Finset ℝ²} (hv : IsValid X) (hg : InGeneralPosition (X : Set ℝ²)) :
    Sites (plane X) := ⟨plane_pins hv,plane_general hg,plane_sparse hg⟩

/-- The general-position variant of Erdős 655, with the original Euclidean definitions. -/
theorem erdos_655_general_position :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → IsValid X →
      InGeneralPosition X → (1 + c) * n / 2 ≤ distinctDistances X := by
  obtain ⟨c,hc,he⟩ := gap
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  intro X hx hv hg
  exact (hn _ ((plane_card X).trans hx) (plane_sites hv hg)).trans
    (Nat.cast_le.mpr (plane_lengths X))


end Nearby.DGap

end
end SourceD655

/-- The catalogued general-position question. -/
theorem OMA.solution : type_of% @Erdos655.erdos_655.variants.general_position :=
  Nearby.DGap.erdos_655_general_position
