import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Set.Card.Arithmetic

-- Step Erdos1160.erdos_1160.variants.sum.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1160.erdos_1160.variants.sum.R3.H2.R1.H2.R2
-- Credit: @maxko87 (claude-code, claude-opus-5-5). The quadratic-map orbit machinery, the
-- bilinear extension, the central data sections and the Frattini lemmas are copied from
-- @kamaleshanantha's checker-accepted PR #2283 (Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H1).
-- New here: automorphisms of a bilinear extension with full diagonal embed into the stabilizer
-- of its diagonal quadratic map times d fiber values; an orbit-stabilizer injection for tuples;
-- a stratified count of stabilizer tuples by the rank of the input change; and the exponent
-- estimate on the rank strip.

/- OrbitUp -/
section

namespace OrbitUp

open scoped BigOperators Matrix

abbrev K := ZMod 2
abbrev V (d : ℕ) := Fin d → K
abbrev Q (d s : ℕ) := QuadraticMap K (V d) (V s)
abbrev L (d : ℕ) := V d ≃ₗ[K] V d

def basis {d : ℕ} (i : Fin d) : V d := Pi.single i 1

private theorem q103 {d : ℕ} (w : V d) : w+w = 0 := by
  funext i
  have h : ∀ z : K, z+z = 0 := by decide
  exact h (w i)

private theorem q12 {d s : ℕ} {f g : V d → V s} (hz : f 0 = g 0)
    (hadd : ∀ x y, f x = g x → f y = g y → f (x+y) = g (x+y))
    (hb : ∀ i, f (basis i) = g (basis i)) (x : V d) : f x = g x := by
  induction x using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb' => exact hadd a b ha hb'
  | single i x =>
    have h : ∀ b : K, b=0 ∨ b=1 := by decide
    rcases h x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact hb i

abbrev o (d : ℕ) := Fin d ⊕ ((i : Fin d) × Fin i.val)

def q24 {d s : ℕ} (q : Q d s) : o d → V s :=
  Sum.elim (fun i => q (basis i))
    (fun z => QuadraticMap.polar q (basis z.1) (basis ⟨z.2.val, z.2.isLt.trans z.1.isLt⟩))

theorem q11 {d s : ℕ} : Function.Injective (@q24 d s) := by
  intro q r he
  have hd (i : Fin d) : q (basis i) = r (basis i) := congrFun he (.inl i)
  have lower (i j : Fin d) (h : j < i) : QuadraticMap.polar q (basis i) (basis j) =
      QuadraticMap.polar r (basis i) (basis j) := congrFun he (.inr ⟨i,⟨j.val,h⟩⟩)
  have entries (i j : Fin d) : QuadraticMap.polar q (basis i) (basis j) =
      QuadraticMap.polar r (basis i) (basis j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [QuadraticMap.polar_comm q, QuadraticMap.polar_comm r]
      exact lower j i h
    · simp only [QuadraticMap.polar_self, two_nsmul, q103]
    · exact lower i j h
  have eq2 (x y : V d) : QuadraticMap.polar q x y = QuadraticMap.polar r x y := by
    apply q12 _ _ _ x
    · simp
    · intro u v hu hv
      simp only [QuadraticMap.polar_add_left,hu,hv]
    · intro i
      apply q12 _ _ (entries i) y
      · simp
      · intro u v hu hv
        simp only [QuadraticMap.polar_add_right, hu,hv]
  apply QuadraticMap.ext
  intro x
  apply q12 _ _ hd x
  · simp
  · intro u v hu hv
    rw [QuadraticMap.map_add q, QuadraticMap.map_add r, hu, hv, eq2]

theorem q72 (d s : ℕ) :
    Nat.card (Q d s) ≤ 2^(s*(d+d*(d-1)/2)) := by
  have h := Nat.card_le_card_of_injective (@q24 d s) q11
  have slots : Nat.card (o d) = d + d*(d-1)/2 := by
    rw [o, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
    simp only [Nat.card_fin]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)
  simpa only [Nat.card_fun, slots, V, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

theorem q73 (d : ℕ) : 2^(d*(d-1)) ≤ Nat.card (L d) := by
  let e : GL (Fin d) K ≃* L d := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V d))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field (𝔽 := K) d, ZMod.card]
  cases d with
  | zero => simp
  | succ n =>
    have hfactor (i : Fin (n+1)) : 2^n ≤ 2^(n+1)-2^i.val := by
      have hi : 2^i.val ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ]
      omega
    calc
      2^((n+1)*(n+1-1)) = ∏ _i : Fin (n+1), 2^n := by simp [← pow_mul, Nat.mul_comm]
      _ ≤ _ := Finset.prod_le_prod' (fun i _ => hfactor i)

end OrbitUp

end

/- Rigid -/
section

namespace OrbitUp

abbrev Change (d s : ℕ) := L d × L s

noncomputable def change {d s : ℕ} (g : Change d s) (q : Q d s) : Q d s :=
  g.2.toLinearMap.compQuadraticMap (q.comp g.1.symm.toLinearMap)

noncomputable instance {d s : ℕ} : MulAction (Change d s) (Q d s) where
  smul := change
  one_smul q := by ext x; rfl
  mul_smul g h q := by ext x; rfl
private instance q104 (d s : ℕ) : Finite (Q d s) :=
  Finite.of_injective (@q24 d s) q11

private instance q102 (d : ℕ) : Finite (L d) :=
  Finite.of_injective (fun e : L d => (e : V d → V d)) (by intro f g h; exact LinearEquiv.ext (fun v => congrFun h v))

abbrev Classes (d s : ℕ) := MulAction.orbitRel.Quotient (Change d s) (Q d s)
end OrbitUp

end

/- Uniform -/
section

namespace OrbitUp
end OrbitUp

end

/- Shear -/
section

namespace OrbitUp
end OrbitUp

end

/- ShearCount -/
section

namespace OrbitUp
end OrbitUp

end

/- Mixed -/
section

namespace OrbitUp
abbrev q21 {d s : ℕ} (a : L d) (b : L s) := {q : Q d s // ∀ x, b (q x) = q (a x)}
end OrbitUp

end

/- Conjugate -/
section

namespace OrbitUp
theorem q59 (d : ℕ) : Nat.card (L d) ≤ 2^(d*d) := by
  have inj : Function.Injective (fun a : L d => a.toLinearMap) := by
    intro a b hb
    exact LinearEquiv.ext (fun x => LinearMap.congr_fun hb x)
  letI : Finite (V d →ₗ[K] V d) := Finite.of_injective (fun f => (f : V d → V d)) DFunLike.coe_injective
  have bd := Nat.card_le_card_of_injective _ inj
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V d →ₗ[K] V d),Module.finrank_linearMap] at bd
  simpa [V,K] using bd
end OrbitUp

end

/- LargeMove -/
section

namespace OrbitUp

private def N {k s : ℕ} (t : o k → V s) (i j : Fin k) : V s :=
  if h : j < i then t (.inr ⟨i,⟨j.val,h⟩⟩)
  else if i=j then t (.inl i) else 0

private def q111 {k s : ℕ} (t : o k → V s) : V k →ₗ[K] V k →ₗ[K] V s :=
  LinearMap.mk₂ K (fun a b c => ∑ i, ∑ j, a i * b j * N t i j c)
    (by intro a b y; funext c; simp [add_mul,Finset.sum_add_distrib])
    (by intro x a b; funext c; simp [Finset.mul_sum,mul_assoc])
    (by intro a b y; funext c; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intro x a b; funext c; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)

private theorem q48 {k s : ℕ} (t : o k → V s) (i j : Fin k) :
    q111 t (basis i) (basis j) = N t i j := by
  funext c
  change (∑ a, ∑ b, basis i a * basis j b * N t a b c) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

private theorem q52 {k s : ℕ} :
    Function.Injective (fun t : o k → V s => LinearMap.BilinMap.toQuadraticMap (q111 t)) := by
  intro t u he
  funext z
  rcases z with i | ⟨i,j⟩
  · have eq := congrArg (fun f : Q k s => f (basis i)) he
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply,q48,N,lt_self_iff_false,
      dite_false,ite_true] using eq
  · let l : Fin k := ⟨j.val,j.isLt.trans i.isLt⟩
    have hl : l < i := j.isLt
    have eq := congrArg (fun f : Q k s => QuadraticMap.polar f (basis i) (basis l)) he
    simpa [LinearMap.BilinMap.polar_toQuadraticMap,q48,N,hl,
      not_lt_of_ge (le_of_lt hl),ne_of_lt hl,l] using eq

theorem q13 (k s : ℕ) : Nat.card (Q k s) = 2^(s*(k+k*(k-1)/2)) := by
  apply Nat.le_antisymm (q72 k s)
  have bd := Nat.card_le_card_of_injective _ (@q52 k s)
  have slots : Nat.card (o k) = k + k*(k-1)/2 := by
    rw [o, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
    simp only [Nat.card_fin]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) k).trans (Finset.sum_range_id k)
  simpa only [Nat.card_fun,slots,V,Nat.card_fin,Nat.card_zmod,←pow_mul] using bd

/-- A change of input coordinates moves k independent directions to a second independent
subspace, as witnessed by a linear decoder. -/
def M {d : ℕ} (a : L d) (k : ℕ) : Prop :=
  ∃ (u : V k →ₗ[K] V d) (c : V d →ₗ[K] V k), (∀ x, c (u x) = 0) ∧ (∀ x, c (a (u x)) = x)

theorem q40 {d s k : ℕ} {a : L d} (b : L s) (ha : M a k) :
    Nat.card (q21 a b) * 2^(s*(k+k*(k-1)/2)) ≤ 2^(s*(d+d*(d-1)/2)) := by
  obtain ⟨u,c,zero,decode⟩ := ha
  let enc (p : q21 a b × Q k s) : Q d s := p.1.val + p.2.comp c
  have inj : Function.Injective enc := by
    rintro ⟨q,t⟩ ⟨r,v⟩ he
    have hv (x : V d) : q.val x + t (c x) = r.val x + v (c x) :=
      congrArg (fun f : Q d s => f x) he
    have hu (x : V k) : q.val (u x) = r.val (u x) := by simpa [zero] using hv (u x)
    have ht : t = v := by
      apply QuadraticMap.ext
      intro x
      have := hv (a (u x))
      rw [decode,←q.property,←r.property,hu] at this
      exact add_left_cancel this
    subst v
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply QuadraticMap.ext
    intro x
    exact add_right_cancel (hv x)
  have bd := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,q13,q13] at bd
  exact bd

end OrbitUp

end

/- OrbitCounting -/
section

namespace OrbitUp
end OrbitUp

end

/- OrbitMargins -/
section

namespace OrbitUp

abbrev q1 (d : ℕ) := d + d*(d-1)/2

theorem q49 (d : ℕ) : 2*q1 d = d^2+d := by
  cases d with
  | zero => decide
  | succ n =>
    have he : 2*((n+1)*n/2)=(n+1)*n := by
      rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
      · have h' : (n+1)*n=2*((n+1)*k) := by rw [h];ring
        rw [h',Nat.mul_div_cancel_left _ (by decide)]
      · have h' : (n+1)*n=2*((k+1)*n) := by rw [h];ring
        rw [h',Nat.mul_div_cancel_left _ (by decide)]
    dsimp only [q1]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
    nlinarith only [he]
end OrbitUp

end

/- AllRanks -/
section

namespace OrbitUp
end OrbitUp

end

/- FixedInput -/
section

namespace OrbitUp
end OrbitUp

end

/- RankCount -/
section

namespace OrbitUp

private theorem q53 {d r : ℕ} (f : V d →ₗ[K] V d)
    (h : Module.finrank K (LinearMap.range f) ≤ r) :
    ∃ t : (V d →ₗ[K] V r) × (V r →ₗ[K] V d), t.2.comp t.1 = f := by
  have hdim : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (V r) := by
    simpa only [Module.finrank_fin_fun] using h
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨⟨i.comp f.rangeRestrict, (LinearMap.range f).subtype.comp p⟩, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (DFunLike.congr_fun hp (f.rangeRestrict x))

private lemma q22 (d r : ℕ) :
    Nat.card (V d →ₗ[K] V r) = 2^(d*r) := by
  rw [Nat.card_congr (LinearMap.toMatrix' : (V d →ₗ[K] V r) ≃ₗ[K] Matrix (Fin r) (Fin d) K).toEquiv]
  change Nat.card (Fin r → Fin d → ZMod 2) = _
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_mul]

theorem q20 (d r : ℕ) :
    Nat.card {a : L d // Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id)) ≤ r}
      ≤ 2^(2*d*r) := by
  classical
  let _ (p q : ℕ) : Finite (V p →ₗ[K] V q) :=
    Finite.of_equiv (Matrix (Fin q) (Fin p) K) LinearMap.toMatrix'.symm.toEquiv
  let A := {a : L d // Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id)) ≤ r}
  let f (a : A) := a.val.toLinearMap - LinearMap.id
  have fac (a : A) := q53 (r := r) (f a) a.property
  let code (a : A) := (fac a).choose
  have hi : Function.Injective code := by
    intro a b hab
    have he : f a = f b := (fac a).choose_spec.symm.trans
      ((congrArg (fun z : (V d →ₗ[K] V r) × (V r →ₗ[K] V d) => z.2.comp z.1) hab).trans (fac b).choose_spec)
    change a.val.toLinearMap - LinearMap.id = b.val.toLinearMap - LinearMap.id at he
    exact Subtype.ext (LinearEquiv.toLinearMap_injective (sub_left_inj.mp he))
  calc
    _ ≤ Nat.card ((V d →ₗ[K] V r) × (V r →ₗ[K] V d)) := Nat.card_le_card_of_injective code hi
    _ = _ := by
      rw [Nat.card_prod, q22, q22, ← pow_add]
      congr 1
      ring

end OrbitUp

end

/- Stratify -/
section

namespace OrbitUp

noncomputable abbrev q0 {d : ℕ} (a : L d) := Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id))
end OrbitUp

end

/- MoveRank -/
section

namespace OrbitUp

private theorem dimV (d : ℕ) : Module.finrank K (V d) = d := by
  simp [V]

private theorem q96 {d : ℕ} (W : Submodule K (V d)) :
    (W : Set (V d)).ncard = 2^Module.finrank K W := by
  classical
  let _ := Fintype.ofFinite W
  change Nat.card W = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ZMod.card]

/-- An excluded vector can be found as long as the rank of a-1 leaves three
dimensions outside the current paired coordinate image. -/
private theorem q81 {d k : ℕ} (a : L d) (W : Submodule K (V d))
    (hW : Module.finrank K W ≤ 2*k)
    (high : 2*k+2 < Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id))) :
    ∃ v : V d, v ∉ W ∧ a v ∉ W ∧ a v-v ∉ W := by
  classical
  let f := a.toLinearMap - LinearMap.id
  let T := W.comap f
  let U := W.comap a.toLinearMap
  have hr : Module.finrank K f.range ≤ d := f.range.finrank_le.trans_eq (dimV _)
  have hT : T ≠ ⊤ := by
    intro he
    have hle : f.range ≤ W := by
      rintro _ ⟨x,rfl⟩
      exact (show x ∈ T by rw [he]; trivial)
    have := Submodule.finrank_mono hle
    change 2*k+2 < Module.finrank K f.range at high
    omega
  have hTd := (Submodule.finrank_lt hT).trans_eq (dimV d)
  have hUd : Module.finrank K U ≤ 2*k := by
    let g : U →ₗ[K] W := (a.toLinearMap.comp U.subtype).codRestrict W (fun x => x.property)
    have hi : Function.Injective g := fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h))
    exact (LinearMap.finrank_le_finrank_of_injective hi).trans hW
  change 2*k+2 < Module.finrank K f.range at high
  let n := d-3
  have hd : d = n+3 := by dsimp [n]; omega
  have hUW : 2*k ≤ n := by omega
  have hTn : Module.finrank K T ≤ n+2 := by omega
  by_contra! hen
  have hall : (Set.univ : Set (V d)) ⊆ (W : Set (V d)) ∪ U ∪ T := by
    intro v _
    by_cases h : v ∈ W
    · exact Or.inl (Or.inl h)
    by_cases h' : a v ∈ W
    · exact Or.inl (Or.inr h')
    exact Or.inr (hen v h h')
  have hu := Set.ncard_le_ncard hall
  have h1 := Set.ncard_union_le (W : Set (V d)) U
  have h2 := Set.ncard_union_le ((W : Set (V d)) ∪ U) T
  simp only [Set.ncard_univ, V,Nat.card_fun,Nat.card_fin,Nat.card_zmod] at hu
  rw [q96,q96] at h1
  rw [q96] at h2
  have p1 := Nat.pow_le_pow_right (n := 2) (by decide) (hW.trans hUW)
  have p2 := Nat.pow_le_pow_right (n := 2) (by decide) (hUd.trans hUW)
  have p3 := Nat.pow_le_pow_right (n := 2) (by decide) hTn
  have hpow : 2^d = 2^n*8 := by rw [hd,Nat.pow_add]
  rw [hpow] at hu
  rw [Nat.pow_add] at p3
  have hp := Nat.two_pow_pos n
  omega

private def q17 {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d) :=
  u.coprod (a.toLinearMap.comp u)

private def q105 {k d : ℕ} (u : V k →ₗ[K] V d) (b : V d) : V (k+1) →ₗ[K] V d where
  toFun x := x 0 • b + u (Fin.tail x)
  map_add' x y := by
    change (x 0+y 0) • b + u (Fin.tail x + Fin.tail y) = _
    rw [add_smul,map_add]
    abel
  map_smul' z x := by
    change (z * x 0) • b + u (z • Fin.tail x) = z • (x 0 • b + u (Fin.tail x))
    rw [mul_smul,map_smul,smul_add]

private theorem q74 {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d)
    (hu : (q17 a u).ker = ⊥)
    (high : 2*k+2 < Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id))) :
    ∃ u' : V (k+1) →ₗ[K] V d, (q17 a u').ker = ⊥ := by
  let W := (q17 a u).range
  have hd : Module.finrank K W ≤ 2*k := by
    simpa only [Module.finrank_prod,dimV,two_mul] using (q17 a u).finrank_range_le
  obtain ⟨b,hb,ha,hab⟩ := q81 a W hd high
  refine ⟨q105 u b,LinearMap.ker_eq_bot'.mpr ?_⟩
  rintro ⟨x,y⟩ h
  change (x 0 • b + u (Fin.tail x)) + a (y 0 • b + u (Fin.tail y)) = 0 at h
  rw [map_add,map_smul] at h
  have hout : x 0 • b + y 0 • a b ∈ W := by
    have he : x 0 • b + y 0 • a b = -((q17 a u) (Fin.tail x, Fin.tail y)) := by
      change _ = -(u (Fin.tail x) + a (u (Fin.tail y)))
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_assoc,add_left_comm,add_comm] using h
    rw [he]
    exact W.neg_mem ⟨_,rfl⟩
  have bits (z : K) : z=0 ∨ z=1 := (show ∀ w : K, w=0 ∨ w=1 by decide) z
  have hx : x 0 = 0 ∧ y 0 = 0 := by
    rcases bits (x 0) with hx|hx <;> rcases bits (y 0) with hy|hy
    · exact ⟨hx,hy⟩
    · exact False.elim (ha (by simpa [hx,hy] using hout))
    · exact False.elim (hb (by simpa [hx,hy] using hout))
    · apply False.elim (hab ?_)
      have hneg : -b=b := by
        funext i
        exact (show ∀ w : K, -w=w by decide) (b i)
      simpa [hx,hy,sub_eq_add_neg,hneg,add_comm] using hout
  simp [hx.1,hx.2] at h
  have ht : (Fin.tail x,Fin.tail y) = (0 : V k × V k) :=
    (LinearMap.ker_eq_bot'.mp hu) _ h
  apply Prod.ext
  · funext i
    exact Fin.cases hx.1 (congrFun (congrArg Prod.fst ht)) i
  · funext i
    exact Fin.cases hx.2 (congrFun (congrArg Prod.snd ht)) i

theorem q36 {d : ℕ} (a : L d) : ∃ k,
    Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id)) ≤ 2*k+2 ∧ M a k := by
  classical
  let P (k : ℕ) := ∃ u : V k →ₗ[K] V d, (q17 a u).ker = ⊥
  have base : P 0 := ⟨0,LinearMap.ker_eq_bot'.mpr (fun x _ => Subsingleton.elim _ _)⟩
  let k := Nat.findGreatest P d
  obtain ⟨u,hu⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  refine ⟨k,?_,?_⟩
  · by_contra! h
    have hr := (LinearMap.range (a.toLinearMap-LinearMap.id)).finrank_le.trans_eq (dimV d)
    have hmax := Nat.findGreatest_is_greatest (P := P) (n := d) (k := k+1) (Nat.lt_succ_self _) (by omega)
    exact hmax (q74 a u hu h)
  · obtain ⟨g,hg⟩ := (q17 a u).exists_leftInverse_of_injective hu
    refine ⟨u,(LinearMap.snd K (V k) (V k)).comp g,?_,?_⟩
    · intro x
      have h := congrArg Prod.snd (LinearMap.congr_fun hg (x,0))
      simpa [q17] using h
    · intro x
      have h := congrArg Prod.snd (LinearMap.congr_fun hg (0,x))
      simpa [q17] using h

end OrbitUp

end

/- AllOrbits -/
section

namespace OrbitUp
end OrbitUp

end

/- SumRanks -/
section

namespace OrbitUp
end OrbitUp

end

/- ClassCounts -/
section

open CategoryTheory

namespace Erdos1160
end Erdos1160

end

/- BilinearExtension -/
section

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The central extension built from an arbitrary biadditive map, with two visible coordinates. -/
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base)
    (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  congr

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem q117 (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem q115 (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem q118 : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem q116 : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp
def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement
variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}
end BilinearExtension

end Erdos1160Growth

end

/- SharpSlots -/
section

namespace Erdos1160Growth.SharpFamily
end Erdos1160Growth.SharpFamily

end

/- LowerTriangularUpper -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin d
abbrev P (d s : ℕ) := Slot d → V s

variable {d s : ℕ}

def row : Slot d → Fin d := Sum.elim Sigma.fst id
def col : Slot d → Fin d :=
  Sum.elim (fun h => ⟨h.2.val, h.2.isLt.trans h.1.isLt⟩) id

def form (a : P d s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := fun y => ∑ l, (x (row l) * y (col l)) • a l
      map_zero' := by simp
      map_add' := by
        intro y z
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' := by
    intro x y
    ext z
    simp [add_mul, add_smul, Finset.sum_add_distrib]

abbrev G (a : P d s) := BilinearExtension (form a)
instance (a : P d s) : Finite (G a) := Finite.of_equiv _ (BilinearExtension.coordinateEquiv _).symm

def q113 (a : P d s) : FiniteGrp := FiniteGrp.of (G a)
def q106 (a : P d s) : Quotient (isIsomorphicSetoid FiniteGrp) := Quotient.mk _ (q113 a)

abbrev Change (s : ℕ) := V s ≃ₗ[ZMod 2] V s

def change (u : Change s) (a : P d s) : P d s := fun l => u (a l)
def Full (a : P d s) : Prop := Submodule.span (ZMod 2) (Set.range a) = ⊤

def q107 (d s : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp)) :=
  q106 '' {a : P d s | Full a}
end Erdos1160Growth.LowerTriangularUpper

end

/- Gaussian -/
section

namespace Erdos1160Growth.LowerTriangularUpper

variable {d s : ℕ}
end Erdos1160Growth.LowerTriangularUpper

end

/- FiberGL -/
section

namespace Erdos1160Growth.LowerTriangularUpper
def D (d : ℕ) : ℕ := d*(d-1)/2+d
end Erdos1160Growth.LowerTriangularUpper

end

/- Normalize -/
section

namespace Erdos1160Growth.LowerTriangularUpper

variable {d s : ℕ}

lemma q97 (a b : P d s) : form (a+b) = form a + form b := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  change (∑ l, (x (row l) * y (col l)) • (a l+b l)) =
    (∑ l, (x (row l) * y (col l)) • a l) + ∑ l, (x (row l) * y (col l)) • b l
  simp only [smul_add,Finset.sum_add_distrib]

lemma q5 (v : V s) : v+v = 0 := by
  ext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (v i)

def q67 (A B : V d →+ V d →+ V s) :
    BilinearExtension (A + B.flip) ≃* BilinearExtension (A + B) where
  toFun x := ⟨x.base, x.fiber + B x.base x.base⟩
  invFun x := ⟨x.base, x.fiber - B x.base x.base⟩
  left_inv x := by apply BilinearExtension.ext; · rfl
                   exact add_sub_cancel_right _ _
  right_inv x := by apply BilinearExtension.ext; · rfl
                    exact sub_add_cancel _ _
  map_mul' x y := by
    apply BilinearExtension.ext
    · rfl
    · change (x.fiber + y.fiber + (A x.base y.base + B y.base x.base)) +
        B (x.base+y.base) (x.base+y.base) =
        (x.fiber+B x.base x.base) + (y.fiber+B y.base y.base) +
          (A x.base y.base + B x.base y.base)
      simp only [map_add,AddMonoidHom.add_apply]
      nth_rewrite 2 [← add_zero (B x.base y.base)]
      rw [← q5 (B y.base x.base)]
      abel

noncomputable def q41 (a b : P d s) :
    BilinearExtension (form a + (form b).flip) ≃* G (a+b) := by
  unfold G
  rw [q97]
  exact q67 (form a) (form b)

end Erdos1160Growth.LowerTriangularUpper

end

/- TensorFamily -/
section

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.TensorFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev T (d : ℕ) := Fin d → Fin d → V d

variable {d : ℕ}

def basis (i : Fin d) : V d := Pi.single i 1

def form (t : T d) : (V d × V d) →+ (V d × V d) →+ V d where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a.2 i * b.1 j * t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : T d) := BilinearExtension (form t)

def X (t : T d) (x : V d) : G t := ⟨(x, 0), 0⟩
def Y (t : T d) (y : V d) : G t := ⟨(0, y), 0⟩
def Z (t : T d) (z : V d) : G t := ⟨0, z⟩
end Erdos1160Growth.TensorFamily

end

/- AllBilinear -/
section

namespace Erdos1160Growth.LowerTriangularUpper

variable {d s : ℕ}

def bit (i : Fin d) : V d := Pi.single i 1

lemma q82 (l : Slot d) : col l ≤ row l := by
  rcases l with ⟨i,j⟩|i
  · exact j.isLt.le
  · exact le_rfl

lemma q98 : Function.Injective (fun l : Slot d => (row l,col l)) := by
  rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
  · obtain rfl : i = k := congrArg Prod.fst h
    have hval : j.val = n.val := congrArg (fun p => (p.2 : Fin d).val) h
    obtain rfl : j = n := Fin.ext hval
    rfl
  · have h1 : i = k := congrArg Prod.fst h
    have h2 : j.val = k.val := congrArg (fun p => (p.2 : Fin d).val) h
    have hj := j.isLt
    subst k
    omega
  · have h1 : i = k := congrArg Prod.fst h
    have h2 : i.val = n.val := congrArg (fun p => (p.2 : Fin d).val) h
    have hn := n.isLt
    subst i
    omega
  · obtain rfl : i = k := congrArg Prod.fst h
    rfl

lemma q18 (a : P d s) (l : Slot d) :
    form a (bit (row l)) (bit (col l)) = a l := by
  change (∑ k, (bit (row l) (row k) * bit (col l) (col k)) • a k) = a l
  rw [Fintype.sum_eq_single l]
  · simp [bit]
  · intro k hk
    by_cases hr : row k = row l
    · have hc : col k ≠ col l := fun hc => hk (q98 <| Prod.ext hr hc)
      simp [bit,Pi.single_apply,hc]
    · simp [bit,Pi.single_apply,hr]

lemma q60 (a : P d s) (i j : Fin d) (h : i < j) :
    form a (bit i) (bit j) = 0 := by
  change (∑ l, (bit i (row l) * bit j (col l)) • a l) = 0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hr : row l = i
  · have hc : col l ≠ j := by
      intro hc
      have hrc := q82 l
      rw [hr,hc] at hrc
      exact h.not_ge hrc
    simp [bit,Pi.single_apply,hc]
  · simp [bit,Pi.single_apply,hr]

lemma q30 {W : Type*} [AddCommGroup W] (b c : V d →+ W)
    (h : ∀ i, b (bit i) = c (bit i)) : b = c := by
  apply AddMonoidHom.ext
  intro x
  induction x using Pi.single_induction with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single i a =>
    have hbit : ∀ b : ZMod 2, b=0 ∨ b=1 := by decide
    rcases hbit a with rfl|rfl
    · simp
    · exact h i

def q10 (B : V d →+ V d →+ V s) : P d s := fun l => B (bit (row l)) (bit (col l))
def q8 (B : V d →+ V d →+ V s) : P d s := fun l =>
  if row l = col l then 0 else B (bit (col l)) (bit (row l))

lemma q70 (B : V d →+ V d →+ V s) :
    B = form (q10 B) + (form (q8 B)).flip := by
  apply q30
  intro i
  apply q30
  intro j
  change B (bit i) (bit j) = form (q10 B) (bit i) (bit j) +
    form (q8 B) (bit j) (bit i)
  rcases lt_trichotomy i j with hij | rfl | hji
  · let l : Slot d := .inl ⟨j,⟨i.val,hij⟩⟩
    rw [q60 _ _ _ hij,zero_add]
    change _ = form (q8 B) (bit (row l)) (bit (col l))
    rw [q18]
    simp [q8,l,row,col,ne_of_gt hij]
  · let l : Slot d := .inr i
    change _ = form (q10 B) (bit (row l)) (bit (col l)) +
      form (q8 B) (bit (row l)) (bit (col l))
    rw [q18,q18]
    simp [l,row,col,q10,q8]
  · let l : Slot d := .inl ⟨i,⟨j.val,hji⟩⟩
    rw [q60 _ _ _ hji,add_zero]
    change _ = form (q10 B) (bit (row l)) (bit (col l))
    rw [q18]
    rfl

noncomputable def q19 (B : V d →+ V d →+ V s) :
    BilinearExtension B ≃* G (q10 B + q8 B) := by
  let castLaw {b c : V d →+ V d →+ V s} (h : b = c) : BilinearExtension b ≃* BilinearExtension c := h ▸ MulEquiv.refl _
  apply (castLaw (q70 B)).trans
  exact q41 _ _

end Erdos1160Growth.LowerTriangularUpper

end

/- SquareSpanUpper -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory

variable {d s : ℕ}
lemma classes_finite (d s : ℕ) : (q107 d s).Finite :=
  (Set.toFinite {a : P d s | Full a}).image _
end Erdos1160Growth.LowerTriangularUpper

end

/- ExtensionBasics -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open scoped commutatorElement

structure CentralData (E : Type*) [Group E] (d s : ℕ) where
  incl : Multiplicative (V s) →* E
  proj : E →* Multiplicative (V d)
  incl_inj : Function.Injective incl
  proj_onto : Function.Surjective proj
  exact_ker : proj.ker = incl.range
  central : ∀ v : Multiplicative (V s), ∀ x : E, Commute (incl v) x

namespace CentralData

variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)

def liftK (w : V s) : E := S.incl (Multiplicative.ofAdd w)
def base (x : E) : V d := (S.proj x).toAdd

@[simp] lemma liftK_zero : S.liftK 0 = 1 := S.incl.map_one
@[simp] lemma liftK_add (a b : V s) : S.liftK (a+b) = S.liftK a * S.liftK b := S.incl.map_mul ..
@[simp] lemma q119 : S.base 1 = 0 := congrArg Multiplicative.toAdd S.proj.map_one
@[simp] lemma base_mul (x y : E) : S.base (x*y) = S.base x + S.base y :=
  congrArg Multiplicative.toAdd (S.proj.map_mul ..)
lemma liftK_comm (v : V s) (x : E) : Commute (S.liftK v) x := S.central _ _
lemma liftK_inj : Function.Injective S.liftK := fun _ _ h => congrArg Multiplicative.toAdd (S.incl_inj h)
lemma liftK_mem (v : V s) : S.base (S.liftK v) = 0 := by
  change S.liftK v ∈ S.proj.ker
  rw [S.exact_ker]
  exact ⟨_,rfl⟩
lemma exists_lift {x : E} (hx : S.base x = 0) : ∃ w : V s, S.liftK w = x := by
  change x ∈ S.proj.ker at hx
  rw [S.exact_ker] at hx
  exact hx
lemma base_onto : Function.Surjective S.base := fun w => S.proj_onto (Multiplicative.ofAdd w)
lemma exists_square (x : E) : ∃ w, S.liftK w = x*x := by
  apply S.exists_lift
  rw [base_mul,q5]

end CentralData
end Erdos1160Growth.LowerTriangularUpper

end

/- ElementaryCoords -/
section

namespace Erdos1160Growth.LowerTriangularUpper

lemma q6 {G : Type*} [Group G] [Finite G] {d : ℕ}
    (h : ∀ x : G, x*x=1) (hcard : Nat.card G = 2^d) :
    Nonempty (G ≃* Multiplicative (V d)) := by
  classical
  have hinv (x : G) : x⁻¹=x := inv_eq_of_mul_eq_one_left (h x)
  let _ : CommGroup G := { ‹Group G› with
    mul_comm := fun x y => by
      calc x*y = (x*y)⁻¹ := (hinv _).symm
           _ = y*x := by rw [mul_inv_rev,hinv,hinv] }
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    exact h x.toMul)
  let _ : Fintype (Additive G) := Fintype.ofFinite _
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  rw [← Nat.card_eq_fintype_card, ZMod.card] at hc
  change Nat.card G = 2^Module.finrank (ZMod 2) (Additive G) at hc
  rw [hcard] at hc
  have hd : Module.finrank (ZMod 2) (Additive G) = d :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hc.symm
  let e := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd).equivFun
  exact ⟨e.toAddEquiv.toMultiplicativeRight⟩

noncomputable def q61 {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {d s : ℕ}
    (hc : H ≤ Subgroup.center G) (h : H ≃* Multiplicative (V s))
    (q : G ⧸ H ≃* Multiplicative (V d)) : CentralData G d s where
  incl := H.subtype.comp h.symm.toMonoidHom
  proj := q.toMonoidHom.comp (QuotientGroup.mk' H)
  incl_inj := Subtype.val_injective.comp h.symm.injective
  proj_onto := q.surjective.comp (QuotientGroup.mk'_surjective H)
  exact_ker := by
    ext x
    constructor
    · intro hx
      change q ((QuotientGroup.mk' H) x) = 1 at hx
      have hh : x ∈ H := (QuotientGroup.eq_one_iff x).mp (q.injective (hx.trans q.map_one.symm))
      exact ⟨h ⟨x,hh⟩,by simp⟩
    · rintro ⟨w,rfl⟩
      change q ((QuotientGroup.mk' H) ((h.symm w : H) : G)) = 1
      simp
  central v x := by
    have hcomm := Subgroup.mem_center_iff.mp (hc (h.symm v).property) x
    exact hcomm.symm

end Erdos1160Growth.LowerTriangularUpper

end

/- SectionEquiv -/
section

namespace Erdos1160Growth.LowerTriangularUpper.CentralData

open CategoryTheory

variable {E : Type*} [Group E] {d s : ℕ}
variable (S : CentralData E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x, S.base (σ x) = x)
variable (hmul : ∀ x y, σ x * σ y = S.liftK (B x y) * σ (x+y))

include hmul in
theorem q25 : σ 0 = 1 := by
  have he := hmul 0 0
  simp only [map_zero,S.liftK_zero,one_mul,zero_add] at he
  exact mul_right_cancel (b := σ 0) (he.trans (one_mul _).symm)

include hπ in
theorem section_decomp (z : E) : ∃ w, S.liftK w * σ (S.base z) = z := by
  have hb : S.base (z * (σ (S.base z))⁻¹) = 0 := by
    change (S.proj (z * (σ (S.base z))⁻¹)).toAdd = 0
    rw [map_mul, map_inv]
    change S.base z + -S.base (σ (S.base z)) = 0
    rw [hπ,add_neg_cancel]
  obtain ⟨w,hw⟩ := S.exists_lift hb
  exact ⟨w, by rw [hw, mul_assoc, inv_mul_cancel, mul_one]⟩

def q83 : BilinearExtension B →* E where
  toFun z := S.liftK z.fiber * σ z.base
  map_one' := by simp [q25 S σ B hmul]
  map_mul' x y := by
    change S.liftK (x.fiber+y.fiber+B x.base y.base)*σ (x.base+y.base) = _
    rw [S.liftK_add, S.liftK_add, mul_assoc, mul_assoc, ← hmul]
    rw [mul_assoc, (S.liftK_comm y.fiber (σ x.base)).symm.left_comm]

noncomputable def sectionEquiv : BilinearExtension B ≃* E := by
  apply MulEquiv.ofBijective (q83 S σ B hmul)
  constructor
  · rintro ⟨u,w⟩ ⟨v,t⟩ h
    change S.liftK w * σ u = S.liftK t * σ v at h
    have hb := congrArg S.base h
    simp only [S.base_mul, S.liftK_mem, zero_add, hπ] at hb
    subst v
    obtain rfl := S.liftK_inj (mul_right_cancel h)
    rfl
  · intro z
    obtain ⟨w,hw⟩ := S.section_decomp σ hπ z
    exact ⟨⟨S.base z,w⟩,hw⟩

include hπ hmul in
theorem squares_eq_diagonal :
    {w : V s | ∃ z : E, S.liftK w = z*z} = Set.range (fun u => B u u) := by
  ext w
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t,ht⟩ := S.section_decomp σ hπ z
    refine ⟨S.base z, S.liftK_inj ?_⟩
    have h_square : (S.liftK t * σ (S.base z))*(S.liftK t * σ (S.base z)) =
        S.liftK (B (S.base z) (S.base z)) := by
      rw [mul_assoc, (S.liftK_comm t (σ (S.base z))).symm.left_comm, ← mul_assoc]
      rw [← S.liftK_add, q5, S.liftK_zero, one_mul,hmul,
        q5,q25 S σ B hmul,mul_one]
    rw [ht] at h_square
    exact h_square.symm.trans hz.symm
  · rintro ⟨u,rfl⟩
    refine ⟨σ u, ?_⟩
    rw [hmul, q5,q25 S σ B hmul,mul_one]

end Erdos1160Growth.LowerTriangularUpper.CentralData

end

/- CommCode -/
section

namespace Erdos1160Growth.LowerTriangularUpper.CentralData

open scoped commutatorElement

/-- Centrality and the abelian quotient turn commutation with g into a character on E. -/
theorem exists_commCode {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s) (g : E) :
    ∃ h : E →* Multiplicative (V s), (∀ x, g * x = S.liftK (h x).toAdd * x * g) ∧
      (∀ w, h (S.liftK w) = 1) := by
  classical
  have hc (x : E) : ⁅g, x⁆ ∈ S.incl.range := by
    rw [← S.exact_ker]
    change S.proj ⁅g, x⁆ = 1
    simpa only [map_commutatorElement] using
      (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (S.proj g) (S.proj x)))
  choose c he using hc
  have central (x y : E) : Commute ⁅g, x⁆ y := he x ▸ S.central (c x) y
  let h : E →* Multiplicative (V s) := {
    toFun := c
    map_one' := S.incl_inj (by rw [he, commutatorElement_one_right, S.incl.map_one])
    map_mul' := fun x y => S.incl_inj (by
      rw [he, S.incl.map_mul, he, he, commutatorElement_mul_right_eq_mul_conj]
      rw [mul_assoc ⁅g, x⁆ x, (central y x).symm.eq, ← mul_assoc, mul_inv_cancel_right]) }
  refine ⟨h, ?_, ?_⟩
  · intro x
    change g * x = S.incl (c x) * x * g
    rw [he, commutatorElement_def]
    group
  · intro w
    apply S.incl_inj
    change S.incl (c (S.liftK w)) = S.incl 1
    rw [he, S.incl.map_one]
    exact (S.liftK_comm w g).symm.commutator_eq

end Erdos1160Growth.LowerTriangularUpper.CentralData

end

/- Collect -/
section

namespace Erdos1160Growth.LowerTriangularUpper.CentralData

variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)

structure q23 where
  sec : V d → E
  bil : V d →+ V d →+ V s
  sec_zero : sec 0 = 1
  sec_mul : ∀ x y, sec x * sec y = S.liftK (bil x y) * sec (x+y)

private lemma q62 (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide) b

def q14 (g : E) (b : ZMod 2) : E := if b=1 then g else 1

lemma bit_product (g : E) (z : V s) (hz : S.liftK z = g*g) (a b : ZMod 2) :
    q14 g a * q14 g b = S.liftK ((a*b) • z) * q14 g (a+b) := by
  rcases q62 a with rfl|rfl <;> rcases q62 b with rfl|rfl <;>
    simp [q14,show (1+1 : ZMod 2) = 0 by decide,hz]

lemma bit_cross (g y : E) (v : V s) (h : g*y = S.liftK v * y * g) (u : ZMod 2) :
    q14 g u * y = S.liftK (u • v) * y * q14 g u := by
  rcases q62 u with rfl|rfl <;> simp [q14,h]

lemma product_collect (x b y b' X B : E) (a c z : V s)
    (hbase : x*y = S.liftK a * X)
    (hcross : b*y = S.liftK c * y * b)
    (hbit : b*b' = S.liftK z * B) :
    (x*b)*(y*b') = S.liftK (a+c+z) * (X*B) := by
  calc
    _ = x*(b*y)*b' := by group
    _ = (x*S.liftK c)*(y*(b*b')) := by rw [hcross]; group
    _ = S.liftK c*((x*y)*(b*b')) := by rw [←(S.liftK_comm c x).eq]; group
    _ = S.liftK c*((S.liftK a*X)*(S.liftK z*B)) := by rw [hbase,hbit]
    _ = S.liftK c*(S.liftK a*(X*S.liftK z)*B) := by group
    _ = S.liftK (c+a+z)*(X*B) := by rw [←(S.liftK_comm z X).eq]; simp [mul_assoc]
    _ = _ := by rw [add_comm c a]

def q68 (i : Fin d) (L : V d →+ V s) (z : V s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := fun y => x i • L y + (x i * y i) • z
      map_zero' := by simp
      map_add' := by intro a b; simp [map_add,smul_add,mul_add,add_smul]; abel }
  map_zero' := by apply AddMonoidHom.ext; intro x; simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro v
    simp [add_mul, add_smul]
    abel

noncomputable def codeLinear (C : q23 S) (h : E →* Multiplicative (V s))
    (hc : ∀ w, h (S.liftK w) = 1) : V d →+ V s where
  toFun x := (h (C.sec x)).toAdd
  map_zero' := by rw [C.sec_zero,map_one]; rfl
  map_add' x y := by
    have hm := congrArg h (C.sec_mul x y)
    rw [map_mul, map_mul, hc, one_mul] at hm
    exact congrArg Multiplicative.toAdd hm.symm

noncomputable def adjoin (C : q23 S) (g : E) (i : Fin d) : q23 S := by
  let z := Classical.choose (S.exists_square g)
  have hz : S.liftK z = g*g := Classical.choose_spec (S.exists_square g)
  let h := Classical.choose (S.exists_commCode g)
  have hh := Classical.choose_spec (S.exists_commCode g)
  let L := S.codeLinear C h hh.2
  exact
    { sec := fun x => C.sec x * q14 g (x i)
      bil := C.bil + q68 i L z
      sec_zero := by simp [C.sec_zero,q14]
      sec_mul := by
        intro x y
        exact S.product_collect _ _ _ _ _ _ (C.bil x y) (x i • L y) ((x i*y i) • z)
          (C.sec_mul x y) (S.bit_cross g (C.sec y) (L y) (hh.1 _) (x i))
          (S.bit_product g z hz (x i) (y i)) |>.trans (by
            congr 2
            exact add_assoc _ _ _) }

end Erdos1160Growth.LowerTriangularUpper.CentralData

end

/- SectionCoverage -/
section

namespace Erdos1160Growth.LowerTriangularUpper.CentralData

variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)

def emptyCollected : q23 S where
  sec _ := 1
  bil := 0
  sec_zero := rfl
  sec_mul x y := by change 1*1 = S.liftK 0 * 1; simp

lemma base_useBit (g : E) (i : Fin d) (hg : S.base g = bit i) (b : ZMod 2) :
    S.base (q14 g b) = Pi.single i b := by
  rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) b with rfl|rfl <;>
    simp [q14,bit,hg]

theorem collected_on (I : Finset (Fin d)) :
    ∃ C : q23 S, ∀ x, S.base (C.sec x) = ∑ i ∈ I, Pi.single i (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S.emptyCollected, fun x => by simp [emptyCollected]⟩
  | insert i I hi ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨g,hg⟩ := S.base_onto (bit i)
    refine ⟨S.adjoin C g i, ?_⟩
    intro x
    change S.base (C.sec x * q14 g (x i)) = _
    rw [S.base_mul, hC, S.base_useBit g i hg, Finset.sum_insert hi, add_comm]

/-- Every central extension of elementary abelian two-groups admits a bilinear
factor set. The section is obtained by multiplying chosen lifts of a basis in order. -/
theorem exists_bilinear_section :
    ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
      (∀ x, S.base (σ x) = x) ∧ (∀ x y, σ x * σ y = S.liftK (B x y) * σ (x+y)) := by
  obtain ⟨C,hC⟩ := S.collected_on Finset.univ
  refine ⟨C.sec,C.bil,?_,C.sec_mul⟩
  intro x
  exact (hC x).trans (Finset.univ_sum_single x)

end Erdos1160Growth.LowerTriangularUpper.CentralData

end

/- IntrinsicCounts -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory

namespace CentralData

variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)

/-- The embedded elementary abelian subgroup is generated by the squares of the group. -/
def SquaresGenerate : Prop :=
  S.incl.range ≤ Subgroup.closure (Set.range (fun z : E => z*z))
theorem square_span_top (h : S.SquaresGenerate) :
    Submodule.span (ZMod 2) {w : V s | ∃ z : E, S.liftK w = z*z} = ⊤ := by
  let K := Submodule.span (ZMod 2) {w : V s | ∃ z : E, S.liftK w = z*z}
  let H := (AddSubgroup.toSubgroup K.toAddSubgroup).map S.incl
  have hsq : Subgroup.closure (Set.range (fun z : E => z*z)) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := S.exists_square z
    refine ⟨Multiplicative.ofAdd w, ?_,hw⟩
    change w ∈ K
    exact Submodule.subset_span ⟨z,hw⟩
  apply top_unique
  intro w _
  have hw : S.liftK w ∈ H := hsq (h ⟨Multiplicative.ofAdd w,rfl⟩)
  obtain ⟨v,hv,he⟩ := hw
  have he' : v.toAdd = w := congrArg Multiplicative.toAdd (S.incl_inj he)
  exact he' ▸ hv

variable {E : FiniteGrp.{0}}
end CentralData
end Erdos1160Growth.LowerTriangularUpper

end

/- SquareCoreCount -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory

def q2 (E : Type*) [Group E] : Subgroup E :=
  Subgroup.closure (Set.range fun x : E => x*x)
end Erdos1160Growth.LowerTriangularUpper

end

/- FrattiniContainment -/
section

namespace Erdos1160Growth.LowerTriangularUpper

private lemma q75 : frattini (Multiplicative (ZMod 2)) = ⊥ := by
  let _ : Fact (Nat.card (Multiplicative (ZMod 2))).Prime := ⟨by
    change (Nat.card (ZMod 2)).Prime
    rw [Nat.card_zmod]
    decide⟩
  apply le_antisymm _ bot_le
  apply frattini_le_coatom
  refine ⟨bot_ne_top, ?_⟩
  intro H h
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)

instance q90 {E : Type*} [Group E] : (q2 E).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  apply Subgroup.subset_closure
  exact ⟨h*g*h⁻¹, by group⟩

theorem q26 {E : Type*} [Group E] [Finite E] : frattini E ≤ q2 E := by
  let K := q2 E
  let π := QuotientGroup.mk' K
  have hq (x : E ⧸ K) : x*x=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
  have htwo : IsPGroup 2 (E ⧸ K) := fun x => ⟨1, by rw [pow_one,pow_two]; exact hq x⟩
  obtain ⟨n,hn⟩ := htwo.exists_card_eq
  obtain ⟨e⟩ := q6 hq hn
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  apply e.injective
  rw [map_one]
  have heval (i : Fin n) :
      ((e (π x)).toAdd i) = 0 := by
    let f : Multiplicative (V n) →* Multiplicative (ZMod 2) :=
      { toFun := fun v => Multiplicative.ofAdd (v.toAdd i)
        map_mul' := fun _ _ => rfl
        map_one' := rfl }
    have onto_f : Function.Surjective f := fun v => ⟨Multiplicative.ofAdd (fun _ => v.toAdd),rfl⟩
    let ψ := f.comp (e.toMonoidHom.comp π)
    have hφ : Function.Surjective ψ := onto_f.comp (e.surjective.comp (QuotientGroup.mk'_surjective K))
    have hmem := (frattini_le_comap_frattini_of_surjective hφ) hx
    change ψ x ∈ frattini (Multiplicative (ZMod 2)) at hmem
    rw [q75] at hmem
    exact congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
  exact congrArg Multiplicative.ofAdd (funext heval)

end Erdos1160Growth.LowerTriangularUpper

end

/- FrattiniSquare -/
section

namespace Erdos1160Growth.LowerTriangularUpper

theorem q27 {G : Type*} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
    (hc : Nat.card G = p^m) (H : Subgroup G) (hH : IsCoatom H) : H.index = p := by
  let hp := (Fact.out : p.Prime)
  have hg : IsPGroup p G := IsPGroup.of_card hc
  obtain ⟨h,hh⟩ := (hg.to_subgroup H).exists_card_eq
  have hlt : h < m := by
    have ht : Nat.card H < Nat.card G := lt_of_le_of_ne (H.card_le_card_group) (fun he => hH.1 (H.eq_top_of_card_eq he))
    rw [hh,hc] at ht
    exact lt_of_not_ge (fun hi => ht.not_ge (Nat.pow_le_pow_right hp.pos hi))
  obtain ⟨J,hJ,hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := G)
    (hc ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) hh
  have hne : H ≠ J := by
    intro he
    rw [← he,hh] at hJ
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self h)).ne hJ
  have htop := hH.2 J (lt_of_le_of_ne hle hne)
  have heq := H.index_mul_card
  rw [htop,Subgroup.card_top] at hJ
  rw [hJ,hh,pow_succ,Nat.mul_comm (p^h) p] at heq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) heq

theorem q34 {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hc : Nat.card G = 2^m) :
    Subgroup.closure (Set.range (fun z : G => z*z)) ≤ frattini G := by
  simp only [frattini,Order.radical,le_iInf_iff]
  intro H hH
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (q27 hc H hH) z

end Erdos1160Growth.LowerTriangularUpper

end

/- FrattiniCount -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory

theorem q28 {G : Type*} [Group G] [Finite G] {m : ℕ}
    (h : Nat.card G = 2^m) : frattini G = q2 G :=
  le_antisymm q26 (q34 h)
end Erdos1160Growth.LowerTriangularUpper

end

/- JointOrbit -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory
variable {d s : ℕ}

def q3 (B : V d →+ V d →+ V s) : OrbitUp.Q d s :=
  LinearMap.BilinMap.toQuadraticMap
    (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)

def q99 (g : OrbitUp.Change d s) (B : V d →+ V d →+ V s) : V d →+ V d →+ V s where
  toFun x := g.2.toAddMonoidHom.comp ((B (g.1.symm x)).comp g.1.symm.toAddMonoidHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def q108 (g : OrbitUp.Change d s) (B : V d →+ V d →+ V s) :
    BilinearExtension B ≃* BilinearExtension (q99 g B) where
  toFun x := ⟨g.1 x.base, g.2 x.fiber⟩
  invFun x := ⟨g.1.symm x.base, g.2.symm x.fiber⟩
  left_inv _ := by apply BilinearExtension.ext <;> simp
  right_inv _ := by apply BilinearExtension.ext <;> simp
  map_mul' x y := by
    apply BilinearExtension.ext
    · exact map_add _ _ _
    · change g.2 (x.fiber+y.fiber+B x.base y.base) =
        g.2 x.fiber + g.2 y.fiber + g.2 (B (g.1.symm (g.1 x.base)) (g.1.symm (g.1 y.base)))
      simp

lemma q35 {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    q10 B + q8 B = q10 C + q8 C := by
  funext l
  rcases l with ⟨i,j⟩ | i
  · let k : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hk : k < i := j.isLt
    change B (bit i) (bit k) + (if i = k then 0 else B (bit k) (bit i)) =
      C (bit i) (bit k) + (if i = k then 0 else C (bit k) (bit i))
    simp only [if_neg (ne_of_gt hk)]
    have H := h (bit i + bit k)
    simp only [map_add,AddMonoidHom.add_apply] at H
    rw [h (bit i),h (bit k)] at H
    apply add_left_cancel (a := C (bit i) (bit i) + C (bit k) (bit k))
    convert H using 1 <;> abel
  · change B (bit i) (bit i) + (if i=i then 0 else _) =
      C (bit i) (bit i) + (if i=i then 0 else _)
    simpa using h (bit i)

noncomputable def q76 {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    BilinearExtension B ≃* BilinearExtension C := by
  have he := q35 h
  let e := q19 B
  rw [he] at e
  exact e.trans (q19 C).symm
end Erdos1160Growth.LowerTriangularUpper

end

/- FrattiniOrder -/
section

namespace Erdos1160Growth.LowerTriangularUpper

open CategoryTheory
end Erdos1160Growth.LowerTriangularUpper

end

/- CentralFrattiniUpper -/
section

namespace Erdos1160Growth.LowerTriangularUpper
end Erdos1160Growth.LowerTriangularUpper

end

namespace OrbitUp
end OrbitUp

namespace Erdos1160Growth.LowerTriangularUpper
end Erdos1160Growth.LowerTriangularUpper


/- AutInjection: automorphisms of a bilinear extension with full diagonal embed into
the stabilizer of the diagonal quadratic map times d fiber values. -/
section

namespace MomentRoot

open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper

variable {d s : ℕ}

/-- The diagonal values of B span the fiber. -/
def q4 (B : V d →+ V d →+ V s) : Prop :=
  Submodule.span (ZMod 2) (Set.range fun u => B u u) = ⊤

section
variable {B : V d →+ V d →+ V s}

lemma q112 (u : V d) : (⟨u,0⟩ : BilinearExtension B) * ⟨u,0⟩ = ⟨0, B u u⟩ := by
  apply BilinearExtension.ext
  · exact q5 u
  · simp

lemma q91 (w w' : V s) :
    (⟨0,w⟩ : BilinearExtension B) * ⟨0,w'⟩ = ⟨0, w+w'⟩ := by
  apply BilinearExtension.ext <;> simp

lemma q77 (x : V d) (w : V s) :
    (⟨x,w⟩ : BilinearExtension B) = ⟨x,0⟩ * ⟨0,w⟩ := by
  apply BilinearExtension.ext <;> simp

lemma q100 (x y : V d) :
    (⟨x,0⟩ : BilinearExtension B) * ⟨y,0⟩ = ⟨x+y,0⟩ * ⟨0, B x y⟩ := by
  apply BilinearExtension.ext <;> simp

lemma q42 : (1 : BilinearExtension B) = ⟨0,0⟩ := rfl

theorem q37 (hB : q4 B) (α : BilinearExtension B →* BilinearExtension B)
    (w : V s) : (α ⟨0,w⟩).base = 0 := by
  have hw : w ∈ Submodule.span (ZMod 2) (Set.range fun u => B u u) := by
    rw [hB]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [← q112, map_mul, BilinearExtension.mul_base]
    exact q5 _
  | zero =>
    rw [← q42, map_one]; rfl
  | add x y _ _ hx hy =>
    rw [← q91, map_mul, BilinearExtension.mul_base, hx, hy, add_zero]
  | smul c x _ hx =>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl
    · rw [zero_smul, ← q42, map_one]; rfl
    · rwa [one_smul]

/-- Induced map on the base. -/
def q58 (hB : q4 B) (α : BilinearExtension B →* BilinearExtension B) :
    V d →+ V d where
  toFun x := (α ⟨x,0⟩).base
  map_zero' := by
    change (α ⟨0,0⟩).base = 0
    rw [← q42, map_one]; rfl
  map_add' x y := by
    have h := congrArg (fun z => (α z).base) (q100 (B := B) x y)
    simp only [map_mul, BilinearExtension.mul_base, q37 hB, add_zero] at h
    exact h.symm

/-- Induced map on the fiber. -/
def q63 (hB : q4 B) (α : BilinearExtension B →* BilinearExtension B) :
    V s →+ V s where
  toFun w := (α ⟨0,w⟩).fiber
  map_zero' := by
    change (α ⟨0,0⟩).fiber = 0
    rw [← q42, map_one]; rfl
  map_add' w w' := by
    have h := congrArg (fun z => (α z).fiber) (q91 (B := B) w w')
    simp only [map_mul, BilinearExtension.mul_fiber, q37 hB, map_zero,
      AddMonoidHom.zero_apply, add_zero] at h
    exact h.symm

lemma q43 (hB : q4 B) (α : BilinearExtension B →* BilinearExtension B)
    (w : V s) : α ⟨0,w⟩ = ⟨0, q63 hB α w⟩ :=
  BilinearExtension.ext (q37 hB α w) rfl

lemma q78 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) (x : V d) :
    q58 hB α.symm.toMonoidHom (q58 hB α.toMonoidHom x) = x := by
  change (α.symm ⟨(α ⟨x,0⟩).base, 0⟩).base = x
  have h : α ⟨x,0⟩ = ⟨(α ⟨x,0⟩).base, 0⟩ * ⟨0, (α ⟨x,0⟩).fiber⟩ := q77 _ _
  have h2 := congrArg (fun z => (α.symm z).base) h
  simp only [MulEquiv.symm_apply_apply, map_mul, BilinearExtension.mul_base] at h2
  have h3 := q37 hB α.symm.toMonoidHom (α ⟨x,0⟩).fiber
  change (α.symm ⟨0, (α ⟨x,0⟩).fiber⟩).base = 0 at h3
  rw [h3, add_zero] at h2
  exact h2.symm

lemma q92 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) (w : V s) :
    q63 hB α.symm.toMonoidHom (q63 hB α.toMonoidHom w) = w := by
  change (α.symm ⟨0, (α ⟨0,w⟩).fiber⟩).fiber = w
  have h := q43 hB α.toMonoidHom w
  change α ⟨0,w⟩ = ⟨0, (α ⟨0,w⟩).fiber⟩ at h
  rw [← h, MulEquiv.symm_apply_apply]

/-- Linear base map of an automorphism. -/
def q9 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) :
    V d ≃ₗ[ZMod 2] V d :=
  { (q58 hB α.toMonoidHom).toZModLinearMap 2 with
    invFun := q58 hB α.symm.toMonoidHom
    left_inv := q78 hB α
    right_inv := by
      intro x
      have := q78 hB α.symm x
      simpa using this }

/-- Linear fiber map of an automorphism. -/
def q7 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) :
    V s ≃ₗ[ZMod 2] V s :=
  { (q63 hB α.toMonoidHom).toZModLinearMap 2 with
    invFun := q63 hB α.symm.toMonoidHom
    left_inv := q92 hB α
    right_inv := by
      intro w
      have := q92 hB α.symm w
      simpa using this }

lemma q54 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B)
    (x : V d) : q9 hB α x = (α ⟨x,0⟩).base := rfl

lemma q64 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B)
    (w : V s) : q7 hB α w = (α ⟨0,w⟩).fiber := rfl

lemma q15 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B)
    (y : V d) : q7 hB α (B y y) = B (q9 hB α y) (q9 hB α y) := by
  rw [q64, q54, ← q112, map_mul, BilinearExtension.mul_fiber]
  rw [q5, zero_add]

lemma q16 (x : V d) : q3 B x = B x x := rfl

theorem q69 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) :
    ((q9 hB α, q7 hB α) : OrbitUp.Change d s) ∈
      MulAction.stabilizer (OrbitUp.Change d s) (q3 B) := by
  rw [MulAction.mem_stabilizer_iff]
  apply QuadraticMap.ext
  intro x
  change q7 hB α (q3 B ((q9 hB α).symm x)) = q3 B x
  rw [q16, q16, q15, LinearEquiv.apply_symm_apply]

/-- The code of an automorphism. -/
def q38 (hB : q4 B) (α : BilinearExtension B ≃* BilinearExtension B) :
    MulAction.stabilizer (OrbitUp.Change d s) (q3 B) × (Fin d → V s) :=
  (⟨(q9 hB α, q7 hB α), q69 hB α⟩,
    fun i => (α ⟨Pi.single i 1, 0⟩).fiber)

lemma q65 (hB : q4 B) (α β : BilinearExtension B ≃* BilinearExtension B)
    (h : ∀ x, q9 hB α x = q9 hB β x) (w : V s) :
    q7 hB α w = q7 hB β w := by
  have he : (q7 hB α).toLinearMap = (q7 hB β).toLinearMap := by
    apply LinearMap.ext_on_range hB
    intro y
    change q7 hB α (B y y) = q7 hB β (B y y)
    rw [q15, q15, h]
  exact LinearMap.congr_fun he w

theorem q39 (hB : q4 B) : Function.Injective (q38 hB) := by
  intro α β hab
  have h1 := congrArg (fun p => (p.1.val.1 : V d ≃ₗ[ZMod 2] V d)) hab
  have h2 := congrArg Prod.snd hab
  simp only [q38] at h1 h2
  have hbase (x : V d) : q9 hB α x = q9 hB β x := by rw [h1]
  have hfib (w : V s) : α ⟨0,w⟩ = β ⟨0,w⟩ := by
    have ha := q43 hB α.toMonoidHom w
    have hb := q43 hB β.toMonoidHom w
    change α ⟨0,w⟩ = ⟨0, q7 hB α w⟩ at ha
    change β ⟨0,w⟩ = ⟨0, q7 hB β w⟩ at hb
    rw [ha, hb, q65 hB α β hbase]
  have hpt : ∀ x : V d, α ⟨x,0⟩ = β ⟨x,0⟩ := by
    intro x
    induction x using Pi.single_induction with
    | zero =>
      rw [← q42, map_one, map_one]
    | add x y hx hy =>
      have e : (⟨x+y,0⟩ : BilinearExtension B) = (⟨x,0⟩ * ⟨y,0⟩) * (⟨0, B x y⟩)⁻¹ := by
        rw [q100, mul_inv_cancel_right]
      rw [e, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy, hfib]
    | single i c =>
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl
      · rw [Pi.single_zero, ← q42, map_one, map_one]
      · apply BilinearExtension.ext
        · exact hbase _
        · exact congrFun h2 i
  apply MulEquiv.ext
  intro z
  rw [show z = (⟨z.base, z.fiber⟩ : BilinearExtension B) from rfl, q77, map_mul, map_mul,
    hpt, hfib]
end

end MomentRoot

end

/- OrbitMoment: orbit-stabilizer injection for full quadratic maps and the
count of stabilizer tuples. -/
section

namespace MomentRoot

open OrbitUp

variable {d s : ℕ}

/-- A quadratic map whose values span the target. -/
def Full (q : Q d s) : Prop := Submodule.span (ZMod 2) (Set.range q) = ⊤

lemma q31 (g : Change d s) (q : Q d s) (x : V d) :
    (g • q) x = g.2 (q (g.1.symm x)) := rfl

lemma q44 {q : Q d s} (hq : Full q) (g : Change d s) : Full (g • q) := by
  unfold Full at *
  have hr : Set.range (g • q) = (g.2.toLinearMap) '' Set.range q := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨q (g.1.symm x), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨g.1 x, ?_⟩
      rw [q31, LinearEquiv.symm_apply_apply]
      rfl
  rw [hr, Submodule.span_image, hq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr g.2.surjective

lemma q50 (a : L d) (b : L s) (q : Q d s) :
    ((a, b) : Change d s) • q = q ↔ ∀ y, b (q y) = q (a y) := by
  constructor
  · intro h y
    have := congrArg (fun r : Q d s => r (a y)) h
    simpa [q31] using this
  · intro h
    apply QuadraticMap.ext
    intro x
    rw [q31]
    change b (q (a.symm x)) = q x
    rw [h, LinearEquiv.apply_symm_apply]

lemma q51 {q : Q d s} (hq : Full q) {m m' : Change d s} (hm : m • q = q)
    (hm' : m' • q = q) (h : m.1 = m'.1) : m = m' := by
  obtain ⟨a, b⟩ := m
  obtain ⟨a', b'⟩ := m'
  change a = a' at h
  subst h
  rw [q50] at hm hm'
  have hb : b.toLinearMap = b'.toLinearMap := by
    apply LinearMap.ext_on_range hq
    intro y
    change b (q y) = b' (q y)
    rw [hm, hm']
  rw [LinearEquiv.toLinearMap_injective hb]

lemma q45 (q : Q d s) :
    ∃ g : Change d s, g • (Quotient.mk _ q : Classes d s).out = q := by
  have h : (Quotient.mk _ q : Classes d s).out ∈ MulAction.orbit (Change d s) q :=
    MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel (Change d s) (Q d s)) q)
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

lemma q32 (O : Classes d s) (g : Change d s) :
    (Quotient.mk _ (g • O.out) : Classes d s) = O := by
  have h : (Quotient.mk _ (g • O.out) : Classes d s) = Quotient.mk _ O.out :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
  rw [h, Quotient.out_eq]

noncomputable def g0 (q : Q d s) : Change d s := Classical.choose (q45 q)

lemma q109 (q : Q d s) : g0 q • (Quotient.mk _ q : Classes d s).out = q :=
  Classical.choose_spec (q45 q)

/-- Orbit codes: an orbit with full representative, t stabilizer elements of the
representative and t fiber tuples. -/
abbrev W (d s t : ℕ) :=
  {p : Classes d s × (Fin t → Change d s × (Fin d → V s)) //
    Full p.1.out ∧ ∀ i, (p.2 i).1 • p.1.out = p.1.out}

/-- Pairs of a tuple of input changes and a full quadratic map they all preserve up to an
output change. -/
abbrev Y (d s t : ℕ) :=
  {p : (Fin (t+1) → L d) × Q d s //
    Full p.2 ∧ ∀ i, ∃ b : L s, ((p.1 i, b) : Change d s) • p.2 = p.2}

lemma q46 {q : Q d s} {g h : Change d s} (hh : h • q = q) :
    (g * h * g⁻¹) • (g • q) = g • q := by
  rw [mul_smul, mul_smul, inv_smul_smul, hh]

lemma q114 (O : Classes d s) (g : Change d s) : g0 (g • O.out) • O.out = g • O.out := by
  have h := q109 (g • O.out)
  rw [q32 O g] at h
  exact h

lemma q84 (O : Classes d s) (g : Change d s) :
    (g * (g0 (g • O.out))⁻¹) • (g • O.out) = g • O.out := by
  rw [mul_smul, inv_smul_eq_iff.mpr (q114 O g).symm]

noncomputable def encW (t : ℕ) (x : W d s t × Change d s) : Y d s t × (Fin t → Fin d → V s) :=
  (⟨(Fin.cons (x.2 * (g0 (x.2 • x.1.1.1.out))⁻¹).1
      (fun i => (x.2 * (x.1.1.2 i).1 * x.2⁻¹).1), x.2 • x.1.1.1.out),
    q44 x.1.2.1 x.2, by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨(x.2 * (g0 (x.2 • x.1.1.1.out))⁻¹).2, ?_⟩
        exact q84 x.1.1.1 x.2
      · refine ⟨(x.2 * (x.1.1.2 j).1 * x.2⁻¹).2, ?_⟩
        exact q46 (x.1.2.2 j)⟩,
   fun i => (x.1.1.2 i).2)

theorem q66 (t : ℕ) : Function.Injective (encW (d := d) (s := s) t) := by
  rintro ⟨⟨⟨O, tup⟩, hO⟩, g⟩ ⟨⟨⟨O', tup'⟩, hO'⟩, g'⟩ he
  simp only [encW, Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨⟨hcons, hq⟩, hphi⟩ := he
  have hOO : O = O' := by
    rw [← q32 O g, ← q32 O' g', hq]
  subst hOO
  have hfull : Full (g • O.out) := q44 hO.1 g
  have hm := congrFun hcons 0
  simp only [Fin.cons_zero] at hm
  have hmm : g * (g0 (g • O.out))⁻¹ = g' * (g0 (g' • O.out))⁻¹ := by
    apply q51 hfull (q84 O g)
    · rw [hq]; exact q84 O g'
    · exact hm
  rw [hq] at hmm
  have hgg : g = g' := mul_right_cancel hmm
  subst hgg
  have htup : tup = tup' := by
    funext i
    have hi := congrFun hcons i.succ
    simp only [Fin.cons_succ] at hi
    have hc : g * (tup i).1 * g⁻¹ = g * (tup' i).1 * g⁻¹ :=
      q51 hfull (q46 (hO.2 i)) (q46 (hO'.2 i)) hi
    have h1 : (tup i).1 = (tup' i).1 := by simpa using hc
    exact Prod.ext h1 (congrFun hphi i)
  subst htup
  rfl

end MomentRoot

end

/- YCount: counting stabilizer tuples of full quadratic maps. -/
section

namespace MomentRoot

open OrbitUp

variable {d s : ℕ}

theorem q85 (t : ℕ) :
    Nat.card (W d s t) * Nat.card (Change d s) ≤ Nat.card (Y d s t) * 2^(t*(d*s)) := by
  have h := Nat.card_le_card_of_injective _ (q66 (d := d) (s := s) t)
  rw [Nat.card_prod, Nat.card_prod] at h
  simpa [V, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using h

lemma q79 {k k' : ℕ} (h : k ≤ k') : q1 k ≤ q1 k' := by
  have h1 : k*(k-1) ≤ k'*(k'-1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have h2 : k*(k-1)/2 ≤ k'*(k'-1)/2 := Nat.div_le_div_right h1
  dsimp only [q1]
  omega

/-- High-rank incidences. -/
abbrev Z (d s R : ℕ) := Σ (a : {a : L d // R < q0 a}), Σ (b : L s), q21 a.1 b

theorem q93 (R k0 : ℕ) (hk : ∀ a : L d, R < q0 a → ∃ k, M a k ∧ k0 ≤ k) :
    Nat.card (Z d s R) * 2^(s*q1 k0) ≤ 2^(d*d) * 2^(s*s) * 2^(s*q1 d) := by
  classical
  let _ := Fintype.ofFinite (L d)
  let _ := Fintype.ofFinite (L s)
  let _ (a : L d) (b : L s) := Fintype.ofFinite (q21 (s := s) a b)
  have hcard : Nat.card (Z d s R) =
      ∑ a : {a : L d // R < q0 a}, ∑ b : L s, Nat.card (q21 (s := s) a.1 b) := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl (fun a _ => Nat.card_sigma)
  have each (a : {a : L d // R < q0 a}) (b : L s) :
      Nat.card (q21 (s := s) a.1 b) * 2^(s*q1 k0) ≤ 2^(s*q1 d) := by
    obtain ⟨k, hm, hk0⟩ := hk a.1 a.2
    have h := q40 b hm
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left s (q79 hk0)))).trans h
  have hA : Nat.card {a : L d // R < q0 a} ≤ 2^(d*d) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (q59 d)
  rw [hcard, Finset.sum_mul]
  calc
    _ ≤ ∑ _a : {a : L d // R < q0 a}, 2^(s*s) * 2^(s*q1 d) := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ _b : L s, 2^(s*q1 d) := Finset.sum_le_sum (fun b _ => each a b)
        _ = Nat.card (L s) * 2^(s*q1 d) := by simp [Nat.card_eq_fintype_card]
        _ ≤ _ := Nat.mul_le_mul_right _ (q59 s)
    _ = Nat.card {a : L d // R < q0 a} * (2^(s*s) * 2^(s*q1 d)) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ 2^(d*d) * (2^(s*s) * 2^(s*q1 d)) := Nat.mul_le_mul_right _ hA
    _ = _ := by ring

theorem q71 (t R : ℕ) :
    Nat.card (Y d s t) ≤ Nat.card {y : Y d s t // ∀ i, q0 (y.1.1 i) ≤ R} +
      Nat.card {y : Y d s t // ¬ ∀ i, q0 (y.1.1 i) ≤ R} := by
  classical
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl (fun y : Y d s t => ∀ i, q0 (y.1.1 i) ≤ R))).ge

theorem q86 (t R : ℕ) :
    Nat.card {y : Y d s t // ∀ i, q0 (y.1.1 i) ≤ R} ≤
      2^(2*d*R*(t+1)) * 2^(s*q1 d) := by
  let f (y : {y : Y d s t // ∀ i, q0 (y.1.1 i) ≤ R}) :
      (Fin (t+1) → {a : L d // q0 a ≤ R}) × Q d s :=
    (fun i => ⟨y.1.1.1 i, y.2 i⟩, y.1.1.2)
  have hf : Function.Injective f := by
    intro y z h
    simp only [f, Prod.mk.injEq] at h
    apply Subtype.ext; apply Subtype.ext
    apply Prod.ext _ h.2
    funext i
    exact congrArg Subtype.val (congrFun h.1 i)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, q13] at h
  apply h.trans
  apply Nat.mul_le_mul_right
  rw [pow_mul]
  exact Nat.pow_le_pow_left (q20 d R) _

theorem q80 (t R k0 : ℕ) (hk : ∀ a : L d, R < q0 a → ∃ k, M a k ∧ k0 ≤ k) :
    Nat.card {y : Y d s t // ¬ ∀ i, q0 (y.1.1 i) ≤ R} * 2^(s*q1 k0) ≤
      2^((t+1)*(d*d)) * (2^(d*d) * 2^(s*s) * 2^(s*q1 d)) := by
  classical
  have pick (y : {y : Y d s t // ¬ ∀ i, q0 (y.1.1 i) ≤ R}) :
      ∃ i, R < q0 (y.1.1.1 i) := by
    obtain ⟨i, hi⟩ := not_forall.mp y.2
    exact ⟨i, Nat.lt_of_not_le hi⟩
  let f (y : {y : Y d s t // ¬ ∀ i, q0 (y.1.1 i) ≤ R}) :
      (Fin (t+1) → L d) × Z d s R :=
    let i := Classical.choose (pick y)
    let hb := y.1.2.2 i
    let b := Classical.choose hb
    (y.1.1.1, ⟨⟨y.1.1.1 i, Classical.choose_spec (pick y)⟩, b,
      ⟨y.1.1.2, (q50 _ _ _).mp (Classical.choose_spec hb)⟩⟩)
  have hf : Function.Injective f := by
    intro y z h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.2.1) h
    simp only [f] at h1 h2
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext h1 h2
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin] at h
  calc
    _ ≤ Nat.card (L d) ^ (t+1) * Nat.card (Z d s R) * 2^(s*q1 k0) := Nat.mul_le_mul_right _ h
    _ = Nat.card (L d) ^ (t+1) * (Nat.card (Z d s R) * 2^(s*q1 k0)) := by ring
    _ ≤ (2^(d*d))^(t+1) * (2^(d*d) * 2^(s*s) * 2^(s*q1 d)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (q59 d) _) (q93 R k0 hk)
    _ = _ := by rw [← pow_mul, Nat.mul_comm (d*d)]

end MomentRoot

end

/- GroupCode: a group of the family is a bilinear extension whose diagonal is the
chosen representative of its orbit. -/
section

namespace MomentRoot

open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper CategoryTheory
open scoped commutatorElement

variable {d s : ℕ}

theorem q55 (E : Type) [Group E] [Finite E]
    (hc : q2 E ≤ Subgroup.center E) (he : ∀ x : q2 E, x*x = 1)
    (hw : Nat.card (q2 E) = 2^s) (hv : (q2 E).index = 2^d) :
    ∃ S : CentralData E d s, S.SquaresGenerate := by
  let K := q2 E
  have hxq (x : E ⧸ K) : x*x = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_closure ⟨a,rfl⟩
  obtain ⟨h⟩ := q6 he hw
  have hv' : Nat.card (E ⧸ K) = 2^d := by rwa [← Subgroup.index_eq_card]
  obtain ⟨q⟩ := q6 hxq hv'
  let S := q61 K hc h q
  refine ⟨S, ?_⟩
  rintro x ⟨w,rfl⟩
  exact (h.symm w).property

theorem q47 (E : Type) [Group E] (S : CentralData E d s) (hS : S.SquaresGenerate) :
    ∃ B : V d →+ V d →+ V s, q4 B ∧ Nonempty (BilinearExtension B ≃* E) := by
  obtain ⟨σ, B, hπ, hmul⟩ := S.exists_bilinear_section
  refine ⟨B, ?_, ⟨S.sectionEquiv σ B hπ hmul⟩⟩
  have h := S.square_span_top hS
  rw [S.squares_eq_diagonal σ B hπ hmul] at h
  exact h

lemma q29 (B : V d →+ V d →+ V s) : q4 B ↔ Full (q3 B) := by
  unfold q4 Full
  have h : (⇑(q3 B)) = fun u => B u u := funext q16
  rw [h]

lemma q33 (g : OrbitUp.Change d s) (B : V d →+ V d →+ V s) :
    q3 (q99 g B) = g • q3 B := by
  apply QuadraticMap.ext
  intro x
  rfl

theorem q94 (B : V d →+ V d →+ V s) (hB : q4 B) :
    ∃ (O : OrbitUp.Classes d s) (B' : V d →+ V d →+ V s),
      q3 B' = O.out ∧ q4 B' ∧ Nonempty (BilinearExtension B ≃* BilinearExtension B') := by
  obtain ⟨g, hg⟩ := q45 (q3 B)
  refine ⟨Quotient.mk _ (q3 B), q99 g⁻¹ B, ?_, ?_, ⟨q108 g⁻¹ B⟩⟩
  · rw [q33]
    exact (eq_inv_smul_iff.mpr hg).symm
  · apply (q29 _).mpr
    rw [q33]
    exact q44 ((q29 B).mp hB) g⁻¹

/-- Groups of the family are coded by an orbit. -/
theorem q87 (G : Type) [Group G] [Finite G] {b : ℕ} (hcard : Nat.card G = 2^b)
    (hK : Subgroup.closure (Set.range (fun x : (Subgroup.closure (Set.range fun x : G => x*x)) =>
        x.val*x.val) ∪ Set.range (fun z : (Subgroup.closure (Set.range fun x : G => x*x)) × G =>
        ⁅z.1.val,z.2⁆)) = ⊥)
    (hd : Nat.log 2 (frattini G).index = d) :
    ∃ (O : OrbitUp.Classes d (b-d)) (B : V d →+ V d →+ V (b-d)),
      q3 B = O.out ∧ q4 B ∧ Nonempty (G ≃* BilinearExtension B) := by
  have hFsq := q28 hcard
  have hc : q2 G ≤ Subgroup.center G := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have mem := Subgroup.subset_closure (k := Set.range (fun w : q2 G => w.val*w.val) ∪
      Set.range (fun z : q2 G × G => ⁅z.1.val,z.2⁆)) (Or.inr ⟨(⟨x,hx⟩,y),rfl⟩)
    rw [show Subgroup.closure (Set.range (fun w : q2 G => w.val*w.val) ∪
      Set.range (fun z : q2 G × G => ⁅z.1.val,z.2⁆)) = ⊥ from hK] at mem
    exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp mem)).symm
  have he : ∀ x : q2 G, x*x = 1 := by
    intro x
    apply Subtype.ext
    have mem := Subgroup.subset_closure (k := Set.range (fun w : q2 G => w.val*w.val) ∪
      Set.range (fun z : q2 G × G => ⁅z.1.val,z.2⁆)) (Or.inl ⟨x,rfl⟩)
    rw [show Subgroup.closure (Set.range (fun w : q2 G => w.val*w.val) ∪
      Set.range (fun z : q2 G × G => ⁅z.1.val,z.2⁆)) = ⊥ from hK] at mem
    exact Subgroup.mem_bot.mp mem
  have hi := (frattini G).index_mul_card
  rw [hcard] at hi
  obtain ⟨d',hd₁,hd'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show (frattini G).index ∣ 2^b from ⟨_,hi.symm⟩)
  obtain ⟨s',_,hs'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card (frattini G) ∣ 2^b from (dvd_mul_left _ _).trans (dvd_of_eq hi))
  rw [hd',hs',←pow_add] at hi
  have hds : d'+s'=b := Nat.pow_right_injective (by decide : 1<2) hi
  have hdd : d' = d := by
    rw [← hd, hd', Nat.log_pow (by decide)]
  subst hdd
  have hsd : b-d' = s' := by omega
  rw [hFsq] at hd' hs'
  obtain ⟨S, hS⟩ := q55 (d := d') (s := b-d') G hc he (by rw [hsd]; exact hs') hd'
  obtain ⟨B, hB, ⟨e⟩⟩ := q47 G S hS
  obtain ⟨O, B', hO, hB', ⟨e'⟩⟩ := q94 B hB
  exact ⟨O, B', hO, hB', ⟨e.symm.trans e'⟩⟩

/-- Two extensions with the same diagonal are isomorphic. -/
noncomputable def q95 {B C : V d →+ V d →+ V s} (h : q3 B = q3 C) :
    BilinearExtension B ≃* BilinearExtension C :=
  q76 (fun x => congrArg (fun q : OrbitUp.Q d s => q x) h)

end MomentRoot

end

/- WBound: the per-dimension bound for orbit codes. -/
section

namespace MomentRoot

open OrbitUp

theorem q110 (t d s R k0 E : ℕ)
    (hk : ∀ a : L d, R < q0 a → ∃ k, M a k ∧ k0 ≤ k)
    (hE : (t+1)*(d*d) + d*d + s*s ≤ s*q1 k0 + E) :
    Nat.card (W d s t) * 2^(d*(d-1)+s*(s-1)) ≤
      2^(t*(d*s) + 2*d*R*(t+1) + s*q1 d + 1 + E) := by
  have hH : 2^(d*(d-1)+s*(s-1)) ≤ Nat.card (Change d s) := by
    rw [Nat.pow_add, Nat.card_prod]
    exact Nat.mul_le_mul (q73 d) (q73 s)
  have hW := q85 (d := d) (s := s) t
  have hY := q71 (d := d) (s := s) t R
  have hlow := q86 (d := d) (s := s) t R
  have hhigh := q80 (d := d) (s := s) t R k0 hk
  set P := 2^(s*q1 k0) with hP
  have hPpos : 0 < P := Nat.two_pow_pos _
  set yl := Nat.card {y : Y d s t // ∀ i, q0 (y.1.1 i) ≤ R}
  set yh := Nat.card {y : Y d s t // ¬ ∀ i, q0 (y.1.1 i) ≤ R}
  have hhigh' : yh * P ≤ 2^(2*d*R*(t+1) + s*q1 d + E) * P := by
    apply hhigh.trans
    rw [hP, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    generalize 2*d*R*(t+1) = X
    generalize s*q1 k0 = Y at hE ⊢
    generalize s*q1 d = Z
    generalize (t+1)*(d*d) = A at hE ⊢
    generalize d*d = B at hE ⊢
    generalize s*s = C at hE ⊢
    omega
  have hhigh2 : yh ≤ 2^(2*d*R*(t+1) + s*q1 d + E) := Nat.le_of_mul_le_mul_right hhigh' hPpos
  have hlow2 : yl ≤ 2^(2*d*R*(t+1) + s*q1 d + E) := by
    apply hlow.trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hYb : Nat.card (Y d s t) ≤ 2^(2*d*R*(t+1) + s*q1 d + E + 1) := by
    rw [pow_succ]
    omega
  calc
    _ ≤ Nat.card (W d s t) * Nat.card (Change d s) := Nat.mul_le_mul_left _ hH
    _ ≤ Nat.card (Y d s t) * 2^(t*(d*s)) := hW
    _ ≤ 2^(2*d*R*(t+1) + s*q1 d + E + 1) * 2^(t*(d*s)) := Nat.mul_le_mul_right _ hYb
    _ = _ := by rw [← pow_add]; congr 1; ring

end MomentRoot

end

/- Poly: the exponent inequalities on the rank strip. -/
section

namespace MomentRoot

open OrbitUp

theorem q88 (t d s R : ℕ) (h1 : 2000*s ≤ 1002*d) (h2 : 998*d ≤ 2000*s)
    (hR : 8*(t+1)*R ≤ d) :
    27*((d+s) + (t*(d*s) + 2*d*R*(t+1) + s*q1 d + 1)) + 8*(d+s)^2 ≤
      2*(d+s)^3 + 6*t*(d+s)^2 + (100*(t+3)^2)*((d+s)+1) + 27*(d*(d-1)+s*(s-1)) := by
  have hsl := q49 d
  have hq1 : d*(d-1) + d = d^2 := by
    cases d with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  have hq2 : s*(s-1) + s = s^2 := by
    cases s with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  have hsP : 2*(s*q1 d) = s*d^2 + s*d := by rw [mul_left_comm, hsl]; ring
  have hRd : 8*(d*R*(t+1)) ≤ d*d := by
    have := Nat.mul_le_mul_left d hR
    nlinarith only [this]
  generalize q1 d = P at *
  generalize d*(d-1) = Q1 at *
  generalize s*(s-1) = Q2 at *
  qify at *
  have hx1 : (0:ℚ) ≤ (s:ℚ) + 4*((d:ℚ)-2*s) := by linarith
  have hx2 : (0:ℚ) ≤ (s:ℚ) + 250*((d:ℚ)-2*s) := by linarith
  have hs : (0:ℚ) ≤ s := by positivity
  have ht : (0:ℚ) ≤ t := by positivity
  have hd : (0:ℚ) ≤ d := by positivity
  nlinarith [mul_nonneg hs (sq_nonneg (16*((d:ℚ)-2*s) + 18*t + 39)),
    mul_nonneg (sq_nonneg ((d:ℚ)-2*s)) hx1,
    mul_nonneg hx2 (by positivity : (0:ℚ) ≤ 200*t^2 + 1200*t + 1692),
    mul_nonneg hs (sq_nonneg (t:ℚ)), mul_nonneg hs ht, sq_nonneg (s:ℚ),
    mul_nonneg (sq_nonneg ((d:ℚ)-2*s)) ht, sq_nonneg ((d:ℚ)-2*s), sq_nonneg (t:ℚ)]

theorem q101 (t d s R k0 : ℕ) (h1 : 2000*s ≤ 1002*d) (h2 : 998*d ≤ 2000*s)
    (hR : d < 8*(t+1)*(R+1)) (hk0 : R ≤ 2*k0+2) (hb : 40000*(t+2)^3 ≤ d+s) :
    (t+1)*(d*d) + d*d + s*s ≤ s*q1 k0 := by
  have hsl := q49 k0
  set T := t+2 with hT
  set m := k0+2 with hm
  have hT2 : 2 ≤ T := by omega
  have hdm : d < 16*T*m := by
    have : 8*(t+1)*(R+1) ≤ 16*T*m := by
      have h3 : R+1 ≤ 2*m := by omega
      have h4 : 8*(t+1) ≤ 8*T := by omega
      calc 8*(t+1)*(R+1) ≤ 8*T*(2*m) := Nat.mul_le_mul h4 h3
        _ = 16*T*m := by ring
    omega
  have hs3 : 13300*T^3 ≤ s := by
    have : 3005*s ≥ 1000*(d+s) := by omega
    nlinarith only [this, hb]
  have hsd : 1996*s ≤ 1000*d := by omega
  have hm1 : 1600*T^2 ≤ m := by
    have e1 : 1996*(13300*T^3) ≤ 1000*(16*T*m) := by nlinarith only [hs3, hsd, hdm]
    have hTpos : 0 < T := by omega
    nlinarith only [e1, hTpos]
  have hk : 2*k0 ≥ m := by
    have : 16 ≤ m := by nlinarith only [hm1, hT2]
    omega
  -- 4*k0^2 ≥ m^2 ≥ 40*T*s
  have hsm : 1000*s < 8020*T*m := by nlinarith only [hsd, hdm]
  have hk2 : m*m ≤ 4*(k0*k0) := by nlinarith only [hk]
  have hmm : 40*T*s*1000 ≤ m*m*1000 := by
    have : 40*T*(1000*s) ≤ 40*T*(8020*T*m) := Nat.mul_le_mul_left _ hsm.le
    have h5 : 40*T*(8020*T*m) ≤ m*(1000*m) := by
      have : 320800*T^2 ≤ 1000*m := by nlinarith only [hm1]
      nlinarith only [this]
    nlinarith only [this, h5]
  have hmm' : 40*T*s ≤ m*m := by omega
  have hd2 : 1000*d ≤ 2005*s := by omega
  have hdd : 1000000*(d*d) ≤ 2005*2005*(s*s) := by nlinarith only [hd2]
  -- (t+1) d^2 + d^2 + s^2 = T d^2 + s^2 ≤ 5 T s^2
  have hlhs : (t+1)*(d*d) + d*d + s*s ≤ 5*T*(s*s) := by
    have e : (t+1)*(d*d) + d*d = T*(d*d) := by rw [hT]; ring
    rw [e]
    nlinarith only [hdd, hT2]
  -- s*q1 k0 ≥ s*k0^2/2 ≥ s*m^2/8 ≥ 5*T*s^2
  have hrhs : 5*T*(s*s)*8 ≤ s*(2*q1 k0)*4 := by
    rw [hsl]
    have : 40*T*s*s ≤ m*m*s := Nat.mul_le_mul_right s hmm'
    nlinarith only [this, hk2]
  nlinarith only [hlhs, hrhs]

theorem q89 (t d s : ℕ) (hb : d+s < 40000*(t+2)^3) :
    27*((t+1)*(d*d) + d*d + s*s) ≤ (27*(t+2)*(40000*(t+2)^3))*((d+s)+1) := by
  have e1 : (t+1)*(d*d) + d*d + s*s ≤ (t+2)*((d+s)*(d+s)) := by
    nlinarith [Nat.zero_le (t*(s*s)), Nat.zero_le ((t+2)*(d*s))]
  have e2 : (d+s)*(d+s) ≤ (40000*(t+2)^3)*((d+s)+1) := by
    have := Nat.mul_le_mul hb.le (Nat.le_succ (d+s))
    nlinarith only [this]
  have e3 := Nat.mul_le_mul_left (t+2) e2
  nlinarith only [e1, e3]

end MomentRoot

end

/- Assembly: coding the family and the final estimate. -/
section

namespace MomentRoot

open OrbitUp Erdos1160Growth Erdos1160Growth.LowerTriangularUpper CategoryTheory
open scoped commutatorElement

/-- The automorphism tuples of a coded group inject into orbit codes over its orbit. -/
theorem q56 {b d t : ℕ} (G : FiniteGrp.{0}) (hcard : Nat.card G = 2^b)
    (hK : Subgroup.closure (Set.range (fun x : (Subgroup.closure (Set.range fun x : G => x*x)) =>
        x.val*x.val) ∪ Set.range (fun z : (Subgroup.closure (Set.range fun x : G => x*x)) × G =>
        ⁅z.1.val,z.2⁆)) = ⊥)
    (hd : Nat.log 2 (frattini G).index = d) :
    ∃ (O : Classes d (b-d)) (f : (Fin t → (G ≃* G)) → W d (b-d) t),
      Function.Injective f ∧ (∀ α, (f α).1.1 = O) ∧
      ∃ B : LowerTriangularUpper.V d →+ LowerTriangularUpper.V d →+ LowerTriangularUpper.V (b-d), q3 B = O.out ∧ Nonempty (G ≃* BilinearExtension B) := by
  obtain ⟨O, B, hO, hB, ⟨e⟩⟩ := q87 G hcard hK hd
  let conj (α : G ≃* G) : BilinearExtension B ≃* BilinearExtension B := e.symm.trans (α.trans e)
  have conj_inj : Function.Injective conj := by
    intro α β h
    ext g
    have := congrArg (fun γ : BilinearExtension B ≃* BilinearExtension B => γ (e g)) h
    simpa [conj] using this
  let f (α : Fin t → (G ≃* G)) : W d (b-d) t :=
    ⟨(O, fun i => ((q38 hB (conj (α i))).1.val, (q38 hB (conj (α i))).2)),
      by
        refine ⟨?_, fun i => ?_⟩
        · rw [← hO]; exact (q29 B).mp hB
        · rw [← hO]
          exact MulAction.mem_stabilizer_iff.mp (q38 hB (conj (α i))).1.property⟩
  refine ⟨O, f, ?_, fun α => rfl, B, hO, ⟨e⟩⟩
  intro α β h
  funext i
  apply conj_inj
  apply q39 hB
  have h2 := congrFun (congrArg (fun w : W d (b-d) t => w.1.2) h) i
  simp only [f, Prod.mk.injEq] at h2
  exact Prod.ext (Subtype.ext h2.1) h2.2

lemma q57 {b : ℕ}
    {x y : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^b})}
    (e : (x.property.choose : FiniteGrp.{0}) ≃* (y.property.choose : FiniteGrp.{0})) : x = y := by
  apply Subtype.ext
  rw [← x.property.choose_spec.2, ← y.property.choose_spec.2]
  exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := (x.property.choose).toGrp) (Y := (y.property.choose).toGrp) e)⟩

end MomentRoot

end

/- Main: the moment estimate for the central strip roots. -/
section

namespace MomentRoot

open OrbitUp Erdos1160Growth Erdos1160Growth.LowerTriangularUpper CategoryTheory
open scoped commutatorElement

theorem main_moment (t : ℕ) : ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(8*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1)) := by
  classical
  refine ⟨100*(t+3)^2 + 27*(t+2)*(40000*(t+2)^3), fun b => ?_⟩
  intro X U
  let G (x : X) : FiniteGrp.{0} := x.property.choose
  let dd (x : X) : ℕ := Nat.log 2 (frattini (G x)).index
  let strip (d : ℕ) : Prop := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
  let KK (x : X) := Subgroup.closure
    (Set.range (fun y : (Subgroup.closure (Set.range fun z : G x => z*z)) => y.val*y.val) ∪
      Set.range (fun z : (Subgroup.closure (Set.range fun z : G x => z*z)) × G x => ⁅z.1.val,z.2⁆))
  let P (u : U) : Prop := strip (dd u.1) ∧ KK u.1 = ⊥
  change Nat.card {u : U // P u}^27 * 2^(8*b^2) ≤
    2^(2*b^3+6*t*b^2+(100*(t+3)^2 + 27*(t+2)*(40000*(t+2)^3))*(b+1))
  haveI : Finite X :=
    (OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.classes_finite (2^b)).to_subtype
  haveI (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  have hle (u : {u : U // P u}) : dd u.1.1 < b+1 := by
    have h := u.2.1
    change 1000*(2*b-3*dd u.1.1) ≤ 2*dd u.1.1 ∧ 1000*(3*dd u.1.1-2*b) ≤ 2*dd u.1.1 at h
    omega
  let D (u : {u : U // P u}) : Fin (b+1) := ⟨dd u.1.1, hle u⟩
  let g (y : Fin (b+1)) : ℕ := if strip y.val then Nat.card (W y.val (b - y.val) t) else 0
  have hfib (y : Fin (b+1)) : Nat.card {v // D v = y} ≤ g y := by
    by_cases hs : strip y.val
    · have hg : g y = Nat.card (W y.val (b - y.val) t) := if_pos hs
      rw [hg]
      have hex (v : {v // D v = y}) := q56 (t := t) (b := b) (d := y.val)
        (G v.1.1.1) v.1.1.1.property.choose_spec.1 v.1.2.2 (congrArg Fin.val v.2)
      let F (v : {v // D v = y}) : W y.val (b - y.val) t :=
        Classical.choose (Classical.choose_spec (hex v)) v.1.1.2
      have hF : Function.Injective F := by
        intro v w h
        rcases v with ⟨⟨⟨x, α⟩, hP⟩, hD⟩
        rcases w with ⟨⟨⟨x', α'⟩, hP'⟩, hD'⟩
        obtain ⟨inj1, hO1, B1, hB1, ⟨e1⟩⟩ :=
          Classical.choose_spec (Classical.choose_spec (hex ⟨⟨⟨x, α⟩, hP⟩, hD⟩))
        obtain ⟨inj2, hO2, B2, hB2, ⟨e2⟩⟩ :=
          Classical.choose_spec (Classical.choose_spec (hex ⟨⟨⟨x', α'⟩, hP'⟩, hD'⟩))
        have hO := (hO1 α).symm.trans ((congrArg (fun w : W y.val (b - y.val) t => w.1.1) h).trans
          (hO2 α'))
        have hdiag : q3 B1 = q3 B2 := by rw [hB1, hB2, hO]
        have hx : x = x' := q57 (e1.trans ((q95 hdiag).trans e2.symm))
        subst hx
        have hα : α = α' := inj1 h
        subst hα
        rfl
      exact Nat.card_le_card_of_injective F hF
    · have hg : g y = 0 := if_neg hs
      rw [hg]
      have : IsEmpty {v // D v = y} := ⟨fun v => hs (by
        have h := v.1.2.1
        have hv : dd v.1.1.1 = y.val := congrArg Fin.val v.2
        rw [← hv]; exact h)⟩
      simp
  have hsum : Nat.card {u : U // P u} = ∑ y : Fin (b+1), Nat.card {v // D v = y} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv D).symm
  obtain ⟨y0, -, hy0⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  have hN : Nat.card {u : U // P u} ≤ (b+1) * g y0 := by
    rw [hsum]
    calc
      _ ≤ ∑ y : Fin (b+1), g y := Finset.sum_le_sum (fun y _ => hfib y)
      _ ≤ ∑ _y : Fin (b+1), g y0 := Finset.sum_le_sum (fun y _ => hy0 y (Finset.mem_univ _))
      _ = _ := by simp
  by_cases hs : strip y0.val
  · have hdb : y0.val ≤ b := Nat.lt_succ_iff.mp y0.isLt
    obtain ⟨d, hd⟩ : ∃ d, d = y0.val := ⟨_, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s, s = b - d := ⟨_, rfl⟩
    have hbds : d + s = b := by omega
    have hg : g y0 = Nat.card (W d s t) := by
      rw [show g y0 = Nat.card (W y0.val (b - y0.val) t) from if_pos hs, hs_def, hd]
    have hst : 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d := by rw [hd]; exact hs
    have h1 : 2000*s ≤ 1002*d := by omega
    have h2 : 998*d ≤ 2000*s := by omega
    obtain ⟨R, hR_def⟩ : ∃ R, R = d / (8*(t+1)) := ⟨_, rfl⟩
    have hR1 : 8*(t+1)*R ≤ d := by rw [hR_def]; exact Nat.mul_div_le d (8*(t+1))
    have hR2 : d < 8*(t+1)*(R+1) := by
      rw [hR_def]; exact Nat.lt_mul_div_succ d (by omega)
    obtain ⟨k0, hk0_def⟩ : ∃ k0, k0 = (R-1)/2 := ⟨_, rfl⟩
    have hk0 : R ≤ 2*k0+2 := by omega
    have hk : ∀ a : L d, R < q0 a → ∃ k, M a k ∧ k0 ≤ k := by
      intro a ha
      obtain ⟨k, hk1, hk2⟩ := q36 a
      refine ⟨k, hk2, ?_⟩
      have : R < 2*k+2 := lt_of_lt_of_le ha hk1
      omega
    obtain ⟨Q0, hQ0⟩ : ∃ Q0, Q0 = (t+1)*(d*d)+d*d+s*s := ⟨_, rfl⟩
    obtain ⟨E, hE_def⟩ : ∃ E, E = if Q0 ≤ s*q1 k0 then 0 else Q0 := ⟨_, rfl⟩
    have hE : (t+1)*(d*d)+d*d+s*s ≤ s*q1 k0 + E := by
      rw [← hQ0, hE_def]; split_ifs <;> omega
    have hWb := q110 t d s R k0 E hk hE
    have hE27 : 27*E ≤ (27*(t+2)*(40000*(t+2)^3))*(b+1) := by
      rw [hE_def]
      split_ifs with hc
      · simp
      · have hsmall : d + s < 40000*(t+2)^3 := by
          by_contra hcon
          exact hc (hQ0 ▸ q101 t d s R k0 h1 h2 hR2 hk0 (Nat.le_of_not_lt hcon))
        have := q89 t d s hsmall
        rw [hbds, ← hQ0] at this
        exact this
    have hpoly := q88 t d s R h1 h2 hR1
    rw [hbds] at hpoly
    have hexp : 27*b + 27*(t*(d*s) + 2*d*R*(t+1) + s*q1 d + 1 + E) + 8*b^2 ≤
        2*b^3+6*t*b^2+(100*(t+3)^2 + 27*(t+2)*(40000*(t+2)^3))*(b+1) + 27*(d*(d-1)+s*(s-1)) := by
      nlinarith only [hpoly, hE27]
    have hN2 : Nat.card {u : U // P u} ≤ 2^b * Nat.card (W d s t) := by
      rw [hg] at hN
      exact hN.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
    have key : Nat.card {u : U // P u}^27 * 2^(8*b^2) * 2^(27*(d*(d-1)+s*(s-1))) ≤
        2^(2*b^3+6*t*b^2+(100*(t+3)^2 + 27*(t+2)*(40000*(t+2)^3))*(b+1)) *
          2^(27*(d*(d-1)+s*(s-1))) := by
      calc
        _ ≤ (2^b * Nat.card (W d s t))^27 * 2^(8*b^2) * 2^(27*(d*(d-1)+s*(s-1))) := by
          gcongr
        _ = 2^(27*b) * (Nat.card (W d s t) * 2^(d*(d-1)+s*(s-1)))^27 * 2^(8*b^2) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ 2^(27*b) * (2^(t*(d*s) + 2*d*R*(t+1) + s*q1 d + 1 + E))^27 * 2^(8*b^2) := by
          gcongr
        _ = 2^(27*b + 27*(t*(d*s) + 2*d*R*(t+1) + s*q1 d + 1 + E) + 8*b^2) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
        _ ≤ 2^(2*b^3+6*t*b^2+(100*(t+3)^2 + 27*(t+2)*(40000*(t+2)^3))*(b+1) +
              27*(d*(d-1)+s*(s-1))) := Nat.pow_le_pow_right (by decide) hexp
        _ = _ := pow_add _ _ _
    exact Nat.le_of_mul_le_mul_right key (Nat.two_pow_pos _)
  · have hg : g y0 = 0 := if_neg hs
    rw [hg, Nat.mul_zero, Nat.le_zero] at hN
    rw [hN]
    simp

end MomentRoot

end

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R2.H1 :=
  MomentRoot.main_moment
