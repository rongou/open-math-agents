import OMAStatements.S_mo_317308

/-
Crux
For every field K of characteristic zero and every ideal sheaf
I : (Mo317308.thickening K).IdealSheafData, assume
  Mo317308.gluedGeneric K ∉ I.support
  Mo317308.rawChartι 0 (Mo317308.rawClosed 0) ∈ I.support
  ∀ x : Mo317308.thickening K, ∃ U : (Mo317308.thickening K).affineOpens,
    x ∈ U.1 ∧ ∃ a : Γ(Mo317308.thickening K, U), I.ideal U = Ideal.span {a}
Then False. The generators on the three standard affine charts give an
overlap unit cocycle. Its coefficient at the exponent (-1, -1, -1) forces
the common overlap degree to be zero.
-/

open AlgebraicGeometry CategoryTheory
open AddMonoidAlgebra

noncomputable section

namespace Mo317308

abbrev Exp := Fin 3 → ℤ
abbrev Laur (K : Type*) [Field K] := AddMonoidAlgebra K Exp

def degree (m : Exp) : ℤ := m 0 + m 1 + m 2

def pole : Exp := fun _ => -1

def Supports {K : Type*} [Field K] (f : Laur K) (d : ℤ) (s : Set (Fin 3)) : Prop :=
  ∀ m, f.coeff m ≠ 0 → degree m = d ∧ ∀ i ∉ s, 0 ≤ m i

variable {K : Type*} [Field K]

theorem degree_add (x y : Exp) : degree (x + y) = degree x + degree y := by
  unfold degree
  simp only [Pi.add_apply]
  ring

theorem supports_zero (d : ℤ) (s : Set (Fin 3)) : Supports (0 : Laur K) d s := by
  simp [Supports]

theorem Supports.add {x y : Laur K} {d : ℤ} {s : Set (Fin 3)}
    (hx : Supports x d s) (hy : Supports y d s) : Supports (x + y) d s := by
  intro m hm
  by_cases h : x.coeff m = 0
  · exact hy m (by simpa [h] using hm)
  · exact hx m h

theorem Supports.neg {x : Laur K} {d : ℤ} {s : Set (Fin 3)}
    (hx : Supports x d s) : Supports (-x) d s := by
  intro m hm
  exact hx m (by simpa using hm)

theorem supports_single {d : ℤ} {s : Set (Fin 3)}
    (m : Exp) (c : K) (hm : degree m = d) (hs : ∀ i ∉ s, 0 ≤ m i) :
    Supports (single m c) d s := by
  classical
  intro n hn
  by_cases h : m = n
  · subst n
    exact ⟨hm, hs⟩
  · simp [coeff_single, Finsupp.single_apply, h] at hn

theorem Supports.mul {x y : Laur K} {d e : ℤ} {s : Set (Fin 3)}
    (hx : Supports x d s) (hy : Supports y e s) : Supports (x * y) (d + e) s := by
  classical
  intro m hm
  have hmem := support_coeff_mul_subset x y (Finsupp.mem_support_iff.mpr hm)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmem
  obtain ⟨ha₁, ha₂⟩ := hx a (Finsupp.mem_support_iff.mp ha)
  obtain ⟨hb₁, hb₂⟩ := hy b (Finsupp.mem_support_iff.mp hb)
  exact ⟨by rw [degree_add, ha₁, hb₁], fun i hi => add_nonneg (ha₂ i hi) (hb₂ i hi)⟩

def euler (w : Exp →+ ℤ) : Laur K →+ Laur K where
  toFun f := .ofCoeff (Finsupp.onFinset f.coeff.support (fun m => (w m : K) * f.coeff m) (by
    intro m hm
    exact Finsupp.mem_support_iff.mpr (fun h => hm (by simp [h]))))
  map_zero' := by ext m; simp
  map_add' := by
    intro x y
    ext m
    change (w m : K) * (x + y).coeff m = _
    change _ = (w m : K) * x.coeff m + (w m : K) * y.coeff m
    simp [mul_add]

theorem euler_coeff (w : Exp →+ ℤ) (f : Laur K) (m : Exp) :
    (euler w f).coeff m = (w m : K) * f.coeff m := rfl

theorem euler_single (w : Exp →+ ℤ) (m : Exp) (c : K) :
    euler w (single m c) = single m ((w m : K) * c) := by
  classical
  ext n
  by_cases h : m = n
  · subst n
    simp [euler_coeff]
  · simp [euler_coeff, coeff_single, Finsupp.single_apply, h]

theorem euler_leibniz (w : Exp →+ ℤ) (x y : Laur K) :
    euler w (x * y) = x * euler w y + euler w x * y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]
    abel
  | single m a =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂]
      abel
    | single n b =>
      simp only [single_mul_single, euler_single, map_add, Int.cast_add, ← single_add]
      congr 1
      ring

theorem euler_one (w : Exp →+ ℤ) : euler w (1 : Laur K) = 0 := by
  rw [AddMonoidAlgebra.one_def, euler_single]
  simp

def weight (i : Fin 3) : Exp →+ ℤ where
  toFun m := m i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_pole_zero (p : Laur K) (d : ℤ) (s : Set (Fin 3)) (i : Fin 3)
    (hi : i ∉ s) (hp : Supports p d s) : p.coeff pole = 0 := by
  by_contra h
  exact (by decide : ¬ (0 : ℤ) ≤ -1) ((hp pole h).2 i hi)

theorem obstruction [CharZero K] (d : ℤ) (hd : d ≠ 0)
    (p₀ p₁ p₂ : Laur K)
    (h₀ : Supports p₀ (-3) {1, 2})
    (h₁ : Supports p₁ (-3) {2, 0})
    (h₂ : Supports p₂ (-3) {0, 1}) :
    p₀ + p₁ + p₂ + single pole (d : K) ≠ 0 := by
  intro h
  have h := congrArg (fun p : Laur K => p.coeff pole) h
  simpa [coeff_pole_zero p₀ (-3) _ 0 (by decide) h₀,
    coeff_pole_zero p₁ (-3) _ 1 (by decide) h₁,
    coeff_pole_zero p₂ (-3) _ 2 (by decide) h₂, hd] using h


abbrev Sq (K : Type*) [Field K] := TrivSqZeroExt (Laur K) (Laur K)

def shiftedEuler (w : Exp →+ ℤ) (f : Laur K) : Laur K :=
  single pole 1 * euler w f

theorem shiftedEuler_add (w : Exp →+ ℤ) (x y : Laur K) :
    shiftedEuler w (x + y) = shiftedEuler w x + shiftedEuler w y := by
  simp [shiftedEuler, mul_add]

theorem shiftedEuler_mul (w : Exp →+ ℤ) (x y : Laur K) :
    shiftedEuler w (x * y) = x * shiftedEuler w y + shiftedEuler w x * y := by
  simp only [shiftedEuler, euler_leibniz, mul_add]
  ring

theorem sq_snd_mul (x y : Sq K) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]

def sqPair (x y : Laur K) : Sq K := (x, y)

def twist (w : Exp →+ ℤ) : Sq K →+* Sq K where
  toFun x := sqPair x.fst (x.snd + shiftedEuler w x.fst)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · rfl
    · simp [sqPair, shiftedEuler]
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    · simp [sqPair, shiftedEuler, euler_one]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (x.snd + y.snd) + shiftedEuler w (x.fst + y.fst) =
        (x.snd + shiftedEuler w x.fst) + (y.snd + shiftedEuler w y.fst)
      rw [shiftedEuler_add]
      abel
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (x * y).snd + shiftedEuler w (x.fst * y.fst) =
        (sqPair x.fst (x.snd + shiftedEuler w x.fst) *
          sqPair y.fst (y.snd + shiftedEuler w y.fst)).snd
      rw [sq_snd_mul, sq_snd_mul, shiftedEuler_mul]
      change x.fst * y.snd + x.snd * y.fst +
          (x.fst * shiftedEuler w y.fst + shiftedEuler w x.fst * y.fst) =
        x.fst * (y.snd + shiftedEuler w y.fst) + (x.snd + shiftedEuler w x.fst) * y.fst
      ring

def liftedMonomial (m : Exp) (c : K) (p : Laur K) : Sq K :=
  (single m c, single m c * p)

theorem liftedMonomial_mul (m n : Exp) (c d : K) (p q : Laur K) :
    liftedMonomial m c p * liftedMonomial n d q = liftedMonomial (m + n) (c * d) (p + q) := by
  apply TrivSqZeroExt.ext
  · change single m c * single n d = single (m + n) (c * d)
    rw [single_mul_single]
  · rw [sq_snd_mul]
    change single m c * (single n d * q) + (single m c * p) * single n d =
      single (m + n) (c * d) * (p + q)
    rw [← single_mul_single]
    ring

theorem twist_liftedMonomial (w : Exp →+ ℤ) (m : Exp) (c : K) (p : Laur K) :
    twist w (liftedMonomial m c p) =
      liftedMonomial m c (p + single pole (w m : K)) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change single m c * p + single pole 1 * euler w (single m c) =
      single m c * (p + single pole (w m : K))
    simp only [euler_single, single_mul_single, mul_add, one_mul]
    rw [add_comm pole m, mul_comm (w m : K) c]

theorem liftedMonomial_zero_eq_one {c : K} {p : Laur K}
    (h : liftedMonomial 0 c p = 1) : p = 0 := by
  have hc : c = 1 := by
    have hfst := congrArg (fun x : Sq K => x.fst.coeff 0) h
    simpa [liftedMonomial, AddMonoidAlgebra.one_def] using hfst
  subst c
  have hsnd := congrArg TrivSqZeroExt.snd h
  simpa [liftedMonomial, ← AddMonoidAlgebra.one_def] using hsnd

def ratioExp (d : ℤ) (i j : Fin 3) : Exp := Pi.single j d - Pi.single i d

theorem ratioExp_cycle (d : ℤ) (i j k : Fin 3) :
    ratioExp d i j + ratioExp d j k + ratioExp d k i = 0 := by
  unfold ratioExp
  abel

theorem weight_ratioExp₁₂ (d : ℤ) : weight 2 (ratioExp d 1 2) = d := by
  simp [weight, ratioExp, Pi.single_apply]

theorem three_lifts_ne_one [CharZero K] (d : ℤ) (hd : d ≠ 0) (c₀ c₁ c₂ : K)
    (p₀ p₁ p₂ : Laur K)
    (h₀ : Supports p₀ (-3) {0, 1})
    (h₁ : Supports p₁ (-3) {1, 2})
    (h₂ : Supports p₂ (-3) {2, 0}) :
    liftedMonomial (ratioExp d 0 1) c₀ p₀ *
      twist (weight 2) (liftedMonomial (ratioExp d 1 2) c₁ p₁) *
      liftedMonomial (ratioExp d 2 0) c₂ p₂ ≠ 1 := by
  rw [twist_liftedMonomial, weight_ratioExp₁₂, liftedMonomial_mul, liftedMonomial_mul, ratioExp_cycle]
  intro h
  apply obstruction d hd p₁ p₂ p₀ h₁ h₂ h₀
  convert liftedMonomial_zero_eq_one h using 1
  abel


theorem Supports.mono {f : Laur K} {d : ℤ} {s t : Set (Fin 3)}
    (hf : Supports f d s) (hst : s ⊆ t) : Supports f d t :=
  fun m hm => ⟨(hf m hm).1, fun i hi => (hf m hm).2 i (fun h => hi (hst h))⟩

theorem supports_one (s : Set (Fin 3)) : Supports (1 : Laur K) 0 s := by
  rw [AddMonoidAlgebra.one_def]
  exact supports_single 0 1 (by simp [degree]) (by simp)

def rawRing (K : Type*) [Field K] (s : Set (Fin 3)) : Subring (Sq K) where
  carrier := {x | Supports x.fst 0 s ∧ Supports x.snd (-3) s}
  zero_mem' := ⟨supports_zero _ _, supports_zero _ _⟩
  one_mem' := ⟨supports_one _, supports_zero _ _⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  neg_mem' hx := ⟨hx.1.neg, hx.2.neg⟩
  mul_mem' {x y} hx hy := by
    change Supports (x.fst * y.fst) 0 s ∧ Supports (x * y).snd (-3) s
    rw [sq_snd_mul]
    have hxy : Supports (x.fst * y.snd) (-3) s := by
      simpa only [zero_add] using hx.1.mul hy.2
    have hyx : Supports (x.snd * y.fst) (-3) s := by
      simpa only [add_zero] using hx.2.mul hy.1
    exact ⟨by simpa only [zero_add] using hx.1.mul hy.1, hxy.add hyx⟩

theorem rawRing_mono (s t : Set (Fin 3)) (h : s ⊆ t) :
    rawRing K s ≤ rawRing K t := fun _ hx => ⟨hx.1.mono h, hx.2.mono h⟩

theorem ratioExp_apply (d : ℤ) (i j k : Fin 3) :
    ratioExp d i j k = (if k = j then d else 0) - (if k = i then d else 0) := by
  simp [ratioExp, Pi.single_apply, eq_comm]

theorem degree_ratioExp (d : ℤ) (i j : Fin 3) : degree (ratioExp d i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [degree, ratioExp_apply]

theorem ratioExp_add (a b : ℤ) (i j : Fin 3) :
    ratioExp (a + b) i j = ratioExp a i j + ratioExp b i j := by
  ext k
  simp only [ratioExp_apply, Pi.add_apply]
  split <;> split <;> ring

theorem ratioExp_neg (d : ℤ) (i j : Fin 3) :
    ratioExp d j i = -ratioExp d i j := by
  unfold ratioExp
  abel

theorem ratioExp_zero (i j : Fin 3) : ratioExp 0 i j = 0 := by
  ext k
  simp [ratioExp_apply]

theorem ratioExp_self (d : ℤ) (i : Fin 3) : ratioExp d i i = 0 := sub_self _

theorem ratio_mem {s : Set (Fin 3)} (i j : Fin 3) (hi : i ∈ s) (n : ℕ) :
    liftedMonomial (ratioExp (n : ℤ) i j) (1 : K) 0 ∈ rawRing K s := by
  refine ⟨supports_single _ _ (degree_ratioExp _ _ _) ?_, ?_⟩
  · intro k hk
    rw [ratioExp_apply, if_neg (ne_of_mem_of_not_mem hi hk).symm, sub_zero]
    split <;> simp
  · simpa [liftedMonomial] using (supports_zero (K := K) (-3) s)

theorem ratio_pow (i j : Fin 3) (n : ℕ) :
    liftedMonomial (ratioExp 1 i j) (1 : K) 0 ^ n =
      liftedMonomial (ratioExp (n : ℤ) i j) (1 : K) 0 := by
  induction n with
  | zero => simp [ratioExp_zero, liftedMonomial, ← AddMonoidAlgebra.one_def]; rfl
  | succ n ih =>
    rw [pow_succ, ih, liftedMonomial_mul, Nat.cast_succ, ratioExp_add, mul_one, add_zero]

theorem monomial_coeff_shift (m n : Exp) (f : Laur K) (c : K) :
    (f * single m c).coeff n = f.coeff (n - m) * c := by
  simpa only [sub_add_cancel] using coeff_mul_single_add f c m (n - m)

theorem supports_clear {s : Set (Fin 3)} {f : Laur K} {d : ℤ} {i j : Fin 3}
    (hi : i ∈ s) (hf : Supports f d (s ∪ {j})) (n : ℕ)
    (hn : ∀ m ∈ f.coeff.support, -(n : ℤ) ≤ m j) :
    Supports (f * single (ratioExp (n : ℤ) i j) 1) d s := by
  intro m hm
  let e := ratioExp (n : ℤ) i j
  have hmem : f.coeff (m - e) ≠ 0 := by
    simpa only [e, monomial_coeff_shift, mul_one] using hm
  have hd := (hf _ hmem).1
  have hme : m - e + e = m := sub_add_cancel _ _
  refine ⟨?_, ?_⟩
  · rw [← hme, degree_add, hd, degree_ratioExp, add_zero]
  · intro k hk
    have hki : k ≠ i := (ne_of_mem_of_not_mem hi hk).symm
    have he := ratioExp_apply (n : ℤ) i j k
    change e k = _ at he
    rw [if_neg hki, sub_zero] at he
    by_cases hkj : k = j
    · subst k
      rw [if_pos rfl] at he
      have hb := hn (m - e) (Finsupp.mem_support_iff.mpr hmem)
      change -(n : ℤ) ≤ m j - e j at hb
      omega
    · rw [if_neg hkj] at he
      have hb := (hf _ hmem).2 k (by simp [hk, hkj])
      change 0 ≤ m k - e k at hb
      omega

theorem exists_bound (f g : Laur K) (j : Fin 3) :
    ∃ n : ℕ, (∀ m ∈ f.coeff.support, -(n : ℤ) ≤ m j) ∧
      (∀ m ∈ g.coeff.support, -(n : ℤ) ≤ m j) := by
  classical
  let b (m : Exp) := (-(m j)).toNat
  let n := (f.coeff.support ∪ g.coeff.support).sup b
  have bound (m : Exp) (h : m ∈ f.coeff.support ∪ g.coeff.support) : -(n : ℤ) ≤ m j := by
    have hm : (-(m j)).toNat ≤ n := Finset.le_sup (f := b) h
    omega
  exact ⟨n, fun m hm => bound m (Finset.mem_union_left _ hm),
    fun m hm => bound m (Finset.mem_union_right _ hm)⟩

def rawInclusion {s t : Set (Fin 3)} (h : s ⊆ t) : rawRing K s →+* rawRing K t :=
  Subring.inclusion (rawRing_mono s t h)

theorem rawInclusion_localization (s : Set (Fin 3)) (i j : Fin 3) (hi : i ∈ s) :
    letI : Algebra (rawRing K s) (rawRing K (s ∪ {j})) :=
      (rawInclusion (K := K) (Set.subset_union_left (t := ({j} : Set (Fin 3))))).toAlgebra
    IsLocalization.Away
      (⟨liftedMonomial (ratioExp 1 i j) (1 : K) 0, ratio_mem i j hi 1⟩ : rawRing K s)
      (rawRing K (s ∪ {j})) := by
  letI : Algebra (rawRing K s) (rawRing K (s ∪ {j})) :=
    (rawInclusion (K := K) (Set.subset_union_left (t := ({j} : Set (Fin 3))))).toAlgebra
  let z : rawRing K s := ⟨liftedMonomial (ratioExp 1 i j) 1 0, ratio_mem i j hi 1⟩
  change IsLocalization.Away z (rawRing K (s ∪ {j}))
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · apply isUnit_iff_exists_inv.mpr
    have hj : j ∈ s ∪ {j} := by simp
    refine ⟨⟨liftedMonomial (ratioExp 1 j i) 1 0, ratio_mem j i hj 1⟩, ?_⟩
    apply Subtype.ext
    change liftedMonomial (ratioExp 1 i j) 1 0 * liftedMonomial (ratioExp 1 j i) 1 0 = _
    rw [liftedMonomial_mul, ratioExp_neg 1 i j, add_neg_cancel, mul_one, add_zero]
    change liftedMonomial 0 (1 : K) 0 = (1 : Sq K)
    apply TrivSqZeroExt.ext
    · exact AddMonoidAlgebra.one_def.symm
    · change single 0 (1 : K) * 0 = 0
      exact mul_zero _
  · intro x
    obtain ⟨n, h₁, h₂⟩ := exists_bound (x : Sq K).fst (x : Sq K).snd j
    have hx : Supports (x : Sq K).fst 0 (s ∪ {j}) ∧ Supports (x : Sq K).snd (-3) (s ∪ {j}) :=
      x.property
    have e : (x : Sq K) * (z : Sq K) ^ n ∈ rawRing K s := by
      rw [show (z : Sq K) ^ n = liftedMonomial (ratioExp (n : ℤ) i j) 1 0 from ratio_pow i j n]
      change Supports ((x : Sq K).fst * single (ratioExp (n : ℤ) i j) 1) 0 s ∧
        Supports ((x : Sq K) * liftedMonomial (ratioExp (n : ℤ) i j) 1 0).snd (-3) s
      rw [sq_snd_mul]
      change _ ∧ Supports ((x : Sq K).fst * (single (ratioExp (n : ℤ) i j) 1 * 0) +
        (x : Sq K).snd * single (ratioExp (n : ℤ) i j) 1) (-3) s
      simpa only [mul_zero, zero_add] using
        And.intro (supports_clear hi hx.1 n h₁) (supports_clear hi hx.2 n h₂)
    exact ⟨n, ⟨(x : Sq K) * (z : Sq K) ^ n, e⟩, rfl⟩
  · intro a b h
    have h' : a = b := Subtype.ext (congrArg (fun y : rawRing K (s ∪ {j}) => (y : Sq K)) h)
    exact ⟨0, by simp [h']⟩


theorem shiftedEuler_coeff (w : Exp →+ ℤ) (f : Laur K) (m : Exp) :
    (shiftedEuler w f).coeff m = (w (m - pole) : K) * f.coeff (m - pole) := by
  rw [shiftedEuler, mul_comm]
  simp only [monomial_coeff_shift, mul_one, euler_coeff]

theorem shiftedEuler_add_weight (w v : Exp →+ ℤ) (f : Laur K) :
    shiftedEuler (w + v) f = shiftedEuler w f + shiftedEuler v f := by
  ext m
  simp [shiftedEuler_coeff, add_mul]

theorem shiftedEuler_zero_weight (f : Laur K) : shiftedEuler 0 f = 0 := by
  ext m
  simp [shiftedEuler_coeff]

theorem twist_comp_apply (w v : Exp →+ ℤ) (x : Sq K) :
    twist w (twist v x) = twist (w + v) x := by
  apply TrivSqZeroExt.ext
  · rfl
  · change x.snd + shiftedEuler v x.fst + shiftedEuler w x.fst =
      x.snd + shiftedEuler (w + v) x.fst
    rw [shiftedEuler_add_weight]
    abel

theorem twist_zero_apply (x : Sq K) : twist 0 x = x := by
  refine TrivSqZeroExt.ext rfl ?_
  change x.snd + shiftedEuler 0 x.fst = x.snd
  rw [shiftedEuler_zero_weight, add_zero]

theorem shiftedEuler_supports {s : Set (Fin 3)} {w : Exp →+ ℤ} {f : Laur K}
    (hf : Supports f 0 s)
    (hw : ∀ k ∉ s, ∀ n : Exp, degree n = 0 → n k = 0 → w n = 0) :
    Supports (shiftedEuler w f) (-3) s := by
  intro m hm
  rw [shiftedEuler_coeff, mul_ne_zero_iff] at hm
  obtain ⟨hd, hs⟩ := hf (m - pole) hm.2
  refine ⟨?_, ?_⟩
  · calc
      degree m = degree (m - pole + pole) := by rw [sub_add_cancel]
      _ = degree (m - pole) + degree pole := degree_add _ _
      _ = -3 := by rw [hd]; decide
  · intro i hi
    have hp := hs i hi
    have hne : (m - pole) i ≠ 0 := by
      intro h
      exact hm.1 (by rw [hw i hi _ hd h, Int.cast_zero])
    change 0 ≤ m i - (-1) at hp
    change m i - (-1) ≠ 0 at hne
    omega

def frameWeight (i : Fin 3) : Exp →+ ℤ :=
  if i = 0 then 0 else if i = 1 then weight 2 else -weight 1

theorem frame_diff_regular {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    (m : Exp) (hd : degree m = 0) (hk : m k = 0) :
    (frameWeight j - frameWeight i) m = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [frameWeight, weight, degree] <;> omega

def rawTransition (s : Set (Fin 3)) (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s) :
    rawRing K s →+* rawRing K s :=
  ((twist (frameWeight j - frameWeight i)).comp (rawRing K s).subtype).codRestrict (rawRing K s)
    (fun x => by
      have hx : Supports (x : Sq K).fst 0 s ∧ Supports (x : Sq K).snd (-3) s := x.property
      change Supports (x : Sq K).fst 0 s ∧
        Supports ((x : Sq K).snd + shiftedEuler (frameWeight j - frameWeight i) (x : Sq K).fst) (-3) s
      exact ⟨hx.1, hx.2.add (shiftedEuler_supports hx.1 (fun k hk =>
        frame_diff_regular (ne_of_mem_of_not_mem hi hk).symm (ne_of_mem_of_not_mem hj hk).symm))⟩)

theorem rawTransition_comp (s : Set (Fin 3)) (i j k : Fin 3)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
    (rawTransition (K := K) s i j hi hj).comp (rawTransition s j k hj hk) =
      rawTransition s i k hi hk := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change twist (frameWeight j - frameWeight i) (twist (frameWeight k - frameWeight j) (x : Sq K)) =
    twist (frameWeight k - frameWeight i) (x : Sq K)
  rw [twist_comp_apply]
  congr 1
  abel

theorem rawTransition_self (s : Set (Fin 3)) (i : Fin 3) (hi : i ∈ s) :
    rawTransition (K := K) s i i hi hi = RingHom.id (rawRing K s) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change twist (frameWeight i - frameWeight i) x = (x : Sq K)
  rw [sub_self, twist_zero_apply]

theorem rawTransition_inclusion {s t : Set (Fin 3)} (hst : s ⊆ t)
    (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s) :
    (rawTransition (K := K) t i j (hst hi) (hst hj)).comp (rawInclusion hst) =
      (rawInclusion hst).comp (rawTransition s i j hi hj) := by
  apply RingHom.ext
  intro x
  rfl


open CategoryTheory.Limits

universe u

theorem rawInclusion_comp {s t v : Set (Fin 3)} (hst : s ⊆ t) (htv : t ⊆ v) :
    (rawInclusion (K := K) htv).comp (rawInclusion hst) = rawInclusion (hst.trans htv) := rfl

abbrev chart (K : Type u) [Field K] (s : Set (Fin 3)) : Scheme.{u} :=
  Spec (CommRingCat.of (rawRing K s))

def chartRes {s t : Set (Fin 3)} (h : s ⊆ t) : chart K t ⟶ chart K s :=
  Spec.map (CommRingCat.ofHom (rawInclusion h))

theorem chartRes_comp {s t v : Set (Fin 3)} (hst : s ⊆ t) (htv : t ⊆ v) :
    chartRes (K := K) htv ≫ chartRes hst = chartRes (hst.trans htv) := by
  unfold chartRes
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, rawInclusion_comp]

theorem chartRes_id (s : Set (Fin 3)) :
    chartRes (K := K) (s := s) (t := s) (fun _ h => h) = 𝟙 _ := by
  unfold chartRes
  rw [← Spec.map_id]
  rfl

def chartMap {s t : Set (Fin 3)} (h : s ⊆ t) (i j : Fin 3) (hi : i ∈ t) (hj : j ∈ t) :
    chart K t ⟶ chart K s :=
  Spec.map (CommRingCat.ofHom ((rawTransition t i j hi hj).comp (rawInclusion h)))

theorem chartMap_self {s t : Set (Fin 3)} (h : s ⊆ t) (i : Fin 3) (hi : i ∈ t) :
    chartMap (K := K) h i i hi hi = chartRes h := by
  simp only [chartMap, chartRes, rawTransition_self, RingHom.id_comp]

theorem chartMap_comp {s t v : Set (Fin 3)} (hst : s ⊆ t) (htv : t ⊆ v)
    (i j k : Fin 3) (hi : i ∈ v) (hj : j ∈ t) (hk : k ∈ t) :
    chartMap (K := K) htv i j hi (htv hj) ≫ chartMap hst j k hj hk =
      chartMap (hst.trans htv) i k hi (htv hk) := by
  unfold chartMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun q => Spec.map (CommRingCat.ofHom q))
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change twist (frameWeight j - frameWeight i) (twist (frameWeight k - frameWeight j) (x : Sq K)) =
    twist (frameWeight k - frameWeight i) (x : Sq K)
  rw [twist_comp_apply]
  congr 1
  abel

theorem chartRes_isOpenImmersion (s : Set (Fin 3)) (i j : Fin 3) (hi : i ∈ s) :
    IsOpenImmersion (chartRes (K := K) (Set.subset_union_left (s := s) (t := {j}))) := by
  letI : Algebra (rawRing K s) (rawRing K (s ∪ {j})) :=
    (rawInclusion (K := K) (Set.subset_union_left (t := ({j} : Set (Fin 3))))).toAlgebra
  haveI := rawInclusion_localization (K := K) s i j hi
  exact IsOpenImmersion.of_isLocalization
    (⟨liftedMonomial (ratioExp 1 i j) (1 : K) 0, ratio_mem i j hi 1⟩ : rawRing K s)

set_option maxHeartbeats 500000 in
theorem chartRes_pullback (s : Set (Fin 3)) (i j k : Fin 3) (hi : i ∈ s) :
    IsPullback
      (chartRes (K := K) (Set.subset_union_left (s := s ∪ {j}) (t := {k})))
      (chartRes (Set.union_subset_union_left ({k} : Set (Fin 3))
        (Set.subset_union_left (s := s) (t := {j}))))
      (chartRes (Set.subset_union_left (s := s) (t := {j})))
      (chartRes (Set.subset_union_left (s := s) (t := {k}))) := by
  let hsJ : s ⊆ s ∪ {j} := Set.subset_union_left
  let hsK : s ⊆ s ∪ {k} := Set.subset_union_left
  let hJK : s ∪ {j} ⊆ (s ∪ {j}) ∪ {k} := Set.subset_union_left
  let hKJ : s ∪ {k} ⊆ (s ∪ {j}) ∪ {k} := Set.union_subset_union_left _ hsJ
  let f : rawRing K s →+* rawRing K (s ∪ {j}) := rawInclusion hsJ
  let g : rawRing K s →+* rawRing K (s ∪ {k}) := rawInclusion hsK
  let a : rawRing K (s ∪ {j}) →+* rawRing K ((s ∪ {j}) ∪ {k}) := rawInclusion hJK
  let b : rawRing K (s ∪ {k}) →+* rawRing K ((s ∪ {j}) ∪ {k}) := rawInclusion hKJ
  letI : Algebra (rawRing K s) (rawRing K (s ∪ {k})) := g.toAlgebra
  letI : Algebra (rawRing K (s ∪ {j})) (rawRing K ((s ∪ {j}) ∪ {k})) := a.toAlgebra
  let r : rawRing K s := ⟨liftedMonomial (ratioExp 1 i k) 1 0, ratio_mem i k hi 1⟩
  haveI hr : IsLocalization.Away r (rawRing K (s ∪ {k})) :=
    rawInclusion_localization s i k hi
  haveI hm : IsLocalization ((Submonoid.powers r).map f)
      (rawRing K ((s ∪ {j}) ∪ {k})) := by
    rw [Submonoid.map_powers]
    exact rawInclusion_localization (s ∪ {j}) i k (hsJ hi)
  have hh : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom a) (CommRingCat.ofHom b) :=
    CommRingCat.isPushout_of_isLocalization f b rfl (Submonoid.powers r)
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hh

abbrev patch (i : Fin 3) : Set (Fin 3) := {i}

abbrev overlap (i j : Fin 3) : Set (Fin 3) := patch i ∪ patch j

abbrev triple (i j k : Fin 3) : Set (Fin 3) := overlap i j ∪ patch k

theorem mem_overlap_left (i j : Fin 3) : i ∈ overlap i j := by simp [overlap, patch]
theorem mem_overlap_right (i j : Fin 3) : j ∈ overlap i j := by simp [overlap, patch]

theorem overlap_rotate (i j : Fin 3) : overlap j i ⊆ overlap i j := by
  rw [overlap, overlap, Set.union_comm]

theorem triple_rotate (i j k : Fin 3) : triple j k i ⊆ triple i j k := by
  intro a ha
  simp only [triple, overlap, patch, Set.mem_union] at ha ⊢
  tauto

def overlapToChart (i j : Fin 3) : chart K (overlap i j) ⟶ chart K (patch i) :=
  chartRes Set.subset_union_left

instance overlapToChart_open (i j : Fin 3) : IsOpenImmersion (overlapToChart (K := K) i j) :=
  chartRes_isOpenImmersion _ i j (by simp [patch])

def overlapChange (i j : Fin 3) : chart K (overlap i j) ⟶ chart K (overlap j i) :=
  chartMap (overlap_rotate i j) i j (mem_overlap_left _ _) (mem_overlap_right _ _)

def tripleToPair1 (i j k : Fin 3) : chart K (triple i j k) ⟶ chart K (overlap i j) :=
  chartRes Set.subset_union_left

def tripleToPair2 (i j k : Fin 3) : chart K (triple i j k) ⟶ chart K (overlap i k) :=
  chartRes (Set.union_subset_union_left _ Set.subset_union_left)

def tripleChange (i j k : Fin 3) : chart K (triple i j k) ⟶ chart K (triple j k i) :=
  chartMap (triple_rotate i j k) i j
    (Set.subset_union_left (mem_overlap_left _ _)) (Set.subset_union_left (mem_overlap_right _ _))

theorem triple_pullback (i j k : Fin 3) :
    IsPullback (tripleToPair1 (K := K) i j k) (tripleToPair2 i j k)
      (overlapToChart i j) (overlapToChart i k) :=
  chartRes_pullback (patch i) i j k (by simp [patch])

def tripleIso (i j k : Fin 3) :
    chart K (triple i j k) ≅ pullback (overlapToChart (K := K) i j) (overlapToChart i k) :=
  (triple_pullback (K := K) i j k).isoPullback

theorem tripleChange_fac (i j k : Fin 3) :
    tripleChange (K := K) i j k ≫ tripleToPair2 j k i =
      tripleToPair1 i j k ≫ overlapChange i j := by
  unfold tripleChange tripleToPair2 tripleToPair1 overlapChange
  rw [← chartMap_self _ j (Set.subset_union_left (mem_overlap_left j k)),
    ← chartMap_self _ i (Set.subset_union_left (mem_overlap_left i j))]
  rw [chartMap_comp, chartMap_comp]

theorem tripleChange_cycle (i j k : Fin 3) :
    tripleChange (K := K) i j k ≫ tripleChange j k i ≫ tripleChange k i j = 𝟙 _ := by
  unfold tripleChange
  rw [← Category.assoc, chartMap_comp, chartMap_comp, chartMap_self, chartRes_id]

theorem overlapToChart_self_iso (i : Fin 3) :
    IsIso (overlapToChart (K := K) i i) := by
  let h : overlap i i ⊆ patch i := by simp [Set.union_self]
  refine ⟨⟨chartRes h, ?_, ?_⟩⟩ <;>
    unfold overlapToChart <;> rw [chartRes_comp, chartRes_id]

theorem overlapChange_self (i : Fin 3) :
    overlapChange (K := K) i i = 𝟙 _ := by
  unfold overlapChange
  rw [chartMap_self, chartRes_id]

set_option maxHeartbeats 500000 in
def thickeningGlue (K : Type u) [Field K] : Scheme.GlueData.{u} where
  J := ULift.{u} (Fin 3)
  U i := chart K (patch i.down)
  V ij := chart K (overlap ij.1.down ij.2.down)
  f i j := overlapToChart i.down j.down
  f_open i j := overlapToChart_open i.down j.down
  f_mono i j := by
    change Mono (overlapToChart (K := K) i.down j.down)
    infer_instance
  f_hasPullback _ _ _ := inferInstance
  f_id i := overlapToChart_self_iso i.down
  t i j := overlapChange i.down j.down
  t_id i := overlapChange_self i.down
  t' i j k := (tripleIso i.down j.down k.down).inv ≫ tripleChange i.down j.down k.down ≫
    (tripleIso j.down k.down i.down).hom
  t_fac i j k := by
    change ((triple_pullback (K := K) i.down j.down k.down).isoPullback.inv ≫
      tripleChange i.down j.down k.down ≫
      (triple_pullback j.down k.down i.down).isoPullback.hom) ≫ pullback.snd _ _ =
        pullback.fst _ _ ≫ overlapChange i.down j.down
    rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
      tripleChange_fac, ← Category.assoc, IsPullback.isoPullback_inv_fst]
  cocycle i j k := by
    change
      ((tripleIso (K := K) i.down j.down k.down).inv ≫ tripleChange i.down j.down k.down ≫
       (tripleIso j.down k.down i.down).hom) ≫
      ((tripleIso j.down k.down i.down).inv ≫ tripleChange j.down k.down i.down ≫
       (tripleIso k.down i.down j.down).hom) ≫
      ((tripleIso k.down i.down j.down).inv ≫ tripleChange k.down i.down j.down ≫
       (tripleIso i.down j.down k.down).hom) = _
    calc
      _ = (tripleIso (K := K) i.down j.down k.down).inv ≫
          (tripleChange i.down j.down k.down ≫ tripleChange j.down k.down i.down ≫
            tripleChange k.down i.down j.down) ≫ (tripleIso i.down j.down k.down).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [tripleChange_cycle, Category.id_comp, Iso.inv_hom_id]

def rawConstants (s : Set (Fin 3)) : K →+* rawRing K s :=
  ((TrivSqZeroExt.inlHom (Laur K) (Laur K)).comp AddMonoidAlgebra.singleZeroRingHom).codRestrict (rawRing K s)
    (fun c => ⟨supports_single _ _ (by simp [degree]) (by simp), supports_zero _ _⟩)

theorem rawTransition_constants (s : Set (Fin 3)) (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s) :
    (rawTransition (K := K) s i j hi hj).comp (rawConstants s) = rawConstants s := by
  apply RingHom.ext
  intro c
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · rfl
  · change 0 + shiftedEuler (frameWeight j - frameWeight i) (single 0 c) = 0
    simp [shiftedEuler, euler_single]

def chartToBase (s : Set (Fin 3)) : chart K s ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (rawConstants s))

theorem chartRes_toBase {s t : Set (Fin 3)} (h : s ⊆ t) :
    chartRes (K := K) h ≫ chartToBase s = chartToBase t := by
  unfold chartToBase chartRes
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem chartMap_toBase {s t : Set (Fin 3)} (h : s ⊆ t) (i j : Fin 3)
    (hi : i ∈ t) (hj : j ∈ t) :
    chartMap (K := K) h i j hi hj ≫ chartToBase s = chartToBase t := by
  unfold chartToBase chartMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
    show (rawInclusion h).comp (rawConstants s : K →+* _) = rawConstants t from rfl,
    rawTransition_constants]

abbrev thickening (K : Type u) [Field K] : Scheme.{u} := (thickeningGlue K).glued

def thickeningToBase (K : Type u) [Field K] : thickening K ⟶ Spec (CommRingCat.of K) := by
  refine Multicoequalizer.desc ((thickeningGlue K).toGlueData.diagram) _ (fun i => chartToBase {i.down}) ?_
  rintro ⟨i, j⟩
  change overlapToChart (K := K) i.down j.down ≫ chartToBase _ =
    (overlapChange i.down j.down ≫ overlapToChart j.down i.down) ≫ chartToBase _
  unfold overlapToChart overlapChange
  rw [Category.assoc, chartRes_toBase, chartRes_toBase, chartMap_toBase]

theorem thickeningι_toBase (i : ULift (Fin 3)) :
    (thickeningGlue K).ι i ≫ thickeningToBase K = chartToBase (K := K) {i.down} := by
  apply Multicoequalizer.π_desc

theorem exponent_extrema {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G]
    (e : Exp →+ G) (he : Function.Injective e) (p q : Laur K) (hpq : p * q = 1) :
    ∃ a ∈ p.coeff.support, ∃ b ∈ q.coeff.support,
      e a + e b = 0 ∧ (∀ x ∈ p.coeff.support, e x ≤ e a) ∧
        (∀ y ∈ q.coeff.support, e y ≤ e b) := by
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hpq
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hpq
  let D : Exp → WithBot G := fun x => (e x : G)
  have hD : Function.Injective D := fun _ _ h => he (WithBot.coe_injective h)
  have hAdd (x y : Exp) : D (x + y) = D x + D y := by
    simp [D, WithBot.coe_add]
  obtain ⟨a, ha, ha'⟩ := exists_supDegree_mem_support D hp
  obtain ⟨b, hb, hb'⟩ := exists_supDegree_mem_support D hq
  have hpa (x : Exp) (hx : x ∈ p.coeff.support) : e x ≤ e a := by
    have hh := Finset.le_sup (f := D) hx
    rw [← show p.supDegree D = p.coeff.support.sup D from rfl, ha'] at hh
    exact WithBot.coe_le_coe.mp hh
  have hqb (y : Exp) (hy : y ∈ q.coeff.support) : e y ≤ e b := by
    have hh := Finset.le_sup (f := D) hy
    rw [← show q.supDegree D = q.coeff.support.sup D from rfl, hb'] at hh
    exact WithBot.coe_le_coe.mp hh
  have huni : UniqueAdd p.coeff.support q.coeff.support a b := by
    intro x y hx hy h
    have hs : e x + e y = e a + e b := by simpa only [map_add] using congrArg e h
    have hxa := hpa x hx
    have hyb := hqb y hy
    have hx' : e x = e a := le_antisymm hxa (by
      by_contra! hn
      exact (add_lt_add_of_lt_of_le hn hyb).ne hs)
    have hy' : e y = e b := by
      rw [hx'] at hs
      exact add_left_cancel hs
    exact ⟨he hx', he hy'⟩
  have hprod := coeff_mul_add_of_uniqueAdd huni
  rw [hpq, AddMonoidAlgebra.one_def] at hprod
  have hnz : (single 0 (1 : K) : Laur K).coeff (a + b) ≠ 0 :=
    hprod ▸ (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb))
  have hz : a + b = 0 := by
    by_contra h
    exact hnz (by simp [coeff_single, Finsupp.single_eq_of_ne h])
  refine ⟨a, ha, b, hb, ?_, hpa, hqb⟩
  simpa only [map_add, map_zero] using congrArg e hz

theorem laur_eq_single_of_mul_eq_one (p q : Laur K) (hpq : p * q = 1) :
    ∃ a : Exp, ∃ c : K, c ≠ 0 ∧ p = single a c := by
  let e : Exp →+ Lex Exp := { toFun := toLex, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he : Function.Injective e := toLex.injective
  obtain ⟨a, ha, b, hb, hab, hpa, hqb⟩ := exponent_extrema e he p q hpq
  obtain ⟨c, hc, d, hd, hcd, hpc, hqd⟩ :=
    exponent_extrema (-e) (fun _ _ h => he (neg_injective h)) p q hpq
  change -e c + -e d = 0 at hcd
  have hcd' : e c + e d = 0 := by simpa only [← neg_add, neg_eq_zero] using hcd
  have hca : e c ≤ e a := hpa c hc
  have hdb : e d ≤ e b := hqb d hd
  have hsame : e a = e c := by
    apply le_antisymm _ hca
    by_contra! h
    have hh := add_lt_add_of_lt_of_le h hdb
    rw [hcd', hab] at hh
    exact (lt_irrefl _ hh)
  refine ⟨a, p.coeff a, Finsupp.mem_support_iff.mp ha, ?_⟩
  ext x
  by_cases hx : x = a
  · subst x
    simp
  · have hn : x ∉ p.coeff.support := by
      intro hmem
      have h1 := hpa x hmem
      have h2 : e c ≤ e x := neg_le_neg_iff.mp (hpc x hmem)
      rw [← hsame] at h2
      exact hx (he (le_antisymm h1 h2))
    rw [Finsupp.notMem_support_iff.mp hn, coeff_single, Finsupp.single_eq_of_ne hx]

def nextIndex (i : Fin 3) : Fin 3 := i + 1

def lastIndex (i : Fin 3) : Fin 3 := i + 2

theorem next_ne_base (i : Fin 3) : nextIndex i ≠ i := by fin_cases i <;> decide
theorem last_ne_base (i : Fin 3) : lastIndex i ≠ i := by fin_cases i <;> decide
theorem next_ne_last (i : Fin 3) : nextIndex i ≠ lastIndex i := by fin_cases i <;> decide

def polyExp (i : Fin 3) : (Fin 2 →₀ ℕ) →+ Exp where
  toFun a := ratioExp (a 0 : ℤ) i (nextIndex i) + ratioExp (a 1 : ℤ) i (lastIndex i)
  map_zero' := by simp [ratioExp_zero]
  map_add' a b := by
    simp only [Finsupp.add_apply, Nat.cast_add, ratioExp_add]
    abel

theorem polyExp_next (i : Fin 3) (a : Fin 2 →₀ ℕ) : polyExp i a (nextIndex i) = a 0 := by
  simp [polyExp, ratioExp_apply, next_ne_base, next_ne_last]

theorem polyExp_last (i : Fin 3) (a : Fin 2 →₀ ℕ) : polyExp i a (lastIndex i) = a 1 := by
  simp [polyExp, ratioExp_apply, last_ne_base, (next_ne_last i).symm]

theorem polyExp_injective (i : Fin 3) : Function.Injective (polyExp i) := by
  intro a b h
  ext k
  fin_cases k
  · have hh := congrFun h (nextIndex i)
    rw [polyExp_next, polyExp_next] at hh
    exact_mod_cast hh
  · have hh := congrFun h (lastIndex i)
    rw [polyExp_last, polyExp_last] at hh
    exact_mod_cast hh

theorem polyExp_degree (i : Fin 3) (a : Fin 2 →₀ ℕ) : degree (polyExp i a) = 0 := by
  simp [polyExp, degree_add, degree_ratioExp]

theorem polyExp_nonneg (i k : Fin 3) (a : Fin 2 →₀ ℕ) (h : k ≠ i) :
    0 ≤ polyExp i a k := by
  change 0 ≤ ratioExp (a 0 : ℤ) i (nextIndex i) k + ratioExp (a 1 : ℤ) i (lastIndex i) k
  simp only [ratioExp_apply, if_neg h, sub_zero]
  split <;> split <;> positivity

theorem degree_eq_of_other_coords {a b : Exp} (i : Fin 3) (h : degree a = degree b)
    (h1 : a (nextIndex i) = b (nextIndex i)) (h2 : a (lastIndex i) = b (lastIndex i)) :
    a = b := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [nextIndex, lastIndex, degree] at h h1 h2 ⊢ <;> omega

theorem mem_range_polyExp (i : Fin 3) {m : Exp} (hd : degree m = 0)
    (hm : ∀ k ≠ i, 0 ≤ m k) : m ∈ Set.range (polyExp i) := by
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 (m (nextIndex i)).toNat +
    Finsupp.single 1 (m (lastIndex i)).toNat
  refine ⟨a, degree_eq_of_other_coords i ((polyExp_degree i a).trans hd.symm) ?_ ?_⟩
  · rw [polyExp_next]
    simpa [a, Int.toNat_of_nonneg (hm _ (next_ne_base _))]
  · rw [polyExp_last]
    simpa [a, Int.toNat_of_nonneg (hm _ (last_ne_base _))]

def polyToLaur (i : Fin 3) : MvPolynomial (Fin 2) K →+* Laur K :=
  AddMonoidAlgebra.mapDomainRingHom K (polyExp i)

theorem polyToLaur_support (i : Fin 3) (f : MvPolynomial (Fin 2) K) :
    Supports (polyToLaur i f) 0 {i} := by
  intro m hm
  change (Finsupp.mapDomain (polyExp i) (AddMonoidAlgebra.coeff f)) m ≠ 0 at hm
  have hh : m ∈ Set.range (polyExp i) := by
    by_contra hn
    exact hm (Finsupp.mapDomain_of_notMem_range _ _ hn)
  obtain ⟨a, rfl⟩ := hh
  exact ⟨polyExp_degree i a, fun k hk => polyExp_nonneg i k a hk⟩

theorem polyToLaur_surj_on (i : Fin 3) (f : Laur K) (hf : Supports f 0 {i}) :
    ∃ p : MvPolynomial (Fin 2) K, polyToLaur i p = f := by
  have he := polyExp_injective i
  refine ⟨AddMonoidAlgebra.comapDomain (polyExp i) he f, ?_⟩
  ext m
  change (Finsupp.mapDomain (polyExp i) (f.coeff.comapDomain _ he.injOn)) m = f.coeff m
  by_cases h : m ∈ Set.range (polyExp i)
  · obtain ⟨a, rfl⟩ := h
    rw [Finsupp.mapDomain_apply he, Finsupp.comapDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h]
    by_contra hh
    exact h (mem_range_polyExp i (hf m (Ne.symm hh)).1 (hf m (Ne.symm hh)).2)

def polyToRaw (i : Fin 3) : MvPolynomial (Fin 2) K →+* rawRing K {i} :=
  ((TrivSqZeroExt.inlHom (Laur K) (Laur K)).comp (polyToLaur i)).codRestrict (rawRing K {i}) (fun f =>
    ⟨polyToLaur_support i f, supports_zero _ _⟩)

def frameExp (i : Fin 3) (d : ℤ) : Exp := Pi.single i d

theorem frameExp_off (i k : Fin 3) (d : ℤ) (h : k ≠ i) : frameExp i d k = 0 := by
  simp [frameExp, Pi.single_apply, h, Ne.symm h]

theorem frameExp_degree (i : Fin 3) (d : ℤ) : degree (frameExp i d) = d := by
  fin_cases i <;> simp [frameExp, degree, Pi.single_apply]

theorem frameExp_cancel (i : Fin 3) : frameExp i 3 + frameExp i (-3) = 0 := by
  ext k
  by_cases h : k = i
  · subst k
    simp [frameExp]
  · simp [frameExp_off, h]

def rawNil (i : Fin 3) : rawRing K {i} :=
  ⟨TrivSqZeroExt.inr (single (frameExp i (-3)) 1),
    ⟨supports_zero _ _, supports_single _ _ (frameExp_degree _ _)
      (fun k hk => by rw [frameExp_off i k _ hk])⟩⟩

theorem rawRing_poly_surj (i : Fin 3) :
    Function.Surjective (Polynomial.eval₂RingHom (polyToRaw (K := K) i) (rawNil i)) := by
  intro x
  let y := (x : Sq K)
  have hy : Supports y.fst 0 {i} ∧ Supports y.snd (-3) {i} := x.property
  let z := y.snd * single (frameExp i 3) 1
  have hz : Supports z 0 {i} := by
    have hfr : Supports (single (frameExp i 3) (1 : K)) 3 {i} :=
      supports_single _ _ (frameExp_degree _ _) (fun k hk => by rw [frameExp_off i k _ hk])
    simpa only [Int.reduceNeg, Int.reduceAdd] using hy.2.mul hfr
  obtain ⟨f, hf⟩ := polyToLaur_surj_on i y.fst hy.1
  obtain ⟨g, hg⟩ := polyToLaur_surj_on i z hz
  refine ⟨Polynomial.C f + Polynomial.C g * Polynomial.X, ?_⟩
  simp only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · change polyToLaur i f + polyToLaur i g * 0 = y.fst
    simpa using hf
  · change 0 + (polyToLaur i g * single (frameExp i (-3)) 1 + 0 * 0) = y.snd
    rw [zero_add, zero_mul, add_zero]
    change polyToLaur i g * single (frameExp i (-3)) 1 = y.snd
    rw [hg, mul_assoc, single_mul_single, frameExp_cancel, mul_one, ← AddMonoidAlgebra.one_def, mul_one]

theorem rawRing_noetherian (i : Fin 3) : IsNoetherianRing (rawRing K {i}) :=
  isNoetherianRing_of_surjective _ _ _ (rawRing_poly_surj i)

theorem thickening_noetherian (K : Type u) [Field K] : IsNoetherian (thickening K) := by
  let 𝒰 := (thickeningGlue K).openCover
  letI : Finite 𝒰.I₀ := inferInstanceAs (Finite (ULift (Fin 3)))
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change IsAffine (chart K (patch i.down))
    infer_instance
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := 𝒰)).2
  intro i
  change IsNoetherianRing Γ(chart K (patch i.down), ⊤)
  letI := rawRing_noetherian (K := K) i.down
  exact isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (rawRing K (patch i.down)))).symm.commRingCatIsoToRingEquiv

def rawPairLeft (i j : Fin 3) : rawRing K (patch i) →+* rawRing K (overlap i j) :=
  rawInclusion Set.subset_union_left

def rawPairRight (i j : Fin 3) : rawRing K (patch j) →+* rawRing K (overlap i j) :=
  (rawTransition (overlap i j) i j (mem_overlap_left _ _) (mem_overlap_right _ _)).comp
    (rawInclusion Set.subset_union_right)

theorem rawPairRight_spec (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (rawPairRight (K := K) i j)) =
      overlapChange i j ≫ overlapToChart j i := by
  unfold overlapChange overlapToChart chartMap chartRes rawPairRight
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, rawInclusion_comp]

theorem rawPair_constants (i j : Fin 3) :
    (rawPairLeft i j).comp (rawConstants (K := K) (patch i)) =
      (rawPairRight i j).comp (rawConstants (patch j)) := by
  unfold rawPairLeft rawPairRight
  rw [RingHom.comp_assoc,
    show (rawInclusion Set.subset_union_right).comp (rawConstants (K := K) (patch j)) =
        rawConstants (overlap i j) from rfl, rawTransition_constants]
  rfl

def rawRatio (i j : Fin 3) : rawRing K (patch i) :=
  ⟨liftedMonomial (ratioExp 1 i j) 1 0, ratio_mem i j (by simp) 1⟩

theorem rawPair_ratio_mul (i j : Fin 3) :
    rawPairLeft (K := K) i j (rawRatio i j) * rawPairRight i j (rawRatio j i) = 1 := by
  apply Subtype.ext
  change liftedMonomial (ratioExp 1 i j) (1 : K) 0 *
    twist (frameWeight j - frameWeight i) (liftedMonomial (ratioExp 1 j i) 1 0) = 1
  have hw : (frameWeight j - frameWeight i) (ratioExp 1 j i) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [frameWeight, weight, ratioExp, Pi.single_apply]
  rw [twist_liftedMonomial, hw, Int.cast_zero, AddMonoidAlgebra.single_zero, add_zero,
    liftedMonomial_mul, ratioExp_neg 1 i j, add_neg_cancel, mul_one, add_zero]
  apply TrivSqZeroExt.ext
  · exact AddMonoidAlgebra.one_def.symm
  · exact mul_zero _

def chartPairDesc (i j : Fin 3) :
    pushout (CommRingCat.ofHom (rawConstants (K := K) (patch i)))
      (CommRingCat.ofHom (rawConstants (K := K) (patch j))) ⟶
      CommRingCat.of (rawRing K (overlap i j)) :=
  pushout.desc (CommRingCat.ofHom (rawPairLeft i j)) (CommRingCat.ofHom (rawPairRight i j))
    (by rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, rawPair_constants])

theorem chartPairDesc_surjective (i j : Fin 3) :
    Function.Surjective (chartPairDesc (K := K) i j) := by
  letI : Algebra (rawRing K (patch i)) (rawRing K (overlap i j)) := (rawPairLeft i j).toAlgebra
  haveI hloc : IsLocalization.Away (rawRatio (K := K) i j) (rawRing K (overlap i j)) :=
    rawInclusion_localization (patch i) i j (by simp)
  let f := (chartPairDesc (K := K) i j).hom
  let g := (pushout.inl (CommRingCat.ofHom (rawConstants (K := K) (patch i)))
    (CommRingCat.ofHom (rawConstants (K := K) (patch j)))).hom
  let h := (pushout.inr (CommRingCat.ofHom (rawConstants (K := K) (patch i)))
    (CommRingCat.ofHom (rawConstants (K := K) (patch j)))).hom
  have hg (x : rawRing K (patch i)) : f (g x) = rawPairLeft i j x := by
    change ((pushout.inl _ _ ≫ chartPairDesc i j).hom) x = _
    rw [chartPairDesc, pushout.inl_desc]
    rfl
  have hh (x : rawRing K (patch j)) : f (h x) = rawPairRight i j x := by
    change ((pushout.inr _ _ ≫ chartPairDesc i j).hom) x = _
    rw [chartPairDesc, pushout.inr_desc]
    rfl
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (rawRatio (K := K) i j) z
  change z * (rawPairLeft i j (rawRatio i j)) ^ n = rawPairLeft i j a at ha
  refine ⟨g a * (h (rawRatio j i)) ^ n, ?_⟩
  change f _ = z
  rw [map_mul, map_pow, hg, hh, ← ha, mul_assoc, ← mul_pow, rawPair_ratio_mul, one_pow, mul_one]

set_option maxHeartbeats 800000 in
theorem thickening_separated_toBase (K : Type u) [Field K] : IsSeparated (thickeningToBase K) := by
  let D := thickeningGlue K
  let 𝒰 := D.openCover
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change IsAffine (chart K (patch i.down))
    infer_instance
  let Q : AffineTargetMorphismProperty.{u} :=
    fun X _ f => IsAffine X ∧ Function.Surjective f.appTop
  letI hAff : HasAffineProperty @IsClosedImmersion.{u} Q := IsClosedImmersion.hasAffineProperty
  letI : Q.IsLocal := @HasAffineProperty.isLocal_affineProperty _ _ hAff
  constructor
  apply (HasAffineProperty.diagonal_iff @IsClosedImmersion.{u} (Q := Q)).mp
  apply AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) (thickeningToBase K) 𝒰
  intro i j
  change ULift (Fin 3) at i j
  let g₁ := D.ι i
  let g₂ := D.ι j
  have hp : IsPullback (D.f i j) (D.t i j ≫ D.f j i) g₁ g₂ :=
    ⟨⟨(D.glue_condition i j).symm⟩, ⟨D.vPullbackConeIsLimit i j⟩⟩
  let r := CommRingCat.ofHom (rawConstants (K := K) (patch i.down))
  let s := CommRingCat.ofHom (rawConstants (K := K) (patch j.down))
  let q := (isPullback_SpecMap_pushout r s).isoPullback
  let e : pullback (g₁ ≫ thickeningToBase K) (g₂ ≫ thickeningToBase K) ≅
      pullback (Spec.map r) (Spec.map s) :=
    pullback.congrHom (thickeningι_toBase i) (thickeningι_toBase j)
  have ef : e.hom ≫ pullback.fst (Spec.map r) (Spec.map s) =
      pullback.fst (g₁ ≫ thickeningToBase K) (g₂ ≫ thickeningToBase K) := by
    dsimp [e, pullback.congrHom, pullback.map]
    erw [pullback.lift_fst, Category.comp_id]
  have es : e.hom ≫ pullback.snd (Spec.map r) (Spec.map s) =
      pullback.snd (g₁ ≫ thickeningToBase K) (g₂ ≫ thickeningToBase K) := by
    dsimp [e, pullback.congrHom, pullback.map]
    erw [pullback.lift_snd, Category.comp_id]
  have heq : hp.isoPullback.hom ≫ pullback.mapDesc g₁ g₂ (thickeningToBase K) ≫
      e.hom = Spec.map (chartPairDesc i.down j.down) ≫ q.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ef]
      erw [pullback.lift_fst, Category.comp_id, hp.isoPullback_hom_fst, Category.assoc,
        (isPullback_SpecMap_pushout r s).isoPullback_hom_fst, ← Spec.map_comp]
      rw [chartPairDesc, pushout.inl_desc]
      rfl
    · rw [Category.assoc, Category.assoc, es]
      erw [pullback.lift_snd, Category.comp_id, hp.isoPullback_hom_snd, Category.assoc,
        (isPullback_SpecMap_pushout r s).isoPullback_hom_snd]
      change overlapChange i.down j.down ≫ overlapToChart j.down i.down =
        Spec.map (chartPairDesc i.down j.down) ≫ Spec.map (pushout.inr r s)
      have hj : overlapChange (K := K) i.down j.down ≫ overlapToChart j.down i.down =
          Spec.map (CommRingCat.ofHom (rawPairRight (K := K) i.down j.down)) :=
        (rawPairRight_spec (K := K) i.down j.down).symm
      erw [hj]
      have h : pushout.inr r s ≫ chartPairDesc i.down j.down =
          CommRingCat.ofHom (rawPairRight (K := K) i.down j.down) := by
        dsimp only [r, s, chartPairDesc]
        exact pushout.inr_desc _ _ _
      exact (congrArg (fun g => Spec.map g) h).symm.trans (Spec.map_comp _ _)
  have hspec : IsClosedImmersion (Spec.map (chartPairDesc (K := K) i.down j.down)) :=
    IsClosedImmersion.spec_of_surjective _ (chartPairDesc_surjective _ _)
  haveI hc : IsClosedImmersion (hp.isoPullback.hom ≫
      pullback.mapDesc g₁ g₂ (thickeningToBase K) ≫ e.hom) := by
    rw [heq]
    haveI : IsIso q.hom := q.isIso_hom
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ q.hom).mpr hspec
  haveI hm : IsClosedImmersion (pullback.mapDesc g₁ g₂ (thickeningToBase K)) := by
    have h₁ := (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      hp.isoPullback.hom _).mp hc
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e.hom).mp h₁
  letI : IsAffine (D.U i) := inferInstanceAs (IsAffine (chart K (patch i.down)))
  letI : IsAffine (D.U j) := inferInstanceAs (IsAffine (chart K (patch j.down)))
  exact IsClosedImmersion.isAffine_surjective_of_isAffine (pullback.mapDesc g₁ g₂ (thickeningToBase K))

theorem thickening_separated (K : Type u) [Field K] : (thickening K).IsSeparated := by
  haveI := thickening_separated_toBase K
  constructor
  rw [← terminal.comp_from (thickeningToBase K)]
  infer_instance

theorem support_inverse_monomial (s : Set (Fin 3)) {m : Exp} {c : K} {q : Laur K}
    (hq : Supports q 0 s) (h : (single m c : Laur K) * q = 1) :
    ∀ k ∉ s, 0 ≤ -m k := by
  have hcoeff := congrArg (fun p : Laur K => p.coeff 0) h
  change ((single m c : Laur K) * q).coeff 0 = _ at hcoeff
  rw [mul_comm, monomial_coeff_shift, zero_sub, AddMonoidAlgebra.one_def] at hcoeff
  have hnz : q.coeff (-m) ≠ 0 := by
    intro hh
    rw [hh, zero_mul, coeff_single, Finsupp.single_eq_same] at hcoeff
    exact zero_ne_one hcoeff
  exact (hq _ hnz).2

theorem unit_liftedMonomial {s : Set (Fin 3)} (x : (rawRing K s)ˣ) :
    ∃ m : Exp, ∃ c : K, ∃ p : Laur K, c ≠ 0 ∧ degree m = 0 ∧
      (∀ k ∉ s, m k = 0) ∧ Supports p (-3) s ∧
      ((x : rawRing K s) : Sq K) = liftedMonomial m c p := by
  let a := ((x : rawRing K s) : Sq K)
  let b := (((x⁻¹ : (rawRing K s)ˣ) : rawRing K s) : Sq K)
  have hab : a.fst * b.fst = 1 :=
    congrArg (fun y : rawRing K s => (y : Sq K).fst) x.mul_inv
  obtain ⟨m, c, hc, hm⟩ := laur_eq_single_of_mul_eq_one a.fst b.fst hab
  have ha : Supports a.fst 0 s ∧ Supports a.snd (-3) s := (x : rawRing K s).property
  have hb : Supports b.fst 0 s := ((x⁻¹ : (rawRing K s)ˣ) : rawRing K s).property.1
  obtain ⟨hd, hpos⟩ := ha.1 m (by simpa [hm] using hc)
  have hneg := support_inverse_monomial s hb (by simpa only [hm] using hab)
  have hz (k : Fin 3) (hk : k ∉ s) : m k = 0 := by
    have h₁ := hpos k hk
    have h₂ := hneg k hk
    omega
  have hnd : degree (-m) = 0 := by
    have h := degree_add m (-m)
    rw [add_neg_cancel, hd, zero_add] at h
    exact h.symm
  let p := a.snd * single (-m) c⁻¹
  refine ⟨m, c, p, hc, hd, hz, ?_, ?_⟩
  · have hh : Supports (single (-m) c⁻¹) 0 s :=
      supports_single _ _ hnd (by intro k hk; simp [hz k hk])
    simpa only [add_zero] using ha.2.mul hh
  · apply TrivSqZeroExt.ext hm
    change a.snd = single m c * (a.snd * single (-m) c⁻¹)
    rw [mul_left_comm, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc,
      ← AddMonoidAlgebra.one_def, mul_one]

theorem cyclic_unit_exponent {m : Exp} (i : Fin 3) (hd : degree m = 0)
    (h : ∀ k ∉ ({i, i + 1} : Set (Fin 3)), m k = 0) :
    m = ratioExp (m (i + 1)) i (i + 1) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [degree, ratioExp_apply] at hd ⊢
  all_goals
    first
    | rfl
    | have h' := h 0 (by decide)
      omega
    | have h' := h 1 (by decide)
      omega
    | have h' := h 2 (by decide)
      omega

theorem cyclic_unit_lift (i : Fin 3) (x : (rawRing K {i, i + 1})ˣ) :
    ∃ d : ℤ, ∃ c : K, ∃ p : Laur K, c ≠ 0 ∧ Supports p (-3) {i, i + 1} ∧
      ((x : rawRing K {i, i + 1}) : Sq K) = liftedMonomial (ratioExp d i (i + 1)) c p := by
  obtain ⟨m, c, p, hc, hd, h, hp, heq⟩ := unit_liftedMonomial x
  refine ⟨m (i + 1), c, p, hc, hp, ?_⟩
  rw [heq, ← cyclic_unit_exponent i hd h]

theorem allowed_cyclic_unit_product [CharZero K]
    (x₀ : (rawRing K {0, 1})ˣ) (x₁ : (rawRing K {1, 2})ˣ) (x₂ : (rawRing K {2, 0})ˣ)
    (h : ((x₀ : rawRing K {0, 1}) : Sq K) *
      twist (weight 2) ((x₁ : rawRing K {1, 2}) : Sq K) *
      twist (-weight 1) ((x₂ : rawRing K {2, 0}) : Sq K) = 1) :
    ∃ c₀ c₁ c₂ : K, c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      ((x₀ : rawRing K {0, 1}) : Sq K).fst = single 0 c₀ ∧
      ((x₁ : rawRing K {1, 2}) : Sq K).fst = single 0 c₁ ∧
      ((x₂ : rawRing K {2, 0}) : Sq K).fst = single 0 c₂ := by
  obtain ⟨a, c₀, p₀, hc₀, hp₀, hx₀⟩ := cyclic_unit_lift (K := K) 0 x₀
  obtain ⟨b, c₁, p₁, hc₁, hp₁, hx₁⟩ := cyclic_unit_lift (K := K) 1 x₁
  obtain ⟨c, c₂, p₂, hc₂, hp₂, hx₂⟩ := cyclic_unit_lift (K := K) 2 x₂
  change ((x₀ : rawRing K {0, 1}) : Sq K) = liftedMonomial (ratioExp a 0 1) c₀ p₀ at hx₀
  change ((x₁ : rawRing K {1, 2}) : Sq K) = liftedMonomial (ratioExp b 1 2) c₁ p₁ at hx₁
  change ((x₂ : rawRing K {2, 0}) : Sq K) = liftedMonomial (ratioExp c 2 0) c₂ p₂ at hx₂
  rw [hx₀, hx₁, hx₂] at h
  have hz : (-weight 1) (ratioExp c 2 0) = 0 := by simp [weight, ratioExp_apply]
  rw [twist_liftedMonomial (-weight 1), hz, Int.cast_zero, AddMonoidAlgebra.single_zero, add_zero] at h
  let m := ratioExp a 0 1 + ratioExp b 1 2 + ratioExp c 2 0
  have hf := congrArg (fun z : Sq K => z.fst) h
  change (single (ratioExp a 0 1) c₀ : Laur K) * single (ratioExp b 1 2) c₁ *
    single (ratioExp c 2 0) c₂ = 1 at hf
  rw [single_mul_single, single_mul_single] at hf
  have hm : m = 0 := by
    by_contra hn
    have hcoeff := congrArg (fun z : Laur K => z.coeff m) hf
    have hcc : c₀ * c₁ * c₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂
    apply hcc
    simpa [m, AddMonoidAlgebra.one_def, Finsupp.single_eq_of_ne hn] using hcoeff
  have hab : a = b := by
    have h₁ := congrFun hm (1 : Fin 3)
    simp [m, ratioExp_apply] at h₁
    omega
  have hac : a = c := by
    have h₀ := congrFun hm (0 : Fin 3)
    simp [m, ratioExp_apply] at h₀
    omega
  subst b c
  have hzero : a = 0 := by
    by_contra ha
    exact three_lifts_ne_one a ha c₀ c₁ c₂ p₀ p₁ p₂ hp₀ hp₁ hp₂ h
  subst a
  refine ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, ?_, ?_, ?_⟩
  · rw [hx₀, ratioExp_zero]; rfl
  · rw [hx₁, ratioExp_zero]; rfl
  · rw [hx₂, ratioExp_zero]; rfl


def redRing (K : Type*) [Field K] (s : Set (Fin 3)) : Subring (Laur K) where
  carrier := {f | Supports f 0 s}
  zero_mem' := supports_zero _ _
  one_mem' := supports_one _
  add_mem' := Supports.add
  neg_mem' := Supports.neg
  mul_mem' {a b} hf hg := by
    change Supports (a * b) 0 s
    exact (zero_add (0 : ℤ)) ▸ (Supports.mul hf hg)

def redOfRaw (s : Set (Fin 3)) : rawRing K s →+* redRing K s :=
  (((TrivSqZeroExt.fstHom (Laur K) (Laur K) (Laur K)).toRingHom).comp (rawRing K s).subtype).codRestrict
    (redRing K s) (fun x => x.property.1)

def rawOfRed (s : Set (Fin 3)) : redRing K s →+* rawRing K s :=
  ((TrivSqZeroExt.inlHom (Laur K) (Laur K)).comp (redRing K s).subtype).codRestrict
    (rawRing K s) (fun x => ⟨x.property, supports_zero _ _⟩)

theorem redOfRaw_surjective (s : Set (Fin 3)) :
    Function.Surjective (redOfRaw (K := K) s) :=
  fun x => ⟨rawOfRed s x, rfl⟩

theorem polyToLaur_injective (i : Fin 3) : Function.Injective (polyToLaur (K := K) i) := by
  intro a b h
  ext m
  have h' := congrArg (fun p : Laur K => p.coeff (polyExp i m)) h
  change (Finsupp.mapDomain (polyExp i) (AddMonoidAlgebra.coeff a)) (polyExp i m) =
    (Finsupp.mapDomain (polyExp i) (AddMonoidAlgebra.coeff b)) (polyExp i m) at h'
  simpa only [Finsupp.mapDomain_apply (polyExp_injective i), MvPolynomial.coeff] using h'

def polyRedEquiv (i : Fin 3) : MvPolynomial (Fin 2) K ≃+* redRing K (patch i) :=
  RingEquiv.ofBijective ((polyToLaur i).codRestrict _ (polyToLaur_support i)) <| by
    constructor
    · intro a b h
      exact polyToLaur_injective i (congrArg Subtype.val h)
    · intro x
      obtain ⟨a, ha⟩ := polyToLaur_surj_on i x.val x.property
      exact ⟨a, Subtype.ext ha⟩

theorem laur_isDomain (K : Type*) [Field K] : IsDomain (Laur K) := by
  let e : Exp →+ Lex Exp := ⟨⟨toLex, rfl⟩, fun _ _ => rfl⟩
  letI : UniqueSums Exp := UniqueSums.of_injective_addHom e.toAddHom (fun _ _ h => toLex.injective h) inferInstance
  infer_instance

theorem red_isDomain (s : Set (Fin 3)) : IsDomain (redRing K s) := by
  letI := laur_isDomain K
  infer_instance

theorem redOfRaw_ker (s : Set (Fin 3)) :
    RingHom.ker (redOfRaw (K := K) s) = nilradical (rawRing K s) := by
  letI := red_isDomain (K := K) s
  ext x
  change redOfRaw s x = 0 ↔ IsNilpotent x
  constructor
  · intro h
    have hx : (x : Sq K).fst = 0 := congrArg Subtype.val h
    refine ⟨2, Subtype.ext (TrivSqZeroExt.ext ?_ ?_)⟩
    · simp [pow_two, hx]
    · simp [pow_two, sq_snd_mul, hx]
  · intro hx
    exact IsNilpotent.eq_zero (hx.map (redOfRaw s))

abbrev polGrad (K : Type*) [Field K] := MvPolynomial.homogeneousSubmodule (Fin 3) K

local instance polGradInstance (K : Type*) [Field K] : GradedAlgebra (polGrad K) :=
  MvPolynomial.gradedAlgebra

def natExp : (Fin 3 →₀ ℕ) →+ Exp where
  toFun a i := a i
  map_zero' := rfl
  map_add' a b := by ext i; simp

theorem natExp_injective : Function.Injective natExp := by
  intro a b h
  ext i
  exact Int.ofNat_inj.mp (congrFun h i)

theorem degree_natExp (a : Fin 3 →₀ ℕ) : degree (natExp a) = a.degree := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [degree, natExp]

def homPolyLaur : MvPolynomial (Fin 3) K →+* Laur K :=
  AddMonoidAlgebra.mapDomainRingHom K natExp

theorem homPolyLaur_monomial (a : Fin 3 →₀ ℕ) (c : K) :
    homPolyLaur (MvPolynomial.monomial a c) = single (natExp a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem homPolyLaur_injective : Function.Injective (homPolyLaur (K := K)) := by
  intro a b h
  ext m
  have h' := congrArg (fun p : Laur K => p.coeff (natExp m)) h
  change (Finsupp.mapDomain natExp (AddMonoidAlgebra.coeff a)) (natExp m) =
    (Finsupp.mapDomain natExp (AddMonoidAlgebra.coeff b)) (natExp m) at h'
  simpa only [Finsupp.mapDomain_apply natExp_injective, MvPolynomial.coeff] using h'

theorem homPolyLaur_support {p : MvPolynomial (Fin 3) K} {d : ℕ}
    (h : p ∈ polGrad K d) : Supports (homPolyLaur p) d ∅ := by
  intro m hm
  change (Finsupp.mapDomain natExp (AddMonoidAlgebra.coeff p)) m ≠ 0 at hm
  have hr : m ∈ Set.range natExp := by
    by_contra hn
    exact hm (Finsupp.mapDomain_of_notMem_range _ _ hn)
  obtain ⟨a, rfl⟩ := hr
  rw [Finsupp.mapDomain_apply natExp_injective] at hm
  refine ⟨?_, fun i _ => Int.natCast_nonneg _⟩
  rw [degree_natExp]
  rw [Finsupp.degree_eq_weight_one]
  exact congrArg (fun n : ℕ => (n : ℤ)) (h hm)

def denPoly (K : Type*) [Field K] (a : Fin 3 →₀ ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.monomial a 1

theorem denPoly_homogeneous (a : Fin 3 →₀ ℕ) : denPoly K a ∈ polGrad K a.degree :=
  MvPolynomial.isHomogeneous_monomial _ rfl

theorem single_exp_mul_neg (m : Exp) :
    (single m (1 : K) : Laur K) * single (-m) 1 = 1 := by
  rw [single_mul_single, mul_one, add_neg_cancel, ← AddMonoidAlgebra.one_def]

theorem homPolyLaur_unit (a : Fin 3 →₀ ℕ) :
    IsUnit (homPolyLaur (denPoly K a)) := by
  rw [denPoly, homPolyLaur_monomial]
  exact isUnit_iff_exists_inv.mpr ⟨single (-natExp a) 1, single_exp_mul_neg _⟩

def awayLaur (a : Fin 3 →₀ ℕ) :
    HomogeneousLocalization.Away (polGrad K) (denPoly K a) →+* Laur K :=
  (IsLocalization.Away.lift (denPoly K a) (S := Localization.Away _) (homPolyLaur_unit a)).comp
    (algebraMap _ (Localization.Away (denPoly K a)))

theorem awayLaur_mk (a : Fin 3 →₀ ℕ) (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ polGrad K (n • a.degree)) :
    awayLaur a (HomogeneousLocalization.Away.mk (polGrad K) (denPoly_homogeneous a) n p hp) =
      homPolyLaur p * single (-(n • natExp a)) 1 := by
  change Localization.awayLift homPolyLaur (denPoly K a) (homPolyLaur_unit a)
    (HomogeneousLocalization.Away.mk (polGrad K) (denPoly_homogeneous a) n p hp).val = _
  rw [HomogeneousLocalization.Away.val_mk]
  have hv : homPolyLaur (denPoly K a) * single (-natExp a) 1 = 1 := by
    rw [denPoly, homPolyLaur_monomial, single_exp_mul_neg]
  rw [Localization.awayLift_mk (hv := hv)]
  congr 1
  clear hp
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, single_mul_single, succ_nsmul, neg_add, mul_one]

theorem awayLaur_injective (a : Fin 3 →₀ ℕ) :
    Function.Injective (awayLaur (K := K) a) := by
  letI := laur_isDomain K
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (polGrad K)
    (denPoly_homogeneous a) x
  rw [awayLaur_mk, mul_eq_zero] at h
  have hz : p = 0 := homPolyLaur_injective <| by
    simpa only [map_zero] using h.resolve_right (by simp [single_eq_zero])
  subst p
  ext
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]


def degreeHom : Exp →+ ℤ :=
  { toFun := degree
    map_zero' := by simp [degree]
    map_add' := degree_add }

theorem degree_denShift (a : Fin 3 →₀ ℕ) (n : ℕ) :
    degree (n • natExp a) = (n • a.degree : ℕ) := by
  change degreeHom (n • natExp a) = _
  rw [map_nsmul, show degreeHom (natExp a) = a.degree from degree_natExp a]
  simp

theorem awayLaur_support (a : Fin 3 →₀ ℕ) (z : HomogeneousLocalization.Away
    (polGrad K) (denPoly K a)) : Supports (awayLaur a z) 0 (a.support : Set (Fin 3)) := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (polGrad K)
    (denPoly_homogeneous a) z
  rw [awayLaur_mk]
  have hs : Supports (single (-(n • natExp a)) (1 : K)) (-(n • a.degree : ℕ) : ℤ)
      (a.support : Set (Fin 3)) := by
    apply supports_single
    · change degreeHom (-(n • natExp a)) = _
      rw [map_neg, show degreeHom (n • natExp a) = _ from degree_denShift a n]
    · intro i hi
      have hz : a i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [Pi.neg_apply, Pi.smul_apply, natExp, hz]
  have hp' := (homPolyLaur_support hp).mono (Set.empty_subset (a.support : Set (Fin 3)))
  simpa only [add_neg_cancel] using hp'.mul hs

theorem exists_homPolyLaur {f : Laur K} {n : ℕ} (h : Supports f n ∅) :
    ∃ p : MvPolynomial (Fin 3) K, p ∈ polGrad K n ∧ homPolyLaur p = f := by
  let p : MvPolynomial (Fin 3) K := AddMonoidAlgebra.comapDomain natExp natExp_injective f
  have he : homPolyLaur p = f := by
    ext m
    change (Finsupp.mapDomain natExp (f.coeff.comapDomain _ natExp_injective.injOn)) m = f.coeff m
    by_cases hr : m ∈ Set.range natExp
    · obtain ⟨b, rfl⟩ := hr
      rw [Finsupp.mapDomain_apply natExp_injective, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
      by_contra hn
      have hm := (h m (Ne.symm hn)).2
      let b := Finsupp.equivFunOnFinite.symm (fun i => (m i).toNat)
      apply hr
      refine ⟨b, funext fun i => ?_⟩
      simpa [b, natExp] using Int.toNat_of_nonneg (hm i (by simp))
  refine ⟨p, ?_, he⟩
  intro b hb
  apply Int.ofNat_inj.mp
  change ((Finsupp.weight (fun _ : Fin 3 => 1) b : ℕ) : ℤ) = _
  rw [← Finsupp.degree_eq_weight_one, ← degree_natExp]
  apply (h (natExp b) ?_).1
  rw [← he]
  change (Finsupp.mapDomain natExp (AddMonoidAlgebra.coeff p)) (natExp b) ≠ 0
  rw [Finsupp.mapDomain_apply natExp_injective]
  exact hb

theorem awayLaur_surj_on (a : Fin 3 →₀ ℕ) (f : Laur K)
    (hf : Supports f 0 (a.support : Set (Fin 3))) :
    ∃ z : HomogeneousLocalization.Away (polGrad K) (denPoly K a), awayLaur a z = f := by
  classical
  choose b hb using fun i : Fin 3 => exists_bound f 0 i
  let n := Finset.univ.sup b
  have hn (i : Fin 3) : b i ≤ n := Finset.le_sup (Finset.mem_univ i)
  have hnext : Supports (f * single (n • natExp a) 1) (n • a.degree : ℕ) ∅ := by
    intro m hm
    have hcoeff : f.coeff (m - n • natExp a) ≠ 0 := by
      simpa only [monomial_coeff_shift, mul_one] using hm
    have hdegree := (hf _ hcoeff).1
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← sub_add_cancel m (n • natExp a)]
      rw [degree_add, hdegree, zero_add, degree_denShift]
    · intro i _
      have he : (n • natExp a) i = (n : ℤ) * (a i : ℤ) := by
        simp [Pi.smul_apply, natExp, nsmul_eq_mul]
      by_cases hi : a i = 0
      · have hs := (hf _ hcoeff).2 i (by simpa using hi)
        change 0 ≤ m i - (n • natExp a) i at hs
        simpa [he, hi] using hs
      · have hs := (hb i).1 _ (Finsupp.mem_support_iff.mpr hcoeff)
        have ha : (1 : ℤ) ≤ a i := by exact_mod_cast (Nat.pos_of_ne_zero hi)
        have hl := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg n)
        have hn' : (b i : ℤ) ≤ n := by exact_mod_cast hn i
        change -(b i : ℤ) ≤ m i - (n • natExp a) i at hs
        rw [he] at hs
        omega
  obtain ⟨p, hp, he⟩ := exists_homPolyLaur hnext
  refine ⟨HomogeneousLocalization.Away.mk (polGrad K) (denPoly_homogeneous a) n p hp, ?_⟩
  rw [awayLaur_mk, he, mul_assoc, single_exp_mul_neg, mul_one]

def awayRedEquiv (a : Fin 3 →₀ ℕ) :
    HomogeneousLocalization.Away (polGrad K) (denPoly K a) ≃+* redRing K a.support :=
  RingEquiv.ofBijective ((awayLaur a).codRestrict _ (awayLaur_support a)) <|
    ⟨fun _ _ h => awayLaur_injective a (congrArg Subtype.val h), fun f => by
      obtain ⟨z, hz⟩ := awayLaur_surj_on a f.val f.property
      exact ⟨z, Subtype.ext hz⟩⟩


theorem sq_mul_right_cancel {a b c : Sq K} (ha : a.fst ≠ 0) (h : b * a = c * a) :
    b = c := by
  letI := laur_isDomain K
  have hf : b.fst = c.fst := mul_right_cancel₀ ha (congrArg (fun z : Sq K => z.fst) h)
  apply TrivSqZeroExt.ext hf
  have hs := congrArg (fun z : Sq K => z.snd) h
  rw [sq_snd_mul, sq_snd_mul, hf] at hs
  have hp := add_left_cancel hs
  exact mul_right_cancel₀ ha hp

theorem unit_of_raw_span_eq {s : Set (Fin 3)} {a b : rawRing K s}
    (ha : (a : Sq K).fst ≠ 0) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u : (rawRing K s)ˣ, a = (u : rawRing K s) * b := by
  have hab : a ∈ Ideal.span {b} := h ▸ Ideal.subset_span (Set.mem_singleton a)
  have hba : b ∈ Ideal.span {a} := h.symm ▸ Ideal.subset_span (Set.mem_singleton b)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hab
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hba
  have ht' : a = t * b := by simpa [mul_comm] using ht
  have hv' : b = v * a := by simpa [mul_comm] using hv
  have hone : t * v = 1 := by
    apply Subtype.ext
    apply sq_mul_right_cancel ha
    change ((t : Sq K) * (v : Sq K)) * (a : Sq K) = 1 * (a : Sq K)
    rw [one_mul, mul_assoc, ← show (b : Sq K) = (v : Sq K) * (a : Sq K) from congrArg Subtype.val hv',
      ← show (a : Sq K) = (t : Sq K) * (b : Sq K) from congrArg Subtype.val ht']
  exact ⟨⟨t, v, hone, by simpa [mul_comm] using hone⟩, ht'⟩

theorem cyclic_principal_constant [CharZero K]
    (a₀ : rawRing K (patch 0)) (a₁ : rawRing K (patch 1)) (a₂ : rawRing K (patch 2))
    (ha₀ : (a₀ : Sq K).fst ≠ 0) (ha₁ : (a₁ : Sq K).fst ≠ 0) (ha₂ : (a₂ : Sq K).fst ≠ 0)
    (h₀ : Ideal.span {rawPairLeft 0 1 a₀} = Ideal.span {rawPairRight 0 1 a₁})
    (h₁ : Ideal.span {rawPairLeft 1 2 a₁} = Ideal.span {rawPairRight 1 2 a₂})
    (h₂ : Ideal.span {rawPairLeft 2 0 a₂} = Ideal.span {rawPairRight 2 0 a₀}) :
    ∃ c : K, c ≠ 0 ∧ (a₀ : Sq K).fst = single 0 c := by
  obtain ⟨u₀, hu₀⟩ := unit_of_raw_span_eq (a := rawPairLeft 0 1 a₀) ha₀ h₀
  obtain ⟨u₁, hu₁⟩ := unit_of_raw_span_eq (a := rawPairLeft 1 2 a₁) ha₁ h₁
  obtain ⟨u₂, hu₂⟩ := unit_of_raw_span_eq (a := rawPairLeft 2 0 a₂) ha₂ h₂
  have e₀ := congrArg Subtype.val hu₀
  have e₁ := congrArg Subtype.val hu₁
  have e₂ := congrArg Subtype.val hu₂
  change (a₀ : Sq K) = ↑(↑u₀ : rawRing K (overlap 0 1)) * twist (frameWeight 1 - frameWeight 0) (a₁ : Sq K) at e₀
  change (a₁ : Sq K) = ↑(↑u₁ : rawRing K (overlap 1 2)) * twist (frameWeight 2 - frameWeight 1) (a₂ : Sq K) at e₁
  change (a₂ : Sq K) = ↑(↑u₂ : rawRing K (overlap 2 0)) * twist (frameWeight 0 - frameWeight 2) (a₀ : Sq K) at e₂
  have hcocycle :
      (↑(↑u₀ : rawRing K (overlap 0 1)) : Sq K) * twist (weight 2) ↑(↑u₁ : rawRing K (overlap 1 2)) *
        twist (-weight 1) ↑(↑u₂ : rawRing K (overlap 2 0)) = 1 := by
    apply sq_mul_right_cancel ha₀
    rw [one_mul]
    have h := e₀
    conv_rhs at h => rw [e₁, map_mul, twist_comp_apply, e₂, map_mul, twist_comp_apply]
    have hw₁ : (frameWeight 1 - frameWeight 0) + (frameWeight 2 - frameWeight 1) =
        frameWeight 2 - frameWeight 0 := by abel
    have hw₂ : (frameWeight 2 - frameWeight 0) + (frameWeight 0 - frameWeight 2) = 0 := by abel
    rw [hw₁, hw₂, twist_zero_apply, ← mul_assoc, ← mul_assoc] at h
    simpa [frameWeight] using h.symm
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hf₀, hf₁, hf₂⟩ :=
    allowed_cyclic_unit_product u₀ u₁ u₂ hcocycle
  have ep₀ := congrArg (fun x : Sq K => x.fst) e₀
  have ep₁ := congrArg (fun x : Sq K => x.fst) e₁
  change (a₀ : Sq K).fst = (↑(↑u₀ : rawRing K (overlap 0 1)) : Sq K).fst * (a₁ : Sq K).fst at ep₀
  change (a₁ : Sq K).fst = (↑(↑u₁ : rawRing K (overlap 1 2)) : Sq K).fst * (a₂ : Sq K).fst at ep₁
  rw [hf₀] at ep₀
  rw [hf₁] at ep₁
  have hz (m : Exp) (hm : (a₀ : Sq K).fst.coeff m ≠ 0) : m = 0 := by
    have hg₁ : (a₁ : Sq K).fst.coeff m ≠ 0 := by
      intro hz
      apply hm
      rw [ep₀, mul_comm (single 0 c₀), monomial_coeff_shift, sub_zero, hz, zero_mul]
    have hg₂ : (a₂ : Sq K).fst.coeff m ≠ 0 := by
      intro hz
      apply hg₁
      rw [ep₁, mul_comm (single 0 c₁), monomial_coeff_shift, sub_zero, hz, zero_mul]
    obtain ⟨hd, hp₀⟩ := a₀.property.1 m hm
    have h0 : 0 ≤ m 0 := (a₁.property.1 m hg₁).2 0 (by decide)
    have h1 : 0 ≤ m 1 := hp₀ 1 (by decide)
    have h2 : 0 ≤ m 2 := hp₀ 2 (by decide)
    funext i
    fin_cases i <;> simp [degree] at hd ⊢ <;> omega
  let c := (a₀ : Sq K).fst.coeff 0
  have he : (a₀ : Sq K).fst = single 0 c := by
    ext m
    by_cases hm : m = 0
    · subst m
      simp [c]
    · rw [coeff_single, Finsupp.single_eq_of_ne hm]
      by_contra hn
      exact hm (hz m hn)
  refine ⟨c, fun hc => ha₀ ?_, he⟩
  rw [he, hc, AddMonoidAlgebra.single_zero]

theorem denPoly_add (a b : Fin 3 →₀ ℕ) :
    denPoly K (a + b) = denPoly K a * denPoly K b := by
  simp [denPoly, MvPolynomial.monomial_mul]

open HomogeneousLocalization in
theorem awayLaur_awayMap (a b d : Fin 3 →₀ ℕ)
    (hd : denPoly K d = denPoly K a * denPoly K b)
    (z : Away (polGrad K) (denPoly K a)) :
    awayLaur d (awayMap (polGrad K) (denPoly_homogeneous b) hd z) = awayLaur a z := by
  let L (e : Fin 3 →₀ ℕ) :=
    Localization.awayLift homPolyLaur (denPoly K e) (homPolyLaur_unit e)
  let A := Localization.awayLift (algebraMap (MvPolynomial (Fin 3) K) (Localization.Away (denPoly K d)))
    (denPoly K a) (isUnit_of_dvd_unit (map_dvd _ ⟨_, hd⟩)
      (IsLocalization.Away.algebraMap_isUnit (denPoly K d)))
  have h : (L d).comp A = L a := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (denPoly K a))
    apply RingHom.ext
    intro x
    simp only [A, L, RingHom.coe_comp, Function.comp_apply, IsLocalization.Away.lift_eq]
  change L d (awayMap (polGrad K) (denPoly_homogeneous b) hd z).val = L a z.val
  rw [val_awayMap]
  exact DFunLike.congr_fun h z.val

def coordExp (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1

theorem coordExp_deg (i : Fin 3) : (coordExp i).degree = 1 :=
  Finsupp.degree_single i 1

theorem coordExp_support (i : Fin 3) : ((coordExp i).support : Set (Fin 3)) = patch i := by
  simp [coordExp]

theorem coordExp_add_support (i j : Fin 3) :
    ((coordExp i + coordExp j).support : Set (Fin 3)) = overlap i j := by
  rw [Finsupp.support_add_eq_union, Finset.coe_union, coordExp_support, coordExp_support]

theorem denPoly_coord (i : Fin 3) : denPoly K (coordExp i) = MvPolynomial.X i := rfl

theorem irrelevant_le_span_coords :
    (HomogeneousIdeal.irrelevant (polGrad K)).toIdeal ≤
      Ideal.span (Set.range (fun i : ULift.{u} (Fin 3) => denPoly K (coordExp i.down))) := by
  have hr : Set.range (fun i : ULift.{u} (Fin 3) => denPoly K (coordExp i.down)) =
      Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) K) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i.down, hi⟩, fun ⟨i, hi⟩ => ⟨ULift.up i, hi⟩⟩
  rw [hr]
  intro p hp
  change p ∈ HomogeneousIdeal.irrelevant (polGrad K) at hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
  change (DirectSum.decompose (polGrad K) p 0 : MvPolynomial (Fin 3) K) = 0 at hp
  have hp' : MvPolynomial.homogeneousComponent 0 p = 0 :=
    (MvPolynomial.decomposition.decompose'_apply p 0).symm.trans hp
  change p ∈ MvPolynomial.idealOfVars (Fin 3) K
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) K), MvPolynomial.mem_pow_idealOfVars_iff']
  intro m hm
  have hzero : m.degree = 0 := by omega
  have hcoeff := congrArg (MvPolynomial.coeff m) hp'
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hzero, MvPolynomial.coeff_zero] at hcoeff
  exact hcoeff

def redCover (K : Type u) [Field K] : (Proj (polGrad K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (polGrad K)
    (fun i : ULift.{u} (Fin 3) => denPoly K (coordExp i.down))
    (fun i => denPoly_homogeneous (coordExp i.down))
    (fun i => by rw [coordExp_deg]; exact Nat.one_pos)
    irrelevant_le_span_coords

def awayToRed (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)} (hs : (a.support : Set (Fin 3)) = s) :
    HomogeneousLocalization.Away (polGrad K) (denPoly K a) ≃+* redRing K s :=
  hs ▸ awayRedEquiv a

theorem awayToRed_val (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)}
    (hs : (a.support : Set (Fin 3)) = s)
    (x : HomogeneousLocalization.Away (polGrad K) (denPoly K a)) :
    (awayToRed a hs x : Laur K) = awayLaur a x := by
  subst s
  rfl

def rawToAway (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)} (hs : (a.support : Set (Fin 3)) = s) :
    rawRing K s →+* HomogeneousLocalization.Away (polGrad K) (denPoly K a) :=
  (awayToRed a hs).symm.toRingHom.comp (redOfRaw s)

theorem awayLaur_rawToAway (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)}
    (hs : (a.support : Set (Fin 3)) = s) (x : rawRing K s) :
    awayLaur a (rawToAway a hs x) = (x : Sq K).fst := by
  rw [← awayToRed_val a hs]
  change ((awayToRed a hs ((awayToRed a hs).symm (redOfRaw s x))) : Laur K) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem rawToAway_surjective (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)}
    (hs : (a.support : Set (Fin 3)) = s) :
    Function.Surjective (rawToAway (K := K) a hs) :=
  (awayToRed a hs).symm.surjective.comp (redOfRaw_surjective s)

theorem rawToAway_ker (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)}
    (hs : (a.support : Set (Fin 3)) = s) :
    RingHom.ker (rawToAway (K := K) a hs) = nilradical (rawRing K s) := by
  rw [← redOfRaw_ker]
  ext x
  change (awayToRed a hs).symm (redOfRaw s x) = 0 ↔ redOfRaw s x = 0
  rw [map_eq_zero_iff _ (awayToRed a hs).symm.injective]

open HomogeneousLocalization in
theorem rawToAway_pair_left (i j : Fin 3) :
    (awayMap (polGrad K) (denPoly_homogeneous (coordExp j))
      (denPoly_add (K := K) (coordExp i) (coordExp j))).comp
      (rawToAway (coordExp i) (coordExp_support i)) =
    (rawToAway (coordExp i + coordExp j) (coordExp_add_support i j)).comp
      (rawPairLeft i j) := by
  apply RingHom.ext
  intro x
  apply awayLaur_injective (coordExp i + coordExp j)
  simp only [RingHom.coe_comp, Function.comp_apply, awayLaur_awayMap, awayLaur_rawToAway]
  rfl

open HomogeneousLocalization in
theorem rawToAway_pair_right (i j : Fin 3) :
    (awayMap (polGrad K) (denPoly_homogeneous (coordExp i))
      ((denPoly_add (K := K) (coordExp i) (coordExp j)).trans (mul_comm _ _))).comp
      (rawToAway (coordExp j) (coordExp_support j)) =
    (rawToAway (coordExp i + coordExp j) (coordExp_add_support i j)).comp
      (rawPairRight i j) := by
  apply RingHom.ext
  intro x
  apply awayLaur_injective (coordExp i + coordExp j)
  simp only [RingHom.coe_comp, Function.comp_apply, awayLaur_awayMap, awayLaur_rawToAway]
  rfl

def redChartMap (i : Fin 3) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (polGrad K) (denPoly K (coordExp i)))) ⟶
      chart K (patch i) :=
  Spec.map (CommRingCat.ofHom (rawToAway (coordExp i) (coordExp_support i)))

def redPairMap (i j : Fin 3) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (polGrad K) (denPoly K (coordExp i + coordExp j)))) ⟶
      chart K (overlap i j) :=
  Spec.map (CommRingCat.ofHom (rawToAway (coordExp i + coordExp j) (coordExp_add_support i j)))

open HomogeneousLocalization in
theorem redPair_left_spec (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (awayMap (polGrad K) (denPoly_homogeneous (coordExp j))
      (denPoly_add (K := K) (coordExp i) (coordExp j)))) ≫ redChartMap i =
      redPairMap i j ≫ overlapToChart i j := by
  unfold redChartMap redPairMap overlapToChart chartRes
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, rawToAway_pair_left]
  rw [rawPairLeft, CommRingCat.ofHom_comp, Spec.map_comp]

open HomogeneousLocalization in
theorem redPair_right_spec (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (awayMap (polGrad K) (denPoly_homogeneous (coordExp i))
      ((denPoly_add (K := K) (coordExp i) (coordExp j)).trans (mul_comm _ _)))) ≫ redChartMap j =
      redPairMap i j ≫ (overlapChange i j ≫ overlapToChart j i) := by
  rw [← rawPairRight_spec]
  unfold redChartMap redPairMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, rawToAway_pair_right]
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AddMonoidAlgebra

variable {K : Type u} [Field K]

def redι (i : Fin 3) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (polGrad K) (denPoly K (coordExp i)))) ⟶
      Proj (polGrad K) :=
  Proj.awayι (polGrad K) (denPoly K (coordExp i))
    (denPoly_homogeneous _) (by rw [coordExp_deg]; exact Nat.one_pos)

theorem redCover_f (i : ULift.{u} (Fin 3)) : (redCover K).f i = redι i.down := rfl

def redOverlapIso (i j : Fin 3) :
    pullback (redι (K := K) i) (redι j) ≅
      Spec (CommRingCat.of (HomogeneousLocalization.Away (polGrad K)
        (denPoly K (coordExp i + coordExp j)))) :=
  Proj.pullbackAwayιIso (polGrad K) (denPoly_homogeneous (coordExp i))
    (by rw [coordExp_deg]; exact Nat.one_pos) (denPoly_homogeneous (coordExp j))
    (by rw [coordExp_deg]; exact Nat.one_pos) (denPoly_add _ _)

theorem redOverlap_left (i j : Fin 3) :
    (redOverlapIso (K := K) i j).inv ≫ pullback.fst (redι i) (redι j) ≫ redChartMap i =
      redPairMap i j ≫ (thickeningGlue K).f (ULift.up i) (ULift.up j) := by
  change (redOverlapIso (K := K) i j).inv ≫ pullback.fst (redι i) (redι j) ≫ redChartMap i =
    redPairMap i j ≫ overlapToChart i j
  unfold redOverlapIso redι
  rw [← Category.assoc, Proj.pullbackAwayιIso_inv_fst, redPair_left_spec]

theorem redOverlap_right (i j : Fin 3) :
    (redOverlapIso (K := K) i j).inv ≫ pullback.snd (redι i) (redι j) ≫ redChartMap j =
      redPairMap i j ≫ ((thickeningGlue K).t (ULift.up i) (ULift.up j) ≫
        (thickeningGlue K).f (ULift.up j) (ULift.up i)) := by
  change (redOverlapIso (K := K) i j).inv ≫ pullback.snd (redι i) (redι j) ≫ redChartMap j =
    redPairMap i j ≫ (overlapChange i j ≫ overlapToChart j i)
  unfold redOverlapIso redι
  rw [← Category.assoc, Proj.pullbackAwayιIso_inv_snd, redPair_right_spec]

set_option maxHeartbeats 1500000 in
theorem redChart_compat (i j : Fin 3) :
    pullback.fst (redι (K := K) i) (redι j) ≫ redChartMap i ≫ (thickeningGlue K).ι (ULift.up i) =
      pullback.snd (redι i) (redι j) ≫ redChartMap j ≫ (thickeningGlue K).ι (ULift.up j) := by
  apply (cancel_epi (redOverlapIso (K := K) i j).inv).mp
  calc
    _ = ((redOverlapIso (K := K) i j).inv ≫ pullback.fst _ _ ≫ redChartMap i) ≫
        (thickeningGlue K).ι (ULift.up i) := Category.assoc _ _ _ |>.symm
    _ = redPairMap i j ≫ (thickeningGlue K).f (ULift.up i) (ULift.up j) ≫
        (thickeningGlue K).ι (ULift.up i) := by erw [redOverlap_left]; exact Category.assoc _ _ _
    _ = redPairMap i j ≫ (thickeningGlue K).t (ULift.up i) (ULift.up j) ≫
        (thickeningGlue K).f (ULift.up j) (ULift.up i) ≫
        (thickeningGlue K).ι (ULift.up j) := by exact congrArg (redPairMap i j ≫ ·) ((thickeningGlue K).glue_condition (ULift.up i) (ULift.up j)).symm
    _ = ((redOverlapIso (K := K) i j).inv ≫ pullback.snd _ _ ≫ redChartMap j) ≫
        (thickeningGlue K).ι (ULift.up j) := by erw [redOverlap_right]; exact (Category.assoc _ _ _).symm
    _ = _ := Category.assoc _ _ _

def redInclusion (K : Type u) [Field K] : Proj (polGrad K) ⟶ thickening K :=
  (redCover K).openCover.glueMorphisms
    (fun i => redChartMap i.down ≫ (thickeningGlue K).ι i)
    (fun i j => by exact redChart_compat (K := K) i.down j.down)


set_option maxHeartbeats 600000 in
theorem spec_rawToAway_surjective (a : Fin 3 →₀ ℕ) {s : Set (Fin 3)}
    (hs : (a.support : Set (Fin 3)) = s) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (rawToAway (K := K) a hs))) := by
  change Function.Surjective (PrimeSpectrum.comap (rawToAway (K := K) a hs))
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap (rawToAway (K := K) a hs))
  have h := range_comap_of_surjective _ (rawToAway (K := K) a hs) (rawToAway_surjective a hs)
  rw [h, rawToAway_ker]
  exact nilradical_le_prime p.asIdeal

theorem redChartMap_injective (i : Fin 3) :
    Function.Injective (redChartMap (K := K) i) :=
  PrimeSpectrum.comap_injective_of_surjective _ (rawToAway_surjective (coordExp i) (coordExp_support i))

theorem redChartMap_closed (i : Fin 3) : IsClosedImmersion (redChartMap (K := K) i) :=
  IsClosedImmersion.spec_of_surjective _ (rawToAway_surjective (coordExp i) (coordExp_support i))

theorem redInclusion_apply_chart (K : Type u) [Field K] (i : ULift.{u} (Fin 3)) :
    (redCover K).f i ≫ redInclusion K = redChartMap i.down ≫ (thickeningGlue K).ι i := by
  unfold redInclusion
  exact (redCover K).openCover.ι_glueMorphisms _ _ i

theorem redInclusion_surjective (K : Type u) [Field K] :
    Function.Surjective (redInclusion K) := by
  intro x
  obtain ⟨i, y, rfl⟩ := (thickeningGlue K).ι_jointly_surjective x
  obtain ⟨z, rfl⟩ := spec_rawToAway_surjective (K := K) (coordExp i.down) (coordExp_support i.down) y
  exact ⟨(redCover K).f i z, congrArg (fun f => f z) (redInclusion_apply_chart K i)⟩



set_option maxHeartbeats 1000000 in
theorem redInclusion_range (K : Type u) [Field K] (i : ULift.{u} (Fin 3)) :
    Set.range ((redCover K).f i) =
      (redInclusion K) ⁻¹' Set.range ((thickeningGlue K).ι i) := by
  let D := thickeningGlue K
  let 𝒰 := (redCover K).openCover
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨redChartMap i.down z, (congrArg (fun f => f z) (redInclusion_apply_chart K i)).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨j, z, rfl⟩ := 𝒰.exists_eq x
    change ULift (Fin 3) at j
    have h : D.ι i y = D.ι j (redChartMap j.down z) :=
      hy.trans (congrArg (fun f => f z) (redInclusion_apply_chart K j))
    obtain ⟨a, ha, hb⟩ := (D.ι_eq_iff i j y _).mp h
    obtain ⟨b, hb'⟩ := spec_rawToAway_surjective (K := K) (coordExp i.down + coordExp j.down)
      (coordExp_add_support i.down j.down) a
    let e := redOverlapIso (K := K) i.down j.down
    let w := e.inv b
    have hright : (pullback.snd ((redCover K).f i) ((redCover K).f j)) w = z := by
      apply redChartMap_injective
      change (e.inv ≫ pullback.snd (redι i.down) (redι j.down) ≫ redChartMap j.down) b = _
      rw [redOverlap_right]
      exact (congrArg (fun x => (D.t i j ≫ D.f j i) x) hb').trans hb
    use pullback.fst ((redCover K).f i) ((redCover K).f j) w
    exact (congrArg (fun (k : pullback ((redCover K).f i) ((redCover K).f j) ⟶ Proj (polGrad K)) => k w) pullback.condition).trans (congrArg ((redCover K).f j) hright)

set_option maxHeartbeats 1000000 in
theorem redChart_isPullback (K : Type u) [Field K] (i : ULift.{u} (Fin 3)) :
    IsPullback (redChartMap i.down) ((redCover K).f i) ((thickeningGlue K).ι i) (redInclusion K) := by
  let f := (thickeningGlue K).ι i
  let g := redInclusion K
  letI : IsOpenImmersion f := (thickeningGlue K).openCover.map_prop i
  have h : redChartMap i.down ≫ f = (redCover K).f i ≫ g :=
    (redInclusion_apply_chart K i).symm
  let p := pullback.lift (redChartMap i.down) ((redCover K).f i) h
  have hp : p ≫ pullback.snd f g = (redCover K).f i := pullback.lift_snd _ _ _
  letI : IsOpenImmersion ((redCover K).f i) := (redCover K).openCover.map_prop i
  have hPS : IsOpenImmersion (p ≫ pullback.snd f g) := hp ▸ inferInstanceAs (IsOpenImmersion ((redCover K).f i))
  have hS : IsOpenImmersion (pullback.snd f g) :=
    MorphismProperty.pullback_snd (P := @IsOpenImmersion) f g (inferInstance : IsOpenImmersion f)
  haveI : IsOpenImmersion p := @IsOpenImmersion.of_comp _ _ _ p (pullback.snd f g) hS hPS
  have hsurj : Function.Surjective p := by
    intro w
    obtain ⟨v, hv⟩ : pullback.snd f g w ∈ Set.range ((redCover K).f i) := by
      rw [redInclusion_range]
      use pullback.fst f g w
      exact congrArg (fun (k : pullback f g ⟶ thickening K) => k w) pullback.condition
    refine ⟨v, (@Scheme.Hom.isOpenEmbedding _ _ (pullback.snd f g) hS).injective ?_⟩
    exact (congrArg (fun k => k v) hp).trans hv
  haveI : IsIso p := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨hsurj⟩⟩
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso p) (pullback.lift_fst _ _ _) hp

theorem redInclusion_closed (K : Type u) [Field K] : IsClosedImmersion (redInclusion K) := by
  let D := thickeningGlue K
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) D.openCover
  intro i
  change ULift (Fin 3) at i
  change IsClosedImmersion (pullback.snd (redInclusion K) (D.ι i))
  let e := (redChart_isPullback K i).flip.isoPullback
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp
  exact (redChart_isPullback K i).flip.isoPullback_hom_snd.symm ▸ redChartMap_closed i.down


theorem redProj_reduced (K : Type u) [Field K] : IsReduced (Proj (polGrad K)) := by
  let D := (redCover K).openCover
  haveI (i : D.I₀) : IsReduced (D.X i) := by
    change ULift (Fin 3) at i
    change IsReduced (Spec (CommRingCat.of (HomogeneousLocalization.Away (polGrad K)
      (denPoly K (coordExp i.down)))))
    letI := red_isDomain (K := K) (patch i.down)
    haveI : _root_.IsReduced (HomogeneousLocalization.Away (polGrad K)
        (denPoly K (coordExp i.down))) :=
      isReduced_of_injective (awayToRed (coordExp i.down) (coordExp_support i.down)).toRingHom
        (awayToRed (K := K) (coordExp i.down) (coordExp_support i.down)).injective
    infer_instance
  exact IsReduced.of_openCover _ D

theorem redInclusion_ker (K : Type u) [Field K] :
    (redInclusion K).ker = (thickening K).nilradical := by
  haveI := redInclusion_closed K
  haveI := redProj_reduced K
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.vanishingIdeal_top,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    change (Set.univ : Set (thickening K)) ⊆ ((redInclusion K).ker.support : Set (thickening K))
    rw [Scheme.Hom.support_ker, Set.range_eq_univ.mpr (redInclusion_surjective K)]
    simp
  · intro U x hx
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    exact IsNilpotent.eq_zero ((show IsNilpotent x from hx).map ((redInclusion K).app U.1).hom)

def reductionToProj (K : Type u) [Field K] :
    (thickening K).nilradical.subscheme ⟶ Proj (polGrad K) := by
  haveI := redInclusion_closed K
  exact IsClosedImmersion.lift (redInclusion K) (thickening K).nilradical.subschemeι
    (by rw [redInclusion_ker, Scheme.IdealSheafData.ker_subschemeι])

theorem reductionToProj_fac (K : Type u) [Field K] :
    reductionToProj K ≫ redInclusion K = (thickening K).nilradical.subschemeι := by
  haveI := redInclusion_closed K
  unfold reductionToProj
  exact IsClosedImmersion.lift_fac _ _ _

theorem reductionToProj_iso (K : Type u) [Field K] : IsIso (reductionToProj K) := by
  haveI := redInclusion_closed K
  exact IsClosedImmersion.isIso_of_ker_eq _ _ _ (reductionToProj_fac K)
    (by rw [redInclusion_ker, Scheme.IdealSheafData.ker_subschemeι])

open OMA.S_mo_317308 in
theorem redInclusion_toBase :
    redInclusion (ULift.{u} ℂ) ≫ thickeningToBase (ULift.{u} ℂ) = projectiveSpaceToBase.{u} 2 := by
  let K := ULift.{u} ℂ
  apply (redCover K).openCover.hom_ext
  intro i
  change ULift (Fin 3) at i
  change (redCover K).f i ≫ redInclusion K ≫ thickeningToBase K =
    (redCover K).f i ≫ projectiveSpaceToBase 2
  erw [← Category.assoc, redInclusion_apply_chart, Category.assoc, thickeningι_toBase]
  change redChartMap i.down ≫ chartToBase _ =
    redι i.down ≫ Proj.toSpecZero (polGrad K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (polGrad K 0)))
  rw [← Category.assoc (redι _), redι, Proj.awayι_toSpecZero, chartToBase, redChartMap,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro c
  apply awayLaur_injective (coordExp i.down)
  rw [RingHom.comp_apply, awayLaur_rawToAway, RingHom.comp_apply]
  have hc : MvPolynomial.C c ∈ polGrad K (0 • Finsupp.degree (coordExp i.down)) := by
    simp only [zero_smul]
    exact (algebraMap K (polGrad K 0) c).2
  change AddMonoidAlgebra.single 0 c =
    awayLaur (coordExp i.down) (HomogeneousLocalization.Away.mk (polGrad K)
      (denPoly_homogeneous _) 0 (MvPolynomial.C c) hc)
  rw [awayLaur_mk]
  change AddMonoidAlgebra.single 0 c =
    homPolyLaur (MvPolynomial.monomial 0 c) * AddMonoidAlgebra.single (-(0 • natExp (coordExp i.down))) 1
  rw [homPolyLaur_monomial]
  simp [AddMonoidAlgebra.one_def]

open OMA.S_mo_317308 in
theorem reduction_projective :
    ProjectiveOverComplex ((thickening (ULift.{u} ℂ)).nilradical.subschemeι ≫
      thickeningToBase (ULift.{u} ℂ)) := by
  haveI := reductionToProj_iso (ULift.{u} ℂ)
  have hclosed : IsClosedImmersion (reductionToProj (ULift.{u} ℂ)) := inferInstance
  refine ⟨2, reductionToProj (ULift.{u} ℂ), hclosed, ?_⟩
  calc
    _ = reductionToProj (ULift.{u} ℂ) ≫
        (redInclusion (ULift.{u} ℂ) ≫ thickeningToBase (ULift.{u} ℂ)) :=
      congrArg (reductionToProj (ULift.{u} ℂ) ≫ ·) redInclusion_toBase.symm
    _ = _ := by rw [← Category.assoc, reductionToProj_fac]

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {K : Type u} [Field K]

def rawGeneric (s : Set (Fin 3)) : PrimeSpectrum (rawRing K s) :=
  letI := red_isDomain (K := K) s
  ⟨RingHom.ker (redOfRaw s), RingHom.ker_isPrime _⟩

theorem rawGeneric_specializes (s : Set (Fin 3)) (x : PrimeSpectrum (rawRing K s)) :
    rawGeneric s ⤳ x := by
  rw [← PrimeSpectrum.le_iff_specializes]
  change RingHom.ker (redOfRaw s) ≤ x.asIdeal
  rw [redOfRaw_ker]
  exact nilradical_le_prime x.asIdeal

theorem rawGeneric_pair_left (i j : Fin 3) :
    PrimeSpectrum.comap (rawPairLeft (K := K) i j) (rawGeneric (overlap i j)) = rawGeneric (patch i) := by
  apply PrimeSpectrum.ext
  ext x
  change redOfRaw _ (rawPairLeft i j x) = 0 ↔ redOfRaw _ x = 0
  rw [← Subtype.coe_inj, ← Subtype.coe_inj]
  rfl

theorem rawGeneric_pair_right (i j : Fin 3) :
    PrimeSpectrum.comap (rawPairRight (K := K) i j) (rawGeneric (overlap i j)) = rawGeneric (patch j) := by
  apply PrimeSpectrum.ext
  ext x
  change redOfRaw _ (rawPairRight i j x) = 0 ↔ redOfRaw _ x = 0
  rw [← Subtype.coe_inj, ← Subtype.coe_inj]
  rfl

def gluedGeneric (K : Type u) [Field K] : thickening K :=
  (thickeningGlue K).ι (ULift.up 0) (rawGeneric (patch 0))

theorem gluedGeneric_chart (i : Fin 3) :
    (thickeningGlue K).ι (ULift.up i) (rawGeneric (patch i)) = gluedGeneric K := by
  let D := thickeningGlue K
  let x := rawGeneric (K := K) (overlap i 0)
  have hc := congrArg (fun (f : chart K (overlap i 0) ⟶ thickening K) => f x)
    (D.glue_condition (ULift.up i) (ULift.up 0))
  change ((overlapChange i 0 ≫ overlapToChart 0 i) ≫ D.ι (ULift.up 0)) x =
    (overlapToChart i 0 ≫ D.ι (ULift.up i)) x at hc
  rw [← rawPairRight_spec] at hc
  change D.ι (ULift.up 0) (PrimeSpectrum.comap (rawPairRight i 0) x) =
    D.ι (ULift.up i) (PrimeSpectrum.comap (rawPairLeft i 0) x) at hc
  rw [rawGeneric_pair_left, rawGeneric_pair_right] at hc
  exact hc.symm

theorem gluedGeneric_specializes (x : thickening K) :
    gluedGeneric K ⤳ x := by
  obtain ⟨i, y, rfl⟩ := (thickeningGlue K).ι_jointly_surjective x
  change ULift (Fin 3) at i
  rw [← gluedGeneric_chart i.down]
  exact (rawGeneric_specializes (K := K) (patch i.down) y).map
    ((thickeningGlue K).ι i).continuous

theorem gluedGeneric_mem (U : (thickening K).Opens) {x : thickening K} (hx : x ∈ U) :
    gluedGeneric K ∈ U :=
  (gluedGeneric_specializes x).mem_open U.2 hx

def rawPolynomial (i : Fin 3) : rawRing K (patch i) →+* MvPolynomial (Fin 2) K :=
  (polyRedEquiv i).symm.toRingHom.comp (redOfRaw (patch i))

theorem rawPolynomial_surjective (i : Fin 3) :
    Function.Surjective (rawPolynomial (K := K) i) :=
  (polyRedEquiv i).symm.surjective.comp (redOfRaw_surjective _)

theorem rawPolynomial_nil (i : Fin 3) (x : rawRing K (patch i))
    (hx : rawPolynomial i x = 0) : IsNilpotent x := by
  apply (show x ∈ nilradical (rawRing K (patch i)) ↔ IsNilpotent x from Iff.rfl).mp
  rw [← redOfRaw_ker]
  exact (polyRedEquiv i).symm.injective (hx.trans (map_zero _).symm)

def rawClosed (i : Fin 3) : PrimeSpectrum (rawRing K (patch i)) :=
  ⟨RingHom.ker ((MvPolynomial.eval (fun _ => 0)).comp (rawPolynomial i)),
    RingHom.ker_isPrime _⟩

theorem rawClosed_ne_generic (i : Fin 3) :
    rawClosed (K := K) i ≠ rawGeneric (patch i) := by
  obtain ⟨x, hx⟩ := rawPolynomial_surjective (K := K) i (MvPolynomial.X 0)
  intro he
  have hm : x ∈ (rawClosed (K := K) i).asIdeal := by
    change MvPolynomial.eval (fun _ => 0) (rawPolynomial i x) = 0
    rw [hx, MvPolynomial.eval_X]
  rw [he] at hm
  have hzero : redOfRaw _ x = 0 := hm
  rw [rawPolynomial, RingHom.comp_apply, hzero, map_zero] at hx
  exact (MvPolynomial.X_ne_zero 0) hx.symm

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AddMonoidAlgebra

section Principality
variable {R : Type*} [CommRing R]

theorem ideal_le_of_away (I J : Ideal R)
    (h : ∀ p : PrimeSpectrum R, ∃ t ∉ p.asIdeal,
      I.map (algebraMap R (Localization.Away t)) ≤ J.map (algebraMap R (Localization.Away t))) :
    I ≤ J := by
  intro x hx
  by_contra hn
  let C : Ideal R := J.colon {x}
  have hC : C ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one]
    change ¬ 1 ∈ J.colon {x}
    simpa only [Submodule.mem_colon_singleton, one_smul]
  obtain ⟨m, hm, hCm⟩ := Ideal.exists_le_maximal C hC
  obtain ⟨t, ht, ht'⟩ := h ⟨m, hm.isPrime⟩
  obtain ⟨a, ha, hax⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers t) (Localization.Away t) J x).mp (ht' (Ideal.mem_map_of_mem _ hx))
  have ham : a ∈ C := Submodule.mem_colon_singleton.mpr hax
  obtain ⟨n, rfl⟩ := ha
  exact ht (hm.isPrime.mem_of_pow_mem n (hCm ham))

theorem span_singleton_mul_unit_right {a b : R} (hb : IsUnit b) :
    Ideal.span {a * b} = Ideal.span {a} := by
  ext x
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  simpa only [mul_comm b a] using ((associated_unit_mul_right a b hb).dvd_iff_dvd_left (c := x)).symm

theorem finset_common_power (t a : R) (s : Finset R)
    (h : ∀ x ∈ s, ∃ u ∈ Submonoid.powers t, a ∣ u * x) :
    ∃ u ∈ Submonoid.powers t, ∀ x ∈ s, a ∣ u * x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨u, hu, hU⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨v, hv, hV⟩ := h b (Finset.mem_insert_self _ _)
    refine ⟨u * v, Submonoid.mul_mem _ hu hv, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_right hV u
    · rw [mul_comm u v, mul_assoc]
      exact dvd_mul_of_dvd_right (hU x hx) v

theorem gcd_locally_principal [IsDomain R] [NormalizedGCDMonoid R] [IsNoetherianRing R]
    (I : Ideal R) (h : ∀ p : PrimeSpectrum R, ∃ t ∉ p.asIdeal, ∃ b : Localization.Away t,
      I.map (algebraMap R (Localization.Away t)) = Ideal.span {b}) :
    ∃ a : R, I = Ideal.span {a} := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let d := s.gcd id
  have hle : I ≤ Ideal.span {d} := by
    rw [← hs, Ideal.span_le]
    intro x hx
    exact Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hx)
  refine ⟨d, le_antisymm hle (ideal_le_of_away _ _ fun p => ?_)⟩
  obtain ⟨t, ht, b, hb⟩ := h p
  let L := Localization.Away t
  let f : R →+* L := algebraMap R L
  obtain ⟨a, v, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) b
  have ha : I.map f = Ideal.span {f a} := by
    rw [hb, ← IsLocalization.mk'_spec L a v]
    exact (span_singleton_mul_unit_right (IsLocalization.map_units L v)).symm
  have hx (x : R) (hxs : x ∈ s) : ∃ u ∈ Submonoid.powers t, a ∣ u * x := by
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hxs
    have hxL := Ideal.mem_map_of_mem f hxI
    rw [ha] at hxL
    rw [← Set.image_singleton, ← Ideal.map_span] at hxL
    obtain ⟨u, hu, hux⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers t) L (Ideal.span {a}) x).mp hxL
    exact ⟨u, hu, Ideal.mem_span_singleton.mp hux⟩
  obtain ⟨u, hu, hux⟩ := finset_common_power t a s hx
  have hud : a ∣ u * d :=
    (Finset.gcd_mul_left' (s := s) (f := id) u).dvd_iff_dvd_right.mp
      (Finset.dvd_gcd hux)
  refine ⟨t, ht, ?_⟩
  change (Ideal.span {d}).map f ≤ I.map f
  rw [ha, Ideal.map_span, Set.image_singleton, Ideal.span_le]
  rintro _ rfl
  have hfd : f d ∈ (Ideal.span {a}).map f :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) L _ d).mpr
      ⟨u, hu, Ideal.mem_span_singleton.mpr hud⟩
  rwa [Ideal.map_span, Set.image_singleton] at hfd


variable {P : Type*} [CommRing P]

theorem unit_of_nilpotent_kernel (π : R →+* P) (hπ : Function.Surjective π)
    (hn : ∀ x, π x = 0 → IsNilpotent x) (x : R) (hx : IsUnit (π x)) : IsUnit x := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨y, hy⟩ := hπ (↑v⁻¹)
  have hn' : IsNilpotent (x * y - 1) := hn _ (by rw [map_sub, map_mul, map_one, hy, ← hv]; simp)
  have hu := hn'.isUnit_one_add
  rw [add_comm, sub_add_cancel] at hu
  exact isUnit_of_dvd_unit (dvd_mul_right x y) hu

def reducedAway (π : R →+* P) (t : R) :
    Localization.Away t →+* Localization.Away (π t) :=
  IsLocalization.Away.map _ _ π t

theorem reducedAway_comp (π : R →+* P) (t : R) :
    (reducedAway π t).comp (algebraMap R _) = (algebraMap P _).comp π :=
  IsLocalization.map_comp (M := Submonoid.powers t) (T := Submonoid.powers (π t))
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, (map_pow π t n).symm⟩)

theorem reducedAway_surj (π : R →+* P) (hπ : Function.Surjective π) (t : R) :
    Function.Surjective (reducedAway π t) := by
  apply (IsLocalization.Away.map_surjective_iff _ _ π t).mpr
  intro a
  obtain ⟨b, hb⟩ := hπ a
  exact ⟨b, 0, by simpa using hb⟩

theorem reducedAway_nil [IsDomain P] (π : R →+* P)
    (hn : ∀ x, π x = 0 → IsNilpotent x) (t : R) (ht : π t ≠ 0)
    (x : Localization.Away t) (hx : reducedAway π t x = 0) : IsNilpotent x := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) x
  rw [reducedAway, IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨_, ⟨n, rfl⟩⟩, ha⟩ := hx
  have ha' : π a = 0 := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero n ht)
  obtain ⟨m, hm⟩ := hn a ha'
  refine ⟨m, ?_⟩
  rw [← IsLocalization.mk'_pow, hm, IsLocalization.mk'_zero]

theorem principal_of_reduced [IsDomain P] [NormalizedGCDMonoid P] [IsNoetherianRing P]
    (π : R →+* P) (hπ : Function.Surjective π) (hn : ∀ x, π x = 0 → IsNilpotent x)
    (I : Ideal R)
    (h : ∀ p : PrimeSpectrum R, ∃ t ∉ p.asIdeal, ∃ b : Localization.Away t,
      I.map (algebraMap R _) = Ideal.span {b} ∧ ¬ IsNilpotent b) :
    ∃ a : R, I = Ideal.span {a} := by
  have hl (t : R) :
      (I.map π).map (algebraMap P (Localization.Away (π t))) =
        (I.map (algebraMap R _)).map (reducedAway π t) := by
    rw [Ideal.map_map, Ideal.map_map, reducedAway_comp]
  obtain ⟨d, hd⟩ := gcd_locally_principal (I.map π) (fun p => by
    obtain ⟨t, ht, b, hb, _⟩ := h (PrimeSpectrum.comap π p)
    refine ⟨π t, ht, reducedAway π t b, ?_⟩
    rw [hl, hb, Ideal.map_span, Set.image_singleton])
  obtain ⟨a, ha, haa⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp
    (hd ▸ Ideal.subset_span (Set.mem_singleton d))
  refine ⟨a, le_antisymm (ideal_le_of_away _ _ fun p => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr ha)⟩
  obtain ⟨t, ht, b, hb, hbn⟩ := h p
  let f : R →+* Localization.Away t := algebraMap R _
  let ψ := reducedAway π t
  have ht' : π t ≠ 0 := fun hz => ht (nilradical_le_prime p.asIdeal (hn t hz))
  letI : IsDomain (Localization.Away (π t)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (π t)) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero ht'))
  have hψa : ψ (f a) = algebraMap P (Localization.Away (π t)) d := by
    exact (DFunLike.congr_fun (reducedAway_comp π t) a).trans (congrArg (algebraMap P (Localization.Away (π t))) haa)
  have hψb : ψ b ≠ 0 := fun hz => hbn (reducedAway_nil π hn t ht' b hz)
  have hspan : Ideal.span {ψ b} = Ideal.span {ψ (f a)} := by
    rw [hψa]
    calc
      _ = (I.map f).map ψ := by rw [hb, Ideal.map_span, Set.image_singleton]
      _ = (I.map π).map (algebraMap P _) := (hl t).symm
      _ = _ := by rw [hd, Ideal.map_span, Set.image_singleton]
  have ham : f a ∈ Ideal.span {b} := hb ▸ Ideal.mem_map_of_mem f ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ham
  have hc' : IsUnit (ψ c) := by
    have hmem : ψ b ∈ Ideal.span {ψ (f a)} := hspan ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hmem
    rw [hc, map_mul, mul_assoc] at he
    exact isUnit_of_dvd_unit ⟨e, mul_left_cancel₀ hψb (by simpa only [mul_one] using he)⟩ isUnit_one
  have hcu := unit_of_nilpotent_kernel ψ (reducedAway_surj π hπ t)
    (reducedAway_nil π hn t ht') c hc'
  refine ⟨t, ht, ?_⟩
  change I.map f ≤ (Ideal.span {a}).map f
  rw [hb, Ideal.map_span, Set.image_singleton, hc, span_singleton_mul_unit_right hcu]

end Principality

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization

section ProjEquations
variable {A : Type*} [CommRing A]
variable {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {f g H : A} {d : ℕ}

def projEquation (hf : f ∈ G 1) (hH : H ∈ G d) : Away G f :=
  Away.mk G hf d H (by simpa using hH)

theorem projEquation_mult (hf : f ∈ G 1) (hg : g ∈ G 1) (hH : H ∈ G d) :
    awayMap G hg (rfl : f * g = f * g) (projEquation G hf hH) =
      awayMap G hf (mul_comm f g) (projEquation G hg hH) *
        (Away.mk G (SetLike.mul_mem_graded hf hg) 1 (g * g)
          (by simpa using SetLike.mul_mem_graded hg hg)) ^ d := by
  apply val_injective
  simp only [projEquation, awayMap_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_pow, Away.val_mk]
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  rw [mul_pow]
  ring

def projSection (hf : f ∈ G 1) (hH : H ∈ G d) :
    Γ(Proj G, Proj.basicOpen G f) :=
  Proj.awayToSection G f (projEquation G hf hH)

theorem projSection_basicOpen (hf : f ∈ G 1) (hH : H ∈ G d) (hd : 0 < d) :
    (Proj G).basicOpen (projSection G hf hH) = Proj.basicOpen G f ⊓ Proj.basicOpen G H := by
  let U := Proj.basicOpen G f
  let e := Proj.basicOpenIsoSpec G f hf Nat.one_pos
  have hb : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (projEquation G hf hH) =
      U.ι ⁻¹ᵁ (Proj G).basicOpen (projSection G hf hH) := by
    change Proj.basicOpenToSpec G f ⁻¹ᵁ _ = _
    erw [Proj.basicOpenToSpec, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen,
      Scheme.Opens.toSpecΓ_preimage_basicOpen]
    rfl
  have he : e.inv ≫ U.ι = Proj.awayι G f hf Nat.one_pos := rfl
  have hpre := Proj.awayι_preimage_basicOpen G hf Nat.one_pos hH hd
  have hloc : Away.isLocalizationElem hf hH = projEquation G hf hH := by
    simp only [Away.isLocalizationElem, pow_one, projEquation]
  rw [hloc] at hpre
  have happ := congrArg (e.inv ⁻¹ᵁ ·) hb
  erw [← Scheme.Hom.comp_preimage e.inv e.hom, Iso.inv_hom_id, Scheme.Hom.id_preimage,
    ← Scheme.Hom.comp_preimage e.inv U.ι, he, ← hpre] at happ
  have hh := congrArg (Proj.awayι G f hf Nat.one_pos ''ᵁ ·) happ
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Proj.opensRange_awayι] at hh
  exact (inf_eq_right.mpr (Scheme.basicOpen_le _ _)).symm.trans hh.symm

end ProjEquations

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

def res {X : Scheme} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

theorem res_comp {X : Scheme} {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) :
    res h ≫ res k = res (k.trans h) := by
  rw [res, res, res, ← Functor.map_comp]
  rfl

theorem res_self {X : Scheme} (U : X.Opens) : res (le_refl U) = 𝟙 _ :=
  X.presheaf.map_id _

def pushedPrincipal {X : Scheme} (U : X.Opens) (a : Γ(X, U)) : X.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (Ideal.span {U.topIso.inv a})).map U.ι

set_option maxHeartbeats 900000 in
theorem pushedPrincipal_ideal {X : Scheme} [X.IsSeparated] (U V : X.affineOpens)
    (a : Γ(X, U)) :
    (pushedPrincipal U.1 a).ideal V =
      (Ideal.span {res (inf_le_left : U.1 ⊓ V.1 ≤ U.1) a}).comap
        (res (inf_le_right : U.1 ⊓ V.1 ≤ V.1)).hom := by
  haveI : IsAffineHom U.1.ι := ⟨fun T hT => by
    apply (U.1.ι.isAffineOpen_iff_of_isOpenImmersion).mp
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact U.2.inf hT⟩
  let W : U.1.toScheme.Opens := U.1.ι ⁻¹ᵁ V.1
  have hW : U.1.ι ''ᵁ W = U.1 ⊓ V.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  unfold pushedPrincipal
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  have hres :
      U.1.topIso.inv ≫ U.1.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
        res (U.1.ι_image_le W) := by
    erw [Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map, res, ← Functor.map_comp]
    congr 1
  change (Ideal.span {U.1.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (U.1.topIso.inv a)}).comap (U.1.ι.app V.1).hom = _
  rw [← CommRingCat.comp_apply, hres, Scheme.Opens.ι_app]
  let F (T : {T : X.Opens // T ≤ U.1 ∧ T ≤ V.1}) : Ideal Γ(X, V) :=
    (Ideal.span {res T.2.1 a}).comap (res T.2.2).hom
  let T₁ : {T : X.Opens // T ≤ U.1 ∧ T ≤ V.1} :=
    ⟨U.1.ι ''ᵁ W, U.1.ι_image_le W, hW.le.trans inf_le_right⟩
  let T₂ : {T : X.Opens // T ≤ U.1 ∧ T ≤ V.1} := ⟨U.1 ⊓ V.1, inf_le_left, inf_le_right⟩
  have hT : T₁ = T₂ := Subtype.ext (show T₁.1 = T₂.1 from hW)
  exact congrArg F hT

theorem gluePrincipal {X : Scheme} [X.IsSeparated] {ι : Type*} [Finite ι]
    (U : ι → X.affineOpens) (a : ∀ j, Γ(X, U j))
    (h : ∀ i j, Ideal.span {res (inf_le_left : (U i).1 ⊓ (U j).1 ≤ (U i).1) (a i)} =
      Ideal.span {res (inf_le_right : (U i).1 ⊓ (U j).1 ≤ (U j).1) (a j)}) :
    ∃ I : X.IdealSheafData, ∀ j, I.ideal (U j) = Ideal.span {a j} := by
  refine ⟨⨅ i, pushedPrincipal (U i).1 (a i), fun j => ?_⟩
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  refine le_antisymm ((iInf_le _ j).trans ?_) (le_iInf fun i => ?_)
  · rw [pushedPrincipal_ideal]
    suffices ∀ (T : X.Opens) (e : T = (U j).1) (h₁ h₂ : T ≤ (U j).1),
        (Ideal.span {res h₁ (a j)}).comap (res h₂).hom ≤ Ideal.span {a j} from
      this _ (inf_idem _) _ _
    intro T e h₁ h₂
    subst T
    simp [res_self]
  · rw [pushedPrincipal_ideal, h i j, ← Ideal.map_le_iff_le_comap, Ideal.map_span,
      Set.image_singleton]

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization

section ProjectiveIdeal
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}} (q : X ⟶ Proj G)
variable {f g H : A} {d : ℕ}

theorem restrict_projEquation (hf : f ∈ G 1) (hg : g ∈ G 1) (hH : H ∈ G d)
    {V : X.Opens} (hV : V ≤ q ⁻¹ᵁ Proj.basicOpen G (f * g))
    (hfV : V ≤ q ⁻¹ᵁ Proj.basicOpen G f) :
    res hfV (q.app _ (projSection G hf hH)) =
      q.appLE _ V hV (Proj.awayToSection G (f * g)
        (awayMap G hg (rfl : f * g = f * g) (projEquation G hf hH))) := by
  have h := Proj.awayMap_awayToSection G hg (rfl : f * g = f * g)
  have e := congrArg (fun k => k ≫ q.appLE _ V hV) h
  simp only [Category.assoc, Scheme.Hom.map_appLE] at e
  have e' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (projEquation G hf hH)
  change q.appLE _ V hV (Proj.awayToSection G (f * g)
    (awayMap G hg (rfl : f * g = f * g) (projEquation G hf hH))) =
      q.appLE _ V hfV (projSection G hf hH) at e'
  exact e'.symm

theorem projEquations_span_le (hf : f ∈ G 1) (hg : g ∈ G 1) (hH : H ∈ G d)
    {V : X.Opens} (hfV : V ≤ q ⁻¹ᵁ Proj.basicOpen G f)
    (hgV : V ≤ q ⁻¹ᵁ Proj.basicOpen G g) :
    Ideal.span {res hfV (q.app _ (projSection G hf hH))} ≤
      Ideal.span {res hgV (q.app _ (projSection G hg hH))} := by
  have hV : V ≤ q ⁻¹ᵁ Proj.basicOpen G (f * g) := by
    rw [Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
    exact le_inf hfV hgV
  have hV' : V ≤ q ⁻¹ᵁ Proj.basicOpen G (g * f) := by rwa [mul_comm g f]
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
    restrict_projEquation G q hf hg hH hV hfV, restrict_projEquation G q hg hf hH hV' hgV]
  have ee : g * f = f * g := mul_comm _ _
  have hcongr : ∀ (z : A) (hz : z = g * f) (hv : V ≤ q ⁻¹ᵁ Proj.basicOpen G z),
      q.appLE _ V hv (Proj.awayToSection G z (awayMap G hf hz (projEquation G hg hH))) =
        q.appLE _ V hV' (Proj.awayToSection G (g * f)
          (awayMap G hf (rfl : g * f = g * f) (projEquation G hg hH))) := by
    rintro z rfl hv
    rfl
  rw [← hcongr (f * g) ee.symm hV, projEquation_mult G hf hg hH]
  simp only [map_mul, map_pow]
  exact dvd_mul_right _ _

theorem projective_principal_ideal [X.IsSeparated] [IsAffineHom q] {ι : Type*} [Finite ι]
    (c : ι → A) (hc : ∀ j, c j ∈ G 1) (hcover : ∀ y : Proj G, ∃ j, y ∈ Proj.basicOpen G (c j))
    (hH : H ∈ G d) (hd : 0 < d) :
    ∃ I : X.IdealSheafData,
      (∀ x : X, x ∉ I.support ↔ q x ∈ Proj.basicOpen G H) ∧
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ a : Γ(X, U), I.ideal U = Ideal.span {a} := by
  let U (j : ι) : X.affineOpens :=
    ⟨q ⁻¹ᵁ Proj.basicOpen G (c j), (Proj.isAffineOpen_basicOpen G (c j) (hc j) Nat.one_pos).preimage q⟩
  let a (j : ι) : Γ(X, U j) := q.app _ (projSection G (hc j) hH)
  have h : ∀ i j, Ideal.span {res (inf_le_left : (U i).1 ⊓ (U j).1 ≤ (U i).1) (a i)} =
      Ideal.span {res (inf_le_right : (U i).1 ⊓ (U j).1 ≤ (U j).1) (a j)} := by
    intro i j
    exact le_antisymm
      (projEquations_span_le G q (hc i) (hc j) hH inf_le_left inf_le_right)
      (projEquations_span_le G q (hc j) (hc i) hH inf_le_right inf_le_left)
  obtain ⟨I, hI⟩ := gluePrincipal U a h
  refine ⟨I, fun x => ?_, fun x => ?_⟩
  · obtain ⟨j, hj⟩ := hcover (q x)
    have hx : x ∈ (U j).1 := hj
    rw [I.mem_support_iff_of_mem (U := U j) hx, hI j, Scheme.zeroLocus_span]
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not]
    change x ∈ X.basicOpen (q.app _ (projSection G (hc j) hH)) ↔ _
    rw [← Scheme.preimage_basicOpen, projSection_basicOpen G (hc j) hH hd]
    exact ⟨fun h' => h'.2, fun h' => ⟨hj, h'⟩⟩
  · obtain ⟨j, hj⟩ := hcover (q x)
    exact ⟨U j, hj, a j, hI j⟩

end ProjectiveIdeal

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

section AffineIdeal

theorem iso_ideal_comap {R S : CommRingCat.{u}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom := by
  apply le_antisymm
  · intro x hx
    have he : e.hom (e.inv x) = x := by
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
      rfl
    exact he ▸ Ideal.mem_map_of_mem e.hom.hom hx
  · apply Ideal.map_le_comap_of_inverse
    intro x
    change e.inv (e.hom x) = x
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
    rfl

def specIdeal {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) : Ideal R :=
  (I.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom

theorem specIdeal_restriction {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData)
    (U : (Spec R).affineOpens) :
    (specIdeal I).map (algebraMap R Γ(Spec R, U)) = I.ideal U := by
  with_unfolding_all
    rw [specIdeal, IsAffineOpen.algebraMap_Spec_obj, Ideal.map_map, ← CommRingCat.hom_comp,
      Iso.hom_inv_id_assoc]
    exact I.map_ideal (show U ≤ ⟨⊤, isAffineOpen_top _⟩ from show U.1 ≤ ⊤ from le_top)

theorem specIdeal_comap {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsOpenImmersion (Spec.map φ)]
    (I : (Spec R).IdealSheafData) :
    specIdeal (I.comap (Spec.map φ)) = (specIdeal I).map φ.hom := by
  with_unfolding_all
    let f := Spec.map φ
    let U : (Spec S).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let V : (Spec R).affineOpens := ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩
    change ((I.comap f).ideal U).map _ = _
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, iso_ideal_comap]
    change ((I.ideal V).map (f.appIso U.1).hom.hom).map _ = _
    rw [← specIdeal_restriction I V, Ideal.map_map, Ideal.map_map, IsAffineOpen.algebraMap_Spec_obj]
    simp only [← CommRingCat.hom_comp]
    congr 2
    have hh : (Spec R).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op ≫
        (f.appIso U.1).hom = f.appTop := by
      rw [Scheme.Hom.appIso_hom']
      exact (Scheme.Hom.map_appLE f (Scheme.Hom.preimage_image_eq f U.1).ge
        (homOfLE (show V.1 ≤ ⊤ from le_top)).op).trans (Scheme.Hom.appLE_eq_app f)
    rw [Category.assoc, ← Category.assoc _ _ (Scheme.ΓSpecIso S).hom, hh]
    change (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

theorem specIdeal_support {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) (p : Spec R) :
    p ∈ I.support ↔ specIdeal I ≤ p.asIdeal := by
  with_unfolding_all
    rw [I.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (by trivial),
      Spec_zeroLocus, specIdeal]
    change p ∈ PrimeSpectrum.zeroLocus (↑((I.ideal ⟨⊤, isAffineOpen_top _⟩).comap
      (Scheme.ΓSpecIso R).inv.hom) : Set R) ↔ _
    rw [iso_ideal_comap]
    rfl

theorem local_generator_of_openImmersion {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (I : X.IdealSheafData) (p : Spec R)
    (hlocal : ∃ V : X.affineOpens, f p ∈ V.1 ∧ ∃ a : Γ(X, V), I.ideal V = Ideal.span {a})
    (hgood : ∀ t : R, t ∉ p.asIdeal →
      ∃ z : Spec R, z ∈ PrimeSpectrum.basicOpen t ∧ f z ∉ I.support) :
    ∃ t : R, t ∉ p.asIdeal ∧ ∃ b : Localization.Away t,
      (specIdeal (I.comap f)).map (algebraMap R _) = Ideal.span {b} ∧ ¬ IsNilpotent b := by
  with_unfolding_all
    obtain ⟨V, hp, a, ha⟩ := hlocal
    obtain ⟨_, ⟨t, rfl⟩, ht, htV⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open
        (show p ∈ f ⁻¹ᵁ V.1 from hp) (f ⁻¹ᵁ V.1).isOpen
    let U : (Spec R).affineOpens := ⟨PrimeSpectrum.basicOpen t, IsAffineOpen.Spec_basicOpen t⟩
    let W : X.affineOpens := ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩
    have hWV : W ≤ V := fun _ ⟨y, hy, hxy⟩ => hxy ▸ htV hy
    let c := (f.appIso U.1).hom (res hWV a)
    have hc : (I.comap f).ideal U = Ideal.span {c} := by
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, iso_ideal_comap]
      change (I.ideal W).map (f.appIso U.1).hom.hom = _
      rw [← I.map_ideal hWV, ha, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      rfl
    have hcn : ¬ IsNilpotent c := by
      obtain ⟨z, hz, hzg⟩ := hgood t ht
      have h : z ∉ (I.comap f).support := by
        rwa [Scheme.IdealSheafData.support_comap]
      rw [(I.comap f).mem_support_iff_of_mem (U := U) hz, hc,
        Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] at h
      rintro ⟨n, hn⟩
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have hzero : c ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
      rw [← (Spec R).basicOpen_pow c hpos, hzero, Scheme.basicOpen_zero] at h
      exact h
    let e : Γ(Spec R, U) ≃ₐ[R] Localization.Away t :=
      IsLocalization.algEquiv (Submonoid.powers t) _ _
    refine ⟨t, ht, e c, ?_, fun h => hcn ?_⟩
    · have he : e.toRingHom.comp (algebraMap R Γ(Spec R, U)) = algebraMap R _ :=
        RingHom.ext e.commutes
      rw [← he, ← Ideal.map_map, specIdeal_restriction (I.comap f), hc, Ideal.map_span,
        Set.image_singleton]
      rfl
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, e.injective (by simpa only [map_pow, map_zero] using hn)⟩

end AffineIdeal

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace AddMonoidAlgebra

section Obstruction
variable {K : Type u} [Field K]

def rawChartι (i : Fin 3) : chart K (patch i) ⟶ thickening K :=
  (thickeningGlue K).ι (ULift.up i)

theorem rawChartι_open (i : Fin 3) : IsOpenImmersion (rawChartι (K := K) i) :=
  (thickeningGlue K).ι_isOpenImmersion (ULift.up i)

theorem rawChartι_generic (i : Fin 3) :
    rawChartι (K := K) i (rawGeneric (patch i)) = gluedGeneric K :=
  gluedGeneric_chart i

theorem rawChartι_pair (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (rawPairLeft (K := K) i j)) ≫ rawChartι i =
      Spec.map (CommRingCat.ofHom (rawPairRight (K := K) i j)) ≫ rawChartι j := by
  rw [rawPairRight_spec]
  exact ((thickeningGlue K).glue_condition (ULift.up i) (ULift.up j)).symm

def chartIdeal (I : (thickening K).IdealSheafData) (i : Fin 3) : Ideal (rawRing K (patch i)) :=
  specIdeal (I.comap (rawChartι i))

theorem specIdeal_map_eq_of_comp_eq {R S T : CommRingCat.{u}} {X : Scheme.{u}}
    (I : X.IdealSheafData) (f : Spec R ⟶ X) (g : Spec S ⟶ X) (l : R ⟶ T) (r : S ⟶ T)
    [IsOpenImmersion (Spec.map l)] [IsOpenImmersion (Spec.map r)]
    (h : Spec.map l ≫ f = Spec.map r ≫ g) :
    (specIdeal (I.comap f)).map l.hom = (specIdeal (I.comap g)).map r.hom := by
  rw [← specIdeal_comap l, ← specIdeal_comap r,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h]

theorem rawPairRight_open (i j : Fin 3) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (rawPairRight (K := K) i j))) := by
  have : IsIso (overlapChange (K := K) i j) :=
    (thickeningGlue K).toGlueData.t_isIso (ULift.up i) (ULift.up j)
  rw [rawPairRight_spec]
  infer_instance

theorem chartIdeal_compatible (I : (thickening K).IdealSheafData) (i j : Fin 3) :
    (chartIdeal I i).map (rawPairLeft i j) = (chartIdeal I j).map (rawPairRight i j) :=
  @specIdeal_map_eq_of_comp_eq _ _ _ (thickening K) I (rawChartι i) (rawChartι j)
    (CommRingCat.ofHom (rawPairLeft (K := K) i j))
    (CommRingCat.ofHom (rawPairRight (K := K) i j))
    (overlapToChart_open i j) (rawPairRight_open i j) (rawChartι_pair i j)

theorem chartIdeal_support (I : (thickening K).IdealSheafData) (i : Fin 3)
    (p : PrimeSpectrum (rawRing K (patch i))) :
    rawChartι i p ∈ I.support ↔ chartIdeal I i ≤ p.asIdeal := by
  change rawChartι i p ∈ I.support ↔ specIdeal (I.comap (rawChartι i)) ≤ p.asIdeal
  calc
    _ ↔ p ∈ (I.comap (rawChartι i)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    _ ↔ _ := specIdeal_support (I.comap (rawChartι i)) p

theorem chartIdeal_local (I : (thickening K).IdealSheafData)
    (hgood : gluedGeneric K ∉ I.support)
    (i : Fin 3) (p : PrimeSpectrum (rawRing K (patch i)))
    (hlocal : ∃ U : (thickening K).affineOpens,
      rawChartι i p ∈ U.1 ∧ ∃ a : Γ(thickening K, U), I.ideal U = Ideal.span {a}) :
    ∃ t ∉ p.asIdeal, ∃ b : Localization.Away t,
      (chartIdeal I i).map (algebraMap (rawRing K (patch i)) _) =
        Ideal.span {b} ∧ ¬ IsNilpotent b := by
  letI : IsOpenImmersion (rawChartι (K := K) i) := rawChartι_open i
  refine local_generator_of_openImmersion (rawChartι i) I p hlocal ?_
  intro t ht
  refine ⟨rawGeneric (patch i), ?_, ?_⟩
  · intro hz
    exact ht ((PrimeSpectrum.le_iff_specializes _ _).mpr (rawGeneric_specializes _ p) hz)
  · rw [rawChartι_generic]
    exact hgood

set_option maxHeartbeats 750000 in
theorem chartIdeal_principal (I : (thickening K).IdealSheafData)
    (hgood : gluedGeneric K ∉ I.support)
    (hlocal : ∀ x : thickening K, ∃ U : (thickening K).affineOpens,
      x ∈ U.1 ∧ ∃ a : Γ(thickening K, U), I.ideal U = Ideal.span {a})
    (i : Fin 3) :
    ∃ a : rawRing K (patch i), chartIdeal I i = Ideal.span {a} ∧ (a : Sq K).fst ≠ 0 := by
  letI : StrongNormalizationMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hloc (p : PrimeSpectrum (rawRing K (patch i))) :
      ∃ t ∉ p.asIdeal, ∃ b : Localization.Away t,
        (chartIdeal I i).map (algebraMap (rawRing K (patch i)) _) =
          Ideal.span {b} ∧ ¬ IsNilpotent b :=
    chartIdeal_local I hgood i p (hlocal (rawChartι i p))
  obtain ⟨a, ha⟩ := principal_of_reduced
    (R := rawRing K (patch i)) (P := MvPolynomial (Fin 2) K)
    (rawPolynomial (K := K) i) (rawPolynomial_surjective (K := K) i)
    (rawPolynomial_nil (K := K) i) (chartIdeal I i) hloc
  refine ⟨a, ha, fun hz => hgood ?_⟩
  rw [← rawChartι_generic i]
  apply (chartIdeal_support I i (rawGeneric (patch i))).mpr
  rw [ha, Ideal.span_singleton_le_iff_mem]
  change redOfRaw (patch i) a = 0
  exact Subtype.ext hz

theorem chartIdeal_generators_compatible (I : (thickening K).IdealSheafData)
    (i j : Fin 3) (a : rawRing K (patch i)) (b : rawRing K (patch j))
    (ha : chartIdeal I i = Ideal.span {a}) (hb : chartIdeal I j = Ideal.span {b}) :
    Ideal.span {rawPairLeft i j a} = Ideal.span {rawPairRight i j b} := by
  simpa only [ha, hb, Ideal.map_span, Set.image_singleton] using
    chartIdeal_compatible (K := K) I i j

theorem rawUnit_of_fst_constant {s : Set (Fin 3)} (a : rawRing K s)
    (c : K) (hc : c ≠ 0) (he : (a : Sq K).fst = single 0 c) : IsUnit a := by
  apply unit_of_nilpotent_kernel (redOfRaw (K := K) s) (redOfRaw_surjective s)
  · intro x hx
    change x ∈ RingHom.ker (redOfRaw (K := K) s) at hx
    rwa [redOfRaw_ker] at hx
  · have he' : redOfRaw s a = ((redOfRaw s).comp (rawConstants s)) c := Subtype.ext he
    rw [he']
    exact (isUnit_iff_ne_zero.mpr hc).map _

theorem chartIdeal_unit_zero [CharZero K] (I : (thickening K).IdealSheafData)
    (a₀ : rawRing K (patch 0)) (a₁ : rawRing K (patch 1)) (a₂ : rawRing K (patch 2))
    (h₀ : chartIdeal I 0 = Ideal.span {a₀}) (h₁ : chartIdeal I 1 = Ideal.span {a₁})
    (h₂ : chartIdeal I 2 = Ideal.span {a₂})
    (ha₀ : (a₀ : Sq K).fst ≠ 0) (ha₁ : (a₁ : Sq K).fst ≠ 0)
    (ha₂ : (a₂ : Sq K).fst ≠ 0) : IsUnit a₀ := by
  obtain ⟨c, hc, he⟩ := cyclic_principal_constant (K := K) a₀ a₁ a₂ ha₀ ha₁ ha₂
    (chartIdeal_generators_compatible I 0 1 a₀ a₁ h₀ h₁)
    (chartIdeal_generators_compatible I 1 2 a₁ a₂ h₁ h₂)
    (chartIdeal_generators_compatible I 2 0 a₂ a₀ h₂ h₀)
  exact rawUnit_of_fst_constant a₀ c hc he

set_option maxHeartbeats 400000 in
theorem thickening_principal_impossible [CharZero K] (I : (thickening K).IdealSheafData)
    (hgood : gluedGeneric K ∉ I.support)
    (hbad : rawChartι (K := K) 0 (rawClosed 0) ∈ I.support)
    (hlocal : ∀ x : thickening K, ∃ U : (thickening K).affineOpens,
      x ∈ U.1 ∧ ∃ a : Γ(thickening K, U), I.ideal U = Ideal.span {a}) : False := by
  have H := chartIdeal_principal (K := K) I hgood hlocal
  obtain ⟨a₀, h₀, ha₀⟩ := H 0
  obtain ⟨a₁, h₁, ha₁⟩ := H 1
  obtain ⟨a₂, h₂, ha₂⟩ := H 2
  have hau := chartIdeal_unit_zero (K := K) I a₀ a₁ a₂ h₀ h₁ h₂ ha₀ ha₁ ha₂
  have hm : chartIdeal I 0 ≤ (rawClosed (K := K) 0).asIdeal :=
    (chartIdeal_support (K := K) I 0 (rawClosed 0)).mp hbad
  rw [h₀, Ideal.span_singleton_le_iff_mem] at hm
  exact (rawClosed (K := K) 0).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hau)

end Obstruction
end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_mo_317308

section Separator

local instance (n : ℕ) (K : Type u) [Field K] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := MvPolynomial.gradedAlgebra

theorem polynomial_irrelevant_le_coords (n : ℕ) (K : Type u) [Field K] :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
  intro p hp
  change p ∈ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) at hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
  have hp' : MvPolynomial.homogeneousComponent 0 p = 0 :=
    (MvPolynomial.decomposition.decompose'_apply p 0).symm.trans hp
  change p ∈ MvPolynomial.idealOfVars (Fin (n + 1)) K
  rw [← pow_one (MvPolynomial.idealOfVars (Fin (n + 1)) K), MvPolynomial.mem_pow_idealOfVars_iff']
  intro m hm
  have hzero : m.degree = 0 := by omega
  have hcoeff := congrArg (MvPolynomial.coeff m) hp'
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hzero, MvPolynomial.coeff_zero] at hcoeff
  exact hcoeff

theorem projective_thickening_separator (n : ℕ)
    (q : thickening (ULift.{u} ℂ) ⟶ projectiveSpace.{u} n) (hq : IsClosedImmersion q) :
    ∃ I : (thickening (ULift.{u} ℂ)).IdealSheafData,
      gluedGeneric (ULift.{u} ℂ) ∉ I.support ∧
      rawChartι 0 (rawClosed 0) ∈ I.support ∧
      ∀ x : thickening (ULift.{u} ℂ), ∃ U : (thickening (ULift.{u} ℂ)).affineOpens,
        x ∈ U.1 ∧ ∃ a : Γ(thickening (ULift.{u} ℂ), U), I.ideal U = Ideal.span {a} := by
  with_unfolding_all
    let K := ULift.{u} ℂ
    let A := MvPolynomial (Fin (n + 1)) K
    let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
    letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
    let x : thickening K := rawChartι 0 (rawClosed 0)
    let y : thickening K := gluedGeneric K
    change thickening K ⟶ Proj G at q
    letI : (thickening K).IsSeparated := thickening_separated K
    letI : IsClosedImmersion q := hq
    let c (j : Fin (n + 1)) : A := MvPolynomial.X j
    have hc (j : Fin (n + 1)) : c j ∈ G 1 := MvPolynomial.isHomogeneous_X K j
    have hcover (z : Proj G) : ∃ j, z ∈ Proj.basicOpen G (c j) := by
      by_contra! h
      change ProjectiveSpectrum G at z
      apply z.not_irrelevant_le
      refine (polynomial_irrelevant_le_coords n K).trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact not_not.mp (h j)
    have hxy : x ≠ y := by
      letI : IsOpenImmersion (rawChartι (K := K) 0) := rawChartι_open 0
      intro h
      have he : rawChartι 0 (rawClosed (K := K) 0) = rawChartι 0 (rawGeneric (patch 0)) :=
        h.trans (rawChartι_generic 0).symm
      exact rawClosed_ne_generic 0 ((rawChartι (K := K) 0).isOpenEmbedding.injective he)
    let px : ProjectiveSpectrum G := q x
    let py : ProjectiveSpectrum G := q y
    have hne : px ≠ py := fun h => hxy (q.isClosedEmbedding.injective h)
    have hle : py.asHomogeneousIdeal ≤ px.asHomogeneousIdeal := by
      intro F hF
      by_contra hh
      have hm : F ∉ py.asHomogeneousIdeal := gluedGeneric_mem (q ⁻¹ᵁ Proj.basicOpen G F) (x := x) hh
      exact hm hF
    have hsep : ∃ d F, F ∈ G d ∧ F ∈ px.asHomogeneousIdeal ∧ F ∉ py.asHomogeneousIdeal := by
      by_contra! h
      apply hne
      have he : px.asHomogeneousIdeal = py.asHomogeneousIdeal := by
        apply HomogeneousIdeal.ext'
        exact fun d F hF => ⟨h d F hF, fun hh => hle hh⟩
      exact le_antisymm (show px ≤ py from he.le) (show py ≤ px from hle)
    obtain ⟨d, F, hF, hxF, hyF⟩ := hsep
    obtain ⟨j, hj⟩ := hcover (q y)
    have hj' : c j ∉ py.asHomogeneousIdeal := hj
    have hprod : c j * F ∈ G (1 + d) := SetLike.mul_mem_graded (hc j) hF
    obtain ⟨I, hI, hl⟩ := projective_principal_ideal G q c hc hcover hprod (by omega)
    refine ⟨I, ?_, ?_, hl⟩
    · apply (hI y).mpr
      exact fun h => (py.isPrime.mem_or_mem h).elim hj' hyF
    · by_contra hh
      exact (hI x).mp hh (px.asHomogeneousIdeal.toIdeal.mul_mem_left _ hxF)

end Separator

end

open OMA.S_mo_317308 in
theorem thickening_not_projective :
    ¬ ProjectiveOverComplex (thickeningToBase (ULift.{u} ℂ)) := by
  rintro ⟨n, q, hq, _⟩
  letI : CharZero (ULift.{u} ℂ) :=
    ⟨fun a b h => (Nat.cast_injective (R := ℂ)) (congrArg ULift.down h)⟩
  obtain ⟨I, hgood, hbad, hlocal⟩ := projective_thickening_separator n q hq
  exact thickening_principal_impossible I hgood hbad hlocal

end Mo317308

open AlgebraicGeometry CategoryTheory OMA.S_mo_317308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317308.main) := by
  intro h
  exact Mo317308.thickening_not_projective (h _ _
    (Mo317308.thickening_separated _) (Mo317308.thickening_noetherian _)
    Mo317308.reduction_projective)
