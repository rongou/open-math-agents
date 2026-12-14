import OMAStatements.S_mo_298654
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Fin

/-
Crux: for every field K, type I, and A B C : CoverPresheaf K I, and
every ι : CoverMap A B and π : CoverMap B C satisfying ShortExactCover ι π,
there exists a K-linear map δ : KLin (CechH0 C) (CechH1 A) such that
for every c : (CechH0 C).carrier and every σ : CechC0 B satisfying
∀ i : I, (π.f1 i).toFun (σ i) = c.1 i, there exists α : CechZ1 A with
(∀ i j : I, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j) and
δ.toFun c = Quotient.mk (cechSetoid A) α.
-/

namespace OMA

open S_mo_298654

section Cech

variable {K : Type*} [Field K]
variable {I : Type*} {A B C F : CoverPresheaf K I}

private theorem linZero {V W : KSpace K} (f : KLin V W) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem linSub {V W : KSpace K} (f : KLin V W) (x y : V.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  apply eq_sub_of_add_eq
  rw [← f.map_add, sub_add_cancel]

private theorem scalarZero {V : KSpace K} (k : K) : V.smul k 0 = 0 := by
  have h := V.smul_add k 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem zeroScalar {V : KSpace K} (x : V.carrier) : V.smul 0 x = 0 := by
  have h := V.add_smul 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem scalarSub (V : KSpace K) (k : K) (x y : V.carrier) :
    V.smul k (x - y) = V.smul k x - V.smul k y := by
  apply eq_sub_of_add_eq
  rw [← V.smul_add, sub_add_cancel]

private theorem differentialSquare (s : CechC0 F) (i j k : I) :
    cechD1 F (cechD0 F s) i j k = 0 := by
  unfold cechD1 cechD0
  rw [linSub, linSub, linSub, F.compat_0, F.compat_1, F.compat_2]
  abel

private theorem differentialZero (i j : I) :
    cechD0 F (fun _ => 0) i j = 0 := by
  simp [cechD0, linZero]

private theorem differentialAdd (s t : CechC0 F) (i j : I) :
    cechD0 F (fun k => s k + t k) i j = cechD0 F s i j + cechD0 F t i j := by
  simp only [cechD0, KLin.map_add, add_sub_add_comm]

private theorem differentialSub (s t : CechC0 F) (i j : I) :
    cechD0 F (fun k => s k - t k) i j = cechD0 F s i j - cechD0 F t i j := by
  simp only [cechD0, linSub]
  abel

private theorem differentialScalar (r : K) (s : CechC0 F) (i j : I) :
    cechD0 F (fun k => (F.sec1 k).smul r (s k)) i j =
      (F.sec2 i j).smul r (cechD0 F s i j) := by
  simp only [cechD0, KLin.map_smul, scalarSub]

private theorem secondDifferentialSub (s t : CechC1 F) (i j k : I) :
    cechD1 F (fun u v => s u v - t u v) i j k =
      cechD1 F s i j k - cechD1 F t i j k := by
  simp only [cechD1, linSub]
  abel

private theorem mapDifferential (f : CoverMap A B) (s : CechC0 A) (i j : I) :
    (f.f2 i j).toFun (cechD0 A s i j) =
      cechD0 B (fun k => (f.f1 k).toFun (s k)) i j := by
  simp only [cechD0, linSub, f.comm_r2L, f.comm_r2R]

private theorem mapSecondDifferential (f : CoverMap A B) (t : CechC1 A) (i j k : I) :
    (f.f3 i j k).toFun (cechD1 A t i j k) =
      cechD1 B (fun u v => (f.f2 u v).toFun (t u v)) i j k := by
  simp only [cechD1, KLin.map_add, linSub, f.comm_r3_01, f.comm_r3_02, f.comm_r3_12]

private abbrev classOf (t : CechZ1 F) : (CechH1 F).carrier :=
  Quotient.mk (cechSetoid F) t

private theorem classZero (t : CechZ1 F) :
    classOf t = 0 ↔ ∃ s : CechC0 F, ∀ i j, t.1 i j = cechD0 F s i j := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Quotient.exact h
    exact ⟨s, fun i j => by simpa only [sub_zero] using hs i j⟩
  · rintro ⟨s, hs⟩
    apply Quotient.sound
    exact ⟨s, fun i j => by simpa only [sub_zero] using hs i j⟩

private theorem liftZeroCochain (π : CoverMap B C) (ι : CoverMap A B)
    (h : ShortExactCover ι π) (c : CechC0 C) :
    ∃ s : CechC0 B, ∀ i, (π.f1 i).toFun (s i) = c i :=
  let ⟨s, hs⟩ := Classical.skolem.mp (fun i => h.surj1 i (c i))
  ⟨s, hs⟩

private theorem liftDifferential (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (c : (CechH0 C).carrier) (s : CechC0 B)
    (hs : ∀ i, (π.f1 i).toFun (s i) = c.1 i) :
    ∃ t : CechZ1 A, ∀ i j, (ι.f2 i j).toFun (t.1 i j) = cechD0 B s i j := by
  have hz (i j : I) : (π.f2 i j).toFun (cechD0 B s i j) = 0 := by
    rw [mapDifferential]
    exact (congrArg (fun v => cechD0 C v i j) (funext hs)).trans (c.2 i j)
  choose t ht using fun i j => (h.exact2 i j _).mp (hz i j)
  have htfun : (fun i j => (ι.f2 i j).toFun (t i j)) = cechD0 B s :=
    funext (fun i => funext (ht i))
  refine ⟨⟨t, fun i j k => ?_⟩, ht⟩
  apply h.inj3 i j k
  rw [mapSecondDifferential ι (show CechC1 A from t) i j k, htfun, differentialSquare, linZero]

private theorem liftClassIndependent (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (s s' : CechC0 B) (t t' : CechZ1 A)
    (hs : ∀ i, (π.f1 i).toFun (s i) = (π.f1 i).toFun (s' i))
    (ht : ∀ i j, (ι.f2 i j).toFun (t.1 i j) = cechD0 B s i j)
    (ht' : ∀ i j, (ι.f2 i j).toFun (t'.1 i j) = cechD0 B s' i j) :
    classOf t = classOf t' := by
  have hz (i : I) : (π.f1 i).toFun (s i - s' i) = 0 := by
    rw [linSub, hs, sub_self]
  choose v hv using fun i => (h.exact1 i _).mp (hz i)
  apply Quotient.sound
  refine ⟨v, fun i j => ?_⟩
  apply h.inj2 i j
  rw [linSub, ht, ht', mapDifferential ι (show CechC0 A from v) i j, funext hv, differentialSub]

private theorem existsConnecting (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) :
    ∃ δ : KLin (CechH0 C) (CechH1 A), IsCechConnecting ι π δ := by
  classical
  choose s hs using fun c : (CechH0 C).carrier => liftZeroCochain π ι h c.1
  choose t ht using fun c => liftDifferential ι π h c (s c) (hs c)
  refine ⟨⟨fun c => classOf (t c), ?_, ?_⟩, ?_⟩
  · intro c d
    let u : CechZ1 A := ⟨fun i j => (t c).1 i j + (t d).1 i j, by
      intro i j k
      have hc := (t c).2 i j k
      have hd := (t d).2 i j k
      simp only [cechD1, KLin.map_add, add_sub_add_comm, add_add_add_comm] at *
      rw [hc, hd, add_zero]⟩
    change classOf (t (c + d)) = classOf u
    refine liftClassIndependent ι π h (s (c + d)) (fun i => s c i + s d i)
      (t (c + d)) u (fun i => ?_) (ht _) (fun i j => ?_)
    · rw [(π.f1 i).map_add, hs, hs, hs]
      rfl
    · change (ι.f2 i j).toFun ((t c).1 i j + (t d).1 i j) = _
      rw [(ι.f2 i j).map_add, ht, ht, differentialAdd]
  · intro r c
    let u : CechZ1 A := ⟨fun i j => (A.sec2 i j).smul r ((t c).1 i j), by
      intro i j k
      have hc := (t c).2 i j k
      simp only [cechD1, KLin.map_smul, ← scalarSub, ← KSpace.smul_add] at *
      rw [hc, scalarZero]⟩
    change classOf (t ((CechH0 C).smul r c)) = classOf u
    refine liftClassIndependent ι π h (s ((CechH0 C).smul r c))
      (fun i => (B.sec1 i).smul r (s c i)) (t _) u
      (fun i => ?_) (ht _) (fun i j => ?_)
    · rw [(π.f1 i).map_smul, hs, hs]
      rfl
    · change (ι.f2 i j).toFun ((A.sec2 i j).smul r ((t c).1 i j)) = _
      rw [(ι.f2 i j).map_smul, ht, differentialScalar]
  · intro c σ hσ
    obtain ⟨α, hα⟩ := liftDifferential ι π h c σ hσ
    exact ⟨α, hα, liftClassIndependent ι π h (s c) σ (t c) α
      (fun i => (hs c i).trans (hσ i).symm) (ht c) hα⟩

private theorem connectingUnique (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) {δ δ' : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (hd' : IsCechConnecting ι π δ')
    (c : (CechH0 C).carrier) : δ'.toFun c = δ.toFun c := by
  obtain ⟨s, hs⟩ := liftZeroCochain π ι h c.1
  obtain ⟨α, hα, e⟩ := hd c s hs
  obtain ⟨β, hβ, e'⟩ := hd' c s hs
  rw [e', e]
  exact liftClassIndependent ι π h s s β α (fun _ => rfl) hβ hα

private theorem mapCycleCondition (f : CoverMap A B) (t : CechZ1 A) (i j k : I) :
    cechD1 B (fun u v => (f.f2 u v).toFun (t.1 u v)) i j k = 0 := by
  rw [← mapSecondDifferential f t.1 i j k, t.2 i j k, linZero]

private def mapCycle (f : CoverMap A B) (t : CechZ1 A) : CechZ1 B :=
  ⟨fun i j => (f.f2 i j).toFun (t.1 i j), mapCycleCondition f t⟩

private theorem mapClass (f : CoverMap A B) (t : CechZ1 A) :
    (cechH1Map f).toFun (classOf t) = classOf (mapCycle f t) := rfl

private theorem compositeOne (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (i : I) (x : (A.sec1 i).carrier) :
    (π.f1 i).toFun ((ι.f1 i).toFun x) = 0 :=
  (h.exact1 i _).mpr ⟨x, rfl⟩

private theorem compositeTwo (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (i j : I) (x : (A.sec2 i j).carrier) :
    (π.f2 i j).toFun ((ι.f2 i j).toFun x) = 0 :=
  (h.exact2 i j _).mpr ⟨x, rfl⟩

private theorem h0Injective (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) : Function.Injective (cechH0Map ι).toFun := by
  intro a a' e
  apply Subtype.ext
  exact funext fun i => h.inj1 i (congrArg (fun b : (CechH0 B).carrier => b.1 i) e)

private theorem h0Exact (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (b : (CechH0 B).carrier) :
    (cechH0Map π).toFun b = 0 ↔ ∃ a, (cechH0Map ι).toFun a = b := by
  constructor
  · intro e
    have hz (i : I) : (π.f1 i).toFun (b.1 i) = 0 :=
      congrArg (fun c : (CechH0 C).carrier => c.1 i) e
    choose s hs using fun i => (h.exact1 i _).mp (hz i)
    refine ⟨⟨s, fun i j => ?_⟩, Subtype.ext (funext hs)⟩
    apply h.inj2 i j
    rw [mapDifferential ι (show CechC0 A from s) i j, funext hs, b.2 i j, linZero]
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (funext fun i => compositeOne ι π h i (a.1 i))

private theorem connectingExact (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (c : (CechH0 C).carrier) :
    δ.toFun c = 0 ↔ ∃ b, (cechH0Map π).toFun b = c := by
  constructor
  · intro e
    obtain ⟨s, hs⟩ := liftZeroCochain π ι h c.1
    obtain ⟨α, hα, hδ⟩ := hd c s hs
    obtain ⟨v, hv⟩ := (classZero α).mp (hδ.symm.trans e)
    refine ⟨⟨fun i => s i - (ι.f1 i).toFun (v i), fun i j => ?_⟩, ?_⟩
    · rw [differentialSub s (fun k => (ι.f1 k).toFun (v k)) i j,
        ← mapDifferential ι v i j, ← hv i j, hα, sub_self]
    · apply Subtype.ext
      funext i
      change (π.f1 i).toFun (s i - (ι.f1 i).toFun (v i)) = c.1 i
      rw [linSub, compositeOne ι π h, sub_zero, hs]
  · rintro ⟨b, rfl⟩
    obtain ⟨α, hα, hδ⟩ := hd ((cechH0Map π).toFun b) b.1 (fun _ => rfl)
    rw [hδ]
    apply (classZero α).mpr
    refine ⟨fun _ => 0, fun i j => ?_⟩
    apply h.inj2 i j
    rw [hα, b.2 i j, differentialZero, linZero]

private theorem h1LeftExact (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (a : (CechH1 A).carrier) :
    (cechH1Map ι).toFun a = 0 ↔ ∃ c, δ.toFun c = a := by
  constructor
  · intro e
    obtain ⟨α, rfl⟩ := Quotient.exists_rep a
    change (cechH1Map ι).toFun (classOf α) = 0 at e
    rw [mapClass] at e
    obtain ⟨s, hs⟩ := (classZero (mapCycle ι α)).mp e
    have hs' (i j : I) : (ι.f2 i j).toFun (α.1 i j) = cechD0 B s i j := hs i j
    let c : (CechH0 C).carrier := ⟨fun i => (π.f1 i).toFun (s i), fun i j => by
      rw [← mapDifferential π s i j, ← hs' i j, compositeTwo ι π h]⟩
    obtain ⟨β, hβ, hδ⟩ := hd c s (fun _ => rfl)
    exact ⟨c, hδ.trans (liftClassIndependent ι π h s s β α (fun _ => rfl) hβ hs')⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨s, hs⟩ := liftZeroCochain π ι h c.1
    obtain ⟨α, hα, hδ⟩ := hd c s hs
    rw [hδ, mapClass]
    exact (classZero _).mpr ⟨s, hα⟩

private theorem h1RightExact (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) (b : (CechH1 B).carrier) :
    (cechH1Map π).toFun b = 0 ↔ ∃ a, (cechH1Map ι).toFun a = b := by
  constructor
  · intro e
    obtain ⟨β, rfl⟩ := Quotient.exists_rep b
    change (cechH1Map π).toFun (classOf β) = 0 at e
    rw [mapClass] at e
    obtain ⟨v, hv⟩ := (classZero (mapCycle π β)).mp e
    have hv' (i j : I) : (π.f2 i j).toFun (β.1 i j) = cechD0 C v i j := hv i j
    obtain ⟨s, hs⟩ := liftZeroCochain π ι h v
    let t : CechC1 B := fun i j => β.1 i j - cechD0 B s i j
    have hz (i j : I) : (π.f2 i j).toFun (t i j) = 0 := by
      change (π.f2 i j).toFun (β.1 i j - cechD0 B s i j) = 0
      rw [linSub, hv', mapDifferential π s i j, funext hs, sub_self]
    choose u hu using fun i j => (h.exact2 i j _).mp (hz i j)
    have hufun : (fun i j => (ι.f2 i j).toFun (u i j)) = t :=
      funext (fun i => funext (hu i))
    let α : CechZ1 A := ⟨u, fun i j k => by
      apply h.inj3 i j k
      rw [mapSecondDifferential ι (show CechC1 A from u) i j k, hufun, linZero]
      change cechD1 B (fun i j => β.1 i j - cechD0 B s i j) i j k = 0
      rw [secondDifferentialSub β.1 (cechD0 B s), β.2 i j k, differentialSquare, sub_zero]⟩
    refine ⟨classOf α, ?_⟩
    rw [mapClass]
    symm
    apply Quotient.sound
    refine ⟨s, fun i j => ?_⟩
    change β.1 i j - (ι.f2 i j).toFun (u i j) = _
    rw [hu i j]
    exact sub_sub_cancel _ _
  · rintro ⟨a, rfl⟩
    obtain ⟨α, rfl⟩ := Quotient.exists_rep a
    change (cechH1Map π).toFun ((cechH1Map ι).toFun (classOf α)) = 0
    rw [mapClass, mapClass]
    apply (classZero _).mpr
    refine ⟨fun _ => 0, fun i j => ?_⟩
    change (π.f2 i j).toFun ((ι.f2 i j).toFun (α.1 i j)) = _
    rw [compositeTwo ι π h, differentialZero]

private theorem scalarMonomial {V : KSpace K} {x : V.carrier} (hx : x ≠ 0)
    (r : K) (e : V.smul r x = 0) : r = 0 := by
  by_contra hr
  apply hx
  rw [← V.one_smul x, ← inv_mul_cancel₀ hr, V.mul_smul, e, scalarZero]

private theorem oneDimBijective {V W : KSpace K} (f : KLin V W)
    {v₀ : V.carrier} {w₀ : W.carrier} (hv : IsOneDim V v₀) (hw : IsOneDim W w₀) :
    f.toFun v₀ ≠ 0 ↔ Function.Bijective f.toFun := by
  constructor
  · intro hn
    constructor
    · intro x y hxy
      obtain ⟨r, hr⟩ := hv.2 (x - y)
      have e : W.smul r (f.toFun v₀) = 0 := by
        rw [← f.map_smul, ← hr, linSub, hxy, sub_self]
      exact sub_eq_zero.mp (hr.trans (by rw [scalarMonomial hn r e, zeroScalar]))
    · intro y
      obtain ⟨s, hs⟩ := hw.2 (f.toFun v₀)
      obtain ⟨r, hr⟩ := hw.2 y
      have hsn : s ≠ 0 := by
        intro e
        exact hn (hs.trans (by rw [e, zeroScalar]))
      refine ⟨V.smul (r * s⁻¹) v₀, ?_⟩
      rw [f.map_smul, hs, ← W.mul_smul, mul_assoc, inv_mul_cancel₀ hsn, mul_one, ← hr]
  · intro hf e
    exact hv.1 (hf.1 (e.trans (linZero f).symm))

private theorem bijectiveIffVanish (ι : CoverMap A B) (π : CoverMap B C)
    (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ)
    (ha : ∀ a : (CechH0 A).carrier, a = 0)
    (hc : ∀ c : (CechH1 C).carrier, c = 0) :
    Function.Bijective δ.toFun ↔
      (∀ b : (CechH0 B).carrier, b = 0) ∧ (∀ b : (CechH1 B).carrier, b = 0) := by
  constructor
  · intro hb
    constructor
    · intro b
      have e := (connectingExact ι π h hd ((cechH0Map π).toFun b)).mpr ⟨b, rfl⟩
      have e' := hb.1 (e.trans (linZero δ).symm)
      obtain ⟨a, ha'⟩ := (h0Exact ι π h b).mp e'
      rw [← ha', ha a, linZero]
    · intro b
      obtain ⟨a, ha'⟩ := (h1RightExact ι π h b).mp (hc _)
      exact ha'.symm.trans ((h1LeftExact ι π h hd a).mpr (hb.2 a))
  · rintro ⟨h0, h1⟩
    constructor
    · intro x y e
      have hz : δ.toFun (x - y) = 0 := by rw [linSub, e, sub_self]
      obtain ⟨b, hb⟩ := (connectingExact ι π h hd (x - y)).mp hz
      rw [h0 b, linZero] at hb
      exact sub_eq_zero.mp hb.symm
    · intro a
      exact (h1LeftExact ι π h hd a).mp (h1 _)

end Cech

section Matrix

variable {K : Type*} [Field K] {l : ℕ}

private theorem negativeTwoSupport (hl : 2 ≤ l) (a b : Fin (2 * l + 1)) :
    alpha2Weight l a - alpha2Weight l b = -2 ↔ 2 * l - 1 ≤ a.val ∧ b.val < 2 := by
  unfold alpha2Weight
  split_ifs <;> omega

private theorem lowestRootGrade (hl : 2 ≤ l) : HasGrade (-2) (lowestRootVec K l hl) := by
  intro a b hd
  change (if a.val = 2 * l - 1 ∧ b.val = 0 then (1 : K)
    else if a.val = 2 * l ∧ b.val = 1 then -1 else 0) = 0
  have h : ¬ (2 * l - 1 ≤ a.val ∧ b.val < 2) :=
    fun hs => hd ((negativeTwoSupport hl a b).mpr hs)
  rw [if_neg (by omega), if_neg (by omega)]

private theorem antiDiagonalZero (htwo : (2 : K) ≠ 0) (Z : SoOdd K l)
    (a b : Fin (2 * l + 1)) (hab : a.val + b.val = 2 * l) : Z.1 a b = 0 := by
  have hm₁ : mirrorIdx l b = a := Fin.ext (by change 2 * l - b.val = a.val; omega)
  have hm₂ : mirrorIdx l a = b := Fin.ext (by change 2 * l - a.val = b.val; omega)
  have e := Z.2 a b
  rw [hm₁, hm₂, ← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left htwo

private theorem lowestRootSpans (hl : 2 ≤ l) (htwo : (2 : K) ≠ 0)
    (Z : SoOdd K l) (hZ : HasGrade (-2) Z) :
    ∃ c : K, ∀ a b, Z.1 a b = c * (lowestRootVec K l hl).1 a b := by
  let a₀ : Fin (2 * l + 1) := ⟨2 * l - 1, by omega⟩
  let b₀ : Fin (2 * l + 1) := ⟨0, by omega⟩
  refine ⟨Z.1 a₀ b₀, fun a b => ?_⟩
  change Z.1 a b = Z.1 a₀ b₀ * (if a.val = 2 * l - 1 ∧ b.val = 0 then 1
    else if a.val = 2 * l ∧ b.val = 1 then -1 else 0)
  by_cases h₁ : a.val = 2 * l - 1 ∧ b.val = 0
  · have ha : a = a₀ := Fin.ext h₁.1
    have hb : b = b₀ := Fin.ext h₁.2
    rw [if_pos h₁, mul_one, ha, hb]
  rw [if_neg h₁]
  by_cases h₂ : a.val = 2 * l ∧ b.val = 1
  · rw [if_pos h₂, mul_neg, mul_one]
    have ha : mirrorIdx l b = a₀ := Fin.ext (by change 2 * l - b.val = 2 * l - 1; omega)
    have hb : mirrorIdx l a = b₀ := Fin.ext (by change 2 * l - a.val = 0; omega)
    have e := Z.2 a b
    rw [ha, hb] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [if_neg h₂, mul_zero]
  by_cases hd : alpha2Weight l a - alpha2Weight l b = -2
  · have hs := (negativeTwoSupport hl a b).mp hd
    have ha := a.isLt
    exact antiDiagonalZero htwo Z a b (by omega)
  · exact hZ a b hd

private def raisingMatrix (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l) : SoOdd K l :=
  ⟨fun a b => if a.val = 0 ∧ b.val = 2 then 1
    else if a.val = 2 * l - 2 ∧ b.val = 2 * l then -1 else 0, by
    intro a b
    dsimp only [mirrorIdx]
    have hm₁ : (2 * l - b.val = 0 ∧ 2 * l - a.val = 2) ↔
        (a.val = 2 * l - 2 ∧ b.val = 2 * l) := by
      have ha := a.isLt
      have hb := b.isLt
      omega
    have hm₂ : (2 * l - b.val = 2 * l - 2 ∧ 2 * l - a.val = 2 * l) ↔
        (a.val = 0 ∧ b.val = 2) := by omega
    simp only [hm₁, hm₂]
    by_cases h₁ : a.val = 0 ∧ b.val = 2
    · have h₂ : ¬ (a.val = 2 * l - 2 ∧ b.val = 2 * l) := by omega
      simp only [if_pos h₁, if_neg h₂, add_neg_cancel]
    · by_cases h₂ : a.val = 2 * l - 2 ∧ b.val = 2 * l
      · simp only [if_neg h₁, if_pos h₂, neg_add_cancel]
      · simp only [if_neg h₁, if_neg h₂, add_zero]⟩

private theorem raisingGrade (hl : 2 ≤ l) : HasGrade 1 (raisingMatrix K l hl) := by
  intro a b hd
  change (if a.val = 0 ∧ b.val = 2 then (1 : K)
    else if a.val = 2 * l - 2 ∧ b.val = 2 * l then -1 else 0) = 0
  have h₁ : ¬ (a.val = 0 ∧ b.val = 2) := by
    intro h
    apply hd
    unfold alpha2Weight
    split_ifs <;> omega
  have h₂ : ¬ (a.val = 2 * l - 2 ∧ b.val = 2 * l) := by
    intro h
    apply hd
    unfold alpha2Weight
    split_ifs <;> omega
  rw [if_neg h₁, if_neg h₂]

private theorem finSumAsSum {n : ℕ} (f : Fin n → K) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

private theorem noInvariantLift (hl : 2 ≤ l) :
    ¬ ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z := by
  rintro ⟨Z, hproj, hinv⟩
  let a : Fin (2 * l + 1) := ⟨2 * l - 2, by omega⟩
  let b : Fin (2 * l + 1) := ⟨1, by omega⟩
  let d : Fin (2 * l + 1) := ⟨2 * l, by omega⟩
  let P := raisingMatrix K l hl
  have hZ : Z.1 d b = -1 := by
    have e := congrFun (congrFun hproj d) b
    have hd : alpha2Weight l d - alpha2Weight l b = -2 := by
      apply (negativeTwoSupport hl d b).mpr
      change 2 * l - 1 ≤ 2 * l ∧ 1 < 2
      omega
    change (if alpha2Weight l d - alpha2Weight l b = -2 then Z.1 d b else 0) =
      (if 2 * l = 2 * l - 1 ∧ 1 = 0 then 1 else if 2 * l = 2 * l ∧ 1 = 1 then -1 else 0) at e
    simpa [hd] using e
  have hPa (c : Fin (2 * l + 1)) : P.1 a c = if c = d then -1 else 0 := by
    change (if 2 * l - 2 = 0 ∧ c.val = 2 then 1
      else if 2 * l - 2 = 2 * l - 2 ∧ c.val = 2 * l then -1 else 0) = _
    have h₁ : ¬ (2 * l - 2 = 0 ∧ c.val = 2) := by omega
    have h₂ : c.val = 2 * l ↔ c = d :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [h₁, h₂]
  have hPb (c : Fin (2 * l + 1)) : P.1 c b = 0 := by
    change (if c.val = 0 ∧ 1 = 2 then 1
      else if c.val = 2 * l - 2 ∧ 1 = 2 * l then -1 else 0) = _
    rw [if_neg (by omega), if_neg (by omega)]
  have hPZ : matMul P.1 Z.1 a b = 1 := by
    unfold matMul
    rw [finSumAsSum]
    calc
      (∑ c, P.1 a c * Z.1 c b) = P.1 a d * Z.1 d b := by
        apply Finset.sum_eq_single d
        · intro c _ hc
          simp [hPa, hc]
        · simp
      _ = 1 := by simp [hPa, hZ]
  have hZP : matMul Z.1 P.1 a b = 0 := by
    simp [matMul, finSumAsSum, hPb]
  have hw : alpha2Weight l a - alpha2Weight l b < 0 := by
    change (if 2 * l - 2 < 2 then (1 : ℤ) else if 2 * l - 2 < 2 * l - 1 then 0 else -1) -
      (if 1 < 2 then 1 else if 1 < 2 * l - 1 then 0 else -1) < 0
    split_ifs <;> omega
  have e := hinv P (raisingGrade hl) a b hw
  rw [matBracket, hPZ, hZP, sub_zero] at e
  exact one_ne_zero e

end Matrix

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_298654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ I A B C ι π h
    obtain ⟨δ, hd⟩ := existsConnecting ι π h
    exact ⟨δ, hd, fun _ hd' => connectingUnique ι π h hd hd', h0Injective ι π h,
      h0Exact ι π h, connectingExact ι π h hd, h1LeftExact ι π h hd, h1RightExact ι π h⟩
  · intro K _ I A B C ι π δ c₀ a₀ h hd ha hc hc₀ ha₀
    exact ⟨connectingExact ι π h hd c₀, oneDimBijective δ hc₀ ha₀,
      bijectiveIffVanish ι π h hd ha hc⟩
  · intro K _ l hl htwo
    exact ⟨lowestRootGrade hl, lowestRootSpans hl htwo, noInvariantLift hl⟩
  · intro K _ l hl _ I A B C ι π δ c₀ a₀ h hd ha hc hc₀ ha₀ hLift
    have hn : δ.toFun c₀ ≠ 0 := fun e =>
      noInvariantLift hl (hLift ((connectingExact ι π h hd c₀).mp e))
    have hb := (oneDimBijective δ hc₀ ha₀).mp hn
    exact ⟨hb, (bijectiveIffVanish ι π h hd ha hc).mp hb⟩
