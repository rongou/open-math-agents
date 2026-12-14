import OMAStatements.S_mo_466315
import Mathlib.Tactic
import Mathlib.Topology.Connected.TotallyDisconnected

open OMA.S_mo_466315

namespace OMA.P_mo_466315

def G := Fin 4 × Fin 3
instance : Fintype G := inferInstanceAs (Fintype (Fin 4 × Fin 3))
instance : DecidableEq G := inferInstanceAs (DecidableEq (Fin 4 × Fin 3))

def rot (a : Fin 4) : Fin 4 := if a = 0 then 0 else if a = 3 then 1 else a + 1
def act (t : Fin 3) (a : Fin 4) : Fin 4 :=
  if t = 0 then a else if t = 1 then rot a else rot (rot a)
def mulG (a b : G) : G := (a.1 ^^^ act a.2 b.1, a.2 + b.2)
def invG (a : G) : G := (act (-a.2) a.1, -a.2)
def oneG : G := (0, 0)

set_option maxHeartbeats 4000000 in
lemma assocG : ∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c) := by decide +kernel
lemma leftG : ∀ a : G, mulG oneG a = a := by decide +kernel
lemma rightG : ∀ a : G, mulG a oneG = a := by decide +kernel
lemma invleftG : ∀ a : G, mulG (invG a) a = oneG := by decide +kernel
instance : Group G where
  mul := mulG
  one := oneG
  inv := invG
  mul_assoc := assocG
  one_mul := leftG
  mul_one := rightG
  inv_mul_cancel := invleftG

instance : TopologicalSpace G := ⊥
instance : DiscreteTopology G := ⟨rfl⟩
instance : Fact (Nat.Prime 2) := ⟨by decide⟩
def k : G := (0, 1)
lemma k3 : k * k * k = 1 := by decide +kernel
lemma cubes : ∀ g : G, g * g * g = 1 ∨ (g * k) * (g * k) * (g * k) = 1 := by decide +kernel

def rho : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2) := 1

lemma irreducible : IsAbsIrreducible rho := by
  refine ⟨by decide, ?_⟩
  intro K _ ι W _
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hn⟩ := W.ne_bot_iff.mp h
  have hv0 : v 0 ≠ 0 := by
    intro hz
    apply hn
    funext i
    have : i = 0 := Subsingleton.elim _ _
    simpa [this] using hz
  apply top_unique
  intro w _
  have hw : (w 0 / v 0) • v = w := by
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    change (w 0 / v 0) * v 0 = w 0
    exact div_mul_cancel₀ _ hv0
  rw [← hw]
  exact W.smul_mem _ hv

def entry {R : Type} [CommRing R] : Matrix.GeneralLinearGroup (Fin 1) R →* R where
  toFun M := M 0 0
  map_one' := by simp [Matrix.one_apply]
  map_mul' M N := by
    change (M.val * N.val) 0 0 = M.val 0 0 * N.val 0 0
    simp [Matrix.mul_apply]

lemma entry_inj {R : Type} [CommRing R] : Function.Injective (@entry R _) := by
  intro M N h
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  exact h

lemma lift_cube (A : CompleteLocalZpAlg 2) (r : Lift rho A) (g : G)
    (hg : g * g * g = 1) : r.toFun g = 1 := by
  let x := entry (r.toFun g)
  have hx : x * x * x = 1 := by
    dsimp [x]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hg, map_one, map_one]
  have hr : A.res x = 1 := by
    have h := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) (ZMod 2) => M 0 0) (r.lifts g)
    simpa [x, entry, Matrix.GeneralLinearGroup.map_apply, rho, Matrix.one_apply] using h
  have hu : IsUnit (x * x + x + 1) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← A.ker_res, RingHom.mem_ker, map_add, map_add, map_mul, map_one, hr]
    decide
  have hz : (x - 1) * (x * x + x + 1) = 0 := by
    calc
      _ = x * x * x - 1 := by ring
      _ = 0 := by rw [hx, sub_self]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hz
  have hx1 : x - 1 = 0 := by
    calc
      x - 1 = ((x - 1) * (u : A.carrier)) * (↑u⁻¹ : A.carrier) := by simp [mul_assoc]
      _ = 0 := by rw [hz, zero_mul]
  apply entry_inj
  exact (sub_eq_zero.mp hx1).trans entry.map_one.symm

lemma lift_one (A : CompleteLocalZpAlg 2) (r : Lift rho A) (g : G) : r.toFun g = 1 := by
  rcases cubes g with h | h
  · exact lift_cube A r g h
  · have h1 := lift_cube A r (g * k) h
    rw [map_mul, lift_cube A r k k3, mul_one] at h1
    exact h1

lemma universal : HasUniversalDeformationRingZp rho := by
  let r : Lift rho (zpAlg 2) := ⟨1, by intro g; simp [rho], by
    intro j
    letI : TopologicalSpace (Matrix.GeneralLinearGroup (Fin 1)
      ((zpAlg 2).carrier ⧸ IsLocalRing.maximalIdeal (zpAlg 2).carrier ^ j)) := ⊥
    exact continuous_of_discreteTopology⟩
  refine ⟨r, ?_⟩
  intro A
  constructor
  · intro f g _
    exact Subsingleton.elim _ _
  · intro y
    refine ⟨Algebra.ofId _ _, ?_⟩
    induction y using Quot.ind with
    | mk s =>
      apply Quot.sound
      refine ⟨1, by simp, ?_⟩
      intro g
      simp [r, lift_one]
      change (1 : Matrix.GeneralLinearGroup (Fin 1) A.carrier) =
        Matrix.GeneralLinearGroup.map (algebraMap ℤ_[2] A.carrier) 1
      exact (map_one _).symm

lemma ad_trivial (g : G) (X : Matrix (Fin 1) (Fin 1) (ZMod 2)) : adAction rho g X = X := by
  simp [adAction, rho]

lemma h1 : H1Vanishes rho := by
  intro f _ hf
  simp only [ad_trivial] at hf
  have hf1 : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm) : f 1 = 0)
  have h3 : ∀ g : G, g * g * g = 1 → f g = 0 := by
    intro g h
    have h' := hf (g * g) g
    rw [h, hf1, hf g g] at h'
    have hh := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) h'
    change 0 = f g 0 0 + f g 0 0 + f g 0 0 at hh
    have triple : ∀ x : ZMod 2, x + x + x = x := by decide +kernel
    rw [triple] at hh
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact hh.symm
  refine ⟨0, fun g => ?_⟩
  simp only [ad_trivial, sub_self]
  rcases cubes g with h | h
  · exact h3 g h
  · have hz := h3 (g * k) h
    rw [hf, h3 k k3, add_zero] at hz
    exact hz

def sign (a b : Fin 4) : ZMod 2 := if a = 0 ∨ b = 0 ∨ b = rot a then 0 else 1
def coc (a b : G) : ZMod 2 := sign a.1 (act a.2 b.1)
set_option maxHeartbeats 4000000 in
lemma coc_id : ∀ a b c : G, coc b c - coc (a * b) c + coc a (b * c) - coc a b = 0 := by
  decide +kernel
def a : G := (1, 0)
def b : G := (2, 0)
lemma comm_ab : a * b = b * a := by decide +kernel
lemma coc_ab : coc a b ≠ coc b a := by decide +kernel

lemma h2 : H2Nonzero rho := by
  letI : TopologicalSpace (Matrix (Fin 1) (Fin 1) (ZMod 2)) := ⊥
  refine ⟨fun z => Matrix.of (fun _ _ => coc z.1 z.2), continuous_of_discreteTopology, ?_, ?_⟩
  · intro x y z
    rw [ad_trivial]
    ext i j
    exact coc_id x y z
  · rintro ⟨d, _, hd⟩
    simp only [ad_trivial] at hd
    have hA := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) (hd a b)
    have hB := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) (hd b a)
    change coc a b = d b 0 0 - d (a * b) 0 0 + d a 0 0 at hA
    change coc b a = d a 0 0 - d (b * a) 0 0 + d b 0 0 at hB
    apply coc_ab
    rw [hA, hB, comm_ab]
    ring

end OMA.P_mo_466315
open OMA.P_mo_466315
theorem OMA.solution : type_of% @OMA.S_mo_466315.main := by
  refine ⟨2, inferInstance, G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, rho, ?_, ?_, irreducible,
    universal, h1, h2⟩
  · intro H _
    exact Finite.of_injective (fun f => (f.val : H → ZMod 2)) (fun f g h => Subtype.ext (MonoidHom.ext (congrFun h)))
  · letI : TopologicalSpace (Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) := ⊥
    exact continuous_of_discreteTopology
