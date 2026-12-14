import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1
import Mathlib

/-!
# Proper finite-index subgroups in all nontrivial hyperbolic groups imply residual finiteness

Proves the converse direction of the Kapovich-Wise equivalence: if every nontrivial hyperbolic group
has a proper subgroup of finite index, then every hyperbolic group is residually finite.
This is proved by combining free-product small cancellation for sparse length-32 relators over copies
of a hyperbolic group with the finite affine three-space construction (cf.
`reductions/HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R2.lean`).

Adapted in part from `github.com/openai/math` (commit `3344da59991ed94f9ba711217b29c1d760badfa6`),
`lean/OAI/GroupTheory/Hyperbolic/` (`PermutationCycles`, `Planarity`, `RePairing`, `DiscreteMetric`,
`ThinTriangles`), Copyright OpenAI, licensed under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0), together with the Cayley-graph-to-`Group.IsHyperbolic`
bridge from `proofs/HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite.lean`.
-/

section
namespace OAI
namespace Release075
universe u v
def TorsionFree (G : Type u) [Group G] : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
def Geodesic {V : Type u} (X : SimpleGraph V) {x y : V} (p : X.Walk x y) : Prop :=
  p.length = X.dist x y
def SideThin {V : Type u} (X : SimpleGraph V) (δ : ℕ) {x y z : V}
    (p : X.Walk x y) (q : X.Walk y z) (r : X.Walk z x) : Prop :=
  ∀ a ∈ p.support, ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ X.dist a b ≤ δ
def WordHyperbolic (G : Type u) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ (SimpleGraph.mulCayley S).Connected ∧
    ∃ δ : ℕ, ∀ (x y z : G)
      (p : (SimpleGraph.mulCayley S).Walk x y)
      (q : (SimpleGraph.mulCayley S).Walk y z)
      (r : (SimpleGraph.mulCayley S).Walk z x),
      Geodesic (SimpleGraph.mulCayley S) p →
      Geodesic (SimpleGraph.mulCayley S) q →
      Geodesic (SimpleGraph.mulCayley S) r →
      SideThin (SimpleGraph.mulCayley S) δ p q r ∧
      SideThin (SimpleGraph.mulCayley S) δ q r p ∧
      SideThin (SimpleGraph.mulCayley S) δ r p q
end Release075
end OAI
end

section
namespace OAI
namespace Release075
open scoped BigOperators
open Equiv
namespace PermCycles
open scoped Classical
variable {A : Type*} [Fintype A]
abbrev Cycles (f : Perm A) := Quotient (Perm.SameCycle.setoid f)
noncomputable instance (f : Perm A) : Fintype (Cycles f) := Fintype.ofFinite _
def cl (f : Perm A) (a : A) : Cycles f := Quotient.mk _ a
omit [Fintype A] in
theorem cl_eq_iff (f : Perm A) (a b : A) :
    cl f a = cl f b ↔ f.SameCycle a b := Quotient.eq
omit [Fintype A] in
theorem cl_surjective (f : Perm A) : Function.Surjective (cl f) := Quotient.mk_surjective
noncomputable def orbit (f : Perm A) (a : A) : Finset A := by
  classical
  exact Finset.univ.filter (f.SameCycle a)
theorem mem_orbit (f : Perm A) (a b : A) : b ∈ orbit f a ↔ f.SameCycle a b := by
  classical
  simp [orbit]
theorem orbit_eq_image (f : Perm A) (a : A) {n : ℕ} (hn : 0 < n)
    (hp : (f^n) a = a) :
    orbit f a = Finset.univ.image (fun i : Fin n => (f^i.val) a) := by
  classical
  ext b
  rw [mem_orbit,Finset.mem_image]
  constructor
  · intro hb
    obtain ⟨k,hk⟩ := hb.exists_nat_pow_eq
    refine ⟨⟨k % n,Nat.mod_lt _ hn⟩,Finset.mem_univ _,?_⟩
    have hp' : Function.IsPeriodicPt (f : A → A) n a := by
      change f^[n] a = a
      simpa only [← Perm.coe_pow] using hp
    calc
      (f^(k%n)) a = f^[k%n] a := rfl
      _ = f^[k] a := hp'.iterate_mod_apply k
      _ = b := hk
  · rintro ⟨⟨k,hk⟩,_,rfl⟩
    exact (Perm.sameCycle_pow_right).mpr (Perm.SameCycle.refl f a)
theorem orbit_card_of_period (f : Perm A) (a : A) {n : ℕ} (hn : 0 < n)
    (hp : (f^n) a = a) (hinj : Function.Injective (fun i : Fin n => (f^i.val) a)) :
    (orbit f a).card = n := by
  classical
  rw [orbit_eq_image f a hn hp,Finset.card_image_of_injective _ hinj,Finset.card_univ,
    Fintype.card_fin]
noncomputable def fiberOrbitEquiv (f : Perm A) (a : A) :
    {b : A // cl f b = cl f a} ≃ (orbit f a) where
  toFun b := ⟨b, by simpa only [mem_orbit] using (cl_eq_iff f b a).mp b.property |>.symm⟩
  invFun b := ⟨b, (cl_eq_iff f b a).mpr ((mem_orbit f a b).mp b.property).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem card_fiber (f : Perm A) (a : A) :
    Fintype.card {b : A // cl f b = cl f a} = (orbit f a).card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_congr (fiberOrbitEquiv f a)
theorem sum_card_fibers (f : Perm A) :
    (∑ c : Cycles f, Fintype.card {a : A // cl f a = c}) = Fintype.card A := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (cl f))
theorem card_eq_mul_cycles (f : Perm A) (n : ℕ)
    (h : ∀ a, (orbit f a).card = n) :
    Fintype.card A = n * Fintype.card (Cycles f) := by
  classical
  rw [← sum_card_fibers f]
  have hf (c : Cycles f) : Fintype.card {a : A // cl f a = c} = n := by
    obtain ⟨a,rfl⟩ := cl_surjective f c
    rw [card_fiber f a,h a]
  simp [hf,mul_comm]
theorem orbit_card_involution (f : Perm A) (h : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a : A) : (orbit f a).card = 2 := by
  apply orbit_card_of_period f a (by omega : 0 < 2)
  · simpa [pow_two] using h a
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pow_one,pow_zero,eq_comm]
theorem orbit_card_three (f : Perm A) (a : A) (hp : (f^3) a = a)
    (hne : f a ≠ a) : (orbit f a).card = 3 := by
  apply orbit_card_of_period f a (by omega : 0 < 3) hp
  have h2 : (f^2) a ≠ a := by
    intro he
    have hx := congrArg f he
    have hh : f ((f^2) a) = a := by simpa [pow_succ',Perm.mul_apply] using hp
    rw [hh] at hx
    exact hne hx.symm
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hne (by simpa using hij.symm))
  · exact False.elim (h2 (by simpa using hij.symm))
  · exact False.elim (hne (by simpa using hij))
  · rfl
  · have hx : f a = f (f a) := by simpa [pow_two] using hij
    exact False.elim (hne (f.injective hx).symm)
  · exact False.elim (h2 (by simpa using hij))
  · have hx : f (f a) = f a := by simpa [pow_two] using hij
    exact False.elim (hne (f.injective hx))
  · rfl
theorem minimalPeriod_pos (f : Perm A) (a : A) :
    0 < Function.minimalPeriod (f : A → A) a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a)
theorem orbit_card_eq_minimalPeriod (f : Perm A) (a : A) :
    (orbit f a).card = Function.minimalPeriod (f : A → A) a := by
  apply orbit_card_of_period f a (minimalPeriod_pos f a)
  · exact Function.iterate_minimalPeriod
  · intro i j hij
    apply Fin.ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij
omit [Fintype A] in
theorem cl_apply (f : Perm A) (a : A) : cl f (f a) = cl f a :=
  (cl_eq_iff f _ _).mpr ((Perm.sameCycle_apply_left).mpr (Perm.SameCycle.refl f a))
end PermCycles
end Release075
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem invariant_sameCycle {B : Type*} (f : Perm A) (q : A → B)
    (h : ∀ x, q (f x) = q x) {x y : A} (hxy : f.SameCycle x y) : q x = q y := by
  obtain ⟨n,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [pow_succ',Perm.mul_apply,h] using ih
noncomputable def descend {B : Type*} (f : Perm A) (q : A → B)
    (h : ∀ x, q (f x) = q x) : Cycles f → B :=
  Quotient.lift q (fun _ _ hh => invariant_sameCycle f q h hh)
theorem descend_cl {B : Type*} (f : Perm A) (q : A → B)
    (h : ∀ x, q (f x) = q x) (a : A) : descend f q h (cl f a) = q a := rfl
theorem swap_merges (f : Perm A) {a b : A} (hab : ¬ f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle a b := by
  let g := Equiv.swap a b * f
  let n := Function.minimalPeriod (f : A → A) a
  have hn : 0 < n := minimalPeriod_pos f a
  have ha : (f^n) a = a := Function.iterate_minimalPeriod
  have hnfix (k : ℕ) (hk : 0 < k) (hkn : k < n) : (f^k) a ≠ a := by
    intro he
    have hij := Function.iterate_injOn_Iio_minimalPeriod (f := (f : A → A))
      (x := a) hkn hn he
    omega
  have hnb (k : ℕ) : (f^k) a ≠ b := by
    intro he
    apply hab
    exact he ▸ ((Perm.sameCycle_pow_right).mpr (Perm.SameCycle.refl f a))
  have hm (k : ℕ) (hk : k < n) : (g^k) a = (f^k) a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,ih (by omega),pow_succ',Perm.mul_apply]
      change Equiv.swap a b (f ((f^k) a)) = f ((f^k) a)
      apply Equiv.swap_apply_of_ne_of_ne
      · simpa only [pow_succ',Perm.mul_apply] using hnfix (k+1) (by omega) hk
      · simpa only [pow_succ',Perm.mul_apply] using hnb (k+1)
  have hg : (g^n) a = b := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk,pow_succ',Perm.mul_apply,hm k (by omega)]
    change Equiv.swap a b (f ((f^k) a)) = b
    have hh : f ((f^k) a) = a := by simpa only [hk,pow_succ',Perm.mul_apply] using ha
    rw [hh,Equiv.swap_apply_left]
  exact ⟨(n : ℤ), by simpa only [zpow_natCast] using hg⟩
theorem old_cycles_of_swap_merged (f : Perm A) (a b : A)
    (hm : (Equiv.swap a b * f).SameCycle a b) {x y : A}
    (hxy : f.SameCycle x y) : (Equiv.swap a b * f).SameCycle x y := by
  let g := Equiv.swap a b * f
  have step (z : A) : cl g (f z) = cl g z := by
    have hz := cl_apply g z
    change cl g (Equiv.swap a b (f z)) = cl g z at hz
    by_cases ha : f z = a
    · rw [ha,Equiv.swap_apply_left] at hz
      rw [ha]
      exact ((cl_eq_iff g a b).mpr hm).trans hz
    by_cases hb : f z = b
    · rw [hb,Equiv.swap_apply_right] at hz
      rw [hb]
      exact ((cl_eq_iff g a b).mpr hm).symm.trans hz
    · simpa only [Equiv.swap_apply_of_ne_of_ne ha hb] using hz
  exact (cl_eq_iff g x y).mp (invariant_sameCycle f (cl g) step hxy)
theorem card_subtype_ne_add_one {C : Type*} [Fintype C] (c : C) :
    Nat.card {x : C // x ≠ c} + 1 = Fintype.card C := by
  classical
  have he : Finset.univ.filter (fun x : C => x ≠ c) = Finset.univ.erase c := by
    ext x
    simp
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
  simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ c)
theorem cycles_card_swap_of_not_same (f : Perm A) {a b : A} (hab : ¬ f.SameCycle a b) :
    Fintype.card (Cycles (Equiv.swap a b * f)) + 1 = Fintype.card (Cycles f) := by
  let g := Equiv.swap a b * f
  have hm : g.SameCycle a b := swap_merges f hab
  have hc : cl f a ≠ cl f b := fun h => hab ((cl_eq_iff f a b).mp h)
  let collapse : Cycles f → Cycles f := fun c => if c = cl f b then cl f a else c
  have ha : collapse (cl f a) = cl f a := by simp [collapse]
  have hb : collapse (cl f b) = cl f a := by simp [collapse]
  have hne (c : Cycles f) : collapse c ≠ cl f b := by
    by_cases h : c = cl f b
    · simpa only [collapse,if_pos h] using hc
    · simpa only [collapse,if_neg h] using h
  have hswap (z : A) : collapse (cl f (Equiv.swap a b z)) = collapse (cl f z) := by
    by_cases hza : z = a
    · subst z; simp only [Equiv.swap_apply_left,ha,hb]
    by_cases hzb : z = b
    · subst z; simp only [Equiv.swap_apply_right,ha,hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  let q : A → {c : Cycles f // c ≠ cl f b} := fun x => ⟨collapse (cl f x),hne _⟩
  have hq (x : A) : q (g x) = q x := by
    apply Subtype.ext
    change collapse (cl f (Equiv.swap a b (f x))) = collapse (cl f x)
    rw [hswap,cl_apply]
  let Q := descend g q hq
  let j : Cycles f → Cycles g := Quotient.lift (cl g) (by
    intro x y h
    exact (cl_eq_iff g x y).mpr (old_cycles_of_swap_merged f a b hm h))
  have hj : j (cl f a) = j (cl f b) := (cl_eq_iff g a b).mpr hm
  have hjc (c : Cycles f) : j (collapse c) = j c := by
    by_cases h : c = cl f b
    · simpa [collapse,h] using hj
    · simp only [collapse,if_neg h]
  have hleft : Function.LeftInverse (fun c => j c.val) Q := by
    intro c
    induction c using Quotient.inductionOn with
    | h x => exact hjc (cl f x)
  have hsurj : Function.Surjective Q := by
    intro c
    obtain ⟨x,hx⟩ := cl_surjective f c.val
    refine ⟨cl g x,?_⟩
    apply Subtype.ext
    change collapse (cl f x) = c.val
    rw [hx]
    simp only [collapse,if_neg c.property]
  have hcard := Fintype.card_congr (Equiv.ofBijective Q ⟨hleft.injective,hsurj⟩)
  rw [hcard]
  rw [← Nat.card_eq_fintype_card]
  exact card_subtype_ne_add_one (cl f b)
theorem swap_splits (f : Perm A) {a b : A} (hne : a ≠ b) (hab : f.SameCycle a b) :
    ¬ (Equiv.swap a b * f).SameCycle a b := by
  let n := Function.minimalPeriod (f : A → A) a
  have hn : 0 < n := minimalPeriod_pos f a
  have hp : (f^n) a = a := Function.iterate_minimalPeriod
  have hb : b ∈ orbit f a := (mem_orbit f a b).mpr hab
  rw [orbit_eq_image f a hn hp,Finset.mem_image] at hb
  obtain ⟨⟨k,hkn⟩,_,hk⟩ := hb
  have hk0 : 0 < k := by
    by_contra hh
    have hz : k = 0 := by omega
    simp only [hz,pow_zero,Perm.one_apply] at hk
    exact hne hk
  have hfb (j : ℕ) (hjk : j < k) : (f^j) a ≠ b := by
    intro hj
    have he : (f^j) a = (f^k) a := hj.trans hk.symm
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := (f : A → A))
      (x := a) (by omega : j < n) hkn he
    omega
  have hfa (j : ℕ) (hj : 0 < j) (hjk : j < k) : (f^j) a ≠ a := by
    intro he
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := (f : A → A))
      (x := a) (by omega : j < n) hn he
    omega
  let g := Equiv.swap a b * f
  have hgf (j : ℕ) (hjk : j < k) : (g^j) a = (f^j) a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply,ih (by omega),pow_succ',Perm.mul_apply]
      change Equiv.swap a b (f ((f^j) a)) = f ((f^j) a)
      apply Equiv.swap_apply_of_ne_of_ne
      · simpa only [pow_succ',Perm.mul_apply] using hfa (j+1) (by omega) hjk
      · simpa only [pow_succ',Perm.mul_apply] using hfb (j+1) hjk
  have hgk : (g^k) a = a := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ',Perm.mul_apply,hgf j (by omega)]
    change Equiv.swap a b (f ((f^j) a)) = a
    have hh : f ((f^j) a) = b := by simpa only [pow_succ',Perm.mul_apply] using hk
    rw [hh,Equiv.swap_apply_right]
  intro hgab
  have hmem := (mem_orbit g a b).mpr hgab
  rw [orbit_eq_image g a hk0 hgk,Finset.mem_image] at hmem
  obtain ⟨⟨j,hjk⟩,_,hj⟩ := hmem
  exact hfb j hjk ((hgf j hjk).symm.trans hj)
theorem cycles_card_swap_of_same (f : Perm A) {a b : A} (hne : a ≠ b)
    (hab : f.SameCycle a b) :
    Fintype.card (Cycles (Equiv.swap a b * f)) = Fintype.card (Cycles f) + 1 := by
  have h := cycles_card_swap_of_not_same (Equiv.swap a b * f) (swap_splits f hne hab)
  have he : Equiv.swap a b * (Equiv.swap a b * f) = f := by
    rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
  rw [he] at h
  exact h.symm
end Release075.PermCycles
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
def joinPair (s : Setoid A) (a b : A) : Setoid A :=
  Relation.EqvGen.setoid (fun x y => s x y ∨ (x = a ∧ y = b))
omit [Fintype A] in
theorem le_joinPair (s : Setoid A) (a b : A) : s ≤ joinPair s a b :=
  fun x y h => Relation.EqvGen.rel x y (Or.inl h)
omit [Fintype A] in
theorem joinPair_rel (s : Setoid A) (a b : A) : joinPair s a b a b :=
  Relation.EqvGen.rel a b (Or.inr ⟨rfl,rfl⟩)
omit [Fintype A] in
theorem joinPair_le {s t : Setoid A} {a b : A} (h : s ≤ t) (hab : t a b) :
    joinPair s a b ≤ t := by
  apply Setoid.eqvGen_le
  intro x y hh
  rcases hh with hh | ⟨rfl,rfl⟩
  · exact h hh
  · exact hab
omit [Fintype A] in
theorem joinPair_eq_of_rel (s : Setoid A) {a b : A} (hab : s a b) :
    joinPair s a b = s := le_antisymm (joinPair_le le_rfl hab) (le_joinPair s a b)
theorem card_joinPair (s : Setoid A) {a b : A} (hab : ¬ s a b) :
    Nat.card (Quotient (joinPair s a b)) + 1 = Nat.card (Quotient s) := by
  let : Fintype (Quotient s) := Fintype.ofFinite _
  let : Fintype (Quotient (joinPair s a b)) := Fintype.ofFinite _
  let c : A → Quotient s := Quotient.mk s
  have hc : c a ≠ c b := fun h => hab (Quotient.exact h)
  let collapse : Quotient s → Quotient s := fun v => if v = c b then c a else v
  have hne (v : Quotient s) : collapse v ≠ c b := by
    by_cases h : v = c b
    · simpa only [collapse,if_pos h] using hc
    · simpa only [collapse,if_neg h] using h
  let q : A → {v : Quotient s // v ≠ c b} := fun x => ⟨collapse (c x),hne _⟩
  have hq : joinPair s a b ≤ Setoid.ker q := by
    apply joinPair_le
    · intro x y h
      apply Subtype.ext
      change collapse (c x) = collapse (c y)
      rw [show c x = c y from Quotient.sound h]
    · apply Subtype.ext
      change collapse (c a) = collapse (c b)
      simp [collapse]
  let Q : Quotient (joinPair s a b) → {v : Quotient s // v ≠ c b} :=
    Quotient.lift q (fun _ _ h => hq h)
  let j : Quotient s → Quotient (joinPair s a b) := Setoid.map_of_le (le_joinPair s a b)
  have hj : j (c a) = j (c b) := Quotient.sound (joinPair_rel s a b)
  have hjc (v : Quotient s) : j (collapse v) = j v := by
    by_cases h : v = c b
    · simpa [collapse,h] using hj
    · simp only [collapse,if_neg h]
  have hleft : Function.LeftInverse (fun v => j v.val) Q := by
    intro v
    induction v using Quotient.inductionOn with
    | h x => exact hjc (c x)
  have hsurj : Function.Surjective Q := by
    intro v
    obtain ⟨x,hx⟩ := Quotient.mk_surjective v.val
    refine ⟨Quotient.mk _ x,?_⟩
    apply Subtype.ext
    change collapse (c x) = v.val
    rw [show c x = v.val from hx]
    simp only [collapse,if_neg v.property]
  rw [Nat.card_congr (Equiv.ofBijective Q ⟨hleft.injective,hsurj⟩)]
  simpa only [Nat.card_eq_fintype_card] using card_subtype_ne_add_one (c b)
abbrev components (f g : Perm A) : Setoid A :=
  Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid g
noncomputable def cycleCount (f : Perm A) : ℕ := Nat.card (Cycles f)
noncomputable def componentCount (f g : Perm A) : ℕ := Nat.card (Quotient (components f g))
theorem sameCycle_le_of_step (f : Perm A) (s : Setoid A) (h : ∀ a, s a (f a)) :
    Perm.SameCycle.setoid f ≤ s := by
  intro x y hxy
  obtain ⟨n,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => exact s.refl x
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact s.trans ih (h _)
theorem sameCycle_mul_le_components (f g : Perm A) :
    Perm.SameCycle.setoid (f*g) ≤ components f g := by
  apply sameCycle_le_of_step
  intro a
  exact (components f g).trans
    ((show Perm.SameCycle.setoid g ≤ components f g from le_sup_right)
      ((Perm.sameCycle_apply_right).mpr (Perm.SameCycle.refl g a)))
    ((show Perm.SameCycle.setoid f ≤ components f g from le_sup_left)
      ((Perm.sameCycle_apply_right).mpr (Perm.SameCycle.refl f (g a))))
theorem components_swap_of_not_same (f g : Perm A) {a b : A}
    (hab : ¬ f.SameCycle a b) :
    components (Equiv.swap a b * f) g = joinPair (components f g) a b := by
  let t := joinPair (components f g) a b
  have oldle : components f g ≤ t := le_joinPair _ a b
  have hswap (z : A) : t z (Equiv.swap a b z) := by
    by_cases ha : z = a
    · subst z
      rw [Equiv.swap_apply_left]
      exact joinPair_rel _ a b
    by_cases hb : z = b
    · subst z
      rw [Equiv.swap_apply_right]
      exact t.symm (joinPair_rel _ a b)
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  apply le_antisymm
  · apply sup_le
    · apply sameCycle_le_of_step
      intro z
      exact t.trans (oldle ((show Perm.SameCycle.setoid f ≤ components f g from le_sup_left)
        ((Perm.sameCycle_apply_right).mpr (Perm.SameCycle.refl f z)))) (hswap (f z))
    · exact le_trans le_sup_right oldle
  · apply joinPair_le
    · apply sup_le
      · intro x y hxy
        exact (show Perm.SameCycle.setoid (Equiv.swap a b * f) ≤
          components (Equiv.swap a b * f) g from le_sup_left)
          (old_cycles_of_swap_merged f a b (swap_merges f hab) hxy)
      · exact le_sup_right
    · exact (show Perm.SameCycle.setoid (Equiv.swap a b * f) ≤
        components (Equiv.swap a b * f) g from le_sup_left) (swap_merges f hab)
theorem cycleCount_one : cycleCount (1 : Perm A) = Fintype.card A := by
  have hinj : Function.Injective (cl (1 : Perm A)) := by
    intro x y h
    exact Perm.sameCycle_one.mp ((cl_eq_iff 1 x y).mp h)
  have hh := Nat.card_congr (Equiv.ofBijective (cl (1 : Perm A)) ⟨hinj,cl_surjective 1⟩)
  simpa only [cycleCount,Nat.card_eq_fintype_card] using hh.symm
omit [Fintype A] in
theorem components_one (g : Perm A) : components 1 g = Perm.SameCycle.setoid g := by
  apply sup_eq_right.mpr
  intro x y h
  have he := Perm.sameCycle_one.mp h
  subst y
  exact Perm.SameCycle.refl g x
omit [Fintype A] in
theorem componentCount_one (g : Perm A) : componentCount 1 g = cycleCount g := by
  simp only [componentCount,components_one,cycleCount,Cycles]
theorem cycleCount_swap_of_not_same (f : Perm A) {a b : A} (hab : ¬ f.SameCycle a b) :
    cycleCount (Equiv.swap a b * f) + 1 = cycleCount f := by
  simpa only [cycleCount,Nat.card_eq_fintype_card] using cycles_card_swap_of_not_same f hab
theorem cycleCount_swap_le (f : Perm A) (a b : A) :
    cycleCount (Equiv.swap a b * f) ≤ cycleCount f + 1 := by
  by_cases h : a = b
  · subst b
    simp only [Equiv.swap_self]
    change cycleCount (1*f) ≤ cycleCount f + 1
    rw [one_mul]
    omega
  by_cases hab : f.SameCycle a b
  · have hs := cycles_card_swap_of_same f h hab
    simpa only [cycleCount,Nat.card_eq_fintype_card] using hs.le
  · have hs := cycleCount_swap_of_not_same f hab
    omega
theorem euler_bound (f g : Perm A) :
    cycleCount f + cycleCount g + cycleCount (f*g) ≤
      Fintype.card A + 2 * componentCount f g := by
  generalize hn : f.support.card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hf : f = 1
    · subst f
      simp only [cycleCount_one,one_mul,componentCount_one]
      omega
    have hex : ∃ x, f x ≠ x := by
      by_contra hh
      push Not at hh
      exact hf (Equiv.ext hh)
    obtain ⟨x,hx⟩ := hex
    let f' := Equiv.swap x (f x) * f
    have hsm : f.SameCycle x (f x) :=
      Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f x)
    have hns : ¬ f'.SameCycle x (f x) := swap_splits f hx.symm hsm
    have hdec : f'.support.card < n := by
      rw [← hn]
      exact Perm.card_support_swap_mul hx
    have hi := ih _ hdec (f := f') rfl
    have hret : Equiv.swap x (f x) * f' = f := by
      dsimp [f']
      rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
    have hc : cycleCount f + 1 = cycleCount f' := by
      have h := cycleCount_swap_of_not_same f' hns
      rwa [hret] at h
    have hj : components f g = joinPair (components f' g) x (f x) := by
      have h := components_swap_of_not_same f' g hns
      rwa [hret] at h
    have hprod : Equiv.swap x (f x) * (f'*g) = f*g := by rw [← mul_assoc,hret]
    by_cases hxy : components f' g x (f x)
    · have hcomp : componentCount f g = componentCount f' g := by
        simp only [componentCount,hj,joinPair_eq_of_rel _ hxy]
      have hp := cycleCount_swap_le (f'*g) x (f x)
      rw [hprod] at hp
      omega
    · have hcomp : componentCount f g + 1 = componentCount f' g := by
        simpa only [componentCount,hj] using card_joinPair (components f' g) hxy
      have hnp : ¬ (f'*g).SameCycle x (f x) := fun h =>
        hxy (sameCycle_mul_le_components f' g h)
      have hp := cycleCount_swap_of_not_same (f'*g) hnp
      rw [hprod] at hp
      omega
end Release075.PermCycles
end OAI
end
section
namespace OAI
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem swap_sameCycle_away {C : Type*} (f : Perm A) (color : A → C)
    (hcolor : ∀ z, color (f z) = color z) (a b x y : A)
    (ha : color x ≠ color a) (hb : color x ≠ color b) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y := by
  have hp (n : ℕ) : color ((f^n) x) = color x := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pow_succ',Perm.mul_apply,hcolor] using ih
  have he (n : ℕ) : ((Equiv.swap a b * f)^n) x = (f^n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply,ih,pow_succ',Perm.mul_apply]
      change Equiv.swap a b (f ((f^n) x)) = f ((f^n) x)
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        exact ha (((hcolor _).trans (hp n)).symm.trans (congrArg color h))
      · intro h
        exact hb (((hcolor _).trans (hp n)).symm.trans (congrArg color h))
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ),by simpa only [zpow_natCast,he] using hn⟩
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ),by simpa only [zpow_natCast,he] using hn⟩
omit [Fintype A] in
theorem swap_rel (s : Setoid A) {a b : A} (hab : s a b) (z : A) :
    s z (Equiv.swap a b z) := by
  by_cases ha : z = a
  · subst z
    simpa only [Equiv.swap_apply_left] using hab
  by_cases hb : z = b
  · subst z
    simpa only [Equiv.swap_apply_right] using s.symm hab
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
theorem sameCycle_conjugate_swap_le (f : Perm A) (s : Setoid A) {a b : A}
    (hf : Perm.SameCycle.setoid f ≤ s) (hab : s a b) :
    Perm.SameCycle.setoid (Equiv.swap a b * f * Equiv.swap a b) ≤ s := by
  apply sameCycle_le_of_step
  intro z
  exact s.trans (swap_rel s hab z) (s.trans
    (hf (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f _)))
    (swap_rel s hab _))
theorem components_conjugate_swap (f g : Perm A) {a b : A}
    (hab : components f g a b) :
    components f g = joinPair (components (Equiv.swap a b * f * Equiv.swap a b) g) a b := by
  let f' := Equiv.swap a b * f * Equiv.swap a b
  have hret : Equiv.swap a b * f' * Equiv.swap a b = f := by
    dsimp [f']
    simp only [mul_assoc,Equiv.swap_mul_self,mul_one]
    rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
  have hnew : components f' g ≤ components f g := by
    apply sup_le
    · exact sameCycle_conjugate_swap_le f _ le_sup_left hab
    · exact le_sup_right
  apply le_antisymm
  · let s := joinPair (components f' g) a b
    have hs : components f' g ≤ s := le_joinPair _ a b
    apply sup_le
    · have hh := sameCycle_conjugate_swap_le f' s (le_trans le_sup_left hs) (joinPair_rel _ a b)
      rwa [hret] at hh
    · exact le_trans le_sup_right hs
  · exact joinPair_le hnew hab
noncomputable def rePair (reverse : Perm A) (a b : A) : Perm A :=
  Equiv.swap (reverse a) b * reverse * Equiv.swap (reverse a) b
omit [Fintype A] in
theorem rePair_vertex (reverse face : Perm A) (hi : Function.Involutive reverse) (a b : A) :
    rePair reverse a b * face =
      Equiv.swap (reverse a) b * Equiv.swap a (reverse b) * (reverse * face) := by
  unfold rePair
  rw [mul_assoc (Equiv.swap (reverse a) b) reverse (Equiv.swap (reverse a) b),
    Equiv.mul_swap_eq_swap_mul reverse (reverse a) b,hi a]
  simp only [mul_assoc]
omit [Fintype A] in
theorem cycleCount_conj (f t : Perm A) : cycleCount (t*f*t⁻¹) = cycleCount f := by
  let e : Cycles f ≃ Cycles (t*f*t⁻¹) := Quotient.congr t (by
    intro x y
    change f.SameCycle x y ↔ (t*f*t⁻¹).SameCycle (t x) (t y)
    simp [Perm.sameCycle_conj])
  exact (Nat.card_congr e).symm
omit [Fintype A] in
theorem cycleCount_rePair (reverse : Perm A) (a b : A) :
    cycleCount (rePair reverse a b) = cycleCount reverse := by
  simpa only [rePair,Equiv.swap_inv] using cycleCount_conj reverse (Equiv.swap (reverse a) b)
omit [Fintype A] in
theorem rePair_involutive (reverse : Perm A) (hi : Function.Involutive reverse) (a b : A) :
    Function.Involutive (rePair reverse a b) := by
  intro z
  simp only [rePair,Perm.mul_apply,Equiv.swap_apply_self]
  rw [hi,Equiv.swap_apply_self]
omit [Fintype A] in
theorem rePair_ne (reverse : Perm A) (hn : ∀ z, reverse z ≠ z) (a b z : A) :
    rePair reverse a b z ≠ z := by
  intro h
  have hh := congrArg (Equiv.swap (reverse a) b) h
  simp only [rePair,Perm.mul_apply,Equiv.swap_apply_self] at hh
  exact hn _ hh
omit [Fintype A] in
theorem color_swap {C : Type*} (color : A → C) {a b : A}
    (hab : color a = color b) (z : A) : color (Equiv.swap a b z) = color z := by
  by_cases ha : z = a
  · subst z
    simpa only [Equiv.swap_apply_left] using hab.symm
  by_cases hb : z = b
  · subst z
    simpa only [Equiv.swap_apply_right] using hab
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
omit [Fintype A] in
theorem rePair_apply_a (reverse : Perm A) (hn : ∀ z, reverse z ≠ z) {a b : A}
    (hab : a ≠ b) : rePair reverse a b a = b := by
  simp only [rePair,Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (hn a).symm hab,Equiv.swap_apply_left]
omit [Fintype A] in
theorem rePair_apply_reverse_a (reverse : Perm A) (hn : ∀ z, reverse z ≠ z) {a b : A}
    (hab : a ≠ b) : rePair reverse a b (reverse a) = reverse b := by
  simp only [rePair,Perm.mul_apply,Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (reverse.injective.ne hab.symm) (hn b)
def PlanarMap (reverse face : Perm A) : Prop :=
  cycleCount reverse + cycleCount face + cycleCount (reverse*face) =
    Fintype.card A + 2*componentCount reverse face
theorem planar_rePair {C : Type*} (reverse face : Perm A)
    (hi : Function.Involutive reverse) (hn : ∀ z, reverse z ≠ z)
    (color : A → C) (hcolor : ∀ z, color ((reverse*face) z) = color z)
    {a b : A} (hab : color a ≠ color b)
    (hleft : color (reverse a) = color b) (hright : color a = color (reverse b))
    (hpair : reverse a ≠ b) (hcycle : (reverse*face).SameCycle (reverse a) b)
    (hplanar : PlanarMap reverse face) : PlanarMap (rePair reverse a b) face := by
  let v := reverse * face
  let r' := rePair reverse a b
  let v' := r' * face
  let u := Equiv.swap a (reverse b) * v
  have hab' : a ≠ b := fun h => hab (congrArg color h)
  have hcountR : cycleCount r' = cycleCount reverse := cycleCount_rePair reverse a b
  have hv' : v' = Equiv.swap (reverse a) b * u := rePair_vertex reverse face hi a b
  have haway1 : color (reverse a) ≠ color a := by rw [hleft]; exact hab.symm
  have haway2 : color (reverse a) ≠ color (reverse b) := by rw [← hright]; exact haway1
  have hucycle : u.SameCycle (reverse a) b :=
    (swap_sameCycle_away v color hcolor a (reverse b) (reverse a) b haway1 haway2).mpr hcycle
  have hsplit : cycleCount v' = cycleCount u + 1 := by
    have h := cycles_card_swap_of_same u hpair hucycle
    simpa only [← hv',cycleCount,Nat.card_eq_fintype_card] using h
  have hnab : a ≠ reverse b := by
    intro h
    apply hpair
    rw [h,hi b]
  have hge : cycleCount v ≤ cycleCount v' := by
    by_cases hc : v.SameCycle a (reverse b)
    · have hh := cycles_card_swap_of_same v hnab hc
      have hh' : cycleCount u = cycleCount v + 1 := by
        simpa only [cycleCount,Nat.card_eq_fintype_card] using hh
      omega
    · have hh : cycleCount u + 1 = cycleCount v := cycleCount_swap_of_not_same v hc
      omega
  have hj : components reverse face = joinPair (components r' face) (reverse a) b :=
    components_conjugate_swap reverse face (sameCycle_mul_le_components reverse face hcycle)
  have hvcolor : ∀ z, color (v' z) = color z := by
    intro z
    rw [hv']
    change color (Equiv.swap (reverse a) b (Equiv.swap a (reverse b) (v z))) = color z
    rw [color_swap color hleft,color_swap color hright,hcolor]
  by_cases hc : components r' face (reverse a) b
  · have hcomp : componentCount reverse face = componentCount r' face := by
      simp only [componentCount,hj,joinPair_eq_of_rel _ hc]
    have hbound := euler_bound r' face
    dsimp [PlanarMap] at hplanar ⊢
    change cycleCount reverse + cycleCount face + cycleCount v =
      Fintype.card A + 2*componentCount reverse face at hplanar
    change cycleCount r' + cycleCount face + cycleCount v' ≤
      Fintype.card A + 2*componentCount r' face at hbound
    change cycleCount r' + cycleCount face + cycleCount v' =
      Fintype.card A + 2*componentCount r' face
    omega
  · have hcomp : componentCount reverse face + 1 = componentCount r' face := by
      simpa only [componentCount,hj] using card_joinPair (components r' face) hc
    have hrab : components r' face a b := by
      have hh : r'.SameCycle a (r' a) :=
        Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' a)
      rw [rePair_apply_a reverse hn hab'] at hh
      exact (show Perm.SameCycle.setoid r' ≤ components r' face from le_sup_left) hh
    have hrAB : components r' face (reverse a) (reverse b) := by
      have hh : r'.SameCycle (reverse a) (r' (reverse a)) :=
        Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' (reverse a))
      rw [rePair_apply_reverse_a reverse hn hab'] at hh
      exact (show Perm.SameCycle.setoid r' ≤ components r' face from le_sup_left) hh
    have hsep : ¬ v'.SameCycle a (reverse b) := by
      intro h
      have hh := sameCycle_mul_le_components r' face h
      exact hc ((components r' face).trans hrAB ((components r' face).trans
        ((components r' face).symm hh) hrab))
    have hawayA : color a ≠ color (reverse a) := by rw [hleft]; exact hab
    have hret1 : Equiv.swap (reverse a) b * v' = u := by
      rw [hv',← mul_assoc,Equiv.swap_mul_self,one_mul]
    have hns : ¬ u.SameCycle a (reverse b) := by
      rw [← hret1]
      exact fun h => hsep ((swap_sameCycle_away v' color hvcolor (reverse a) b a
        (reverse b) hawayA hab).mp h)
    have hret2 : Equiv.swap a (reverse b) * u = v := by
      dsimp [u]
      rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
    have hmerge := cycleCount_swap_of_not_same u hns
    rw [hret2] at hmerge
    dsimp [PlanarMap] at hplanar ⊢
    change cycleCount reverse + cycleCount face + cycleCount v =
      Fintype.card A + 2*componentCount reverse face at hplanar
    change cycleCount r' + cycleCount face + cycleCount v' =
      Fintype.card A + 2*componentCount r' face
    omega
end Release075.PermCycles
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem invariant_pred_sameCycle (f : Perm A) (p : A → Prop)
    (hp : ∀ a, p (f a) ↔ p a) {a b : A} (h : f.SameCycle a b) : p a ↔ p b := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pow_succ',Perm.mul_apply,hp] using ih
theorem card_quotient_partition (s : Setoid A) (p : A → Prop)
    (hp : ∀ a b, s a b → (p a ↔ p b)) :
    Nat.card (Quotient s) = Nat.card (Quotient (s.comap (Subtype.val : {a // p a} → A))) +
      Nat.card (Quotient (s.comap (Subtype.val : {a // ¬p a} → A))) := by
  let q : Quotient s → Prop := Quotient.lift p (fun a b h => propext (hp a b h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype p (s₁ := s)
    (s₂ := s.comap Subtype.val) q (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun a => ¬p a) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun a => ¬ q a) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  rw [← Nat.card_congr e₁,← Nat.card_congr e₂,← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl q)).symm
theorem cycleCount_partition (f : Perm A) (p : A → Prop) (hp : ∀ a, p (f a) ↔ p a) :
    cycleCount f = cycleCount (f.subtypePerm hp) +
      cycleCount (f.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hp a))) := by
  have h := card_quotient_partition (Perm.SameCycle.setoid f) p
    (fun _ _ h => invariant_pred_sameCycle f p hp h)
  have hs : Perm.SameCycle.setoid (f.subtypePerm hp) =
      (Perm.SameCycle.setoid f).comap Subtype.val := by
    ext; exact Perm.sameCycle_subtypePerm
  have ht : Perm.SameCycle.setoid (f.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hp a))) =
      (Perm.SameCycle.setoid f).comap Subtype.val := by
    ext; exact Perm.sameCycle_subtypePerm
  simpa only [cycleCount,Cycles,hs,ht] using h
theorem components_subtype (f g : Perm A) (p : A → Prop)
    (hf : ∀ a, p (f a) ↔ p a) (hg : ∀ a, p (g a) ↔ p a) :
    components (f.subtypePerm hf) (g.subtypePerm hg) = (components f g).comap Subtype.val := by
  have hinv : ∀ a b, components f g a b → (p a ↔ p b) := by
    intro a b h
    have hh : components f g ≤ Setoid.ker p := by
      apply sup_le
      · intro a b h; exact propext (invariant_pred_sameCycle f p hf h)
      · intro a b h; exact propext (invariant_pred_sameCycle g p hg h)
    exact propext_iff.mp (hh h)
  apply le_antisymm
  · apply sup_le
    · intro x y h
      exact (show Perm.SameCycle.setoid f ≤ components f g from le_sup_left)
        (Perm.sameCycle_subtypePerm.mp h)
    · intro x y h
      exact (show Perm.SameCycle.setoid g ≤ components f g from le_sup_right)
        (Perm.sameCycle_subtypePerm.mp h)
  · intro x y h
    change components f g x.val y.val at h
    rw [components,Setoid.sup_def] at h
    have hh (a b : A) (h : Relation.EqvGen (⇑(Perm.SameCycle.setoid f) ⊔
        ⇑(Perm.SameCycle.setoid g)) a b) :
        ∀ ha : p a, ∀ hb : p b,
          components (f.subtypePerm hf) (g.subtypePerm hg) ⟨a,ha⟩ ⟨b,hb⟩ := by
      induction h with
      | rel a b h =>
        intro ha hb
        rcases h with h | h
        · exact (show Perm.SameCycle.setoid (f.subtypePerm hf) ≤ _ from le_sup_left)
            (Perm.sameCycle_subtypePerm.mpr h)
        · exact (show Perm.SameCycle.setoid (g.subtypePerm hg) ≤ _ from le_sup_right)
            (Perm.sameCycle_subtypePerm.mpr h)
      | refl a => intros; exact (components (f.subtypePerm hf) (g.subtypePerm hg)).refl _
      | symm a b h ih => intros; exact (components (f.subtypePerm hf) (g.subtypePerm hg)).symm (ih _ _)
      | trans a b c hab hbc ih₁ ih₂ =>
        intro ha hc
        have hab' : components f g a b := by rwa [components,Setoid.sup_def]
        have hb : p b := (hinv a b hab').mp ha
        exact (components (f.subtypePerm hf) (g.subtypePerm hg)).trans (ih₁ ha hb) (ih₂ hb hc)
    exact hh _ _ h x.property y.property
theorem componentCount_partition (f g : Perm A) (p : A → Prop)
    (hf : ∀ a, p (f a) ↔ p a) (hg : ∀ a, p (g a) ↔ p a) :
    componentCount f g = componentCount (f.subtypePerm hf) (g.subtypePerm hg) +
      componentCount (f.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hf a)))
        (g.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hg a))) := by
  have hh : components f g ≤ Setoid.ker p := by
    apply sup_le
    · intro a b h; exact propext (invariant_pred_sameCycle f p hf h)
    · intro a b h; exact propext (invariant_pred_sameCycle g p hg h)
  simpa only [componentCount,components_subtype] using
    card_quotient_partition (components f g) p (fun _ _ h => propext_iff.mp (hh h))
theorem PlanarMap.restrict {f g : Perm A} (h : PlanarMap f g) (p : A → Prop)
    (hf : ∀ a, p (f a) ↔ p a) (hg : ∀ a, p (g a) ↔ p a) :
    PlanarMap (f.subtypePerm hf) (g.subtypePerm hg) := by
  have hfg : ∀ a, p ((f*g) a) ↔ p a := fun a => (hf (g a)).trans (hg a)
  have hF := cycleCount_partition f p hf
  have hG := cycleCount_partition g p hg
  have hFG := cycleCount_partition (f*g) p hfg
  rw [← Perm.subtypePerm_mul f g hf hg,
    ← Perm.subtypePerm_mul (p := fun a => ¬p a) f g (fun a => not_congr (hf a))
      (fun a => not_congr (hg a))] at hFG
  have hC := componentCount_partition f g p hf hg
  have hA : Fintype.card A = Fintype.card {a // p a} + Fintype.card {a // ¬p a} := by
    simpa only [Fintype.card_sum] using (Fintype.card_congr (Equiv.sumCompl p)).symm
  have hB := euler_bound (f.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hf a)))
    (g.subtypePerm (p := fun a => ¬p a) (fun a => not_congr (hg a)))
  have hB' := euler_bound (f.subtypePerm hf) (g.subtypePerm hg)
  unfold PlanarMap at h ⊢
  omega
end Release075.PermCycles
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]
omit [Fintype A] [Fintype B] in
theorem pow_intertwine (f : Perm A) (g : Perm B) (e : A → B)
    (he : ∀ a, e (f a) = g (e a)) (n : ℕ) (a : A) :
    e ((f^n) a) = (g^n) (e a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,he,ih,pow_succ',Perm.mul_apply]
theorem sameCycle_intertwine (f : Perm A) (g : Perm B) (e : A ≃ B)
    (he : ∀ a, e (f a) = g (e a)) (a b : A) : f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n:ℤ),by rw [zpow_natCast,← pow_intertwine f g e he,hn]⟩
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n:ℤ),e.injective ?_⟩
    rwa [zpow_natCast,pow_intertwine f g e he]
theorem cycleCount_intertwine (f : Perm A) (g : Perm B) (e : A ≃ B)
    (he : ∀ a, e (f a) = g (e a)) : cycleCount f = cycleCount g :=
  Nat.card_congr (Quotient.congr e (sameCycle_intertwine f g e he))
omit [Fintype B] in
theorem components_map (f g : Perm A) (f' g' : Perm B) (e : A → B)
    (hf : ∀ a, e (f a) = f' (e a)) (hg : ∀ a, e (g a) = g' (e a)) :
    components f g ≤ (components f' g').comap e := by
  apply sup_le
  · apply sameCycle_le_of_step
    intro a
    change components f' g' (e a) (e (f a))
    rw [hf]
    exact (show Perm.SameCycle.setoid f' ≤ components f' g' from le_sup_left)
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f' _))
  · apply sameCycle_le_of_step
    intro a
    change components f' g' (e a) (e (g a))
    rw [hg]
    exact (show Perm.SameCycle.setoid g' ≤ components f' g' from le_sup_right)
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl g' _))
theorem components_intertwine (f g : Perm A) (f' g' : Perm B) (e : A ≃ B)
    (hf : ∀ a, e (f a) = f' (e a)) (hg : ∀ a, e (g a) = g' (e a)) (a b : A) :
    components f g a b ↔ components f' g' (e a) (e b) := by
  constructor
  · exact fun h => components_map f g f' g' e hf hg h
  · intro h
    have hf' (b : B) : e.symm (f' b) = f (e.symm b) := by
      apply e.injective
      simp only [e.apply_symm_apply,hf]
    have hg' (b : B) : e.symm (g' b) = g (e.symm b) := by
      apply e.injective
      simp only [e.apply_symm_apply,hg]
    have hh := components_map f' g' f g e.symm hf' hg' h
    simpa only [Setoid.comap_rel,e.symm_apply_apply] using hh
theorem componentCount_intertwine (f g : Perm A) (f' g' : Perm B) (e : A ≃ B)
    (hf : ∀ a, e (f a) = f' (e a)) (hg : ∀ a, e (g a) = g' (e a)) :
    componentCount f g = componentCount f' g' :=
  Nat.card_congr (Quotient.congr e (components_intertwine f g f' g' e hf hg))
def leftPred : A ⊕ B → Prop := Sum.elim (fun _ => True) (fun _ => False)
def leftEquiv : {z : A ⊕ B // leftPred z} ≃ A where
  toFun z := match z with
    | ⟨.inl a,_⟩ => a
    | ⟨.inr _,h⟩ => False.elim h
  invFun a := ⟨.inl a,True.intro⟩
  left_inv z := by rcases z with ⟨a|b,h⟩; rfl; exact h.elim
  right_inv _ := rfl
def rightEquiv : {z : A ⊕ B // ¬leftPred z} ≃ B where
  toFun z := match z with
    | ⟨.inl _,h⟩ => False.elim (h True.intro)
    | ⟨.inr b,_⟩ => b
  invFun b := ⟨.inr b,not_false⟩
  left_inv z := by rcases z with ⟨a|b,h⟩; exact (h True.intro).elim; rfl
  right_inv _ := rfl
omit [Fintype A] [Fintype B] in
theorem leftPred_sumCongr (f : Perm A) (g : Perm B) (z : A ⊕ B) :
    leftPred ((f.sumCongr g) z) ↔ leftPred z := by cases z <;> rfl
omit [Fintype A] [Fintype B] in
theorem leftEquiv_intertwine (f : Perm A) (g : Perm B)
    (z : {z : A ⊕ B // leftPred z}) :
    leftEquiv ((f.sumCongr g).subtypePerm (leftPred_sumCongr f g) z) = f (leftEquiv z) := by
  rcases z with ⟨a|b,h⟩; rfl; exact h.elim
omit [Fintype A] [Fintype B] in
theorem rightEquiv_intertwine (f : Perm A) (g : Perm B)
    (z : {z : A ⊕ B // ¬ leftPred z}) :
    rightEquiv ((f.sumCongr g).subtypePerm (p := fun z => ¬leftPred z)
      (fun z => not_congr (leftPred_sumCongr f g z)) z) = g (rightEquiv z) := by
  rcases z with ⟨a|b,h⟩; exact (h True.intro).elim; rfl
theorem cycleCount_sum (f : Perm A) (g : Perm B) :
    cycleCount (f.sumCongr g) = cycleCount f + cycleCount g := by
  rw [cycleCount_partition (f.sumCongr g) leftPred (leftPred_sumCongr f g),
    cycleCount_intertwine _ f leftEquiv (leftEquiv_intertwine f g),
    cycleCount_intertwine _ g rightEquiv (rightEquiv_intertwine f g)]
theorem componentCount_sum (f g : Perm A) (f' g' : Perm B) :
    componentCount (f.sumCongr f') (g.sumCongr g') = componentCount f g + componentCount f' g' := by
  rw [componentCount_partition (f.sumCongr f') (g.sumCongr g') leftPred
    (leftPred_sumCongr f f') (leftPred_sumCongr g g'),
    componentCount_intertwine _ _ f g leftEquiv (leftEquiv_intertwine f f')
      (leftEquiv_intertwine g g'),
    componentCount_intertwine _ _ f' g' rightEquiv (rightEquiv_intertwine f f')
      (rightEquiv_intertwine g g')]
omit [Fintype A] [Fintype B] in
theorem sum_mul (f g : Perm A) (f' g' : Perm B) :
    (f.sumCongr f') * (g.sumCongr g') = (f*g).sumCongr (f'*g') := by
  ext z; cases z <;> rfl
theorem PlanarMap.sum {f g : Perm A} {f' g' : Perm B}
    (h : PlanarMap f g) (h' : PlanarMap f' g') :
    PlanarMap (f.sumCongr f') (g.sumCongr g') := by
  unfold PlanarMap at *
  rw [sum_mul,cycleCount_sum,cycleCount_sum,cycleCount_sum,componentCount_sum,Fintype.card_sum]
  omega
end Release075.PermCycles
end OAI
end
section
namespace OAI
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem cycleCount_mul_comm (f g : Perm A) : cycleCount (f*g) = cycleCount (g*f) :=
  cycleCount_intertwine (f*g) (g*f) g (fun _ => rfl)
omit [Fintype A] in
theorem components_comm (f g : Perm A) : components f g = components g f := sup_comm _ _
omit [Fintype A] in
theorem componentCount_comm (f g : Perm A) : componentCount f g = componentCount g f := by
  simp only [componentCount,components_comm f g]
theorem PlanarMap.symm {f g : Perm A} (h : PlanarMap f g) : PlanarMap g f := by
  simpa only [PlanarMap,cycleCount_mul_comm g f,componentCount_comm g f,
    Nat.add_comm (cycleCount g) (cycleCount f)] using h
theorem PlanarMap.swap_left {f g : Perm A} (hp : PlanarMap f g) {a b : A}
    (hab : f.SameCycle a b) : PlanarMap (Equiv.swap a b * f) g := by
  by_cases he : a = b
  · subst b
    rw [Equiv.swap_self]
    change PlanarMap (1*f) g
    rwa [one_mul]
  let f' := Equiv.swap a b * f
  have hc : cycleCount f' = cycleCount f + 1 := by
    simpa only [cycleCount,Nat.card_eq_fintype_card] using cycles_card_swap_of_same f he hab
  have hns : ¬ f'.SameCycle a b := swap_splits f he hab
  have hret : Equiv.swap a b * f' = f := by
    dsimp [f']; rw [←mul_assoc,Equiv.swap_mul_self,one_mul]
  have hj : components f g = joinPair (components f' g) a b := by
    have h := components_swap_of_not_same f' g hns
    rwa [hret] at h
  have hprod : Equiv.swap a b * (f'*g) = f*g := by rw [←mul_assoc,hret]
  by_cases hrel : components f' g a b
  · have hcomp : componentCount f g = componentCount f' g := by
      simp only [componentCount,hj,joinPair_eq_of_rel _ hrel]
    have hb := euler_bound f' g
    have hh := cycleCount_swap_le (f'*g) a b
    rw [hprod] at hh
    change PlanarMap f' g
    dsimp [PlanarMap] at hp ⊢
    omega
  · have hcomp : componentCount f g + 1 = componentCount f' g := by
      simpa only [componentCount,hj] using card_joinPair (components f' g) hrel
    have hh : cycleCount (f*g) + 1 = cycleCount (f'*g) := by
      have h := cycleCount_swap_of_not_same (f'*g)
        (fun h => hrel (sameCycle_mul_le_components f' g h))
      rwa [hprod] at h
    change PlanarMap f' g
    dsimp [PlanarMap] at hp ⊢
    omega
theorem PlanarMap.swap_right {f g : Perm A} (hp : PlanarMap f g) {a b : A}
    (hab : g.SameCycle a b) : PlanarMap f (Equiv.swap a b * g) :=
  (hp.symm.swap_left hab).symm
theorem PlanarMap.join_left {f g : Perm A} (hp : PlanarMap f g) {a b : A}
    (hab : ¬ components f g a b) : PlanarMap (Equiv.swap a b * f) g := by
  have hnf : ¬ f.SameCycle a b := fun h => hab
    ((show Perm.SameCycle.setoid f ≤ components f g from le_sup_left) h)
  have hnp : ¬ (f*g).SameCycle a b := fun h => hab (sameCycle_mul_le_components f g h)
  have hc := cycleCount_swap_of_not_same f hnf
  have hd := cycleCount_swap_of_not_same (f*g) hnp
  have hj := components_swap_of_not_same f g hnf
  have hcomp : componentCount (Equiv.swap a b*f) g + 1 = componentCount f g := by
    simpa only [componentCount,hj] using card_joinPair (components f g) hab
  rw [←mul_assoc] at hd
  dsimp [PlanarMap] at hp ⊢
  omega
theorem PlanarMap.join_right {f g : Perm A} (hp : PlanarMap f g) {a b : A}
    (hab : ¬ components f g a b) : PlanarMap f (Equiv.swap a b * g) := by
  apply PlanarMap.symm
  apply hp.symm.join_left
  rwa [components_comm]
omit [Fintype A] in
theorem swap_color_preserving {C : Type*} (r f : Perm A) (color : A → C)
    (hc : ∀ a, color ((r*f) a) = color a) {a b : A}
    (hab : color (r a) = color (r b)) :
    ∀ z, color ((r*(Equiv.swap a b * f)) z) = color z := by
  intro z
  change (color ∘ r) (Equiv.swap a b (f z)) = color z
  rw [color_swap (color ∘ r) hab]
  exact hc z
end Release075.PermCycles
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
omit [Fintype A] in
theorem rePair_color {C : Type*} (r f : Perm A) (hi : Function.Involutive r)
    (color : A → C) (hc : ∀ z, color ((r*f) z) = color z) {a b : A}
    (hl : color (r a) = color b) (hr : color a = color (r b)) :
    ∀ z, color ((rePair r a b*f) z) = color z := by
  intro z
  rw [rePair_vertex r f hi]
  change color (Equiv.swap (r a) b (Equiv.swap a (r b) ((r*f) z))) = color z
  rw [color_swap color hl,color_swap color hr,hc]
theorem planar_rePair_allow {C : Type*} (r f : Perm A)
    (hi : Function.Involutive r) (hn : ∀ z, r z ≠ z)
    (color : A → C) (hc : ∀ z, color ((r*f) z) = color z)
    {a b : A} (hab : color a ≠ color b)
    (hl : color (r a) = color b) (hr : color a = color (r b))
    (hcy : (r*f).SameCycle (r a) b) (hp : PlanarMap r f) :
    PlanarMap (rePair r a b) f := by
  by_cases h : r a = b
  · have hr : rePair r a b = r := by
      unfold rePair
      rw [h,Equiv.swap_self]
      change 1 * r * 1 = r
      simp
    rwa [hr]
  · exact planar_rePair r f hi hn color hc hab hl hr h hcy hp
omit [Fintype A] in
theorem rePair_other_edge (r : Perm A) (hi : Function.Involutive r) {a b z : A}
    (hza : z ≠ a) (hzb : z ≠ b) (hra : r z ≠ a) (hrb : r z ≠ b) :
    rePair r a b z = r z := by
  have hzra : z ≠ r a := by intro h; apply hra; rw [h,hi]
  simp only [rePair,Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hzra hzb,
    Equiv.swap_apply_of_ne_of_ne (r.injective.ne hza) hrb]

omit [Fintype A] in
theorem range_invariant {B : Type*} (r : Perm A) (t : Perm B) (e : B → A)
    (he : ∀ b, r (e b) = e (t b)) (a : A) : r a ∈ Set.range e ↔ a ∈ Set.range e := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨t⁻¹ b,r.injective ?_⟩
    rw [he]
    change e (t (t.symm b)) = r a
    rwa [t.apply_symm_apply]
  · rintro ⟨b,rfl⟩
    exact ⟨t b,(he b).symm⟩
theorem components_rePair_le (r f : Perm A) {a b : A}
    (h : components r f (r a) b) : components (rePair r a b) f ≤ components r f := by
  rw [components_conjugate_swap r f h]
  exact le_joinPair _ _ _

end Release075.PermCycles

namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]
theorem cycleCount_delete_range (f : Perm A) (t : Perm B) (e : B ↪ A)
    (he : ∀ b, f (e b) = e (t b)) :
    cycleCount f = cycleCount t + cycleCount
      (f.subtypePerm (p := fun a => a ∉ Set.range e)
        (fun a => not_congr (range_invariant f t e he a))) := by
  have h := cycleCount_partition f (fun a => a ∈ Set.range e) (range_invariant f t e he)
  have hh : cycleCount t = cycleCount (f.subtypePerm (range_invariant f t e he)) := by
    apply cycleCount_intertwine t _ (Equiv.ofInjective e e.injective)
    intro b
    apply Subtype.ext
    exact (he b).symm
  rw [← hh] at h
  exact h
omit [Fintype A] [Fintype B] in
theorem rePair_labels {E : Type*} (r : Perm A) (label : A → E) (flip : E → E)
    (hr : ∀ a, label (r a) = flip (label a)) {a b : A}
    (hl : label (r a) = label b) :
    ∀ z, label (rePair r a b z) = flip (label z) := by
  intro z
  simp only [rePair,Perm.mul_apply,color_swap label hl,hr]

end Release075.PermCycles

namespace Release075
open Equiv
open scoped Classical
variable {A : Type*}
theorem formPerm_append_cons (x y : A) (xs ys : List A) :
    (x :: xs ++ y :: ys).formPerm = (x :: xs).formPerm *
      Equiv.swap ((x::xs).getLast (by simp)) y * (y::ys).formPerm := by
  induction xs generalizing x with
  | nil => simp only [List.cons_append,List.nil_append,List.formPerm_cons_cons,List.formPerm_singleton,
      List.getLast_singleton,one_mul]
  | cons z xs ih =>
    simpa only [List.cons_append,List.formPerm_cons_cons,List.getLast_cons_cons,mul_assoc] using
      congrArg (fun p : Perm A => Equiv.swap x z * p) (ih z)
theorem formPerm_concat (x y : A) (xs ys : List A) (hy : y ∉ x::xs) :
    (x :: xs ++ y :: ys).formPerm =
      Equiv.swap x y * ((x::xs).formPerm * (y::ys).formPerm) := by
  rw [formPerm_append_cons,Equiv.mul_swap_eq_swap_mul,
    List.formPerm_apply_getLast,List.formPerm_apply_of_notMem hy,mul_assoc]
def IsBoundary (f : Perm A) (l : List A) : Prop :=
  l.Nodup ∧ ∀ a ∈ l, f a = l.formPerm a
theorem IsBoundary.mem_iff {f : Perm A} {l : List A} (h : IsBoundary f l) (a : A) :
    f a ∈ l ↔ a ∈ l := by
  constructor
  · intro ha
    let b := l.formPerm.symm (f a)
    have hb : b ∈ l := by
      apply List.mem_of_formPerm_apply_mem (l := l)
      simpa only [b,Equiv.apply_symm_apply] using ha
    have he : f b = f a := by rw [h.2 b hb]; exact l.formPerm.apply_symm_apply _
    rwa [f.injective he] at hb
  · intro ha
    rw [h.2 a ha]
    exact List.formPerm_apply_mem_of_mem ha
theorem IsBoundary.not_mem_iff {f : Perm A} {l : List A} (h : IsBoundary f l) (a : A) :
    f a ∉ l ↔ a ∉ l := not_congr (h.mem_iff a)
theorem formPerm_embedding {B : Type*} (e : A ↪ B) (l : List A) (a : A) :
    (l.map e).formPerm (e a) = e (l.formPerm a) := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y xs _ ih =>
    change Equiv.swap (e x) (e y) (((y::xs).map e).formPerm (e a)) =
      e (Equiv.swap x y ((y::xs).formPerm a))
    rw [ih y,e.injective.swap_apply]
theorem IsBoundary.conjugate {B : Type*} {f : Perm A} {g : Perm B} {l : List A}
    (h : IsBoundary f l) (e : A ↪ B) (he : ∀ a, g (e a) = e (f a)) :
    IsBoundary g (l.map e) := by
  refine ⟨h.1.map e.injective,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  rw [he,h.2 a ha]
  exact (formPerm_embedding e l a).symm
theorem IsBoundary.rotate {f : Perm A} {l : List A} (h : IsBoundary f l) (n : ℕ) :
    IsBoundary f (l.rotate n) := by
  refine ⟨List.nodup_rotate.mpr h.1,?_⟩
  intro a ha
  rw [List.formPerm_rotate l h.1 n]
  exact h.2 a (List.mem_rotate.mp ha)
end Release075
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem components_split_right_le (r f : Perm A) {a b : A}
    (h : f.SameCycle a b) : components r (Equiv.swap a b*f) ≤ components r f := by
  by_cases he : a = b
  · subst b
    simp only [Equiv.swap_self]
    change components r (1*f) ≤ components r f
    rw [one_mul]
  have hn := swap_splits f he h
  have hj := components_swap_of_not_same (Equiv.swap a b*f) r hn
  have hr : Equiv.swap a b * (Equiv.swap a b*f) = f := by
    rw [←mul_assoc,Equiv.swap_mul_self,one_mul]
  rw [hr,components_comm f r,components_comm (Equiv.swap a b*f) r] at hj
  rw [hj]
  exact le_joinPair _ a b
theorem fold_pair {C E : Type*} (r f : Perm A)
    (hi : Function.Involutive r) (hn : ∀ a, r a ≠ a)
    (label : A → E) (flip : E → E) (hflip : Function.Involutive flip)
    (color : E → C) (hedge : ∀ e, color e ≠ color (flip e))
    (hl : ∀ a, label (r a) = flip (label a))
    (hc : ∀ a, color (label ((r*f) a)) = color (label a))
    (hp : PlanarMap r f) {a b : A} (hab : a ≠ b)
    (hf : f b = a) (he : label a = flip (label b)) :
    ∃ r' f' : Perm A,
      Function.Involutive r' ∧ (∀ z, r' z ≠ z) ∧ PlanarMap r' f' ∧
      (∀ z, label (r' z) = flip (label z)) ∧
      (∀ z, color (label ((r'*f') z)) = color (label z)) ∧
      r' a = b ∧ r' b = a ∧ f' a = b ∧ f' b = a ∧
      components r' f' ≤ components r f ∧
      (∀ z, f z ≠ b → f z ≠ f a → f' z = f z) ∧
      f' = Equiv.swap b (f a) * f := by
  have hleft : (color ∘ label) (r a) = (color ∘ label) b := by
    dsimp; rw [hl,he,hflip]
  have hright : (color ∘ label) a = (color ∘ label) (r b) := by
    dsimp; rw [hl,he]
  have hcol : (color ∘ label) a ≠ (color ∘ label) b := by
    dsimp; rw [he]; exact (hedge (label b)).symm
  have hcy : (r*f).SameCycle (r a) b := by
    have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl (r*f) b)
    simpa only [Perm.mul_apply,hf] using h.symm
  let r' := rePair r a b
  have hi' := rePair_involutive r hi a b
  have hn' := rePair_ne r hn a b
  have hp' : PlanarMap r' f := planar_rePair_allow r f hi hn (color ∘ label) hc
    hcol hleft hright hcy hp
  have hc' : ∀ z, color (label ((r'*f) z)) = color (label z) :=
    rePair_color r f hi (color ∘ label) hc hleft hright
  have ha : r' a = b := rePair_apply_a r hn hab
  have hb : r' b = a := by rw [←ha,hi']
  have hlabel : ∀ z, label (r' z) = flip (label z) := rePair_labels r label flip hl
    (by rw [hl,he,hflip])
  let f' := Equiv.swap b (f a) * f
  have hcyf : f.SameCycle b (f a) := by
    have hh : f.SameCycle b a := by
      simpa only [hf] using (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f b))
    exact Perm.sameCycle_apply_right.mpr hh
  have hp'' : PlanarMap r' f' := hp'.swap_right hcyf
  have ha' : f' a = b := Equiv.swap_apply_right b (f a)
  have hb' : f' b = a := by
    change Equiv.swap b (f a) (f b) = a
    rw [hf,Equiv.swap_apply_of_ne_of_ne hab]
    intro h
    have := f.injective (h.symm.trans hf.symm)
    exact hab this
  have hswap : color (label (r' b)) = color (label (r' (f a))) := by
    rw [hb]
    exact (hc' a).symm
  have hmono : components r' f' ≤ components r f :=
    (components_split_right_le r' f hcyf).trans
      (components_rePair_le r f (sameCycle_mul_le_components r f hcy))
  refine ⟨r',f',hi',hn',hp'',hlabel,
    swap_color_preserving r' f (color ∘ label) hc' hswap,ha,hb,ha',hb',hmono,?_,rfl⟩
  intro z hz₁ hz₂
  exact Equiv.swap_apply_of_ne_of_ne hz₁ hz₂
end Release075.PermCycles
end OAI

section

namespace OAI

namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
theorem PlanarMap.involution (r : Perm A) (h : Function.Involutive r) : PlanarMap r r := by
  have hr : r*r = 1 := Equiv.ext h
  have hc : componentCount r r = cycleCount r := by
    simp only [componentCount,components,sup_idem,cycleCount,Cycles]
  simp only [PlanarMap,hr,cycleCount_one,hc]
  omega

end Release075.PermCycles

namespace Release075
open Equiv PermCycles
open scoped Classical
variable {A : Type*}
theorem IsBoundary.step {f : Perm A} {l : List A} (h : IsBoundary f l)
    (n : ℕ) (hn : n+1 < l.length) : f l[n] = l[n+1] := by
  rw [h.2 _ (List.getElem_mem _)]
  exact List.formPerm_apply_lt_getElem l h.1 n hn
theorem IsBoundary.erase_pair {f : Perm A} {a b : A} {l : List A}
    (h : IsBoundary f (b::a::l)) :
    IsBoundary (Equiv.swap b (f a)*f) l ∧
    (∀ z, z ∉ b::a::l → (Equiv.swap b (f a)*f) z = f z) := by
  constructor
  · refine ⟨h.1.of_cons.of_cons,?_⟩
    intro z hz
    cases l with
    | nil => simp at hz
    | cons c cs =>
      have hfa : f a = c := h.step 1 (by simp)
      have hcb : c ∉ [b,a] := by
        have hh := h.1
        simp only [List.nodup_cons,List.mem_cons] at hh ⊢
        tauto
      have hperm : (b::a::c::cs : List A).formPerm =
          Equiv.swap b c * (Equiv.swap b a * (c::cs).formPerm) := by
        simpa only [List.formPerm_pair, List.cons_append, List.nil_append] using formPerm_concat b c [a] cs hcb
      have hmem : (c::cs).formPerm z ∈ c::cs := List.formPerm_apply_mem_of_mem hz
      have hnb : (c::cs).formPerm z ≠ b := by
        intro he; apply h.1.notMem; rw [←he]; exact List.mem_cons_of_mem a hmem
      have hna : (c::cs).formPerm z ≠ a := by
        intro he; apply h.1.of_cons.notMem; rwa [←he]
      have hzfull : z ∈ b::a::c::cs := List.mem_cons_of_mem b (List.mem_cons_of_mem a hz)
      rw [Perm.mul_apply, hfa, h.2 z hzfull, hperm]
      simp only [Perm.mul_apply, Equiv.swap_apply_self,
        Equiv.swap_apply_of_ne_of_ne hnb hna]
  · intro z hz
    have hfz := (h.not_mem_iff z).mpr hz
    have hfa := (h.mem_iff a).mpr (by simp)
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he; apply hfz; simp [he]
    · intro he; apply hfz; rwa [he]
theorem same_outside_boundary_pow {f g : Perm A} {l : List A}
    (hb : IsBoundary f l) (he : ∀ z, z ∉ l → g z = f z)
    {a : A} (ha : a ∉ l) (n : ℕ) : (g^n) a = (f^n) a := by
  have ho (k : ℕ) : (f^k) a ∉ l := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact (hb.not_mem_iff _).mpr ih
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Perm.mul_apply,ih,he _ (ho n)]
end Release075
namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*}
theorem components_pred [Fintype A] (r f : Perm A) (p : A → Prop)
    (hr : ∀ a, p (r a) ↔ p a) (hf : ∀ a, p (f a) ↔ p a)
    {a b : A} (h : components r f a b) : p a ↔ p b := by
  have hh : components r f ≤ Setoid.ker p := by
    apply sup_le
    · intro x y h; exact propext (invariant_pred_sameCycle r p hr h)
    · intro x y h; exact propext (invariant_pred_sameCycle f p hf h)
  exact propext_iff.mp (hh h)
theorem pair_invariant (f : Perm A) {a b : A} (ha : f a = b) (hb : f b = a) (z : A) :
    (f z = a ∨ f z = b) ↔ (z = a ∨ z = b) := by
  constructor
  · rintro (h | h)
    · exact Or.inr (f.injective (h.trans hb.symm))
    · exact Or.inl (f.injective (h.trans ha.symm))
  · rintro (rfl | rfl)
    · exact Or.inr ha
    · exact Or.inl hb

end Release075.PermCycles

namespace Release075
open Equiv PermCycles
open scoped Classical
variable {A : Type*}
theorem IsBoundary.join {f : Perm A} {x y : A} {xs ys : List A}
    (hx : IsBoundary f (x::xs)) (hy : IsBoundary f (y::ys))
    (hd : List.Disjoint (x::xs) (y::ys)) :
    IsBoundary (Equiv.swap x y * f) ((x::xs) ++ (y::ys)) := by
  refine ⟨List.nodup_append.mpr ⟨hx.1,hy.1,by rintro z hz t ht rfl; exact hd hz ht⟩,?_⟩
  intro z hz
  rw [formPerm_concat x y xs ys (fun h => hd h (by simp))]
  simp only [Perm.mul_apply]
  congr 1
  rcases List.mem_append.mp hz with hz|hz
  · rw [List.formPerm_apply_of_notMem (fun h => hd hz h),hx.2 z hz]
  · rw [List.formPerm_apply_of_notMem (fun h => hd h (List.formPerm_apply_mem_of_mem hz)),
      hy.2 z hz]
theorem IsBoundary.swap_outside {f : Perm A} {x y : A} {xs ys : List A}
    (hx : IsBoundary f (x::xs)) (hy : IsBoundary f (y::ys))
    (z : A) (hz : z ∉ (x::xs) ++ (y::ys)) :
    (Equiv.swap x y * f) z = f z := by
  have hn := not_or.mp (List.mem_append.not.mp hz)
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he; apply (hx.not_mem_iff z).mpr hn.1; simp [he]
  · intro he; apply (hy.not_mem_iff z).mpr hn.2; simp [he]

end Release075

namespace Release075.PermCycles
open Equiv
open scoped Classical
variable {A : Type*} [Fintype A]
omit [Fintype A] in
theorem cycleCount_inv (f : Perm A) : cycleCount f⁻¹ = cycleCount f := by
  apply Nat.card_congr
  exact Quotient.congr (Equiv.refl A) (fun _ _ => Perm.sameCycle_inv)
omit [Fintype A] in
theorem components_inv_right (r f : Perm A) : components r f⁻¹ = components r f := by
  have hf : Perm.SameCycle.setoid f⁻¹ = Perm.SameCycle.setoid f :=
    Setoid.ext (fun _ _ => Perm.sameCycle_inv)
  simp only [components,hf]
theorem PlanarMap.inv_right {r f : Perm A} (hi : Function.Involutive r)
    (hp : PlanarMap r f) : PlanarMap r f⁻¹ := by
  have hr : r⁻¹ = r := by
    apply inv_eq_of_mul_eq_one_left
    exact Equiv.ext hi
  have hc : cycleCount (r*f⁻¹) = cycleCount (r*f) := by
    rw [cycleCount_mul_comm]
    have he : f⁻¹*r = (r*f)⁻¹ := by rw [mul_inv_rev,hr]
    rw [he,cycleCount_inv]
  simpa only [PlanarMap,cycleCount_inv,hc,componentCount,components_inv_right] using hp
omit [Fintype A] in
theorem perm_apply_inv (f : Perm A) (a : A) : f (f⁻¹ a) = a := f.apply_symm_apply a
omit [Fintype A] in
theorem inv_cycle_three (f : Perm A) {a : A} (h : (f^3) a = a) :
    f⁻¹ a = (f^2) a ∧ (f⁻¹^2) a = f a ∧ (f⁻¹^3) a = a := by
  have he : f⁻¹ a = (f^2) a := by
    apply f.injective
    rw [perm_apply_inv]
    exact h.symm
  refine ⟨he,?_,?_⟩
  · rw [pow_two,Perm.mul_apply,he]
    change f⁻¹ (f (f a)) = f a
    exact f.symm_apply_apply _
  · rw [inv_pow]
    apply (f^3).injective
    rw [perm_apply_inv,h]

end Release075.PermCycles

end OAI

end

section
namespace OAI
namespace Release075.Discrete
structure Metric (V : Type) where
  dist : V → V → ℕ
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
variable {V : Type} (M : Metric V)
structure Path (a b : V) where
  length : ℕ
  point : ℕ → V
  zero : point 0 = a
  stable : ∀ i, length ≤ i → point i = b
  step : ∀ i, i < length → M.dist (point i) (point (i+1)) ≤ 1
namespace Path
variable {M} {a b c : V}
theorem last (p : Path M a b) : p.point p.length = b := p.stable _ le_rfl
theorem at_min (p : Path M a b) (i : ℕ) : p.point (min i p.length) = p.point i := by
  by_cases h : i ≤ p.length
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),p.last,p.stable i (by omega)]
def Geodesic (p : Path M a b) : Prop := p.length = M.dist a b
def Mem (p : Path M a b) (x : V) : Prop := ∃ i ≤ p.length, p.point i = x
theorem start_mem (p : Path M a b) : p.Mem a := ⟨0,Nat.zero_le _,p.zero⟩
theorem end_mem (p : Path M a b) : p.Mem b := ⟨p.length,le_rfl,p.last⟩
def nil (a : V) : Path M a a where
  length := 0
  point _ := a
  zero := rfl
  stable _ _ := rfl
  step := by intro i hi; omega
def append (p : Path M a b) (q : Path M b c) : Path M a c where
  length := p.length + q.length
  point i := if i < p.length then p.point i else q.point (i-p.length)
  zero := by
    split_ifs with h
    · exact p.zero
    · simpa only [Nat.zero_sub,q.zero] using
        (p.stable 0 (by omega)).symm.trans p.zero
  stable i hi := by
    rw [if_neg (by omega),q.stable _ (by omega)]
  step i hi := by
    by_cases h : i+1 < p.length
    · simpa only [if_pos h,if_pos (show i < p.length by omega)] using p.step i (by omega)
    · by_cases h' : i < p.length
      · have he : i+1 = p.length := by omega
        simpa only [if_pos h',if_neg h,he,Nat.sub_self,q.zero,p.last,ite_self] using p.step i h'
      · simpa only [if_neg h',if_neg h,show i+1-p.length = (i-p.length)+1 by omega] using
          q.step (i-p.length) (by omega)
theorem length_append (p : Path M a b) (q : Path M b c) :
    (p.append q).length = p.length+q.length := rfl
theorem append_at_left (p : Path M a b) (q : Path M b c) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).point i = p.point i := by
  change (if i < p.length then _ else _) = _
  split_ifs with h
  · rfl
  · have he : i = p.length := by omega
    simp only [he,Nat.sub_self,q.zero,p.last]
theorem append_at_right (p : Path M a b) (q : Path M b c) (i : ℕ) :
    (p.append q).point (p.length+i) = q.point i := by
  change (if p.length+i < p.length then _ else _) = _
  simp
def reverse (p : Path M a b) : Path M b a where
  length := p.length
  point i := p.point (p.length-i)
  zero := by simpa only [Nat.sub_zero] using p.last
  stable i hi := by simpa only [Nat.sub_eq_zero_of_le hi] using p.zero
  step i hi := by
    rw [M.symm]
    have he : p.length-i = (p.length-(i+1))+1 := by omega
    rw [he]
    exact p.step _ (by omega)
def sub (p : Path M a b) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    Path M (p.point i) (p.point j) where
  length := j-i
  point k := p.point (min (i+k) j)
  zero := by simp only [Nat.add_zero,min_eq_left hij]
  stable k hk := by rw [min_eq_right (by omega)]
  step k hk := by
    rw [min_eq_left (show i+k ≤ j by omega),min_eq_left (show i+(k+1) ≤ j by omega)]
    simpa only [Nat.add_assoc] using p.step (i+k) (by omega)
theorem sub_at (p : Path M a b) {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hk : k ≤ j-i) : (p.sub i j hij hj).point k = p.point (i+k) := by
  change p.point (min (i+k) j) = _
  rw [min_eq_left (by omega)]
theorem mem_reverse_iff (p : Path M a b) (x : V) : p.reverse.Mem x ↔ p.Mem x := by
  constructor
  · rintro ⟨i,hi,hx⟩; exact ⟨p.length-i,Nat.sub_le _ _,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨p.length-i,Nat.sub_le _ _,by simpa only [reverse,Nat.sub_sub_self hi] using hx⟩
theorem mem_sub (p : Path M a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    {x : V} (hx : (p.sub i j hij hj).Mem x) : p.Mem x := by
  obtain ⟨k,hk,hx⟩ := hx
  exact ⟨i+k,by change k ≤ j-i at hk; omega,(p.sub_at hij hj hk).symm.trans hx⟩
theorem mem_append_iff (p : Path M a b) (q : Path M b c) (x : V) :
    (p.append q).Mem x ↔ p.Mem x ∨ q.Mem x := by
  constructor
  · rintro ⟨i,hi,hx⟩
    by_cases h : i ≤ p.length
    · exact Or.inl ⟨i,h,(p.append_at_left q h).symm.trans hx⟩
    · refine Or.inr ⟨i-p.length,by change i ≤ p.length+q.length at hi; omega,?_⟩
      have he : p.length+(i-p.length) = i := by omega
      have hh := p.append_at_right q (i-p.length)
      rw [he] at hh
      exact hh.symm.trans hx
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,by change i ≤ p.length+q.length; omega,p.append_at_left q hi⟩
    · exact ⟨p.length+i,by change p.length+i ≤ p.length+q.length; omega,p.append_at_right q i⟩
theorem dist_at_le (p : Path M a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    M.dist (p.point i) (p.point j) ≤ j-i := by
  induction j, hij using Nat.le_induction with
  | base => simp only [M.self,Nat.sub_self,le_refl]
  | succ j hij ih =>
    have h := M.triangle (p.point i) (p.point j) (p.point (j+1))
    have h' := p.step j (by omega)
    have hh := ih (by omega)
    omega
theorem dist_le_length (p : Path M a b) : M.dist a b ≤ p.length := by
  simpa only [p.zero,p.last,Nat.sub_zero] using p.dist_at_le (Nat.zero_le _) le_rfl
theorem geodesic_dist_at (p : Path M a b) (hp : p.Geodesic)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    M.dist (p.point i) (p.point j) = j-i := by
  have h₁ := p.dist_at_le (i:=0) (j:=i) (Nat.zero_le _) (hij.trans hj)
  have h₂ := p.dist_at_le (i:=j) (j:=p.length) hj le_rfl
  have h₃ := p.dist_at_le hij hj
  rw [p.zero,Nat.sub_zero] at h₁
  rw [p.last] at h₂
  have h₄ := M.triangle a (p.point i) b
  have h₅ := M.triangle (p.point i) (p.point j) b
  change p.length = M.dist a b at hp
  omega
theorem geodesic_start_dist (p : Path M a b) (hp : p.Geodesic) {i : ℕ} (hi : i ≤ p.length) :
    M.dist a (p.point i) = i := by
  simpa only [p.zero,Nat.sub_zero] using p.geodesic_dist_at hp (Nat.zero_le _) hi
theorem geodesic_end_dist (p : Path M a b) (hp : p.Geodesic) {i : ℕ} (hi : i ≤ p.length) :
    M.dist (p.point i) b = p.length-i := by
  simpa only [p.last] using p.geodesic_dist_at hp hi le_rfl
theorem geodesic_reverse (p : Path M a b) (hp : p.Geodesic) : p.reverse.Geodesic := by
  change p.length = M.dist b a
  rw [M.symm]
  exact hp
theorem geodesic_sub (p : Path M a b) (hp : p.Geodesic)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) : (p.sub i j hij hj).Geodesic :=
  (p.geodesic_dist_at hp hij hj).symm
def integral (p : Path M a b) (F : V → V → ℤ) : ℤ :=
  ∑ i ∈ Finset.range p.length, F (p.point i) (p.point (i+1))
theorem integral_nil (a : V) (F : V → V → ℤ) : (nil (M:=M) a).integral F = 0 := by
  simp [integral,nil]
theorem integral_append (p : Path M a b) (q : Path M b c) (F : V → V → ℤ) :
    (p.append q).integral F = p.integral F+q.integral F := by
  unfold integral
  rw [length_append,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [p.append_at_left q (by have := Finset.mem_range.mp hi; omega),
      p.append_at_left q (by have := Finset.mem_range.mp hi; omega)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [p.append_at_right q i,show p.length+i+1 = p.length+(i+1) by omega,p.append_at_right]
end Path
namespace Metric
variable {M}
theorem int_dist_sub_le (x y z : V) : |(M.dist x y : ℤ)-M.dist x z| ≤ M.dist y z := by
  have h₁ := M.triangle x y z
  have h₂ := M.triangle x z y
  rw [M.symm z y] at h₂
  rw [abs_le]
  constructor <;> omega
def tent (o : V) (R : ℕ) (x : V) : ℤ := max 0 ((R:ℤ)-M.dist o x)
theorem tent_nonneg (o : V) (R : ℕ) (x : V) : 0 ≤ M.tent o R x := le_max_left _ _
theorem tent_zero {o x : V} {R : ℕ} (h : R ≤ M.dist o x) : M.tent o R x = 0 := by
  unfold tent
  omega
theorem tent_lipschitz (o : V) (R : ℕ) (x y : V) :
    |M.tent o R x - M.tent o R y| ≤ M.dist x y := by
  have h := M.int_dist_sub_le o x y
  unfold tent
  rw [abs_le] at h ⊢
  omega
def form (o a : V) (R : ℕ) (x y : V) : ℤ :=
  (M.tent o R x+M.tent o R y)*((M.dist a y:ℤ)-M.dist a x)
theorem form_flip (o a : V) (R : ℕ) (x y : V) : M.form o a R y x = -M.form o a R x y := by
  unfold form
  ring
theorem form_self (o a x : V) (R : ℕ) : M.form o a R x x = 0 := by simp [form]
theorem form_zero {o a x y : V} {R : ℕ} (hx : R ≤ M.dist o x) (hy : R ≤ M.dist o y) :
    M.form o a R x y = 0 := by rw [form,M.tent_zero hx,M.tent_zero hy,zero_add,zero_mul]
theorem form_triangle_bound (o a x y z : V) (R : ℕ)
    (hxy : M.dist x y ≤ 1) (_hyz : M.dist y z ≤ 1) (hzx : M.dist z x ≤ 1) :
    |M.form o a R x y+M.form o a R y z+M.form o a R z x| ≤ 2 := by
  have hF₁ : |M.tent o R y-M.tent o R x| ≤ 1 :=
    (M.tent_lipschitz o R y x).trans (by rw [M.symm y x]; exact_mod_cast hxy)
  have hF₂ : |M.tent o R z-M.tent o R x| ≤ 1 :=
    (M.tent_lipschitz o R z x).trans (by exact_mod_cast hzx)
  have hG₁ : |(M.dist a y:ℤ)-M.dist a x| ≤ 1 :=
    (M.int_dist_sub_le a y x).trans (by rw [M.symm y x]; exact_mod_cast hxy)
  have hG₂ : |(M.dist a z:ℤ)-M.dist a x| ≤ 1 :=
    (M.int_dist_sub_le a z x).trans (by exact_mod_cast hzx)
  have he : M.form o a R x y+M.form o a R y z+M.form o a R z x =
      (M.tent o R y-M.tent o R x)*((M.dist a z:ℤ)-M.dist a x) -
      (M.tent o R z-M.tent o R x)*((M.dist a y:ℤ)-M.dist a x) := by unfold form; ring
  rw [he]
  calc
    _ ≤ |(M.tent o R y-M.tent o R x)*((M.dist a z:ℤ)-M.dist a x)| +
        |(M.tent o R z-M.tent o R x)*((M.dist a y:ℤ)-M.dist a x)| := abs_sub _ _
    _ ≤ 1*1+1*1 := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hF₁ hG₂ (abs_nonneg _) (by omega))
        (mul_le_mul hF₂ hG₁ (abs_nonneg _) (by omega))
    _ = 2 := by norm_num
end Metric
end Release075.Discrete
namespace Release075.Discrete
variable {V : Type} {M : Metric V}
namespace Path
variable {a b c d e f : V}
theorem dist_start_mem (p : Path M a b) {x : V} (hx : p.Mem x) : M.dist a x ≤ p.length := by
  obtain ⟨i,hi,rfl⟩ := hx
  have h := p.dist_at_le (Nat.zero_le i) hi
  rw [p.zero,Nat.sub_zero] at h
  omega
theorem dist_end_mem (p : Path M a b) {x : V} (hx : p.Mem x) : M.dist b x ≤ p.length := by
  exact p.reverse.dist_start_mem ((p.mem_reverse_iff x).mpr hx)
def SideNear (T : ℕ) (p : Path M a b) (q : Path M c d) (s : Path M e f) : Prop :=
  ∀ x, p.Mem x → ∃ y, (q.Mem y ∨ s.Mem y) ∧ M.dist x y ≤ T
theorem SideNear.reverse (T : ℕ) {p : Path M a b} {q : Path M c d} {s : Path M e f}
    (h : SideNear T p q s) : SideNear T p.reverse q s := by
  intro x hx
  exact h x ((p.mem_reverse_iff x).mp hx)
theorem SideNear.swap (T : ℕ) {p : Path M a b} {q : Path M c d} {s : Path M e f}
    (h : SideNear T p q s) : SideNear T p s q := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  exact ⟨y,hy.symm,hd⟩
theorem SideNear.reverse_left (T : ℕ) {p : Path M a b} {q : Path M c d} {s : Path M e f}
    (h : SideNear T p q s) : SideNear T p q.reverse s := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  exact ⟨y,hy.imp ((q.mem_reverse_iff y).mpr) id,hd⟩
theorem SideNear.reverse_right (T : ℕ) {p : Path M a b} {q : Path M c d} {s : Path M e f}
    (h : SideNear T p q s) : SideNear T p q s.reverse := by
  exact ((h.swap T).reverse_left T).swap T
def TriangleNear (T : ℕ) (p : Path M a b) (q : Path M b c) (s : Path M a c) : Prop :=
  SideNear T p q s ∧ SideNear T q s p ∧ SideNear T s p q
theorem synchronous_of_near {p : Path M a b} {s : Path M a c}
    (hp : p.Geodesic) (hs : s.Geodesic) {i j T : ℕ}
    (hi : i ≤ p.length) (hi' : i ≤ s.length) (hj : j ≤ s.length)
    (h : M.dist (p.point i) (s.point j) ≤ T) :
    M.dist (p.point i) (s.point i) ≤ 2*T := by
  have h₁ := M.triangle a (p.point i) (s.point j)
  have h₂ := M.triangle a (s.point j) (p.point i)
  rw [p.geodesic_start_dist hp hi,s.geodesic_start_dist hs hj] at h₁ h₂
  rw [M.symm (s.point j) (p.point i)] at h₂
  have h₃ := M.triangle (p.point i) (s.point j) (s.point i)
  by_cases hij : i ≤ j
  · rw [M.symm (s.point j) (s.point i),s.geodesic_dist_at hs hij hj] at h₃
    omega
  · rw [s.geodesic_dist_at hs (by omega : j ≤ i) hi'] at h₃
    omega
theorem synchronous {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic) {T i : ℕ}
    (hthin : SideNear T p q s) (hi : i ≤ (p.length+s.length-q.length)/2) :
    M.dist (p.point i) (s.point i) ≤ 4*T+2 := by
  have hA : p.length ≤ q.length+s.length := by
    have h := M.triangle a c b
    change p.length = M.dist a b at hp
    change q.length = M.dist b c at hq
    change s.length = M.dist a c at hs
    rw [M.symm c b] at h
    omega
  have hC : s.length ≤ p.length+q.length := by
    have h := M.triangle a b c
    change p.length = M.dist a b at hp
    change q.length = M.dist b c at hq
    change s.length = M.dist a c at hs
    omega
  have hB : q.length ≤ p.length+s.length := by
    have h := M.triangle b a c
    change p.length = M.dist a b at hp
    change q.length = M.dist b c at hq
    change s.length = M.dist a c at hs
    rw [M.symm b a] at h
    omega
  let α := (p.length+s.length-q.length)/2
  have hiA : i ≤ p.length := by omega
  have hiC : i ≤ s.length := by omega
  by_cases hsmall : α ≤ T
  · have h := M.triangle (p.point i) a (s.point i)
    rw [M.symm (p.point i) a,p.geodesic_start_dist hp hiA,
      s.geodesic_start_dist hs hiC] at h
    change i ≤ α at hi
    omega
  · let k := min i (α-(T+1))
    have hki : k ≤ i := min_le_left _ _
    have hkA : k ≤ p.length := hki.trans hiA
    have hkC : k ≤ s.length := hki.trans hiC
    obtain ⟨x,hx,hd⟩ := hthin (p.point k) ⟨k,hkA,rfl⟩
    have hnq : ¬ q.Mem x := by
      rintro ⟨j,hj,rfl⟩
      have h₁ := M.triangle a (p.point k) b
      have h₂ := M.triangle (p.point k) (q.point j) b
      have h₃ := M.triangle a (p.point k) c
      have h₄ := M.triangle (p.point k) (q.point j) c
      rw [p.geodesic_start_dist hp hkA] at h₁ h₃
      rw [M.symm (q.point j) b,q.geodesic_start_dist hq hj] at h₂
      rw [q.geodesic_end_dist hq hj] at h₄
      change p.length = M.dist a b at hp
      change s.length = M.dist a c at hs
      dsimp [k,α] at *
      omega
    obtain ⟨j,hj,hjx⟩ := hx.resolve_left hnq
    rw [←hjx] at hd
    have hsync := synchronous_of_near hp hs hkA hkC hj hd
    have h₁ := M.triangle (p.point i) (p.point k) (s.point i)
    have h₂ := M.triangle (p.point k) (s.point k) (s.point i)
    rw [M.symm (p.point i) (p.point k),p.geodesic_dist_at hp hki hiA] at h₁
    rw [s.geodesic_dist_at hs hki hiC] at h₂
    change i ≤ α at hi
    dsimp [k] at *
    omega
theorem integral_form_nonneg (p : Path M a b) (hp : p.Geodesic) (o : V) (T : ℕ) :
    0 ≤ p.integral (M.form o a T) := by
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Metric.form,p.geodesic_start_dist hp (by omega : i+1 ≤ p.length),
    p.geodesic_start_dist hp (by omega : i ≤ p.length)]
  have h₁ := M.tent_nonneg o T (p.point i)
  have h₂ := M.tent_nonneg o T (p.point (i+1))
  push_cast
  nlinarith
theorem integral_form_quadratic (p : Path M a b) (hp : p.Geodesic) {t T : ℕ}
    (ht : t ≤ p.length) (hend : T ≤ M.dist (p.point t) b) :
    ((T/2:ℕ):ℤ)^2 ≤ p.integral (M.form (p.point t) a T) := by
  let k := T/2
  have htk : t+k ≤ p.length := by
    rw [p.geodesic_end_dist hp ht] at hend
    dsimp [k]
    omega
  have hnneg : ∀ i ∈ Finset.range p.length,
      0 ≤ M.form (p.point t) a T (p.point i) (p.point (i+1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Metric.form,p.geodesic_start_dist hp (by omega : i+1 ≤ p.length),
      p.geodesic_start_dist hp (by omega : i ≤ p.length)]
    have h₁ := M.tent_nonneg (p.point t) T (p.point i)
    have h₂ := M.tent_nonneg (p.point t) T (p.point (i+1))
    push_cast
    nlinarith
  have hsub : Finset.Ico t (t+k) ⊆ Finset.range p.length := by
    intro i hi
    simp only [Finset.mem_Ico,Finset.mem_range] at *
    omega
  have hlarge : ∀ i ∈ Finset.Ico t (t+k),
      (k:ℤ) ≤ M.form (p.point t) a T (p.point i) (p.point (i+1)) := by
    intro i hi
    obtain ⟨hti,hit⟩ := Finset.mem_Ico.mp hi
    have hiA : i+1 ≤ p.length := by omega
    have hdi := p.geodesic_dist_at hp hti (by omega : i ≤ p.length)
    rw [Metric.form,p.geodesic_start_dist hp hiA,
      p.geodesic_start_dist hp (by omega : i ≤ p.length)]
    have h₁ : (k:ℤ) ≤ M.tent (p.point t) T (p.point i) := by
      rw [Metric.tent,hdi]
      dsimp [k] at *
      omega
    have h₂ := M.tent_nonneg (p.point t) T (p.point (i+1))
    push_cast
    nlinarith
  calc
    ((T/2:ℕ):ℤ)^2 = ∑ _i ∈ Finset.Ico t (t+k), (k:ℤ) := by
      simp [Nat.card_Ico,k,pow_two]
    _ ≤ ∑ i ∈ Finset.Ico t (t+k), M.form (p.point t) a T (p.point i) (p.point (i+1)) :=
      Finset.sum_le_sum hlarge
    _ ≤ p.integral (M.form (p.point t) a T) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnneg i hi)
theorem integral_form_zero (p : Path M a b) {o z : V} {T : ℕ}
    (hfar : ∀ x, p.Mem x → T ≤ M.dist o x) : p.integral (M.form o z T) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact M.form_zero (hfar _ ⟨i,by omega,rfl⟩) (hfar _ ⟨i+1,by omega,rfl⟩)
end Path
def CochainBound (M : Metric V) (B : ℕ) : Prop :=
  ∀ (o a x : V) (T : ℕ) (p : Path M x x),
    |p.integral (M.form o a T)| ≤ (B:ℤ)*p.length
def ShortBypass (M : Metric V) (T : ℕ) (o : V) (K : ℕ) : Prop :=
  ∃ (a b : V) (p : Path M a b) (q : Path M b a),
    p.Geodesic ∧ p.Mem o ∧ (∀ x, q.Mem x → T ≤ M.dist o x) ∧
      p.length+q.length ≤ K
theorem shortBypass_quadratic {B T K : ℕ} {o : V}
    (hB : CochainBound M B) (h : ShortBypass M T o K) :
    ((T/2:ℕ):ℤ)^2 ≤ (B:ℤ)*K := by
  obtain ⟨a,b,p,q,hp,⟨t,ht,rfl⟩,hfar,hK⟩ := h
  have h₁ := p.integral_form_quadratic hp ht (hfar b q.start_mem)
  have h₂ := hB (p.point t) a a T (p.append q)
  rw [p.integral_append,q.integral_form_zero hfar,add_zero] at h₂
  have h₃ := le_abs_self (p.integral (M.form (p.point t) a T))
  have hlen : ((p.append q).length:ℤ) ≤ K := by exact_mod_cast hK
  have hmul := mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg B : (0:ℤ) ≤ B)
  omega
end Release075.Discrete
end OAI
end
section
namespace OAI
namespace Release075.Discrete
variable {V : Type} {M : Metric V}
def GeodesicSpace (M : Metric V) : Prop := ∀ a b, ∃ p : Path M a b, p.Geodesic
noncomputable def shortPath (h : GeodesicSpace M) (a b : V) : Path M a b := (h a b).choose
theorem shortPath_geodesic (h : GeodesicSpace M) (a b : V) : (shortPath h a b).Geodesic :=
  (h a b).choose_spec
theorem shortPath_length (h : GeodesicSpace M) (a b : V) :
    (shortPath h a b).length = M.dist a b := shortPath_geodesic h a b
namespace Path
variable {a b c : V}
def Outside (p : Path M a b) (o : V) (T : ℕ) : Prop := ∀ x, p.Mem x → T ≤ M.dist o x
theorem Outside.append {p : Path M a b} {q : Path M b c} {o : V} {T : ℕ}
    (hp : p.Outside o T) (hq : q.Outside o T) : (p.append q).Outside o T := by
  intro x hx
  rcases (p.mem_append_iff q x).mp hx with hx | hx
  · exact hp x hx
  · exact hq x hx
theorem Outside.reverse {p : Path M a b} {o : V} {T : ℕ}
    (hp : p.Outside o T) : p.reverse.Outside o T := by
  intro x hx
  exact hp x ((p.mem_reverse_iff x).mp hx)
theorem Outside.sub {p : Path M a b} {o : V} {T i j : ℕ}
    (hp : p.Outside o T) (hij : i ≤ j) (hj : j ≤ p.length) :
    (p.sub i j hij hj).Outside o T := by
  intro x hx
  exact hp x (p.mem_sub hij hj hx)
theorem outside_of_start (p : Path M a b) {o : V} {T : ℕ}
    (h : T+p.length ≤ M.dist o a) : p.Outside o T := by
  intro x hx
  have h₁ := p.dist_start_mem hx
  have h₂ := M.triangle o x a
  rw [M.symm x a] at h₂
  omega
theorem outside_of_end (p : Path M a b) {o : V} {T : ℕ}
    (h : T+p.length ≤ M.dist o b) : p.Outside o T := by
  intro x hx
  have h₁ := p.dist_end_mem hx
  have h₂ := M.triangle o x b
  rw [M.symm x b] at h₂
  omega
theorem triangle_lengths {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic) :
    p.length ≤ q.length+s.length ∧ q.length ≤ p.length+s.length ∧
      s.length ≤ p.length+q.length := by
  have h₁ := M.triangle a c b
  have h₂ := M.triangle b a c
  have h₃ := M.triangle a b c
  rw [M.symm c b] at h₁
  rw [M.symm b a] at h₂
  change p.length = M.dist a b at hp
  change q.length = M.dist b c at hq
  change s.length = M.dist a c at hs
  omega
theorem shortBypass_arm (hgeo : GeodesicSpace M)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    {T R t : ℕ} (hR : 4*T+2 ≤ R) (ht : t ≤ p.length)
    (hthin : SideNear T p q s)
    (hfar : ∀ x, q.Mem x ∨ s.Mem x → T ≤ M.dist (p.point t) x)
    (harm : t+4*R < (p.length+s.length-q.length)/2) :
    ShortBypass M T (p.point t) (10*R) := by
  obtain ⟨hA,hB,hC⟩ := triangle_lengths hp hq hs
  let l := t-2*R
  let u := t+2*R
  have hlu : l ≤ u := by dsimp [l,u]; omega
  have huα : u ≤ (p.length+s.length-q.length)/2 := by dsimp [u]; omega
  have hlα : l ≤ (p.length+s.length-q.length)/2 := hlu.trans huα
  have huA : u ≤ p.length := by omega
  have huC : u ≤ s.length := by omega
  have hlt : l ≤ t := Nat.sub_le _ _
  have htu : t ≤ u := by dsimp [u]; omega
  let A := p.sub l u hlu huA
  let S := s.sub l u hlu huC
  let U := shortPath hgeo (p.point u) (s.point u)
  let L := shortPath hgeo (s.point l) (p.point l)
  have hU : U.length ≤ R := by
    rw [show U.length = M.dist (p.point u) (s.point u) from shortPath_length hgeo _ _]
    exact (synchronous hp hq hs hthin huα).trans hR
  have hL : L.length ≤ R := by
    rw [show L.length = M.dist (s.point l) (p.point l) from shortPath_length hgeo _ _,M.symm]
    exact (synchronous hp hq hs hthin hlα).trans hR
  have outU : U.Outside (p.point t) T := by
    apply U.outside_of_start
    rw [p.geodesic_dist_at hp htu huA]
    dsimp [u]
    omega
  have outL : L.Outside (p.point t) T := by
    apply L.outside_of_end
    by_cases hl : l = 0
    · have hL0 : L.length = 0 := by
        change (shortPath hgeo (s.point l) (p.point l)).length = 0
        rw [shortPath_length,hl,p.zero,s.zero,M.self]
      have h := hfar a (Or.inr s.start_mem)
      simpa only [hL0,Nat.add_zero,hl,p.zero] using h
    · rw [M.symm (p.point t) (p.point l),p.geodesic_dist_at hp hlt ht]
      dsimp [l] at *
      omega
  have outS : S.reverse.Outside (p.point t) T := by
    apply Outside.reverse
    exact (show s.Outside (p.point t) T from fun x hx => hfar x (Or.inr hx)).sub hlu huC
  refine ⟨p.point l,p.point u,A,(U.append S.reverse).append L,
    p.geodesic_sub hp hlu huA,?_,(outU.append outS).append outL,?_⟩
  · refine ⟨t-l,?_,?_⟩
    · change t-l ≤ u-l
      omega
    · rw [show A.point (t-l) = p.point (l+(t-l)) from p.sub_at hlu huA (by omega)]
      rw [Nat.add_sub_of_le hlt]
  · change (u-l)+(U.length+(u-l)+L.length) ≤ 10*R
    dsimp [u,l]
    omega
theorem shortBypass_center (hgeo : GeodesicSpace M)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    {T R t : ℕ} (hR : 4*T+2 ≤ R) (ht : t ≤ p.length)
    (hthin : TriangleNear T p q s)
    (hfar : ∀ x, q.Mem x ∨ s.Mem x → T ≤ M.dist (p.point t) x)
    (hcenter₁ : (p.length+s.length-q.length)/2 ≤ t+4*R)
    (hcenter₂ : (p.length+q.length-s.length)/2 ≤ p.length-t+4*R) :
    ShortBypass M T (p.point t) (60*R) := by
  obtain ⟨hA,hB,hC⟩ := triangle_lengths hp hq hs
  let α := (p.length+s.length-q.length)/2
  let β := (p.length+q.length-s.length)/2
  let γ := (q.length+s.length-p.length)/2
  have hcoords : α+β ≤ p.length ∧ p.length ≤ α+β+1 ∧
      β+γ ≤ q.length ∧ q.length ≤ β+γ+1 ∧
      α+γ ≤ s.length ∧ s.length ≤ α+γ+1 := by
    dsimp [α,β,γ]
    omega
  change α ≤ t+4*R at hcenter₁
  change β ≤ p.length-t+4*R at hcenter₂
  let x := α-8*R
  let y := β-8*R
  let z := γ-8*R
  have hxα : x ≤ α := Nat.sub_le _ _
  have hyβ : y ≤ β := Nat.sub_le _ _
  have hzγ : z ≤ γ := Nat.sub_le _ _
  have hxt : x ≤ t := by dsimp [x]; omega
  have hty : t ≤ p.length-y := by dsimp [y]; omega
  have hxp : x ≤ p.length-y := hxt.trans hty
  have hyp : p.length-y ≤ p.length := Nat.sub_le _ _
  have hyq : y ≤ q.length-z := by omega
  have hzq : q.length-z ≤ q.length := Nat.sub_le _ _
  have hxs : x ≤ s.length-z := by omega
  have hzs : s.length-z ≤ s.length := Nat.sub_le _ _
  let P := p.sub x (p.length-y) hxp hyp
  let Q := q.sub y (q.length-z) hyq hzq
  let S := s.sub x (s.length-z) hxs hzs
  let X := shortPath hgeo (s.point x) (p.point x)
  let Y := shortPath hgeo (p.point (p.length-y)) (q.point y)
  let Z := shortPath hgeo (q.point (q.length-z)) (s.point (s.length-z))
  have hX : X.length ≤ R := by
    rw [show X.length = M.dist (s.point x) (p.point x) from shortPath_length hgeo _ _,M.symm]
    exact (synchronous hp hq hs hthin.1 hxα).trans hR
  have hY : Y.length ≤ R := by
    have hn : SideNear T p.reverse s q := (hthin.1.reverse T).swap T
    have hd := synchronous (p.geodesic_reverse hp) hs hq hn hyβ
    change M.dist (p.point (p.length-y)) (q.point y) ≤ 4*T+2 at hd
    rw [show Y.length = M.dist (p.point (p.length-y)) (q.point y) from shortPath_length hgeo _ _]
    exact hd.trans hR
  have hZ : Z.length ≤ R := by
    have hn : SideNear T q.reverse p.reverse s.reverse :=
      (((hthin.2.1.swap T).reverse_left T).reverse_right T).reverse T
    have hd := synchronous (q.geodesic_reverse hq) (p.geodesic_reverse hp)
      (s.geodesic_reverse hs) hn hzγ
    change M.dist (q.point (q.length-z)) (s.point (s.length-z)) ≤ 4*T+2 at hd
    rw [show Z.length = M.dist (q.point (q.length-z)) (s.point (s.length-z))
      from shortPath_length hgeo _ _]
    exact hd.trans hR
  have outX : X.Outside (p.point t) T := by
    apply X.outside_of_end
    by_cases hx : x = 0
    · have hl : X.length = 0 := by
        change (shortPath hgeo (s.point x) (p.point x)).length = 0
        rw [shortPath_length,hx,p.zero,s.zero,M.self]
      have hf := hfar a (Or.inr s.start_mem)
      simpa only [hl,Nat.add_zero,hx,p.zero] using hf
    · rw [M.symm (p.point t) (p.point x),p.geodesic_dist_at hp hxt ht]
      dsimp [x] at *
      omega
  have outY : Y.Outside (p.point t) T := by
    apply Y.outside_of_start
    by_cases hy : y = 0
    · have hl : Y.length = 0 := by
        change (shortPath hgeo (p.point (p.length-y)) (q.point y)).length = 0
        rw [shortPath_length,hy,Nat.sub_zero,p.last,q.zero,M.self]
      have hf := hfar b (Or.inl q.start_mem)
      simpa only [hl,Nat.add_zero,hy,Nat.sub_zero,p.last] using hf
    · rw [p.geodesic_dist_at hp hty hyp]
      dsimp [y] at *
      omega
  have outZ : Z.Outside (p.point t) T := by
    apply Z.outside_of_start
    by_cases hz : z = 0
    · have hl : Z.length = 0 := by
        change (shortPath hgeo (q.point (q.length-z)) (s.point (s.length-z))).length = 0
        simp only [shortPath_length,hz,Nat.sub_zero,q.last,s.last,M.self]
      have hf := hfar c (Or.inl q.end_mem)
      simpa only [hl,Nat.add_zero,hz,Nat.sub_zero,q.last] using hf
    · have ha := M.triangle a (p.point t) c
      rw [p.geodesic_start_dist hp ht] at ha
      have hc := M.triangle (p.point t) (q.point (q.length-z)) c
      rw [q.geodesic_end_dist hq hzq] at hc
      have hzz : z ≤ q.length := by omega
      rw [Nat.sub_sub_self hzz] at hc
      change s.length = M.dist a c at hs
      dsimp [z] at *
      omega
  have outQ : Q.Outside (p.point t) T :=
    (show q.Outside (p.point t) T from fun v hv => hfar v (Or.inl hv)).sub hyq hzq
  have outS : S.reverse.Outside (p.point t) T :=
    ((show s.Outside (p.point t) T from fun v hv => hfar v (Or.inr hv)).sub hxs hzs).reverse
  refine ⟨p.point x,p.point (p.length-y),P,(((Y.append Q).append Z).append S.reverse).append X,
    p.geodesic_sub hp hxp hyp,?_,(((outY.append outQ).append outZ).append outS).append outX,?_⟩
  · refine ⟨t-x,?_,?_⟩
    · change t-x ≤ p.length-y-x
      omega
    · rw [show P.point (t-x) = p.point (x+(t-x)) from p.sub_at hxp hyp (by omega)]
      rw [Nat.add_sub_of_le hxt]
  · change (p.length-y-x)+(Y.length+(q.length-z-y)+Z.length+(s.length-z-x)+X.length) ≤ 60*R
    dsimp [x,y,z] at *
    omega
theorem shortBypass_triangle (hgeo : GeodesicSpace M)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    {T : ℕ} (hthin : TriangleNear T p q s) {o : V} (ho : p.Mem o)
    (hfar : ∀ x, q.Mem x ∨ s.Mem x → T ≤ M.dist o x) :
    ShortBypass M T o (1000*(T+1)) := by
  obtain ⟨t,ht,rfl⟩ := ho
  let R := 4*T+4
  have hR : 4*T+2 ≤ R := by dsimp [R]; omega
  have enlarge {K : ℕ} (hK : K ≤ 1000*(T+1))
      (h : ShortBypass M T (p.point t) K) : ShortBypass M T (p.point t) (1000*(T+1)) := by
    obtain ⟨a,b,A,Q,hA,ho,hfar,hlen⟩ := h
    exact ⟨a,b,A,Q,hA,ho,hfar,hlen.trans hK⟩
  by_cases hleft : t+4*R < (p.length+s.length-q.length)/2
  · apply enlarge (K:=10*R) (by dsimp [R]; omega)
    exact shortBypass_arm hgeo hp hq hs hR ht hthin.1 hfar hleft
  by_cases hright : p.length-t+4*R < (p.length+q.length-s.length)/2
  · have hn : SideNear T p.reverse s q := (hthin.1.reverse T).swap T
    have hr := shortBypass_arm hgeo (p.geodesic_reverse hp) hs hq hR
      (t:=p.length-t) (Nat.sub_le _ _) hn
      (fun x hx => by
        change T ≤ M.dist (p.point (p.length-(p.length-t))) x
        rw [Nat.sub_sub_self ht]
        exact hfar x hx.symm) hright
    change ShortBypass M T (p.point (p.length-(p.length-t))) (10*R) at hr
    rw [Nat.sub_sub_self ht] at hr
    exact enlarge (by dsimp [R]; omega) hr
  · apply enlarge (K:=60*R) (by dsimp [R]; omega)
    exact shortBypass_center hgeo hp hq hs hR ht hthin hfar (by omega) (by omega)
end Path
theorem quadratic_bound {B T : ℕ}
    (h : ((T/2:ℕ):ℤ)^2 ≤ (B:ℤ)*(1000*(T+1))) : T ≤ 10000*(B+1) := by
  by_contra hn
  let k := T/2
  have hk : T ≤ 2*k+1 := by dsimp [k]; omega
  have hkT : k ≤ T := Nat.div_le_self _ _
  have hT : (8000:ℤ)*B+10000 ≤ T := by omega
  have hm := mul_nonneg (sub_nonneg.mpr hT) (show (0:ℤ) ≤ (T:ℤ)+1 by omega)
  have hs : (T:ℤ)^2 ≤ (2*(k:ℤ)+1)^2 := by
    apply sq_le_sq₀ (by positivity) (by positivity) |>.mpr
    exact_mod_cast hk
  change (k:ℤ)^2 ≤ (B:ℤ)*(1000*(T+1)) at h
  have hkt : (k:ℤ) ≤ T := by exact_mod_cast hkT
  nlinarith
namespace Path
variable {a b c : V}
theorem SideNear.mono {T U : ℕ} {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (h : SideNear T p q s) (hTU : T ≤ U) : SideNear U p q s := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  exact ⟨y,hy,hd.trans hTU⟩
theorem sideNear_shrink (hgeo : GeodesicSpace M) {B T : ℕ}
    (hB : CochainBound M B) (hlarge : 10000*(B+1) < T)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    (hthin : TriangleNear T p q s) : SideNear (T-1) p q s := by
  classical
  intro o ho
  by_contra hn
  have hfar : ∀ x, q.Mem x ∨ s.Mem x → T ≤ M.dist o x := by
    intro x hx
    have hnot : ¬ M.dist o x ≤ T-1 := fun h => hn ⟨x,hx,h⟩
    omega
  have hb := shortBypass_triangle hgeo hp hq hs hthin ho hfar
  have hh := quadratic_bound (shortBypass_quadratic hB hb)
  omega
theorem triangleNear_shrink (hgeo : GeodesicSpace M) {B T : ℕ}
    (hB : CochainBound M B) (hlarge : 10000*(B+1) < T)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    (hthin : TriangleNear T p q s) : TriangleNear (T-1) p q s := by
  refine ⟨sideNear_shrink hgeo hB hlarge hp hq hs hthin,?_,?_⟩
  · have hn : TriangleNear T q s.reverse p.reverse :=
      ⟨(hthin.2.1.reverse_left T).reverse_right T,
        (hthin.2.2.reverse T).reverse_left T,
        (hthin.1.reverse T).reverse_right T⟩
    have hh := sideNear_shrink hgeo hB hlarge hq (s.geodesic_reverse hs)
      (p.geodesic_reverse hp) hn
    intro x hx
    obtain ⟨y,hy,hd⟩ := hh x hx
    exact ⟨y,hy.imp ((s.mem_reverse_iff y).mp) ((p.mem_reverse_iff y).mp),hd⟩
  · have hn : TriangleNear T s q.reverse p :=
      ⟨(hthin.2.2.swap T).reverse_left T,
        (hthin.2.1.swap T).reverse T,
        (hthin.1.swap T).reverse_right T⟩
    have hh := sideNear_shrink hgeo hB hlarge hs (q.geodesic_reverse hq) hp hn
    intro x hx
    obtain ⟨y,hy,hd⟩ := hh x hx
    exact ⟨y,(hy.imp ((q.mem_reverse_iff y).mp) id).symm,hd⟩
theorem triangleNear_of_cochainBound (hgeo : GeodesicSpace M) {B : ℕ}
    (hB : CochainBound M B) {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic) :
    TriangleNear (10000*(B+1)) p q s := by
  classical
  have hex : ∃ T, TriangleNear T p q s := by
    refine ⟨p.length+q.length+s.length,?_,?_,?_⟩
    · intro x hx
      refine ⟨a,Or.inr s.start_mem,?_⟩
      rw [M.symm]
      exact (p.dist_start_mem hx).trans (by omega)
    · intro x hx
      refine ⟨b,Or.inr p.end_mem,?_⟩
      rw [M.symm]
      exact (q.dist_start_mem hx).trans (by omega)
    · intro x hx
      refine ⟨a,Or.inl p.start_mem,?_⟩
      rw [M.symm]
      exact (s.dist_start_mem hx).trans (by omega)
  let T := Nat.find hex
  have hthin : TriangleNear T p q s := Nat.find_spec hex
  have hT : T ≤ 10000*(B+1) := by
    by_contra hn
    have hshrink := triangleNear_shrink hgeo hB (by omega : 10000*(B+1) < T) hp hq hs hthin
    have hf := Nat.find_min' hex hshrink
    change T ≤ T-1 at hf
    omega
  exact ⟨hthin.1.mono hT,by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hthin.2.1 x hx
    exact ⟨y,hy,hd.trans hT⟩,by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hthin.2.2 x hx
    exact ⟨y,hy,hd.trans hT⟩⟩
end Path
end Release075.Discrete
end OAI
end
section
namespace OAI
namespace Release075.Discrete
variable {V : Type} (X : SimpleGraph V) (hX : X.Connected)
noncomputable def graphMetric : Metric V where
  dist := X.dist
  self _ := X.dist_self
  symm _ _ := X.dist_comm
  triangle _ _ _ := hX.dist_triangle
noncomputable def walkPath {a b : V} (p : X.Walk a b) : Path (graphMetric X hX) a b where
  length := p.length
  point := p.getVert
  zero := p.getVert_zero
  stable _ h := p.getVert_of_length_le h
  step _ h := by
    change X.dist _ _ ≤ 1
    exact (X.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ h)).le
theorem walkPath_mem {a b x : V} (p : X.Walk a b) :
    (walkPath X hX p).Mem x ↔ x ∈ p.support := by
  classical
  constructor
  · rintro ⟨i,_,rfl⟩
    exact p.getVert_mem_support i
  · intro hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i,by change i ≤ p.length; rw [p.length_support] at hi; omega,?_⟩
    exact (p.getVert_eq_support_getElem (by rw [p.length_support] at hi; omega)).trans he
theorem graphMetric_geodesicSpace : GeodesicSpace (graphMetric X hX) := by
  intro a b
  obtain ⟨p,hp⟩ := hX.exists_walk_length_eq_dist a b
  exact ⟨walkPath X hX p,hp⟩
end Release075.Discrete

end OAI

end

open SimpleGraph OAI.Release075
open scoped Classical

namespace OAIBridge
variable {V : Type} {X : SimpleGraph V}

theorem geo_vert (hc : X.Connected) {a b : V} (p : X.Walk a b) (hp : p.length = X.dist a b)
    {t : ℕ} (ht : t ≤ p.length) :
    X.dist a (p.getVert t) = t ∧ X.dist (p.getVert t) b = p.length - t := by
  have h1 := dist_le (p.take t)
  have h2 := dist_le (p.drop t)
  rw [Walk.take_length, inf_eq_left.mpr ht] at h1
  rw [Walk.drop_length] at h2
  have h3 := hc.dist_triangle (u := a) (v := p.getVert t) (w := b)
  omega

theorem on_geo (hc : X.Connected) {x z a : V} (r : X.Walk x z) (hr : r.length = X.dist x z)
    (ha : a ∈ r.support) : X.dist x a + X.dist a z = X.dist x z := by
  have h1 := dist_le (r.takeUntil a ha)
  have h2 := dist_le (r.dropUntil a ha)
  have h3 : (r.takeUntil a ha).length + (r.dropUntil a ha).length = r.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have h4 := hc.dist_triangle (u := x) (v := a) (w := z)
  omega

theorem lower_geo (hc : X.Connected) {x z a : V} (r : X.Walk x z) (hr : r.length = X.dist x z)
    (ha : a ∈ r.support) (w : V) :
    X.dist w x + X.dist w z ≤ X.dist x z + 2 * X.dist w a := by
  have h1 := on_geo hc r hr ha
  have h2 := hc.dist_triangle (u := w) (v := a) (w := x)
  have h3 := hc.dist_triangle (u := w) (v := a) (w := z)
  have e1 : X.dist w a = X.dist a w := dist_comm
  have e2 : X.dist a x = X.dist x a := dist_comm
  omega

theorem near_point (hc : X.Connected) (δ : ℕ)
    {w x z : V} (p : X.Walk w x) (q : X.Walk w z) (r : X.Walk x z)
    (hp : p.length = X.dist w x) (hq : q.length = X.dist w z) (_hr : r.length = X.dist x z)
    (hthin : ∀ a ∈ p.support, ∃ b, (b ∈ r.support ∨ b ∈ q.support) ∧ X.dist a b ≤ δ) :
    ∃ b ∈ r.support, 2 * X.dist w b + X.dist x z ≤ X.dist w x + X.dist w z + 4 * δ + 2 := by
  classical
  let Q : ℕ → Prop := fun t => ∃ a ∈ q.support, X.dist (p.getVert t) a ≤ δ
  have hQ0 : Q 0 := ⟨w, q.start_mem_support, by simp [Walk.getVert_zero]⟩
  set t0 := Nat.findGreatest Q p.length with ht0
  have ht0le : t0 ≤ p.length := Nat.findGreatest_le _
  have hQt0 : Q t0 := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  obtain ⟨a, haq, had⟩ := hQt0
  obtain ⟨g1, g2⟩ := geo_vert hc p hp ht0le
  have ha1 := on_geo hc q hq haq
  have c1 := hc.dist_triangle (u := p.getVert t0) (v := a) (w := w)
  have c2 := hc.dist_triangle (u := w) (v := a) (w := p.getVert t0)
  have c3 := hc.dist_triangle (u := x) (v := p.getVert t0) (w := a)
  have c4 := hc.dist_triangle (u := x) (v := a) (w := z)
  have e1 : X.dist (p.getVert t0) w = X.dist w (p.getVert t0) := dist_comm
  have e2 : X.dist (p.getVert t0) x = X.dist x (p.getVert t0) := dist_comm
  have e3 : X.dist (p.getVert t0) a = X.dist a (p.getVert t0) := dist_comm
  have e4 : X.dist x a = X.dist a x := dist_comm
  have e5 : X.dist (p.getVert t0) x = p.length - t0 := g2
  by_cases hL : t0 = p.length
  · refine ⟨x, r.start_mem_support, ?_⟩
    have hx : p.getVert t0 = x := by rw [hL]; exact Walk.getVert_length p
    rw [hx] at had
    have d1 := hc.dist_triangle (u := w) (v := a) (w := x)
    have d2 := hc.dist_triangle (u := x) (v := a) (w := z)
    have e6 : X.dist x a = X.dist a x := dist_comm
    omega
  · have hlt : t0 < p.length := lt_of_le_of_ne ht0le hL
    have hnQ : ¬ Q (t0 + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt
    have hsupp : p.getVert (t0 + 1) ∈ p.support := p.getVert_mem_support _
    obtain ⟨b, hb, hdb⟩ := hthin _ hsupp
    rcases hb with hb | hb
    · obtain ⟨g1', g2'⟩ := geo_vert hc p hp (show t0 + 1 ≤ p.length from hlt)
      refine ⟨b, hb, ?_⟩
      have d1 := hc.dist_triangle (u := w) (v := p.getVert (t0 + 1)) (w := b)
      omega
    · exact absurd ⟨b, hb, hdb⟩ hnQ

theorem four_point (hc : X.Connected) (δ : ℕ)
    (thin : ∀ {x y z : V} (p : X.Walk x y) (q : X.Walk y z) (r : X.Walk z x),
      Geodesic X p → Geodesic X q → Geodesic X r →
      SideThin X δ p q r ∧ SideThin X δ q r p ∧ SideThin X δ r p q)
    (w x y z : V) :
    min ((X.dist w x : ℤ) + X.dist w y - X.dist x y) ((X.dist w y : ℤ) + X.dist w z - X.dist y z)
      ≤ ((X.dist w x : ℤ) + X.dist w z - X.dist x z) + 2 * (3 * δ + 1) := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w x
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist w z
  obtain ⟨r, hr⟩ := hc.exists_walk_length_eq_dist x z
  obtain ⟨s, hs⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨u, hu⟩ := hc.exists_walk_length_eq_dist y z
  have hqr : q.reverse.length = X.dist z w := by
    rw [Walk.length_reverse, hq, dist_comm]
  have hrr : r.reverse.length = X.dist z x := by
    rw [Walk.length_reverse, hr, dist_comm]
  have T1 := (thin p r q.reverse hp hr hqr).1
  obtain ⟨b, hb, hbd⟩ := near_point hc δ p q r hp hq hr (by
    intro a ha
    obtain ⟨b, hb, hd⟩ := T1 a ha
    refine ⟨b, ?_, hd⟩
    rcases hb with hb | hb
    · exact Or.inl hb
    · right
      rw [Walk.support_reverse, List.mem_reverse] at hb
      exact hb)
  have T2 := (thin s u r.reverse hs hu hrr).2.2
  have hbr : b ∈ r.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]; exact hb
  obtain ⟨c, hc', hcd⟩ := T2 b hbr
  have tri := hc.dist_triangle (u := w) (v := b) (w := c)
  rcases hc' with hc' | hc'
  · have := lower_geo hc s hs hc' w
    omega
  · have := lower_geo hc u hu hc' w
    omega

end OAIBridge

open SimpleGraph OAI.Release075
open scoped Classical

namespace OAIBridge
variable {G : Type} [Group G] {S : Set G}

theorem adj_iff (S : Set G) (a b : G) :
    (mulCayley S).Adj a b ↔ a ≠ b ∧ (a⁻¹ * b ∈ S ∨ b⁻¹ * a ∈ S) := by
  rw [mulCayley_adj']
  constructor
  · rintro ⟨h, g, hg, h2 | h2⟩
    · refine ⟨h, Or.inl ?_⟩
      have : a⁻¹ * b = g := by rw [← h2]; group
      rwa [this]
    · refine ⟨h, Or.inr ?_⟩
      have : b⁻¹ * a = g := by rw [h2]; group
      rwa [this]
  · rintro ⟨h, h2 | h2⟩
    · exact ⟨h, a⁻¹ * b, h2, Or.inl (by group)⟩
    · exact ⟨h, b⁻¹ * a, h2, Or.inr (by group)⟩

theorem walk_mem_closure (S : Set G) {a b : G} (p : (mulCayley S).Walk a b) :
    a⁻¹ * b ∈ Subgroup.closure S := by
  induction p with
  | nil => simp
  | @cons a a' b hadj p ih =>
    have h1 : a⁻¹ * a' ∈ Subgroup.closure S := by
      rcases ((adj_iff S a a').1 hadj).2 with h | h
      · exact Subgroup.subset_closure h
      · have := Subgroup.inv_mem _ (Subgroup.subset_closure h)
        simpa using this
    have := Subgroup.mul_mem _ h1 ih
    simpa [mul_assoc] using this

theorem closure_top (hc : (mulCayley S).Connected) : Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p⟩ := hc.preconnected 1 x
  simpa using walk_mem_closure S p

section
variable (hS : S.Finite)

noncomputable def eqv (hS : S.Finite) : S ≃ Fin (Nat.card S) :=
  haveI := hS.to_subtype
  Finite.equivFin S

noncomputable def gens (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) :
    Group.Generators G (Fin (Nat.card S)) :=
  (Group.Generators.ofSet hcl).reindex (eqv hS).symm

theorem gens_val (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) (i : Fin (Nat.card S)) :
    (gens hS hcl).val i = ((eqv hS).symm i).1 := rfl

theorem gens_val_mem (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) (i : Fin (Nat.card S)) :
    (gens hS hcl).val i ∈ S := ((eqv hS).symm i).2

theorem gens_exists (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) {g : G} (hg : g ∈ S) :
    ∃ i, (gens hS hcl).val i = g :=
  ⟨eqv hS ⟨g, hg⟩, by rw [gens_val, Equiv.symm_apply_apply]⟩

theorem walk_word (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) {a b : G}
    (p : (mulCayley S).Walk a b) :
    ∃ l : List (Fin (Nat.card S) × Bool), l.length = p.length ∧
      (gens hS hcl).wordProd l = a⁻¹ * b := by
  induction p with
  | nil => exact ⟨[], rfl, by rw [Group.Generators.wordProd_nil, inv_mul_cancel]⟩
  | @cons a a' b hadj p ih =>
    obtain ⟨l, hl, hw⟩ := ih
    rcases ((adj_iff S a a').1 hadj).2 with h | h
    · obtain ⟨i, hi⟩ := gens_exists hS hcl h
      refine ⟨(i, true) :: l, by rw [List.length_cons, Walk.length_cons, hl], ?_⟩
      rw [Group.Generators.wordProd_cons, hw, hi]
      simp only [cond_true]
      group
    · obtain ⟨i, hi⟩ := gens_exists hS hcl h
      refine ⟨(i, false) :: l, by rw [List.length_cons, Walk.length_cons, hl], ?_⟩
      rw [Group.Generators.wordProd_cons, hw]
      simp only [Bool.cond_false, hi]
      group

theorem word_dist (hS : S.Finite) (hcl : Subgroup.closure S = ⊤)
    (hc : (mulCayley S).Connected) (l : List (Fin (Nat.card S) × Bool)) (a : G) :
    (mulCayley S).dist a (a * (gens hS hcl).wordProd l) ≤ l.length := by
  induction l generalizing a with
  | nil =>
    rw [Group.Generators.wordProd_nil, mul_one, SimpleGraph.dist_self]
    exact Nat.zero_le _
  | cons e l ih =>
    obtain ⟨i, b⟩ := e
    have h1 : (mulCayley S).dist a (a * cond b ((gens hS hcl).val i) ((gens hS hcl).val i)⁻¹) ≤ 1 := by
      have hmem := gens_val_mem hS hcl i
      by_cases hz : a * cond b ((gens hS hcl).val i) ((gens hS hcl).val i)⁻¹ = a
      · rw [hz]; simp
      · apply le_of_eq
        apply SimpleGraph.dist_eq_one_iff_adj.2
        rw [adj_iff]
        refine ⟨fun h => hz h.symm, ?_⟩
        cases b
        · right; simpa using hmem
        · left; simpa using hmem
    have h2 := ih (a * cond b ((gens hS hcl).val i) ((gens hS hcl).val i)⁻¹)
    have h3 := hc.dist_triangle (u := a) (v := a * cond b ((gens hS hcl).val i) ((gens hS hcl).val i)⁻¹)
      (w := a * (gens hS hcl).wordProd ((i, b) :: l))
    rw [Group.Generators.wordProd_cons]
    simp only [List.length_cons]
    rw [← mul_assoc]
    rw [Group.Generators.wordProd_cons] at h3
    rw [← mul_assoc] at h3
    omega

theorem dist_eq_wordLength (hS : S.Finite) (hcl : Subgroup.closure S = ⊤)
    (hc : (mulCayley S).Connected) (a b : G) :
    (mulCayley S).dist a b = (gens hS hcl).wordLength (a⁻¹ * b) := by
  apply le_antisymm
  · obtain ⟨l, hl, hw⟩ := ((gens hS hcl).wordLength_le_iff (a⁻¹ * b)).1 le_rfl
    have h := word_dist hS hcl hc l a
    rw [hw, mul_inv_cancel_left] at h
    exact h.trans hl
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
    obtain ⟨l, hl, hw⟩ := walk_word hS hcl p
    exact ((gens hS hcl).wordLength_le_iff (a⁻¹ * b)).2 ⟨l, by rw [hl, hp], hw⟩

theorem hyper_of_word (h : WordHyperbolic G) : Group.IsHyperbolic G := by
  obtain ⟨S, hS, hc, δ, hthin⟩ := h
  have hcl := closure_top hc
  refine ⟨⟨Nat.card S, gens hS hcl, (3 * δ + 1 : ℕ), ?_⟩⟩
  intro w x y z
  have hd : ∀ a b : G, @dist G (gens hS hcl).normedGroup.toPseudoMetricSpace.toDist a b
      = ((mulCayley S).dist a b : ℝ) := by
    intro a b
    rw [dist_eq_wordLength hS hcl hc]
    rfl
  have fp := four_point hc δ (fun p q r hp hq hr => hthin _ _ _ p q r hp hq hr) w x y z
  simp only [Metric.gromovProduct_eq, hd]
  have fp' : min (((mulCayley S).dist w x : ℝ) + (mulCayley S).dist w y - (mulCayley S).dist x y)
      (((mulCayley S).dist w y : ℝ) + (mulCayley S).dist w z - (mulCayley S).dist y z)
      ≤ (((mulCayley S).dist w x : ℝ) + (mulCayley S).dist w z - (mulCayley S).dist x z)
        + 2 * ((3 * δ + 1 : ℕ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 fp
    push_cast at this ⊢
    exact this
  rw [min_div_div_right (by norm_num)]
  linarith

end

end OAIBridge

section PathHelpers

open OAI.Release075.Discrete

variable {V : Type} {M : Metric V}

def _root_.OAI.Release075.Discrete.Path.castEnds {a b c d : V} (p : Path M a b) (ha : a = c)
    (hb : b = d) : Path M c d where
  length := p.length
  point := p.point
  zero := p.zero.trans ha
  stable i hi := (p.stable i hi).trans hb
  step := p.step

@[simp] theorem _root_.OAI.Release075.Discrete.Path.castEnds_length {a b c d : V} (p : Path M a b)
    (ha : a = c) (hb : b = d) : (p.castEnds ha hb).length = p.length := rfl

@[simp] theorem _root_.OAI.Release075.Discrete.Path.castEnds_point {a b c d : V} (p : Path M a b)
    (ha : a = c) (hb : b = d) (k : ℕ) : (p.castEnds ha hb).point k = p.point k := rfl

@[simp] theorem _root_.OAI.Release075.Discrete.Path.castEnds_integral {a b c d : V} (p : Path M a b)
    (ha : a = c) (hb : b = d) (F : V → V → ℤ) :
    (p.castEnds ha hb).integral F = p.integral F := rfl

end PathHelpers

namespace FreeProdSC

open OAI.Release075.Discrete

section WordMetric

variable {A ι : Type} [Group A] (P : Group.Generators A ι)

noncomputable def wordMetric : Metric A where
  dist x y := P.wordLength (x⁻¹ * y)
  self x := by simp
  symm x y := by
    have h : (y⁻¹ * x) = (x⁻¹ * y)⁻¹ := by group
    rw [h, P.wordLength_inv]
  triangle x y z := by
    have h : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
    rw [h]
    exact P.wordLength_mul_le _ _

theorem wordMetric_dist (x y : A) : (wordMetric P).dist x y = P.wordLength (x⁻¹ * y) := rfl

noncomputable def wordPathOfList (x : A) (l : List (ι × Bool)) :
    Path (wordMetric P) x (x * P.wordProd l) where
  length := l.length
  point k := x * P.wordProd (l.take k)
  zero := by simp
  stable k hk := by rw [List.take_of_length_le hk]
  step k hk := by
    rw [wordMetric_dist, List.take_succ_eq_append_getElem hk, P.wordProd_append]
    have hmul : (x * P.wordProd (l.take k))⁻¹ * (x * (P.wordProd (l.take k) * P.wordProd [l[k]])) =
        P.wordProd [l[k]] := by group
    rw [hmul]
    exact P.wordLength_wordProd_le [l[k]]

theorem wordMetric_geodesicSpace : GeodesicSpace (wordMetric P) := by
  intro x y
  obtain ⟨l, hl, hprod⟩ := P.exists_isGeodesic (x⁻¹ * y)
  have hxy : x * P.wordProd l = y := by rw [hprod]; group
  refine ⟨(wordPathOfList P x l).castEnds rfl hxy, ?_⟩
  change l.length = P.wordLength (x⁻¹ * y)
  rw [← hprod, hl.eq]

noncomputable def geoWordPath (x y : A) : Path (wordMetric P) x y :=
  shortPath (wordMetric_geodesicSpace P) x y

theorem geoWordPath_length (x y : A) :
    (geoWordPath P x y).length = P.wordLength (x⁻¹ * y) :=
  shortPath_length (wordMetric_geodesicSpace P) x y

end WordMetric

section LipForm

variable {V : Type} {M : Metric V}

def lipForm (F G : V → ℤ) (x y : V) : ℤ :=
  (F x + F y) * (G y - G x)

theorem lipForm_flip (F G : V → ℤ) (x y : V) :
    lipForm F G y x = -lipForm F G x y := by
  unfold lipForm; ring

theorem lipForm_self (F G : V → ℤ) (x : V) :
    lipForm F G x x = 0 := by
  unfold lipForm; ring

theorem lipForm_triangle_bound (F G : V → ℤ)
    (hF : ∀ x y, |F x - F y| ≤ M.dist x y)
    (hG : ∀ x y, |G x - G y| ≤ M.dist x y)
    (x y z : V) :
    |lipForm F G x y + lipForm F G y z + lipForm F G z x| ≤
      2 * (M.dist x y : ℤ) * (M.dist y z : ℤ) := by
  have he : lipForm F G x y + lipForm F G y z + lipForm F G z x =
      (F y - F x) * (G z - G y) - (G y - G x) * (F z - F y) := by
    unfold lipForm; ring
  rw [he]
  have hFy : |F y - F x| ≤ M.dist x y := by
    rw [abs_sub_comm]; exact hF x y
  have hGy : |G y - G x| ≤ M.dist x y := by
    rw [abs_sub_comm]; exact hG x y
  have hFz : |F z - F y| ≤ M.dist y z := by
    rw [abs_sub_comm]; exact hF y z
  have hGz : |G z - G y| ≤ M.dist y z := by
    rw [abs_sub_comm]; exact hG y z
  calc
    |(F y - F x) * (G z - G y) - (G y - G x) * (F z - F y)|
      ≤ |(F y - F x) * (G z - G y)| + |(G y - G x) * (F z - F y)| := abs_sub _ _
    _ = |F y - F x| * |G z - G y| + |G y - G x| * |F z - F y| := by
        rw [abs_mul, abs_mul]
    _ ≤ (M.dist x y : ℤ) * (M.dist y z : ℤ) + (M.dist x y : ℤ) * (M.dist y z : ℤ) :=
        add_le_add
          (mul_le_mul hFy hGz (abs_nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul hGy hFz (abs_nonneg _) (Nat.cast_nonneg _))
    _ = 2 * (M.dist x y : ℤ) * (M.dist y z : ℤ) := by ring

theorem integral_reverse_lipForm (F G : V → ℤ) {a b : V} (p : Path M a b) :
    p.reverse.integral (lipForm F G) = -p.integral (lipForm F G) := by
  unfold Path.integral
  change ∑ i ∈ Finset.range p.length,
      lipForm F G (p.reverse.point i) (p.reverse.point (i + 1)) =
    -(∑ i ∈ Finset.range p.length, lipForm F G (p.point i) (p.point (i + 1)))
  rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < p.length := Finset.mem_range.mp hi
  have h1 : p.reverse.point (p.length - 1 - i) = p.point (i + 1) := by
    change p.point (p.length - (p.length - 1 - i)) = p.point (i + 1)
    congr 1; omega
  have h2 : p.reverse.point (p.length - 1 - i + 1) = p.point i := by
    change p.point (p.length - (p.length - 1 - i + 1)) = p.point i
    congr 1; omega
  rw [h1, h2, lipForm_flip]

theorem integral_loop_quad (F G : V → ℤ)
    (hF : ∀ x y, |F x - F y| ≤ M.dist x y)
    (hG : ∀ x y, |G x - G y| ≤ M.dist x y)
    {x : V} (p : Path M x x) :
    |p.integral (lipForm F G)| ≤ 2 * (p.length : ℤ) * (p.length : ℤ) := by
  have htel : p.integral (lipForm F G) =
      ∑ i ∈ Finset.range p.length,
        (lipForm F G x (p.point i) + lipForm F G (p.point i) (p.point (i + 1)) +
          lipForm F G (p.point (i + 1)) x) := by
    have hsum : (∑ i ∈ Finset.range p.length,
        (lipForm F G x (p.point i) + lipForm F G (p.point (i + 1)) x)) = 0 := by
      have hrewrite : ∀ i, lipForm F G x (p.point i) + lipForm F G (p.point (i + 1)) x =
          lipForm F G x (p.point i) - lipForm F G x (p.point (i + 1)) := by
        intro i; rw [lipForm_flip F G (p.point (i + 1)) x]; ring
      simp_rw [hrewrite]
      rw [Finset.sum_range_sub' (fun i => lipForm F G x (p.point i)) p.length,
          p.zero, p.last, sub_self]
    unfold Path.integral
    have hsplit : (∑ i ∈ Finset.range p.length,
        (lipForm F G x (p.point i) + lipForm F G (p.point i) (p.point (i + 1)) +
          lipForm F G (p.point (i + 1)) x)) =
        (∑ i ∈ Finset.range p.length, lipForm F G (p.point i) (p.point (i + 1))) +
        (∑ i ∈ Finset.range p.length,
          (lipForm F G x (p.point i) + lipForm F G (p.point (i + 1)) x)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hsplit, hsum, add_zero]
  rw [htel]
  calc
    |∑ i ∈ Finset.range p.length,
        (lipForm F G x (p.point i) + lipForm F G (p.point i) (p.point (i + 1)) +
          lipForm F G (p.point (i + 1)) x)|
      ≤ ∑ i ∈ Finset.range p.length,
          |lipForm F G x (p.point i) + lipForm F G (p.point i) (p.point (i + 1)) +
            lipForm F G (p.point (i + 1)) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range p.length, (2 * (p.length : ℤ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i < p.length := Finset.mem_range.mp hi
        have htri := lipForm_triangle_bound (M := M) F G hF hG x (p.point i) (p.point (i + 1))
        have hd1 : (M.dist x (p.point i) : ℤ) ≤ p.length := by
          have := p.dist_at_le (Nat.zero_le i) (by omega)
          rw [p.zero] at this
          exact_mod_cast (this.trans (by omega : i - 0 ≤ p.length))
        have hd2 : (M.dist (p.point i) (p.point (i + 1)) : ℤ) ≤ 1 := by
          exact_mod_cast p.step i hi'
        have hle : 2 * (M.dist x (p.point i) : ℤ) * (M.dist (p.point i) (p.point (i + 1)) : ℤ) ≤
            2 * (p.length : ℤ) * 1 := by
          apply mul_le_mul
          · linarith
          · exact hd2
          · exact Nat.cast_nonneg _
          · linarith [Nat.cast_nonneg (α := ℤ) p.length]
        linarith
    _ = 2 * (p.length : ℤ) * (p.length : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem integral_rotate {x : V} (p : Path M x x) {s : ℕ} (hs : s ≤ p.length) (F : V → V → ℤ) :
    ((p.sub s p.length hs le_rfl).append
      ((p.sub 0 s (Nat.zero_le s) hs).castEnds (p.zero.trans p.last.symm) rfl)).integral F =
      p.integral F := by
  have h1 : (p.sub s p.length hs le_rfl).integral F =
      ∑ i ∈ Finset.range (p.length - s), F (p.point (s + i)) (p.point (s + i + 1)) := by
    unfold Path.integral
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < p.length - s := Finset.mem_range.mp hi
    rw [p.sub_at hs le_rfl (by omega), p.sub_at hs le_rfl (by omega)]
    rw [Nat.add_assoc]
  have h2 : (p.sub 0 s (Nat.zero_le s) hs).integral F =
      ∑ i ∈ Finset.range s, F (p.point i) (p.point (i + 1)) := by
    unfold Path.integral
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < s := Finset.mem_range.mp hi
    rw [p.sub_at (Nat.zero_le s) hs (by omega), p.sub_at (Nat.zero_le s) hs (by omega)]
    simp
  rw [Path.integral_append, Path.castEnds_integral, h1, h2, add_comm]
  unfold Path.integral
  have hlen : p.length = s + (p.length - s) := by omega
  conv_rhs => rw [hlen, Finset.sum_range_add]

theorem integral_split_geodesic (F G : V → ℤ) {a b : V}
    (p1 : Path M a b) (p2 : Path M b a) (γ : Path M a b) :
    (p1.append p2).integral (lipForm F G) =
      (p1.append γ.reverse).integral (lipForm F G) + (γ.append p2).integral (lipForm F G) := by
  rw [Path.integral_append, Path.integral_append, Path.integral_append,
      integral_reverse_lipForm F G γ]
  ring

end LipForm

section HyperbolicLipBound

variable {A ι : Type} [Group A] (P : Group.Generators A ι)

theorem four_point_shortcut {δ : ℝ} (hP : P.IsHyperbolicWith δ) {t : ℕ}
    (ht : 2 * δ < (t : ℝ)) {x u y v : A}
    (huy : P.wordLength (u⁻¹ * y) ≤ t)
    (hyv : P.wordLength (y⁻¹ * v) ≤ t)
    (hux : P.wordLength (x⁻¹ * u) ≤ P.wordLength (x⁻¹ * y))
    (hvx : P.wordLength (x⁻¹ * v) ≤ P.wordLength (x⁻¹ * y)) :
    P.wordLength (u⁻¹ * v) < 2 * t := by
  have htri : P.wordLength (u⁻¹ * v) ≤ P.wordLength (u⁻¹ * y) + P.wordLength (y⁻¹ * v) := by
    have h : u⁻¹ * v = (u⁻¹ * y) * (y⁻¹ * v) := by group
    rw [h]; exact P.wordLength_mul_le _ _
  by_contra hge
  push Not at hge
  have h1 : P.wordLength (u⁻¹ * y) = t := by omega
  have h2 : P.wordLength (y⁻¹ * v) = t := by omega
  have h3 : P.wordLength (u⁻¹ * v) = 2 * t := by omega
  have hfp := hP y u x v
  let _ := P.normedGroup
  have hdist : ∀ a b : A, dist a b = (P.wordLength (a⁻¹ * b) : ℝ) := fun _ _ => rfl
  have hsymm : ∀ a b : A, P.wordLength (a⁻¹ * b) = P.wordLength (b⁻¹ * a) := fun a b =>
    (wordMetric P).symm a b
  simp only [Metric.gromovProduct_eq, hdist] at hfp
  rw [hsymm y u, hsymm y x, hsymm u x] at hfp
  rw [h1, h2, h3] at hfp
  have huxR : (P.wordLength (x⁻¹ * u) : ℝ) ≤ (P.wordLength (x⁻¹ * y) : ℝ) := by exact_mod_cast hux
  have hvxR : (P.wordLength (x⁻¹ * v) : ℝ) ≤ (P.wordLength (x⁻¹ * y) : ℝ) := by exact_mod_cast hvx
  have hmin1 : ((t : ℝ) / 2) ≤
      ((t : ℝ) + (P.wordLength (x⁻¹ * y) : ℝ) - (P.wordLength (x⁻¹ * u) : ℝ)) / 2 := by linarith
  have hmin2 : ((t : ℝ) / 2) ≤
      ((P.wordLength (x⁻¹ * y) : ℝ) + (t : ℝ) - (P.wordLength (x⁻¹ * v) : ℝ)) / 2 := by linarith
  have hmin : (t : ℝ) / 2 ≤
      min (((t : ℝ) + (P.wordLength (x⁻¹ * y) : ℝ) - (P.wordLength (x⁻¹ * u) : ℝ)) / 2)
          (((P.wordLength (x⁻¹ * y) : ℝ) + (t : ℝ) - (P.wordLength (x⁻¹ * v) : ℝ)) / 2) :=
    le_min hmin1 hmin2
  have hzero : ((t : ℝ) + (t : ℝ) - ((2 * t : ℕ) : ℝ)) / 2 = 0 := by push_cast; ring
  rw [hzero] at hfp
  linarith

theorem hyperbolic_lipForm_linear {δ : ℝ} (hP : P.IsHyperbolicWith δ)
    (F G : A → ℤ)
    (hF : ∀ x y, |F x - F y| ≤ (wordMetric P).dist x y)
    (hG : ∀ x y, |G x - G y| ≤ (wordMetric P).dist x y) :
    let t := max 1 (Nat.ceil (2 * δ) + 1)
    ∀ (x : A) (p : Path (wordMetric P) x x),
      |p.integral (lipForm F G)| ≤ ((32 * t * t : ℕ) : ℤ) * p.length := by
  intro t
  have ht_pos : 1 ≤ t := le_max_left _ _
  have ht_gt : 2 * δ < (t : ℝ) := by
    have h1 : (Nat.ceil (2 * δ) + 1 : ℕ) ≤ t := le_max_right _ _
    have h2 : 2 * δ ≤ (Nat.ceil (2 * δ) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (2 * δ) + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  suffices hmain : ∀ L : ℕ, ∀ (x : A) (p : Path (wordMetric P) x x),
      p.length ≤ L → |p.integral (lipForm F G)| ≤ ((32 * t * t : ℕ) : ℤ) * p.length by
    intro x p
    exact hmain p.length x p le_rfl
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro x p hpL
    by_cases hsmall : p.length ≤ 2 * t
    · have hq := integral_loop_quad (M := wordMetric P) F G hF hG p
      have hlen : (p.length : ℤ) ≤ 2 * t := by exact_mod_cast hsmall
      have h0 : (0 : ℤ) ≤ (p.length : ℤ) := Nat.cast_nonneg _
      have h1 : 2 * (p.length : ℤ) * (p.length : ℤ) ≤ 4 * (t : ℤ) * (p.length : ℤ) := by
        nlinarith
      have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht_pos
      have h2 : 4 * (t : ℤ) ≤ ((32 * t * t : ℕ) : ℤ) := by
        push_cast; nlinarith
      nlinarith
    · push Not at hsmall
      have hpos : 0 < p.length := by omega
      have hne : (Finset.range p.length).Nonempty := ⟨0, Finset.mem_range.mpr hpos⟩
      obtain ⟨m, hm_mem, hm_max⟩ :=
        Finset.exists_max_image (Finset.range p.length) (fun i => (wordMetric P).dist x (p.point i)) hne
      have hm_lt : m < p.length := Finset.mem_range.mp hm_mem
      let s : ℕ := if t ≤ m then m - t else p.length + m - t
      have hs_le : s ≤ p.length := by
        dsimp [s]; split_ifs <;> omega
      let p1 := p.sub s p.length hs_le le_rfl
      let p2 : Path (wordMetric P) (p.point p.length) (p.point s) :=
        (p.sub 0 s (Nat.zero_le s) hs_le).castEnds (p.zero.trans p.last.symm) rfl
      let p' : Path (wordMetric P) (p.point s) (p.point s) := p1.append p2
      have hp'_len : p'.length = p.length := by
        change (p.length - s) + s = p.length
        omega
      have hp'_int : p'.integral (lipForm F G) = p.integral (lipForm F G) :=
        integral_rotate p hs_le (lipForm F G)
      have hp'_mem : ∀ j, j ≤ p'.length → ∃ i < p.length, p'.point j = p.point i := by
        intro j hj
        by_cases hj1 : j < p.length - s
        · refine ⟨s + j, by omega, ?_⟩
          have h := p1.append_at_left p2 (by change j ≤ p.length - s; omega)
          rw [h]
          exact p.sub_at hs_le le_rfl (by omega)
        · have hj2 : p.length - s ≤ j := by omega
          by_cases hje : j = p'.length
          · refine ⟨s % p.length, Nat.mod_lt _ hpos, ?_⟩
            rw [hje, p'.last]
            by_cases hsp : s = p.length
            · rw [hsp, Nat.mod_self, p.last, p.zero]
            · rw [Nat.mod_eq_of_lt (by omega)]
          · refine ⟨j - (p.length - s), by omega, ?_⟩
            have hadd : p1.length + (j - (p.length - s)) = j := by
              change (p.length - s) + (j - (p.length - s)) = j; omega
            have h := p1.append_at_right p2 (j - (p.length - s))
            rw [hadd] at h
            rw [h, Path.castEnds_point]
            simpa using p.sub_at (Nat.zero_le s) hs_le (by omega)
      have hp'_t : p'.point t = p.point m := by
        by_cases htm : t ≤ m
        · have hs_eq : s = m - t := if_pos htm
          have h1 : t ≤ p1.length := by change t ≤ p.length - s; omega
          rw [p1.append_at_left p2 h1]
          have := p.sub_at hs_le le_rfl h1
          rw [this]; congr 1; omega
        · have hs_eq : s = p.length + m - t := if_neg htm
          have h1 : p1.length + m = t := by change (p.length - s) + m = t; omega
          have h2 := p1.append_at_right p2 m
          rw [h1] at h2
          rw [h2, Path.castEnds_point]
          simpa using p.sub_at (Nat.zero_le s) hs_le (by omega)
      have hmax_all : ∀ j, j ≤ p'.length →
          P.wordLength (x⁻¹ * p'.point j) ≤ P.wordLength (x⁻¹ * p'.point t) := by
        intro j hj
        obtain ⟨i, hi, heq⟩ := hp'_mem j hj
        rw [heq, hp'_t]
        exact hm_max i (Finset.mem_range.mpr hi)
      have h2t_le : 2 * t ≤ p'.length := by omega
      let u := p'.point 0
      let y := p'.point t
      let v := p'.point (2 * t)
      have huy : P.wordLength (u⁻¹ * y) ≤ t := by
        simpa [u, y, wordMetric_dist] using p'.dist_at_le (Nat.zero_le t) (by omega)
      have hyv : P.wordLength (y⁻¹ * v) ≤ t := by
        have := p'.dist_at_le (i := t) (j := 2 * t) (by omega) h2t_le
        simpa [y, v, wordMetric_dist, show 2 * t - t = t by omega] using this
      have hshort : P.wordLength (u⁻¹ * v) < 2 * t :=
        four_point_shortcut P hP ht_gt huy hyv
          (hmax_all 0 (Nat.zero_le _)) (hmax_all (2 * t) h2t_le)
      let γ := geoWordPath P u v
      have hγ_len : γ.length < 2 * t := by
        rw [geoWordPath_length]; exact hshort
      let head : Path (wordMetric P) u v := p'.sub 0 (2 * t) (Nat.zero_le _) h2t_le
      let tail : Path (wordMetric P) v u :=
        (p'.sub (2 * t) p'.length h2t_le le_rfl).castEnds rfl (p'.last.trans p'.zero.symm)
      have htail_int : p'.integral (lipForm F G) =
          (head.append tail).integral (lipForm F G) := by
        have h1 : head.integral (lipForm F G) =
            ∑ i ∈ Finset.range (2 * t), lipForm F G (p'.point i) (p'.point (i + 1)) := by
          unfold Path.integral
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < 2 * t := Finset.mem_range.mp hi
          simpa [head] using congrArg₂ (lipForm F G)
            (p'.sub_at (Nat.zero_le _) h2t_le (k := i) (by omega))
            (p'.sub_at (Nat.zero_le _) h2t_le (k := i + 1) (by omega))
        have h2 : (p'.sub (2 * t) p'.length h2t_le le_rfl).integral (lipForm F G) =
            ∑ i ∈ Finset.range (p'.length - 2 * t),
              lipForm F G (p'.point (2 * t + i)) (p'.point (2 * t + i + 1)) := by
          unfold Path.integral
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < p'.length - 2 * t := Finset.mem_range.mp hi
          have := congrArg₂ (lipForm F G)
            (p'.sub_at h2t_le le_rfl (k := i) (by omega))
            (p'.sub_at h2t_le le_rfl (k := i + 1) (by omega))
          simpa [Nat.add_assoc] using this
        rw [Path.integral_append head tail, Path.castEnds_integral, h1, h2]
        unfold Path.integral
        have hlen : p'.length = 2 * t + (p'.length - 2 * t) := by omega
        conv_lhs => rw [hlen, Finset.sum_range_add]
      have hsplit := integral_split_geodesic (M := wordMetric P) F G head tail γ
      let qloop : Path (wordMetric P) u u := head.append γ.reverse
      let ploop : Path (wordMetric P) u u := γ.append tail
      have hq_len : qloop.length ≤ 4 * t := by
        change 2 * t - 0 + γ.length ≤ 4 * t; omega
      have hq_bound : |qloop.integral (lipForm F G)| ≤ ((32 * t * t : ℕ) : ℤ) := by
        have hq := integral_loop_quad (M := wordMetric P) F G hF hG qloop
        have hql : (qloop.length : ℤ) ≤ 4 * t := by exact_mod_cast hq_len
        have h0 : 0 ≤ (qloop.length : ℤ) := Nat.cast_nonneg _
        have hmul : (qloop.length : ℤ) * (qloop.length : ℤ) ≤ (4 * t : ℤ) * (4 * t : ℤ) :=
          mul_le_mul hql hql h0 (by linarith)
        push_cast
        linarith
      have htail_len : tail.length = p'.length - 2 * t := rfl
      have hploop_len : ploop.length < p.length := by
        change γ.length + tail.length < p.length
        rw [htail_len]; omega
      have hploop_bound : |ploop.integral (lipForm F G)| ≤
          ((32 * t * t : ℕ) : ℤ) * ploop.length :=
        ih ploop.length (by omega) u ploop le_rfl
      have hploop_len' : (ploop.length : ℤ) + 1 ≤ p.length := by exact_mod_cast hploop_len
      have hcomb : |p.integral (lipForm F G)| ≤
          |qloop.integral (lipForm F G)| + |ploop.integral (lipForm F G)| := by
        rw [← hp'_int, htail_int, hsplit]
        exact abs_add_le _ _
      have hC_nonneg : (0 : ℤ) ≤ ((32 * t * t : ℕ) : ℤ) := Nat.cast_nonneg _
      nlinarith

/-- Concatenating geodesic word paths for a list of increments `l` whose product is `1` yields a
closed loop whose `lipForm` integral is bounded linearly by the sum of word lengths. -/
noncomputable def geoChainPath (x : A) : (l : List A) → Path (wordMetric P) x (x * l.prod)
  | [] => (Path.nil x).castEnds rfl (mul_one x).symm
  | a :: l =>
      (geoWordPath P x (x * a)).append
        ((geoChainPath (x * a) l).castEnds rfl (by rw [List.prod_cons, mul_assoc]))

theorem geoChainPath_length (x : A) (l : List A) :
    (geoChainPath P x l).length = (l.map P.wordLength).sum := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change (geoWordPath P x (x * a)).length + (geoChainPath P (x * a) l).length =
      P.wordLength a + (l.map P.wordLength).sum
    rw [geoWordPath_length, ih]
    have h : x⁻¹ * (x * a) = a := by group
    rw [h]

theorem geoChainPath_integral (x : A) (l : List A) (F : A → A → ℤ) :
    (geoChainPath P x l).integral F =
      ∑ k : Fin l.length,
        (geoWordPath P (x * (l.take k.val).prod)
          (x * (l.take k.val).prod * l[k.val])).integral F := by
  induction l generalizing x with
  | nil =>
    change (Path.nil (M := wordMetric P) x).integral F = 0
    exact Path.integral_nil x F
  | cons a l ih =>
    change ((geoWordPath P x (x * a)).append
      ((geoChainPath P (x * a) l).castEnds rfl _)).integral F = _
    rw [Path.integral_append, Path.castEnds_integral, ih (x * a)]
    simp only [List.length_cons, Fin.sum_univ_succ]
    have hcong : ∀ a₁ a₂ b₁ b₂ : A, a₁ = a₂ → b₁ = b₂ →
        (geoWordPath P a₁ b₁).integral F = (geoWordPath P a₂ b₂).integral F := by
      rintro _ _ _ _ rfl rfl; rfl
    congr 1
    · exact hcong _ _ _ _ (by simp) (by simp)
    · apply Finset.sum_congr rfl
      intro k _
      exact hcong _ _ _ _
        (by simp [List.take_succ_cons, List.prod_cons, mul_assoc])
        (by simp [List.take_succ_cons, List.prod_cons, mul_assoc])

theorem hyperbolic_geoChain_linear {δ : ℝ} (hP : P.IsHyperbolicWith δ)
    (F G : A → ℤ)
    (hF : ∀ x y, |F x - F y| ≤ (wordMetric P).dist x y)
    (hG : ∀ x y, |G x - G y| ≤ (wordMetric P).dist x y)
    (x : A) (l : List A) (hl : l.prod = 1) :
    let t := max 1 (Nat.ceil (2 * δ) + 1)
    |(geoChainPath P x l).integral (lipForm F G)| ≤
      ((32 * t * t : ℕ) : ℤ) * (l.map P.wordLength).sum := by
  intro t
  have hloop := hyperbolic_lipForm_linear P hP F G hF hG x
    ((geoChainPath P x l).castEnds rfl (by rw [hl, mul_one]))
  simpa only [Path.castEnds_integral, Path.castEnds_length, geoChainPath_length] using hloop

end HyperbolicLipBound

end FreeProdSC

namespace FreeProdSC

open Equiv OAI.Release075.PermCycles
open scoped BigOperators Classical

section CycleProd

variable {D A : Type*} [Fintype D] [Group A]

noncomputable def cycleList (f : Perm D) (c : D → A) (d : D) : List A :=
  List.ofFn fun k : Fin (Function.minimalPeriod f d) => c ((f ^ (k : ℕ)) d)

noncomputable def cycleProd (f : Perm D) (c : D → A) (d : D) : A :=
  (cycleList f c d).prod

omit [Fintype D] in
theorem perm_pow_apply_eq_iterate (f : Perm D) (k : ℕ) (d : D) :
    (f ^ k) d = f^[k] d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']

theorem minimalPeriod_perm_pos (f : Perm D) (d : D) : 0 < Function.minimalPeriod f d :=
  minimalPeriod_pos f d

theorem iterate_minimalPeriod_perm (f : Perm D) (d : D) :
    (f ^ Function.minimalPeriod f d) d = d := by
  rw [perm_pow_apply_eq_iterate]
  exact Function.iterate_minimalPeriod

theorem perm_pow_ne_self_of_lt_minimalPeriod (f : Perm D) (d : D) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < Function.minimalPeriod f d) : (f ^ k) d ≠ d := by
  rw [perm_pow_apply_eq_iterate]
  intro h
  have hle : Function.minimalPeriod f d ≤ k :=
    Function.IsPeriodicPt.minimalPeriod_le hk0 h
  omega

theorem minimalPeriod_eq_of_pow (f : Perm D) (d : D) {m : ℕ} (hm0 : 0 < m)
    (hper : (f ^ m) d = d) (hmin : ∀ k, 0 < k → k < m → (f ^ k) d ≠ d) :
    Function.minimalPeriod f d = m := by
  have hper' : Function.IsPeriodicPt f m d := by
    change f^[m] d = d
    rw [← perm_pow_apply_eq_iterate]
    exact hper
  have hle : Function.minimalPeriod f d ≤ m :=
    Function.IsPeriodicPt.minimalPeriod_le hm0 hper'
  have hpos := minimalPeriod_perm_pos f d
  by_contra hne
  have hlt : Function.minimalPeriod f d < m := lt_of_le_of_ne hle hne
  exact hmin _ hpos hlt (iterate_minimalPeriod_perm f d)

theorem minimalPeriod_perm_apply (f : Perm D) (d : D) :
    Function.minimalPeriod f (f d) = Function.minimalPeriod f d := by
  apply minimalPeriod_eq_of_pow f (f d) (minimalPeriod_perm_pos f d)
  · rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, iterate_minimalPeriod_perm]
  · intro k hk0 hkm heq
    have h1 : f ((f ^ k) d) = f d := by
      simpa only [← Perm.mul_apply, ← pow_succ', pow_succ] using heq
    exact perm_pow_ne_self_of_lt_minimalPeriod f d hk0 hkm (f.injective h1)

theorem list_prod_rotate_one_eq_one_iff (l : List A) :
    (l.rotate 1).prod = 1 ↔ l.prod = 1 := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    constructor
    · intro h
      have h1 : t.prod = a⁻¹ := eq_inv_of_mul_eq_one_left h
      rw [h1, mul_inv_cancel]
    · intro h
      have h1 : t.prod = a⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [h1, inv_mul_cancel]

theorem cycleList_apply (f : Perm D) (c : D → A) (d : D) :
    cycleList f c (f d) = (cycleList f c d).rotate 1 := by
  unfold cycleList
  have hm := minimalPeriod_perm_apply f d
  have hpos := minimalPeriod_perm_pos f d
  apply List.ext_getElem
  · simp [hm]
  · intro i hi1 hi2
    have hi : i < Function.minimalPeriod f d := by simpa [hm] using hi1
    simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
    have hidx : (i + 1) % Function.minimalPeriod f d =
        if i + 1 < Function.minimalPeriod f d then i + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : i + 1 = Function.minimalPeriod f d := by omega
        rw [heq, Nat.mod_self]
    rw [hidx]
    split_ifs with hlt
    · rw [← Perm.mul_apply, ← pow_succ]
    · have heq : i + 1 = Function.minimalPeriod f d := by omega
      rw [← Perm.mul_apply, ← pow_succ, heq, iterate_minimalPeriod_perm, pow_zero, Perm.one_apply]

theorem cycleProd_apply_eq_one_iff (f : Perm D) (c : D → A) (d : D) :
    cycleProd f c (f d) = 1 ↔ cycleProd f c d = 1 := by
  unfold cycleProd
  rw [cycleList_apply, list_prod_rotate_one_eq_one_iff]

theorem cycleProd_pow_eq_one_iff (f : Perm D) (c : D → A) (d : D) (k : ℕ) :
    cycleProd f c ((f ^ k) d) = 1 ↔ cycleProd f c d = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, cycleProd_apply_eq_one_iff, ih]

theorem sameCycle_iff_exists_nat_pow (f : Perm D) (a b : D) :
    f.SameCycle a b ↔ ∃ k : ℕ, (f ^ k) a = b := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h
    have hm := minimalPeriod_perm_pos f a
    let m : ℤ := Function.minimalPeriod f a
    have hm0 : 0 < m := Int.natCast_pos.mpr hm
    let r : ℕ := (n % m).toNat
    refine ⟨r, ?_⟩
    have hr : (r : ℤ) = n % m := Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hm0))
    have hdiv : n = (r : ℤ) + m * (n / m) := by
      rw [hr, add_comm]
      exact (Int.mul_ediv_add_emod n m).symm
    have hper_z : ∀ q : ℤ, (f ^ (m * q)) a = a := by
      intro q
      rw [zpow_mul]
      have h1 : (f ^ m) a = a := by
        simpa [m, zpow_natCast] using iterate_minimalPeriod_perm f a
      have h2 : ∀ t : ℕ, ((f ^ m) ^ t) a = a := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht => rw [pow_succ', Perm.mul_apply, iht, h1]
      cases q with
      | ofNat t => simpa [zpow_natCast] using h2 t
      | negSucc t =>
        have hinv : ((f ^ m)⁻¹) a = a := by
          apply (f ^ m).injective
          change (f ^ m) ((f ^ m).symm a) = (f ^ m) a
          rw [(f ^ m).apply_symm_apply, h1]
        have h3 : ∀ t : ℕ, (((f ^ m)⁻¹) ^ t) a = a := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Perm.mul_apply, iht, hinv]
        simpa [zpow_negSucc, ← inv_pow] using h3 (t + 1)
    have hstep : (f ^ n) a = (f ^ (r : ℤ)) a := by
      rw [hdiv, zpow_add, Perm.mul_apply, hper_z]
    rw [hstep, zpow_natCast]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zpow_natCast]⟩

theorem cycleProd_sameCycle_eq_one_iff (f : Perm D) (c : D → A) {a b : D}
    (h : f.SameCycle a b) : cycleProd f c b = 1 ↔ cycleProd f c a = 1 := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow f a b).mp h
  exact cycleProd_pow_eq_one_iff f c a k

theorem cycleProd_fixed (f : Perm D) (c : D → A) {d : D} (h : f d = d) :
    cycleProd f c d = c d := by
  have hm : Function.minimalPeriod f d = 1 := by
    apply minimalPeriod_eq_of_pow f d Nat.one_pos (by simpa using h)
    intro k hk0 hk1; omega
  unfold cycleProd cycleList
  rw [hm]
  simp

theorem cycleProd_pair (f : Perm D) (c : D → A) {d₁ d₂ : D}
    (hne : d₁ ≠ d₂) (h1 : f d₁ = d₂) (h2 : f d₂ = d₁) :
    cycleProd f c d₁ = c d₁ * c d₂ := by
  have hm : Function.minimalPeriod f d₁ = 2 := by
    apply minimalPeriod_eq_of_pow f d₁ (by omega)
    · rw [pow_two, Perm.mul_apply, h1, h2]
    · intro k hk0 hk2
      have hk : k = 1 := by omega
      subst hk
      simpa [h1] using hne.symm
  unfold cycleProd cycleList
  rw [hm, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [h1]

theorem cycleProd_swap_away (f : Perm D) (c : D → A) {a b z : D}
    (ha : ¬ f.SameCycle z a) (hb : ¬ f.SameCycle z b) :
    cycleProd (Equiv.swap a b * f) c z = cycleProd f c z := by
  let f' := Equiv.swap a b * f
  have hpow : ∀ k : ℕ, (f' ^ k) z = (f ^ k) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      have hsc : f.SameCycle z ((f ^ (k + 1)) z) :=
        (sameCycle_iff_exists_nat_pow f z _).mpr ⟨k + 1, rfl⟩
      have hstep : f' ((f ^ k) z) = Equiv.swap a b ((f ^ (k + 1)) z) := by
        dsimp only [f']
        rw [Perm.mul_apply, pow_succ', Perm.mul_apply]
      rw [hstep]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hsc)) (fun h => hb (h ▸ hsc))
  have hm : Function.minimalPeriod f' z = Function.minimalPeriod f z := by
    apply minimalPeriod_eq_of_pow f' z (minimalPeriod_perm_pos f z)
    · rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm
      rw [hpow]
      exact perm_pow_ne_self_of_lt_minimalPeriod f z hk0 hkm
  change (cycleList f' c z).prod = (cycleList f c z).prod
  congr 1
  unfold cycleList
  apply List.ext_getElem
  · simp only [List.length_ofFn]; exact hm
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    rw [hpow]

theorem cycleProd_swap_merge (f : Perm D) (c : D → A) {a b : D}
    (hab : ¬ f.SameCycle a b) :
    cycleProd (Equiv.swap a b * f) c a = cycleProd f c a * cycleProd f c b := by
  let f' := Equiv.swap a b * f
  let m₁ := Function.minimalPeriod f a
  let m₂ := Function.minimalPeriod f b
  have hm₁ : 0 < m₁ := minimalPeriod_perm_pos f a
  have hm₂ : 0 < m₂ := minimalPeriod_perm_pos f b
  have h1 : ∀ k, k < m₁ → (f' ^ k) a = (f ^ k) a := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hstep : f' ((f ^ k) a) = Equiv.swap a b ((f ^ (k + 1)) a) := by
        dsimp only [f']; rw [Perm.mul_apply, pow_succ', Perm.mul_apply]
      rw [hstep]
      have hne_a : (f ^ (k + 1)) a ≠ a :=
        perm_pow_ne_self_of_lt_minimalPeriod f a (Nat.succ_pos k) hk
      have hne_b : (f ^ (k + 1)) a ≠ b := by
        intro h
        exact hab ((sameCycle_iff_exists_nat_pow f a b).mpr ⟨k + 1, h⟩)
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hjump : (f' ^ m₁) a = b := by
    have hm1eq : m₁ = (m₁ - 1) + 1 := by omega
    conv_lhs => rw [hm1eq, pow_succ', Perm.mul_apply, h1 (m₁ - 1) (by omega)]
    have hstep : f' ((f ^ (m₁ - 1)) a) = Equiv.swap a b ((f ^ ((m₁ - 1) + 1)) a) := by
      dsimp only [f']; rw [Perm.mul_apply, pow_succ', Perm.mul_apply]
    rw [hstep, ← hm1eq, iterate_minimalPeriod_perm, Equiv.swap_apply_left]
  have h2 : ∀ j, j < m₂ → (f' ^ (m₁ + j)) a = (f ^ j) b := by
    intro j
    induction j with
    | zero => intro _; simpa using hjump
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc, pow_succ', Perm.mul_apply, ih (by omega)]
      have hstep : f' ((f ^ j) b) = Equiv.swap a b ((f ^ (j + 1)) b) := by
        dsimp only [f']; rw [Perm.mul_apply, pow_succ', Perm.mul_apply]
      rw [hstep]
      have hne_b : (f ^ (j + 1)) b ≠ b :=
        perm_pow_ne_self_of_lt_minimalPeriod f b (Nat.succ_pos j) hj
      have hne_a : (f ^ (j + 1)) b ≠ a := by
        intro h
        exact hab ((sameCycle_iff_exists_nat_pow f b a).mpr ⟨j + 1, h⟩).symm
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hret : (f' ^ (m₁ + m₂)) a = a := by
    have hm2eq : m₂ = (m₂ - 1) + 1 := by omega
    have hadd : m₁ + m₂ = (m₁ + (m₂ - 1)) + 1 := by omega
    rw [hadd, pow_succ', Perm.mul_apply, h2 (m₂ - 1) (by omega)]
    have hstep : f' ((f ^ (m₂ - 1)) b) = Equiv.swap a b ((f ^ ((m₂ - 1) + 1)) b) := by
      dsimp only [f']; rw [Perm.mul_apply, pow_succ', Perm.mul_apply]
    rw [hstep, ← hm2eq, iterate_minimalPeriod_perm, Equiv.swap_apply_right]
  have hm' : Function.minimalPeriod f' a = m₁ + m₂ := by
    apply minimalPeriod_eq_of_pow f' a (by omega) hret
    intro k hk0 hkm
    by_cases hlt : k < m₁
    · rw [h1 k hlt]
      exact perm_pow_ne_self_of_lt_minimalPeriod f a hk0 hlt
    · have hkge : m₁ ≤ k := by omega
      have hsub : k = m₁ + (k - m₁) := by omega
      rw [hsub, h2 (k - m₁) (by omega)]
      intro h
      exact hab ((sameCycle_iff_exists_nat_pow f b a).mpr ⟨k - m₁, h⟩).symm
  have hlist : cycleList f' c a = cycleList f c a ++ cycleList f c b := by
    unfold cycleList
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append]; exact hm'
    · intro i hi1 hi2
      have hi : i < m₁ + m₂ := by
        rw [List.length_ofFn] at hi1; exact hm' ▸ hi1
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · rw [h1 i hlt]
      · have hsub : i = m₁ + (i - m₁) := by omega
        conv_lhs => rw [hsub, h2 (i - m₁) (by omega)]
  change (cycleList f' c a).prod = (cycleList f c a).prod * (cycleList f c b).prod
  rw [hlist, List.prod_append]

theorem cycleProd_swap_split (f : Perm D) (c : D → A) {a b : D}
    (hne : a ≠ b) (hab : f.SameCycle a b) :
    cycleProd f c a =
      cycleProd (Equiv.swap a b * f) c a * cycleProd (Equiv.swap a b * f) c b := by
  let f' := Equiv.swap a b * f
  have hns : ¬ f'.SameCycle a b := swap_splits f hne hab
  have hinv : Equiv.swap a b * f' = f := by
    dsimp [f']; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hm := cycleProd_swap_merge f' c hns
  rwa [hinv] at hm

theorem cycleProd_subtypePerm (f : Perm D) (c : D → A) (p : D → Prop)
    (hp : ∀ d, p (f d) ↔ p d) (x : {d : D // p d}) :
    cycleProd (f.subtypePerm hp) (fun y => c y.val) x = cycleProd f c x.val := by
  let g := f.subtypePerm hp
  have hpow : ∀ k : ℕ, ((g ^ k) x).val = (f ^ k) x.val := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      exact congrArg f ih
  have hm : Function.minimalPeriod g x = Function.minimalPeriod f x.val := by
    apply minimalPeriod_eq_of_pow g x (minimalPeriod_perm_pos f x.val)
    · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm heq
      exact perm_pow_ne_self_of_lt_minimalPeriod f x.val hk0 hkm
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  change (cycleList g (fun y => c y.val) x).prod = (cycleList f c x.val).prod
  congr 1
  unfold cycleList
  apply List.ext_getElem
  · simp only [List.length_ofFn]; exact hm
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    rw [hpow]

end CycleProd

section EulerBounds

variable {D : Type*} [Fintype D]

open scoped Classical

theorem cycleCount_eq_card (f : Perm D) : cycleCount f = Fintype.card (Cycles f) := by
  simpa [cycleCount] using Nat.card_eq_fintype_card (α := Cycles f)

theorem orbit_card_ge_bound (f : Perm D) (k : ℕ)
    (hk : ∀ d : D, k ≤ Function.minimalPeriod f d) :
    k * cycleCount f ≤ Fintype.card D := by
  have hsum := sum_card_fibers f
  rw [← hsum, cycleCount_eq_card]
  calc
    k * Fintype.card (Cycles f) = ∑ _c : Cycles f, k := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ c : Cycles f, Fintype.card {a : D // cl f a = c} := by
      apply Finset.sum_le_sum
      intro c _
      obtain ⟨d, rfl⟩ := cl_surjective f c
      rw [card_fiber, orbit_card_eq_minimalPeriod]
      exact hk d

theorem orbit_card_ge_two_except_one (f : Perm D) (c₀ : Cycles f)
    (hge : ∀ d : D, cl f d ≠ c₀ → 2 ≤ Function.minimalPeriod f d) :
    2 * cycleCount f ≤ Fintype.card D + 1 := by
  have hsum := sum_card_fibers f
  have hle : ∑ c : Cycles f, (if c = c₀ then 1 else 2) ≤
      ∑ c : Cycles f, Fintype.card {a : D // cl f a = c} := by
    apply Finset.sum_le_sum
    intro c _
    obtain ⟨d, rfl⟩ := cl_surjective f c
    rw [card_fiber, orbit_card_eq_minimalPeriod]
    split_ifs with heq
    · exact minimalPeriod_perm_pos f d
    · exact hge d heq
  rw [hsum] at hle
  have hleft : (∑ c : Cycles f, (if c = c₀ then (1 : ℕ) else 2)) + 1 = 2 * cycleCount f := by
    have hsplit : ∑ c : Cycles f, (if c = c₀ then (1 : ℕ) else 2) =
        1 + ∑ c ∈ Finset.univ.erase c₀, (2 : ℕ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      simp only [ite_true]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      simp [Finset.ne_of_mem_erase hc]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
        Finset.card_univ, smul_eq_mul, ← cycleCount_eq_card]
    have hpos : 0 < cycleCount f := by
      rw [cycleCount_eq_card]; exact Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega
  omega

theorem orbit_card_ge_three_outside (f : Perm D) (S : Finset D)
    (hge : ∀ d : D, (∀ s ∈ S, ¬ f.SameCycle d s) → 3 ≤ Function.minimalPeriod f d) :
    3 * cycleCount f ≤ Fintype.card D + 2 * S.card := by
  let hit : Finset (Cycles f) := S.image (cl f)
  have hhit_card : hit.card ≤ S.card := Finset.card_image_le
  have hsum := sum_card_fibers f
  have hle : ∑ c : Cycles f, (if c ∈ hit then 1 else 3) ≤
      ∑ c : Cycles f, Fintype.card {a : D // cl f a = c} := by
    apply Finset.sum_le_sum
    intro c _
    obtain ⟨d, rfl⟩ := cl_surjective f c
    rw [card_fiber, orbit_card_eq_minimalPeriod]
    split_ifs with hmem
    · exact minimalPeriod_perm_pos f d
    · apply hge d
      intro s hs hsc
      apply hmem
      exact Finset.mem_image.mpr ⟨s, hs, (cl_eq_iff f s d).mpr hsc.symm⟩
  rw [hsum] at hle
  have hleft : (∑ c : Cycles f, (if c ∈ hit then (1 : ℕ) else 3)) + 2 * hit.card =
      3 * cycleCount f := by
    have hadd : ∑ c : Cycles f, ((if c ∈ hit then (1 : ℕ) else 3) + (if c ∈ hit then 2 else 0)) =
        ∑ _c : Cycles f, (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hadd
    have h2 : ∑ c : Cycles f, (if c ∈ hit then (2 : ℕ) else 0) = 2 * hit.card := by
      rw [← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun c : Cycles f => c ∈ hit) = hit := by
        ext c; simp
      rw [hflt, Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ _c : Cycles f, (3 : ℕ) = 3 * cycleCount f := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, cycleCount_eq_card]
    rw [h2, h3] at hadd
    exact hadd
  omega

theorem bipartite_half_card (r : Perm D) (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d) :
    Fintype.card D = 2 * Fintype.card {d : D // isBlack d = true} ∧
      Fintype.card {d : D // isBlack d = false} = Fintype.card {d : D // isBlack d = true} := by
  let e : {d : D // isBlack d = true} ≃ {d : D // isBlack d = false} :=
    { toFun := fun x => ⟨r x.val, by rw [hrB, x.property]; rfl⟩
      invFun := fun y => ⟨r.symm y.val, by
        have h := hrB (r.symm y.val)
        rw [r.apply_symm_apply, y.property] at h
        cases hb : isBlack (r.symm y.val) <;> simp [hb] at h ⊢⟩
      left_inv := fun x => Subtype.ext (r.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (r.apply_symm_apply y.val) }
  have heq : Fintype.card {d : D // isBlack d = false} =
      Fintype.card {d : D // isBlack d = true} := (Fintype.card_congr e).symm
  have hpart : Fintype.card D =
      Fintype.card {d : D // isBlack d = true} + Fintype.card {d : D // isBlack d = false} := by
    have h := Fintype.card_subtype_compl (fun d : D => isBlack d = true)
    have heq2 : Fintype.card {d : D // ¬ (isBlack d = true)} =
        Fintype.card {d : D // isBlack d = false} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun d => by cases isBlack d <;> simp)
    omega
  exact ⟨by omega, heq⟩

theorem bipartite_euler_identity (r f : Perm D)
    (hi : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (hp : PlanarMap r f) (hconn : componentCount r f = 1)
    (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * f) d) = isBlack d) :
    cycleCount f +
      cycleCount ((r * f).subtypePerm (p := fun d => isBlack d = true) (fun d => by rw [hvB])) +
      cycleCount ((r * f).subtypePerm (p := fun d => isBlack d = false) (fun d => by rw [hvB])) =
      Fintype.card {d : D // isBlack d = true} + 2 := by
  have hcardR : Fintype.card D = 2 * cycleCount r := by
    rw [cycleCount_eq_card]
    exact card_eq_mul_cycles r 2 (fun d => orbit_card_involution r hi hn d)
  have hhalf := bipartite_half_card r isBlack hrB
  have hBT : ∀ d, (isBlack ((r * f) d) = true) ↔ (isBlack d = true) := fun d => by rw [hvB]
  have hpart := cycleCount_partition (r * f) (fun d => isBlack d = true) hBT
  have hsubF : cycleCount ((r * f).subtypePerm (p := fun d => ¬ isBlack d = true)
      (fun d => not_congr (hBT d))) =
      cycleCount ((r * f).subtypePerm (p := fun d => isBlack d = false) (fun d => by rw [hvB])) := by
    apply cycleCount_intertwine _ _ (Equiv.subtypeEquivRight (fun d => by cases isBlack d <;> simp))
    intro x; rfl
  rw [hsubF] at hpart
  dsimp [PlanarMap] at hp
  rw [hconn] at hp
  omega

theorem closed_sphere_euler_contradiction (r f : Perm D)
    (hi : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (hp : PlanarMap r f) (hconn : componentCount r f = 1)
    (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * f) d) = isBlack d)
    (hface64 : ∀ d, Function.minimalPeriod f d = 64)
    (hwhite3 : ∀ d, isBlack d = false → 3 ≤ Function.minimalPeriod (r * f) d)
    (z₀ : D) (hz₀ : isBlack z₀ = true)
    (hblack2 : ∀ d, isBlack d = true → ¬ (r * f).SameCycle d z₀ →
      2 ≤ Function.minimalPeriod (r * f) d) : False := by
  have heuler := bipartite_euler_identity r f hi hn hp hconn isBlack hrB hvB
  have hhalf := bipartite_half_card r isBlack hrB
  have hcardF : Fintype.card D = 64 * cycleCount f := by
    rw [cycleCount_eq_card]
    exact card_eq_mul_cycles f 64 (fun d => by rw [orbit_card_eq_minimalPeriod]; exact hface64 d)
  have hH : Fintype.card {d : D // isBlack d = true} = 32 * cycleCount f := by omega
  let vB := (r * f).subtypePerm (p := fun d => isBlack d = true) (fun d => by rw [hvB])
  let vW := (r * f).subtypePerm (p := fun d => isBlack d = false) (fun d => by rw [hvB])
  have hperB : ∀ x : {d : D // isBlack d = true},
      Function.minimalPeriod vB x = Function.minimalPeriod (r * f) x.val := by
    intro x
    have hpow : ∀ k, ((vB ^ k) x).val = ((r * f) ^ k) x.val := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    apply minimalPeriod_eq_of_pow vB x (minimalPeriod_perm_pos (r * f) x.val)
    · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm heq
      exact perm_pow_ne_self_of_lt_minimalPeriod (r * f) x.val hk0 hkm
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  have hperW : ∀ x : {d : D // isBlack d = false},
      Function.minimalPeriod vW x = Function.minimalPeriod (r * f) x.val := by
    intro x
    have hpow : ∀ k, ((vW ^ k) x).val = ((r * f) ^ k) x.val := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    apply minimalPeriod_eq_of_pow vW x (minimalPeriod_perm_pos (r * f) x.val)
    · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm heq
      exact perm_pow_ne_self_of_lt_minimalPeriod (r * f) x.val hk0 hkm
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  have hBbound : 2 * cycleCount vB ≤ Fintype.card {d : D // isBlack d = true} + 1 := by
    apply orbit_card_ge_two_except_one vB (cl vB ⟨z₀, hz₀⟩)
    intro x hx
    rw [hperB]
    apply hblack2 x.val x.property
    intro hsc
    apply hx
    rw [cl_eq_iff]
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow (r * f) x.val z₀).mp hsc
    refine (sameCycle_iff_exists_nat_pow vB x ⟨z₀, hz₀⟩).mpr ⟨k, Subtype.ext ?_⟩
    have hpow : ∀ t, ((vB ^ t) x).val = ((r * f) ^ t) x.val := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    rw [hpow, hk]
  have hWbound : 3 * cycleCount vW ≤ Fintype.card {d : D // isBlack d = false} := by
    apply orbit_card_ge_bound vW 3
    intro x
    rw [hperW]
    exact hwhite3 x.val x.property
  dsimp only [vB, vW] at hBbound hWbound
  omega

theorem formPerm_sameCycle_of_nodup {l : List D} (hnd : l.Nodup) {x y : D}
    (hx : x ∈ l) (hy : y ∈ l) : l.formPerm.SameCycle x y := by
  have hpow : ∀ (k : ℕ) (hk : k < l.length), (l.formPerm ^ k) (l[0]'(by omega)) = l[k] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have := List.formPerm_apply_lt_getElem l hnd k (by omega)
      simpa using this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have h1 : l.formPerm.SameCycle (l[0]'(by omega)) l[i] :=
    (sameCycle_iff_exists_nat_pow _ _ _).mpr ⟨i, hpow i hi⟩
  have h2 : l.formPerm.SameCycle (l[0]'(by omega)) l[j] :=
    (sameCycle_iff_exists_nat_pow _ _ _).mpr ⟨j, hpow j hj⟩
  exact h1.symm.trans h2

theorem disk_euler_bound (r f : Perm D)
    (hi : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (hp : PlanarMap r f) (hconn : componentCount r f = 1)
    (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * f) d) = isBlack d)
    (bdry : List D) (hbdry : OAI.Release075.IsBoundary f bdry)
    (B : ℕ) (hBpos : 0 < B) (hbdry_len : bdry.length = 2 * B)
    (hbdry_white : (bdry.filter (fun d => !isBlack d)).length = B)
    (hface64 : ∀ d, d ∉ bdry → Function.minimalPeriod f d = 64)
    (hblack2 : ∀ d, isBlack d = true → 2 ≤ Function.minimalPeriod (r * f) d)
    (hwhite3 : ∀ d, isBlack d = false →
      (∀ b ∈ bdry, ¬ (r * f).SameCycle d b) → 3 ≤ Function.minimalPeriod (r * f) d) :
    26 * (cycleCount f - 1) + 6 ≤ 3 * B := by
  have heuler := bipartite_euler_identity r f hi hn hp hconn isBlack hrB hvB
  have hhalf := bipartite_half_card r isBlack hrB
  have hbdry_inv' : ∀ d, (f d ∈ bdry) ↔ (d ∈ bdry) := fun d => hbdry.mem_iff d
  have hfpart := cycleCount_partition f (fun d => d ∈ bdry) hbdry_inv'
  have hbdry_ne : bdry ≠ [] := by
    intro h; rw [h] at hbdry_len; simp at hbdry_len; omega
  have hbdry_one : cycleCount (f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv') = 1 := by
    obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil bdry hbdry_ne
    have hall : ∀ x : {d : D // d ∈ bdry},
        (f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv').SameCycle x ⟨b₀, hb₀⟩ := by
      intro x
      have hsc_fp : bdry.formPerm.SameCycle x.val b₀ :=
        formPerm_sameCycle_of_nodup hbdry.1 x.property hb₀
      have hpow_eq : ∀ k : ℕ,
          ((f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv' ^ k) x).val =
            (bdry.formPerm ^ k) x.val := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
          have hmem : ((f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv' ^ k) x).val ∈ bdry :=
            ((f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv' ^ k) x).property
          change f ((f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv' ^ k) x).val =
            bdry.formPerm ((bdry.formPerm ^ k) x.val)
          rw [hbdry.2 _ hmem, ih]
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow bdry.formPerm x.val b₀).mp hsc_fp
      exact (sameCycle_iff_exists_nat_pow _ x ⟨b₀, hb₀⟩).mpr ⟨k, Subtype.ext (by rw [hpow_eq, hk])⟩
    have hsub : Subsingleton (Cycles (f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv')) := by
      constructor
      intro c₁ c₂
      obtain ⟨x₁, rfl⟩ := cl_surjective _ c₁
      obtain ⟨x₂, rfl⟩ := cl_surjective _ c₂
      exact (cl_eq_iff _ x₁ x₂).mpr ((hall x₁).trans (hall x₂).symm)
    let _ : Unique (Cycles (f.subtypePerm (p := fun d => d ∈ bdry) hbdry_inv')) :=
      uniqueOfSubsingleton (cl _ ⟨b₀, hb₀⟩)
    rw [cycleCount_eq_card]
    exact Fintype.card_unique
  let fInt := f.subtypePerm (p := fun d => d ∉ bdry) (fun d => not_congr (hbdry_inv' d))
  have hcardInt : Fintype.card {d : D // d ∉ bdry} = 64 * cycleCount fInt := by
    rw [cycleCount_eq_card]
    apply card_eq_mul_cycles fInt 64
    intro x
    rw [orbit_card_eq_minimalPeriod]
    have hpow : ∀ k, ((fInt ^ k) x).val = (f ^ k) x.val := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg f ih
    apply minimalPeriod_eq_of_pow fInt x (by omega)
    · apply Subtype.ext; rw [hpow, ← hface64 x.val x.property, iterate_minimalPeriod_perm]
    · intro k hk0 hk64 heq
      have h64 := hface64 x.val x.property
      exact perm_pow_ne_self_of_lt_minimalPeriod f x.val hk0 (by omega)
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  have hcardBdry : Fintype.card {d : D // d ∈ bdry} = 2 * B := by
    have heq : Fintype.card {d : D // d ∈ bdry} = bdry.toFinset.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))).trans
        (Fintype.card_coe bdry.toFinset)
    rw [heq, List.toFinset_card_of_nodup hbdry.1, hbdry_len]
  have hcardAll : Fintype.card D = Fintype.card {d : D // d ∈ bdry} + Fintype.card {d : D // d ∉ bdry} := by
    have h1 := Fintype.card_subtype_compl (fun d : D => d ∈ bdry)
    have h2 := Fintype.card_subtype_le (fun d : D => d ∈ bdry)
    omega
  have hfInt_eq : cycleCount fInt = cycleCount f - 1 := by
    have h1 : cycleCount f = 1 + cycleCount fInt := by
      simpa only [hbdry_one, fInt] using hfpart
    omega
  have hH : Fintype.card {d : D // isBlack d = true} = 32 * (cycleCount f - 1) + B := by omega
  let vB := (r * f).subtypePerm (p := fun d => isBlack d = true) (fun d => by rw [hvB])
  let vW := (r * f).subtypePerm (p := fun d => isBlack d = false) (fun d => by rw [hvB])
  have hperB : ∀ x : {d : D // isBlack d = true},
      Function.minimalPeriod vB x = Function.minimalPeriod (r * f) x.val := by
    intro x
    have hpow : ∀ k, ((vB ^ k) x).val = ((r * f) ^ k) x.val := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    apply minimalPeriod_eq_of_pow vB x (minimalPeriod_perm_pos (r * f) x.val)
    · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm heq
      exact perm_pow_ne_self_of_lt_minimalPeriod (r * f) x.val hk0 hkm
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  have hperW : ∀ x : {d : D // isBlack d = false},
      Function.minimalPeriod vW x = Function.minimalPeriod (r * f) x.val := by
    intro x
    have hpow : ∀ k, ((vW ^ k) x).val = ((r * f) ^ k) x.val := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    apply minimalPeriod_eq_of_pow vW x (minimalPeriod_perm_pos (r * f) x.val)
    · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
    · intro k hk0 hkm heq
      exact perm_pow_ne_self_of_lt_minimalPeriod (r * f) x.val hk0 hkm
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  have hBbound : 2 * cycleCount vB ≤ Fintype.card {d : D // isBlack d = true} := by
    apply orbit_card_ge_bound vB 2
    intro x; rw [hperB]; exact hblack2 x.val x.property
  let SW : Finset {d : D // isBlack d = false} :=
    Finset.univ.filter (fun x => x.val ∈ bdry)
  have hSW_card : SW.card = B := by
    have himg : (SW.image Subtype.val) = (bdry.filter (fun d => !isBlack d)).toFinset := by
      ext d
      simp only [Finset.mem_image, SW, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨d', hd'⟩, hmem, rfl⟩; exact ⟨hmem, hd'⟩
      · rintro ⟨hmem, hd'⟩; exact ⟨⟨d, hd'⟩, hmem, rfl⟩
    have hcard_eq : SW.card = (SW.image Subtype.val).card :=
      (Finset.card_image_of_injective SW Subtype.val_injective).symm
    rw [hcard_eq, himg, List.toFinset_card_of_nodup (hbdry.1.filter _), hbdry_white]
  have hWbound : 3 * cycleCount vW ≤ Fintype.card {d : D // isBlack d = false} + 2 * B := by
    rw [← hSW_card]
    apply orbit_card_ge_three_outside vW SW
    intro x hx
    rw [hperW]
    apply hwhite3 x.val x.property
    intro b hb hsc
    have hbW : isBlack b = false := by
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow (r * f) x.val b).mp hsc
      rw [← hk]
      have hinv : ∀ t, isBlack (((r * f) ^ t) x.val) = isBlack x.val := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [pow_succ', Perm.mul_apply, hvB, ih]
      rw [hinv, x.property]
    apply hx ⟨b, hbW⟩ (by simp [SW, hb])
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow (r * f) x.val b).mp hsc
    refine (sameCycle_iff_exists_nat_pow vW x ⟨b, hbW⟩).mpr ⟨k, Subtype.ext ?_⟩
    have hpow : ∀ t, ((vW ^ t) x).val = ((r * f) ^ t) x.val := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg (r * f) ih
    rw [hpow, hk]
  dsimp only [vB, vW] at hBbound hWbound
  have hf_ge_one : 1 ≤ cycleCount f := by omega
  omega

end EulerBounds

end FreeProdSC

namespace FreeProdSC

open Equiv OAI.Release075 OAI.Release075.PermCycles
open scoped BigOperators Classical

section RFace

variable {A V R : Type} [Group A]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)

def stepIdx (ε : Bool) (j₀ k : Fin 32) : Fin 32 :=
  if ε then j₀ + k else j₀ - k

def stepLetter (r : R) (ε : Bool) (idx : Fin 32) : A :=
  if ε then letter r idx else (letter r idx)⁻¹

theorem stepLetter_mul_not (r : R) (ε : Bool) (idx : Fin 32) :
    stepLetter letter r (!ε) idx * stepLetter letter r ε idx = 1 := by
  cases ε <;> simp [stepLetter]

theorem stepLetter_ne_one (h_ne : ∀ r j, letter r j ≠ 1) (r : R) (ε : Bool) (idx : Fin 32) :
    stepLetter letter r ε idx ≠ 1 := by
  cases ε
  · simpa [stepLetter] using h_ne r idx
  · exact h_ne r idx

def IsRFace {D : Type*} [Fintype D] (next : Perm D) (isBlack : D → Bool)
    (fac : D → V) (corner : D → A) (d : D) : Prop :=
  isBlack d = true →
    Function.minimalPeriod next d = 64 ∧
    ∃ (r : R) (ε : Bool) (j₀ : Fin 32), ∀ k : Fin 32,
      isBlack ((next ^ (2 * k.val)) d) = true ∧
      isBlack ((next ^ (2 * k.val + 1)) d) = false ∧
      fac ((next ^ (2 * k.val)) d) = tag r (stepIdx ε j₀ k) ∧
      fac ((next ^ (2 * k.val + 1)) d) = tag r (stepIdx ε j₀ k) ∧
      corner ((next ^ (2 * k.val)) d) = stepLetter letter r ε (stepIdx ε j₀ k)

theorem isBlack_next_of_bipartite {D : Type*} (r next : Perm D) (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d) (d : D) :
    isBlack (next d) = !isBlack d := by
  have h1 := hvB d
  rw [Perm.mul_apply, hrB] at h1
  cases hb : isBlack (next d) <;> cases hd : isBlack d <;> simp [hb, hd] at h1 ⊢

theorem isBlack_next_inv_of_bipartite {D : Type*} (r next : Perm D) (isBlack : D → Bool)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d) (d : D) :
    isBlack (next.symm d) = !isBlack d := by
  have h := isBlack_next_of_bipartite r next isBlack hrB hvB (next.symm d)
  rw [next.apply_symm_apply] at h
  cases hb : isBlack (next.symm d) <;> cases hd : isBlack d <;> simp [hb, hd] at h ⊢

theorem IsRFace.minimalPeriod_white {D : Type*} [Fintype D] {r next : Perm D} {isBlack : D → Bool}
    {fac : D → V} {corner : D → A}
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d)
    {d : D} (hd : isBlack d = false)
    (hf : IsRFace tag letter next isBlack fac corner (next.symm d)) :
    Function.minimalPeriod next d = 64 := by
  have hb : isBlack (next.symm d) = true := by
    rw [isBlack_next_inv_of_bipartite r next isBlack hrB hvB, hd]; rfl
  have h1 := (hf hb).1
  have h2 := minimalPeriod_perm_apply next (next.symm d)
  rw [next.apply_symm_apply] at h2
  exact h2.trans h1

theorem IsRFace.corner_ne_one {D : Type*} [Fintype D] {next : Perm D} {isBlack : D → Bool}
    {fac : D → V} {corner : D → A}
    (h_ne : ∀ r j, letter r j ≠ 1) {d : D} (hd : isBlack d = true)
    (hf : IsRFace tag letter next isBlack fac corner d) : corner d ≠ 1 := by
  obtain ⟨_, r, ε, j₀, hspec⟩ := hf hd
  have h0 := (hspec 0).2.2.2.2
  simp only [Fin.val_zero, mul_zero, pow_zero, Perm.one_apply] at h0
  rw [h0]
  exact stepLetter_ne_one letter h_ne r ε _

theorem IsRFace.subtype {D : Type*} [Fintype D] {next : Perm D} {isBlack : D → Bool}
    {fac : D → V} {corner : D → A} {p : D → Prop}
    (hp : ∀ d, p (next d) ↔ p d) {x : {d : D // p d}}
    (hf : IsRFace tag letter next isBlack fac corner x.val) :
    IsRFace tag letter (next.subtypePerm hp) (fun y => isBlack y.val)
      (fun y => fac y.val) (fun y => corner y.val) x := by
  intro hx
  obtain ⟨hper, r, ε, j₀, hspec⟩ := hf hx
  have hpow : ∀ k, ((next.subtypePerm hp ^ k) x).val = (next ^ k) x.val := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg next ih
  refine ⟨?_, r, ε, j₀, ?_⟩
  · apply minimalPeriod_eq_of_pow (next.subtypePerm hp) x (by omega)
    · apply Subtype.ext; rw [hpow, ← hper, iterate_minimalPeriod_perm]
    · intro k hk0 hk64 heq
      exact perm_pow_ne_self_of_lt_minimalPeriod next x.val hk0 (by omega)
        ((hpow k).symm.trans (congrArg Subtype.val heq))
  · intro k
    simpa only [hpow] using hspec k

theorem perm_pow_mod_64 {D : Type*} [Fintype D] {next : Perm D} {d : D}
    (h64 : Function.minimalPeriod next d = 64) (m : ℕ) :
    (next ^ m) d = (next ^ (m % 64)) d := by
  have hper : (next ^ 64) d = d := by rw [← h64]; exact iterate_minimalPeriod_perm next d
  have hmul : ∀ q : ℕ, (next ^ (64 * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  have hdiv : m = m % 64 + 64 * (m / 64) := by omega
  conv_lhs => rw [hdiv, pow_add, Perm.mul_apply, hmul]

theorem fin32_add_one_ne_self (j : Fin 32) : j + 1 ≠ j := by
  intro h
  have h0 : (1 : Fin 32) = 0 := by
    have := congrArg (fun t => t - j) h; simpa using this
  exact absurd h0 (by decide)

theorem fin32_sub_one_ne_self (j : Fin 32) : j - 1 ≠ j := by
  intro h
  have h0 : (1 : Fin 32) = 0 := by
    have := congrArg (fun t => j - t) h; simpa using this
  exact absurd h0 (by decide)

theorem white_deg_ge_two {D : Type*} [Fintype D] {r next : Perm D}
    {isBlack : D → Bool} {fac : D → V} {corner : D → A}
    (h_inj : ∀ s, Function.Injective (tag s))
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d)
    (hfacR : ∀ d, fac (r d) = fac d)
    {d : D} (hd : isBlack d = false)
    (hf : IsRFace tag letter next isBlack fac corner (next.symm d)) :
    2 ≤ Function.minimalPeriod (r * next) d := by
  have hpos := minimalPeriod_perm_pos (r * next) d
  by_contra hlt
  have h1 : Function.minimalPeriod (r * next) d = 1 := by omega
  have hfix : (r * next) d = d := by
    have := iterate_minimalPeriod_perm (r * next) d
    rw [h1, pow_one] at this
    exact this
  have hnd : next d = r.symm d := by
    apply r.injective
    rw [r.apply_symm_apply]
    exact hfix
  have hb : isBlack (next.symm d) = true := by
    rw [isBlack_next_inv_of_bipartite r next isBlack hrB hvB, hd]; rfl
  obtain ⟨_, s, ε, j₀, hspec⟩ := hf hb
  have h0 := (hspec 0).2.2.2.1
  have h1' := (hspec 1).2.2.1
  simp only [Fin.val_zero, mul_zero, zero_add, pow_one, next.apply_symm_apply] at h0
  have hpow2 : (next ^ (2 * (1 : Fin 32).val)) (next.symm d) = next d := by
    change (next ^ 2) (next.symm d) = next d
    rw [pow_two, Perm.mul_apply, next.apply_symm_apply]
  rw [hpow2] at h1'
  have hfac_eq : fac (next d) = fac d := by
    rw [hnd]
    have := hfacR (r.symm d)
    rw [r.apply_symm_apply] at this
    exact this.symm
  rw [hfac_eq, h0] at h1'
  have hidx := h_inj s h1'
  cases ε with
  | false => exact fin32_sub_one_ne_self j₀ (by simpa [stepIdx] using hidx.symm)
  | true => exact fin32_add_one_ne_self j₀ (by simpa [stepIdx] using hidx.symm)

structure DipoleData {D : Type*} (next : Perm D) (isBlack : D → Bool)
    (fac : D → V) (corner : D → A) where
  x : Fin 64 → D
  y : Fin 64 → D
  hx_next : ∀ k : Fin 64, next (x k) = x (k + 1)
  hy_next : ∀ k : Fin 64, next (y (k + 1)) = y k
  hx_inj : Function.Injective x
  hy_inj : Function.Injective y
  hxy_disj : ∀ i j : Fin 64, x i ≠ y j
  hx_black : ∀ k : Fin 64, isBlack (x k) = (k.val % 2 == 1)
  hy_black : ∀ k : Fin 64, isBlack (y k) = (k.val % 2 == 0)
  hxy_fac : ∀ k : Fin 64, fac (y k) = fac (x k)
  hxy_corner : ∀ k : Fin 64, k.val % 2 = 0 → corner (y k) * corner (x (k - 1)) = 1

theorem dipole_of_white_deg_two {D : Type*} [Fintype D] {r next : Perm D}
    {isBlack : D → Bool} {fac : D → V} {corner : D → A}
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (hi : Function.Involutive r)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d)
    (hfacR : ∀ d, fac (r d) = fac d)
    {d₁ : D} (hd₁ : isBlack d₁ = false) (hdeg : Function.minimalPeriod (r * next) d₁ = 2)
    (hf₁ : IsRFace tag letter next isBlack fac corner (next.symm d₁))
    (hf₂ : IsRFace tag letter next isBlack fac corner (next.symm ((r * next) d₁))) :
    ∃ dip : DipoleData next isBlack fac corner,
      dip.x 0 = d₁ ∧ dip.y 0 = r d₁ ∧ r (dip.x 0) = dip.y 0 := by
  let d₂ := (r * next) d₁
  have hd₂_ne : d₂ ≠ d₁ := perm_pow_ne_self_of_lt_minimalPeriod (r * next) d₁ Nat.one_pos (by omega)
  have hv₂ : (r * next) d₂ = d₁ := by
    have := iterate_minimalPeriod_perm (r * next) d₁
    rw [hdeg, pow_two, Perm.mul_apply] at this
    exact this
  have hnd₁ : next d₁ = r d₂ := by
    have : r (next d₁) = d₂ := rfl
    rw [← this, hi]
  have hnd₂ : next d₂ = r d₁ := by
    have : r (next d₂) = d₁ := hv₂
    rw [← this, hi]
  have hd₂B : isBlack d₂ = false := by
    dsimp only [d₂]; rw [hvB, hd₁]
  have hb₁B : isBlack (next.symm d₁) = true := by
    rw [isBlack_next_inv_of_bipartite r next isBlack hrB hvB, hd₁]; rfl
  have hb₂B : isBlack (next.symm d₂) = true := by
    rw [isBlack_next_inv_of_bipartite r next isBlack hrB hvB, hd₂B]; rfl
  obtain ⟨hper₁, r₁, ε₁, j₁, hspec₁⟩ := hf₁ hb₁B
  obtain ⟨hper₂, r₂, ε₂, j₂, hspec₂⟩ := hf₂ hb₂B
  let b₁ := next.symm d₁
  let b₂ := next.symm d₂
  have hfd₁ : fac d₁ = tag r₁ j₁ := by
    have h := (hspec₁ 0).2.2.2.1
    simpa [b₁, stepIdx] using h
  have hfnd₁ : fac (next d₁) = tag r₁ (stepIdx ε₁ j₁ 1) := by
    have h := (hspec₁ 1).2.2.1
    have h2 : (next ^ (2 * (1 : Fin 32).val)) b₁ = next d₁ := by
      change (next ^ 2) (next.symm d₁) = next d₁
      rw [pow_two, Perm.mul_apply, next.apply_symm_apply]
    rw [← h2]
    exact h
  have hfd₂ : fac d₂ = tag r₂ j₂ := by
    have h := (hspec₂ 0).2.2.2.1
    have h1 : (next ^ (2 * (0 : Fin 32).val + 1)) b₂ = d₂ := by
      change (next ^ 1) (next.symm d₂) = d₂
      rw [pow_one, next.apply_symm_apply]
    change fac ((next ^ (2 * (0 : Fin 32).val + 1)) b₂) = tag r₂ (stepIdx ε₂ j₂ 0) at h
    rw [h1] at h
    simpa [stepIdx] using h
  have hfnd₂ : fac (next d₂) = tag r₂ (stepIdx ε₂ j₂ 1) := by
    have h := (hspec₂ 1).2.2.1
    have h2 : (next ^ (2 * (1 : Fin 32).val)) b₂ = next d₂ := by
      change (next ^ 2) (next.symm d₂) = next d₂
      rw [pow_two, Perm.mul_apply, next.apply_symm_apply]
    rw [← h2]
    exact h
  have heq_f1 : tag r₁ j₁ = tag r₂ (stepIdx ε₂ j₂ 1) := by
    rw [← hfd₁, ← hfnd₂, hnd₂, hfacR]
  have heq_f2 : tag r₁ (stepIdx ε₁ j₁ 1) = tag r₂ j₂ := by
    rw [← hfnd₁, ← hfd₂, hnd₁, hfacR]
  have hjne : j₁ ≠ stepIdx ε₁ j₁ 1 := by
    cases ε₁ with
    | false => exact (fin32_sub_one_ne_self j₁).symm
    | true => exact (fin32_add_one_ne_self j₁).symm
  have hr_eq : r₁ = r₂ := h_meet r₁ r₂ j₁ (stepIdx ε₁ j₁ 1) (stepIdx ε₂ j₂ 1) j₂ hjne heq_f1 heq_f2
  subst hr_eq
  have hj1_eq : j₁ = stepIdx ε₂ j₂ 1 := h_inj r₁ heq_f1
  have hj2_eq : j₂ = stepIdx ε₁ j₁ 1 := (h_inj r₁ heq_f2).symm
  have hε_eq : ε₂ = !ε₁ := by
    cases ε₁ <;> cases ε₂ <;> simp [stepIdx] at hj1_eq hj2_eq ⊢
    · have h1 : j₁ = j₁ - 1 - 1 := by rw [← hj2_eq]; exact hj1_eq
      have h0 : (2 : Fin 32) = 0 := by
        have h2 := congrArg (fun t => j₁ - t) h1
        have h3 : j₁ - (j₁ - 1 - 1) = (2 : Fin 32) := by abel_nf; decide
        rw [sub_self, h3] at h2
        exact h2.symm
      exact absurd h0 (by decide)
    · have h1 : j₁ = j₁ + 1 + 1 := by rw [← hj2_eq]; exact hj1_eq
      have h0 : (2 : Fin 32) = 0 := by
        have h2 := congrArg (fun t => t - j₁) h1
        have h3 : j₁ + 1 + 1 - j₁ = (2 : Fin 32) := by abel_nf; decide
        rw [sub_self, h3] at h2
        exact h2.symm
      exact absurd h0 (by decide)
  subst hε_eq
  have hnot_same : ¬ next.SameCycle b₁ b₂ := by
    intro hsc
    obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow next b₁ b₂).mp hsc
    have hm' := perm_pow_mod_64 hper₁ m
    rw [hm] at hm'
    have hlt : m % 64 < 64 := Nat.mod_lt _ (by omega)
    have hpar : (m % 64) % 2 = 0 := by
      have hblk : ∀ t : ℕ, isBlack ((next ^ t) b₁) = (t % 2 == 0) := by
        intro t; induction t with
        | zero => simpa [b₁] using hb₁B
        | succ t ih =>
          rw [pow_succ', Perm.mul_apply, isBlack_next_of_bipartite r next isBlack hrB hvB, ih]
          cases ht : (t % 2 == 0) <;> simp at ht ⊢ <;> omega
      have h1 := hblk (m % 64)
      rw [← hm', hb₂B] at h1
      simpa using h1.symm
    let k : Fin 32 := ⟨(m % 64) / 2, by omega⟩
    have hk2 : 2 * k.val = m % 64 := by dsimp [k]; omega
    have hb2_eq : b₂ = (next ^ (2 * k.val)) b₁ := by rw [hk2]; exact hm'
    have hfb2 : fac b₂ = tag r₁ (stepIdx ε₁ j₁ k) := by
      rw [hb2_eq]; exact (hspec₁ k).2.2.1
    have hfb2' : fac b₂ = tag r₁ j₂ := by
      have h := (hspec₂ 0).2.2.1
      have h0 : (next ^ (2 * (0 : Fin 32).val)) b₂ = b₂ := by simp
      rw [h0] at h
      simpa [stepIdx] using h
    have hk_eq : stepIdx ε₁ j₁ k = j₂ := h_inj r₁ (hfb2.symm.trans hfb2')
    have hk1 : k = 1 := by
      rw [hj2_eq] at hk_eq
      cases ε₁ with
      | false =>
        simp only [stepIdx, Bool.false_eq_true, ↓reduceIte] at hk_eq
        have h := congrArg (fun t => j₁ - t) hk_eq
        simpa using h
      | true =>
        simp only [stepIdx, ↓reduceIte] at hk_eq
        exact add_left_cancel hk_eq
    have hb2_is : b₂ = next d₁ := by
      rw [hb2_eq, hk1]
      change (next ^ 2) (next.symm d₁) = next d₁
      rw [pow_two, Perm.mul_apply, next.apply_symm_apply]
    have hd2_eq : d₂ = (next ^ 2) d₁ := by
      have := congrArg next hb2_is
      simpa [b₂, pow_two, Perm.mul_apply] using this
    have hnd2_eq : (next ^ 4) b₁ = b₁ := by
      have h1 : (next ^ 3) b₁ = d₂ := by
        rw [hd2_eq, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Perm.mul_apply, pow_one]
        change (next ^ 2) (next (next.symm d₁)) = (next ^ 2) d₁
        rw [next.apply_symm_apply]
      have h2 : next d₂ = b₁ := by
        have hfb1' : fac (next d₂) = tag r₁ j₁ := by
          rw [hfnd₂, ← hj1_eq]
        have hnd2_pow : next d₂ = (next ^ 4) b₁ := by
          rw [← h1, ← Perm.mul_apply, ← pow_succ']
        have h4 : (next ^ (2 * (2 : Fin 32).val)) b₁ = next d₂ := by simpa using hnd2_pow.symm
        have hfb4 := (hspec₁ 2).2.2.1
        rw [h4, hfb1'] at hfb4
        have hidx := h_inj r₁ hfb4
        cases ε₁ with
        | false =>
          have h0 : (2 : Fin 32) = 0 := by
            have := congrArg (fun t => j₁ - t) hidx
            simpa [stepIdx] using this
          exact absurd h0 (by decide)
        | true =>
          have h0 : (2 : Fin 32) = 0 := by
            have := congrArg (fun t => t - j₁) hidx
            simpa [stepIdx] using this
          exact absurd h0 (by decide)
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', Perm.mul_apply, h1, h2]
    exact perm_pow_ne_self_of_lt_minimalPeriod next b₁ (by omega) (by rw [hper₁]; omega) hnd2_eq
  let x : Fin 64 → D := fun k => (next ^ k.val) d₁
  let y : Fin 64 → D := fun k => (next.symm ^ k.val) (r d₁)
  have hns_pow : ∀ (t : ℕ) (z : D), (next ^ t) ((next.symm ^ t) z) = z := by
    intro t; induction t with
    | zero => intro z; rfl
    | succ t iht =>
      intro z
      rw [pow_succ, Perm.mul_apply, pow_succ', Perm.mul_apply, next.apply_symm_apply, iht]
  have hper_d₁ : Function.minimalPeriod next d₁ = 64 :=
    IsRFace.minimalPeriod_white tag letter hrB hvB hd₁ hf₁
  have hper_rd₁ : Function.minimalPeriod next (r d₁) = 64 := by
    rw [← hnd₂]
    have h1 := IsRFace.minimalPeriod_white tag letter hrB hvB hd₂B hf₂
    rw [minimalPeriod_perm_apply, h1]
  have hper_rd₁_symm : Function.minimalPeriod next.symm (r d₁) = 64 := by
    apply minimalPeriod_eq_of_pow next.symm (r d₁) (by omega)
    · apply (next ^ 64).injective
      rw [hns_pow, ← hper_rd₁, iterate_minimalPeriod_perm]
    · intro k hk0 hk64 heq
      have h1 : (next ^ k) (r d₁) = r d₁ := by
        have := congrArg (next ^ k) heq
        rw [hns_pow] at this
        exact this.symm
      exact perm_pow_ne_self_of_lt_minimalPeriod next (r d₁) hk0 (by omega) h1
  have hx_eq_b₁ : ∀ k : Fin 64, x k = (next ^ ((k.val + 1) % 64)) b₁ := by
    intro k
    dsimp only [x]
    have h1 : (next ^ k.val) d₁ = (next ^ (k.val + 1)) b₁ := by
      rw [pow_succ, Perm.mul_apply]; simp [b₁]
    rw [h1, perm_pow_mod_64 hper₁]
  have hy_eq_b₂ : ∀ k : Fin 64, y k = (next ^ ((66 - k.val) % 64)) b₂ := by
    intro k
    dsimp only [y]
    have h1 : r d₁ = (next ^ 2) b₂ := by
      rw [← hnd₂, pow_two, Perm.mul_apply]; simp [b₂]
    rw [h1]
    have hinv_pow : ∀ t : ℕ, t ≤ 64 → (next.symm ^ t) ((next ^ 2) b₂) = (next ^ (66 - t)) b₂ := by
      intro t ht
      apply (next ^ t).injective
      rw [hns_pow]
      conv_rhs => rw [← Perm.mul_apply, ← pow_add, show t + (66 - t) = 66 by omega, perm_pow_mod_64 hper₂ 66]
    rw [hinv_pow k.val (by omega), perm_pow_mod_64 hper₂]
  have hstep_match : ∀ m : Fin 32,
      stepIdx (!ε₁) j₂ (1 - m) = stepIdx ε₁ j₁ m := by
    intro m
    rw [hj2_eq]
    cases ε₁ <;> simp [stepIdx] <;> abel
  have hstep_match2 : ∀ m : Fin 32,
      stepIdx (!ε₁) j₂ (-m) = stepIdx ε₁ j₁ (m + 1) := by
    intro m
    rw [hj2_eq]
    cases ε₁ <;> simp [stepIdx] <;> abel
  have hfin32_one_sub : ∀ m : Fin 32, (1 - m).val = (33 - m.val) % 32 := by
    intro m
    rw [Fin.val_sub]
    have hm := m.isLt
    change (32 - m.val + 1) % 32 = (33 - m.val) % 32
    congr 1; omega
  have hfin64_sub_one : ∀ k : Fin 64, (k - 1).val = (k.val + 63) % 64 := by
    intro k
    rw [Fin.val_sub]
    have hk := k.isLt
    change (64 - 1 + k.val) % 64 = (k.val + 63) % 64
    congr 1; omega
  refine ⟨⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro k
    dsimp only [x]
    rw [← Perm.mul_apply, ← pow_succ']
    rw [perm_pow_mod_64 hper_d₁ (k.val + 1)]
    rfl
  · intro k
    dsimp only [y]
    have hk : (k + 1).val = (k.val + 1) % 64 := rfl
    rw [hk]
    by_cases hlt : k.val + 1 < 64
    · rw [Nat.mod_eq_of_lt hlt, pow_succ', Perm.mul_apply, next.apply_symm_apply]
    · have hk63 : k.val = 63 := by omega
      rw [hk63]
      simp only [Nat.reduceAdd, Nat.mod_self, pow_zero, Perm.one_apply]
      have h64 : (next.symm ^ 64) (r d₁) = r d₁ := by
        rw [← hper_rd₁_symm]; exact iterate_minimalPeriod_perm next.symm (r d₁)
      apply next.symm.injective
      rw [next.symm_apply_apply]
      have h64' : next.symm ((next.symm ^ 63) (r d₁)) = r d₁ := by
        simpa only [show (64 : ℕ) = 63 + 1 by rfl, pow_succ', Perm.mul_apply] using h64
      exact h64'.symm
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsub : (next ^ (j.val - i.val)) d₁ = d₁ := by
        apply (next ^ i.val).injective
        rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
        exact hij.symm
      exact perm_pow_ne_self_of_lt_minimalPeriod next d₁ (by omega) (by rw [hper_d₁]; omega) hsub
    · have hsub : (next ^ (i.val - j.val)) d₁ = d₁ := by
        apply (next ^ j.val).injective
        rw [← Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
        exact hij
      exact perm_pow_ne_self_of_lt_minimalPeriod next d₁ (by omega) (by rw [hper_d₁]; omega) hsub
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsub : (next.symm ^ (j.val - i.val)) (r d₁) = r d₁ := by
        apply (next.symm ^ i.val).injective
        rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
        exact hij.symm
      exact perm_pow_ne_self_of_lt_minimalPeriod next.symm (r d₁) (by omega)
        (by rw [hper_rd₁_symm]; omega) hsub
    · have hsub : (next.symm ^ (i.val - j.val)) (r d₁) = r d₁ := by
        apply (next.symm ^ j.val).injective
        rw [← Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
        exact hij
      exact perm_pow_ne_self_of_lt_minimalPeriod next.symm (r d₁) (by omega)
        (by rw [hper_rd₁_symm]; omega) hsub
  · intro i j hij
    apply hnot_same
    have h1 : next.SameCycle b₁ (x i) :=
      (sameCycle_iff_exists_nat_pow next b₁ (x i)).mpr ⟨(i.val + 1) % 64, (hx_eq_b₁ i).symm⟩
    have h2 : next.SameCycle b₂ (y j) :=
      (sameCycle_iff_exists_nat_pow next b₂ (y j)).mpr ⟨(66 - j.val) % 64, (hy_eq_b₂ j).symm⟩
    rw [hij] at h1
    exact h1.trans h2.symm
  · intro k
    rw [hx_eq_b₁ k]
    by_cases hpar : k.val % 2 = 0
    · let m : Fin 32 := ⟨k.val / 2, by omega⟩
      have hidx : (k.val + 1) % 64 = 2 * m.val + 1 := by dsimp [m]; omega
      rw [hidx, (hspec₁ m).2.1]
      simp [hpar]
    · let m : Fin 32 := ⟨((k.val + 1) % 64) / 2, by omega⟩
      have hidx : (k.val + 1) % 64 = 2 * m.val := by dsimp [m]; omega
      rw [hidx, (hspec₁ m).1]
      have : k.val % 2 = 1 := by omega
      simp [this]
  · intro k
    rw [hy_eq_b₂ k]
    by_cases hpar : k.val % 2 = 0
    · let m : Fin 32 := ⟨((66 - k.val) % 64) / 2, by omega⟩
      have hidx : (66 - k.val) % 64 = 2 * m.val := by dsimp [m]; omega
      rw [hidx, (hspec₂ m).1]
      simp [hpar]
    · let m : Fin 32 := ⟨((66 - k.val) % 64) / 2, by omega⟩
      have hidx : (66 - k.val) % 64 = 2 * m.val + 1 := by dsimp [m]; omega
      rw [hidx, (hspec₂ m).2.1]
      simp [hpar]
  · intro k
    rw [hx_eq_b₁ k, hy_eq_b₂ k]
    by_cases hpar : k.val % 2 = 0
    · let m : Fin 32 := ⟨k.val / 2, by omega⟩
      have hidx1 : (k.val + 1) % 64 = 2 * m.val + 1 := by dsimp [m]; omega
      have hidx2 : (66 - k.val) % 64 = 2 * (1 - m).val := by
        rw [hfin32_one_sub m]; dsimp [m]; omega
      rw [hidx1, hidx2, (hspec₁ m).2.2.2.1, (hspec₂ (1 - m)).2.2.1, hstep_match m]
    · let m : Fin 32 := ⟨k.val / 2, by omega⟩
      have hidx1 : (k.val + 1) % 64 = 2 * (m + 1).val := by
        change (k.val + 1) % 64 = 2 * ((m.val + 1) % 32)
        dsimp [m]; omega
      have hidx2 : (66 - k.val) % 64 = 2 * (-m).val + 1 := by
        change (66 - k.val) % 64 = 2 * ((32 - m.val) % 32) + 1
        dsimp [m]; omega
      rw [hidx1, hidx2, (hspec₁ (m + 1)).2.2.1, (hspec₂ (-m)).2.2.2.1, hstep_match2 m]
  · intro k hpar
    rw [hy_eq_b₂ k, hx_eq_b₁ (k - 1)]
    let m : Fin 32 := ⟨k.val / 2, by omega⟩
    have hidx1 : ((k - 1).val + 1) % 64 = 2 * m.val := by
      rw [hfin64_sub_one k]; dsimp [m]; omega
    have hidx2 : (66 - k.val) % 64 = 2 * (1 - m).val := by
      rw [hfin32_one_sub m]; dsimp [m]; omega
    rw [hidx1, hidx2, (hspec₁ m).2.2.2.2, (hspec₂ (1 - m)).2.2.2.2, hstep_match m]
    exact stepLetter_mul_not letter r₁ ε₁ (stepIdx ε₁ j₁ m)

end RFace

section Components

variable {D : Type*} [Fintype D]

theorem componentCount_eq_one_iff (r f : Perm D) [Nonempty D] :
    componentCount r f = 1 ↔ ∀ a b : D, components r f a b := by
  constructor
  · intro h a b
    have hcard : Fintype.card (Quotient (components r f)) = 1 := by
      simpa [componentCount] using (Nat.card_eq_fintype_card (α := Quotient (components r f))).symm.trans h
    have hsub : Subsingleton (Quotient (components r f)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (components r f) a) (Quotient.mk (components r f) b))
  · intro h
    have hsub : Subsingleton (Quotient (components r f)) := by
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound (h a b)
    obtain ⟨d₀⟩ := ‹Nonempty D›
    let _ : Unique (Quotient (components r f)) := uniqueOfSubsingleton (Quotient.mk _ d₀)
    simpa [componentCount] using (Nat.card_eq_fintype_card (α := Quotient (components r f))).trans Fintype.card_unique

theorem components_r_inv (r f : Perm D) (a b : D) :
    components r f (r a) b ↔ components r f a b := by
  have h : components r f a (r a) :=
    (show Perm.SameCycle.setoid r ≤ components r f from le_sup_left)
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r a))
  exact ⟨fun h1 => (components r f).trans h h1, fun h1 => (components r f).trans ((components r f).symm h) h1⟩

theorem components_f_inv (r f : Perm D) (a b : D) :
    components r f (f a) b ↔ components r f a b := by
  have h : components r f a (f a) :=
    (show Perm.SameCycle.setoid f ≤ components r f from le_sup_right)
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f a))
  exact ⟨fun h1 => (components r f).trans h h1, fun h1 => (components r f).trans ((components r f).symm h) h1⟩

theorem componentCount_subtype_comp (r f : Perm D) (d₀ : D) :
    componentCount
      (r.subtypePerm (p := fun d => components r f d d₀) (fun d => components_r_inv r f d d₀))
      (f.subtypePerm (p := fun d => components r f d d₀) (fun d => components_f_inv r f d d₀)) = 1 := by
  haveI : Nonempty {d : D // components r f d d₀} := ⟨⟨d₀, (components r f).refl d₀⟩⟩
  rw [componentCount_eq_one_iff]
  intro x y
  rw [components_subtype r f (fun d => components r f d d₀)
    (fun d => components_r_inv r f d d₀) (fun d => components_f_inv r f d d₀)]
  exact (components r f).trans x.property ((components r f).symm y.property)

end Components

section DipoleRepair

variable {A V R Q : Type} [Group A] [Group Q]

theorem dipole_repair_step {D : Type} [Fintype D]
    {r next : Perm D} {isBlack : D → Bool} {fac : D → V} {corner : D → A}
    (hi : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (hp : PlanarMap r next) (hconn : componentCount r next = 1)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d)
    (hfacR : ∀ d, fac (r d) = fac d)
    (hfacB : ∀ d, isBlack d = true → fac ((r * next) d) = fac d)
    (dip : DipoleData next isBlack fac corner)
    {k : ℕ} (hk1 : 1 ≤ k) (hk64 : k < 64)
    (hprev : ∀ j : Fin 64, j.val < k → r (dip.x j) = dip.y j) :
    let a := dip.x ⟨k, hk64⟩
    let b := dip.y ⟨k, hk64⟩
    let r' := rePair r a b
    let vt := r * next
    let vt' := r' * next
    Function.Involutive r' ∧
    (∀ d, r' d ≠ d) ∧
    PlanarMap r' next ∧
    (∀ d, isBlack (r' d) = !isBlack d) ∧
    (∀ d, isBlack (vt' d) = isBlack d) ∧
    (∀ d, fac (r' d) = fac d) ∧
    (∀ d, isBlack d = true → fac (vt' d) = fac d) ∧
    (∀ j : Fin 64, j.val ≤ k → r' (dip.x j) = dip.y j) ∧
    (r a = b → r' = r) ∧
    (r a ≠ b →
      let u := r a
      let v := r b
      vt.SameCycle u b ∧ u ≠ b ∧
      vt' b = dip.x ⟨k - 1, by omega⟩ ∧ vt' (dip.x ⟨k - 1, by omega⟩) = b ∧
      b ≠ dip.x ⟨k - 1, by omega⟩ ∧
      (∀ d, isBlack d = isBlack b →
        (¬ vt.SameCycle d u → cycleProd vt' corner d = cycleProd vt corner d) ∧
        (vt.SameCycle d u →
          vt'.SameCycle d b ∨ vt'.SameCycle d u) ∧
        (vt'.SameCycle d b → d = b ∨ d = dip.x ⟨k - 1, by omega⟩) ∧
        cycleProd vt corner u = cycleProd vt' corner u * cycleProd vt' corner b) ∧
      (∀ d, isBlack d = isBlack a →
        (¬ vt.SameCycle d a → ¬ vt.SameCycle d v → cycleProd vt' corner d = cycleProd vt corner d)) ∧
      ((componentCount r' next = 1 ∧ ¬ vt.SameCycle a v ∧
          cycleProd vt' corner a = cycleProd vt corner a * cycleProd vt corner v ∧
          ∀ d, isBlack d = isBlack a → (vt.SameCycle d a ∨ vt.SameCycle d v) → vt'.SameCycle d a) ∨
       (componentCount r' next = 2 ∧ vt.SameCycle a v ∧ a ≠ v ∧
          ¬ components r' next (dip.x 0) u ∧
          (∀ d, components r' next d (dip.x 0) ∨ components r' next d u) ∧
          components r' next a (dip.x 0) ∧ components r' next v u ∧
          cycleProd vt corner a = cycleProd vt' corner a * cycleProd vt' corner v ∧
          ∀ d, isBlack d = isBlack a → vt.SameCycle d a →
            (vt'.SameCycle d a ∨ vt'.SameCycle d v)))) := by
  intro a b r' vt vt'
  haveI : Nonempty D := ⟨a⟩
  have hcol_ab : isBlack a ≠ isBlack b := by
    dsimp only [a, b]
    rw [dip.hx_black, dip.hy_black]
    cases h : (k % 2 == 1) <;> simp at h ⊢ <;> omega
  have hcol_ra : isBlack (r a) = isBlack b := by
    rw [hrB]; cases hb : isBlack b <;> cases ha : isBlack a <;> simp [ha, hb] at hcol_ab ⊢
  have hcol_rb : isBlack a = isBlack (r b) := by
    rw [hrB]; cases hb : isBlack b <;> cases ha : isBlack a <;> simp [ha, hb] at hcol_ab ⊢
  have hab_ne : a ≠ b := dip.hxy_disj _ _
  let prevIdx : Fin 64 := ⟨k - 1, by omega⟩
  have hprev_succ : prevIdx + 1 = ⟨k, hk64⟩ := by
    apply Fin.ext; change (k - 1 + 1) % 64 = k; omega
  have hr_prev : r (dip.x prevIdx) = dip.y prevIdx := hprev prevIdx (by dsimp [prevIdx]; omega)
  have hvt_b : vt b = dip.x prevIdx := by
    change r (next (dip.y ⟨k, hk64⟩)) = dip.x prevIdx
    rw [← hprev_succ, dip.hy_next prevIdx, ← hr_prev, hi]
  have hvt_prev : vt (dip.x prevIdx) = r a := by
    change r (next (dip.x prevIdx)) = r (dip.x ⟨k, hk64⟩)
    rw [dip.hx_next prevIdx, hprev_succ]
  have hcy_ub : vt.SameCycle (r a) b := by
    have h2 : (vt ^ 2) b = r a := by rw [pow_two, Perm.mul_apply, hvt_b, hvt_prev]
    exact ((sameCycle_iff_exists_nat_pow vt b (r a)).mpr ⟨2, h2⟩).symm
  have hi' : Function.Involutive r' := rePair_involutive r hi a b
  have hn' : ∀ d, r' d ≠ d := rePair_ne r hn a b
  have hp' : PlanarMap r' next :=
    planar_rePair_allow r next hi hn isBlack hvB hcol_ab hcol_ra hcol_rb hcy_ub hp
  have hrB' : ∀ d, isBlack (r' d) = !isBlack d :=
    rePair_labels r isBlack Bool.not hrB hcol_ra
  have hvB' : ∀ d, isBlack (vt' d) = isBlack d :=
    rePair_color r next hi isBlack hvB hcol_ra hcol_rb
  have hfacR' : ∀ d, fac (r' d) = fac d :=
    rePair_labels r fac id hfacR (by rw [hfacR, dip.hxy_fac])
  have hfacB' : ∀ d, isBlack d = true → fac (vt' d) = fac d := by
    intro d hd
    have hvt_eq : vt' = Equiv.swap (r a) b * (Equiv.swap a (r b) * vt) :=
      rePair_vertex r next hi a b
    rw [hvt_eq, Perm.mul_apply, Perm.mul_apply]
    have hvd : isBlack (vt d) = true := by rw [hvB, hd]
    have hfac_vt : fac (vt d) = fac d := hfacB d hd
    have hswap1 : fac (Equiv.swap a (r b) (vt d)) = fac (vt d) := by
      apply color_swap fac
      rw [hfacR, dip.hxy_fac]
    have hswap2 : fac (Equiv.swap (r a) b (Equiv.swap a (r b) (vt d))) =
        fac (Equiv.swap a (r b) (vt d)) := by
      apply color_swap fac
      rw [hfacR, dip.hxy_fac]
    rw [hswap2, hswap1, hfac_vt]
  have hkeep : ∀ j : Fin 64, j.val ≤ k → r' (dip.x j) = dip.y j := by
    intro j hj
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, hk64⟩ := Fin.ext hjk
      rw [hj_eq]
      exact rePair_apply_a r hn hab_ne
    · have hjlt : j.val < k := by omega
      have hjne : j ≠ ⟨k, hk64⟩ := fun h => hjk (congrArg Fin.val h)
      have h1 : dip.x j ≠ a := fun h => hjne (dip.hx_inj h)
      have h2 : dip.x j ≠ b := dip.hxy_disj _ _
      have h3 : r (dip.x j) ≠ a := by rw [hprev j hjlt]; exact (dip.hxy_disj _ _).symm
      have h4 : r (dip.x j) ≠ b := by rw [hprev j hjlt]; exact fun h => hjne (dip.hy_inj h)
      rw [rePair_other_edge r hi h1 h2 h3 h4, hprev j hjlt]
  have hsame_eq : r a = b → r' = r := by
    intro h
    dsimp only [r', rePair]
    rw [h, Equiv.swap_self]
    change 1 * r * 1 = r
    simp
  refine ⟨hi', hn', hp', hrB', hvB', hfacR', hfacB', hkeep, hsame_eq, ?_⟩
  intro hrne
  let u := r a
  let v := r b
  have hvt_eq : vt' = Equiv.swap u b * (Equiv.swap a v * vt) :=
    rePair_vertex r next hi a b
  let vt_mid := Equiv.swap a v * vt
  have hb_prev_ne : b ≠ dip.x prevIdx := (dip.hxy_disj _ _).symm
  have ha_ne_v : a ≠ v := by
    intro h; apply hrne; rw [h, hi]
  have hcol_mid : ∀ d, isBlack (vt_mid d) = isBlack d := by
    intro d
    change isBlack (Equiv.swap a v (vt d)) = isBlack d
    rw [color_swap isBlack hcol_rb, hvB]
  have hvt_mid_eq_b : ∀ d, isBlack d = isBlack b → vt_mid d = vt d := by
    intro d hd
    change Equiv.swap a v (vt d) = vt d
    have hvd : isBlack (vt d) = isBlack b := by rw [hvB, hd]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; rw [h] at hvd; exact hcol_ab hvd
    · intro h; rw [h, ← hcol_rb] at hvd; exact hcol_ab hvd
  have hvt'_eq_a : ∀ d, isBlack d = isBlack a → vt' d = vt_mid d := by
    intro d hd
    rw [hvt_eq, Perm.mul_apply]
    have hvd : isBlack (vt_mid d) = isBlack a := by rw [hcol_mid, hd]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; rw [h, hcol_ra] at hvd; exact hcol_ab hvd.symm
    · intro h; rw [h] at hvd; exact hcol_ab hvd.symm
  have hvt'_b : vt' b = dip.x prevIdx := by
    rw [hvt_eq, Perm.mul_apply, hvt_mid_eq_b b rfl, hvt_b]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have : vt (dip.x prevIdx) = vt u := congrArg vt h
      have hxu : dip.x prevIdx ≠ u := fun h' => by
        have h1 : dip.x prevIdx = r a := h'
        have h2 : dip.y prevIdx = a := by rw [← hr_prev, h1, hi]
        exact dip.hxy_disj _ _ h2.symm
      exact hxu h
    · exact hb_prev_ne.symm
  have hvt'_prev : vt' (dip.x prevIdx) = b := by
    have hprevB : isBlack (dip.x prevIdx) = isBlack b := by
      rw [← hvt_b, hvB]
    rw [hvt_eq, Perm.mul_apply, hvt_mid_eq_b _ hprevB, hvt_prev, Equiv.swap_apply_left]
  -- Helper: vt' agrees with (swap u b * vt) on isBlack = isBlack b, and with (swap a v * vt) on isBlack = isBlack a
  have hpow_b : ∀ d, isBlack d = isBlack b → ∀ n, (vt' ^ n) d = ((Equiv.swap u b * vt) ^ n) d := by
    intro d hd n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih]
      have hB : isBlack (((Equiv.swap u b * vt) ^ n) d) = isBlack b := by
        clear ih
        induction n with
        | zero => exact hd
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply]
          change isBlack (Equiv.swap u b (vt _)) = isBlack b
          rw [color_swap isBlack hcol_ra, hvB, ihm]
      change vt' (((Equiv.swap u b * vt) ^ n) d) = (Equiv.swap u b * vt) (((Equiv.swap u b * vt) ^ n) d)
      rw [hvt_eq, Perm.mul_apply, hvt_mid_eq_b _ hB]
      rfl
  have hpow_a : ∀ d, isBlack d = isBlack a → ∀ n, (vt' ^ n) d = (vt_mid ^ n) d := by
    intro d hd n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih]
      have hB : isBlack ((vt_mid ^ n) d) = isBlack a := by
        clear ih
        induction n with
        | zero => exact hd
        | succ m ihm => rw [pow_succ', Perm.mul_apply, hcol_mid, ihm]
      exact hvt'_eq_a _ hB
  have hcp_b : ∀ d, isBlack d = isBlack b →
      cycleProd vt' corner d = cycleProd (Equiv.swap u b * vt) corner d := by
    intro d hd
    have hm : Function.minimalPeriod vt' d = Function.minimalPeriod (Equiv.swap u b * vt) d := by
      apply minimalPeriod_eq_of_pow vt' d (minimalPeriod_perm_pos _ d)
      · rw [hpow_b d hd, iterate_minimalPeriod_perm]
      · intro n hn0 hnm
        rw [hpow_b d hd]
        exact perm_pow_ne_self_of_lt_minimalPeriod _ d hn0 hnm
    unfold cycleProd cycleList
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn]; exact hm
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      rw [hpow_b d hd]
  have hcp_a : ∀ d, isBlack d = isBlack a →
      cycleProd vt' corner d = cycleProd vt_mid corner d := by
    intro d hd
    have hm : Function.minimalPeriod vt' d = Function.minimalPeriod vt_mid d := by
      apply minimalPeriod_eq_of_pow vt' d (minimalPeriod_perm_pos _ d)
      · rw [hpow_a d hd, iterate_minimalPeriod_perm]
      · intro n hn0 hnm
        rw [hpow_a d hd]
        exact perm_pow_ne_self_of_lt_minimalPeriod _ d hn0 hnm
    unfold cycleProd cycleList
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn]; exact hm
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      rw [hpow_a d hd]
  have hsc_b_iff : ∀ d₁ d₂, isBlack d₁ = isBlack b →
      (vt'.SameCycle d₁ d₂ ↔ (Equiv.swap u b * vt).SameCycle d₁ d₂) := by
    intro d₁ d₂ hd₁
    simp only [sameCycle_iff_exists_nat_pow, hpow_b d₁ hd₁]
  have hsc_a_iff : ∀ d₁ d₂, isBlack d₁ = isBlack a →
      (vt'.SameCycle d₁ d₂ ↔ vt_mid.SameCycle d₁ d₂) := by
    intro d₁ d₂ hd₁
    simp only [sameCycle_iff_exists_nat_pow, hpow_a d₁ hd₁]
  -- Now prove the properties for color b and color a
  have hfor_b : ∀ d, isBlack d = isBlack b →
      (¬ vt.SameCycle d u → cycleProd vt' corner d = cycleProd vt corner d) ∧
      (vt.SameCycle d u → vt'.SameCycle d b ∨ vt'.SameCycle d u) ∧
      (vt'.SameCycle d b → d = b ∨ d = dip.x prevIdx) ∧
      cycleProd vt corner u = cycleProd vt' corner u * cycleProd vt' corner b := by
    intro d hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnu
      rw [hcp_b d hd]
      exact cycleProd_swap_away vt corner hnu (fun h => hnu (h.trans hcy_ub.symm))
    · intro hdu
      rw [hsc_b_iff d b hd, hsc_b_iff d u hd]
      -- In (swap u b * vt), every element of vt-cycle of u lies in either the cycle of b or u
      by_contra hneither
      push Not at hneither
      have hsc_swap : ¬ (Equiv.swap u b * vt).SameCycle u b := swap_splits vt hrne hcy_ub
      have hret : Equiv.swap u b * (Equiv.swap u b * vt) = vt := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hnot_in : ¬ vt.SameCycle d u := by
        rw [← hret]
        intro h
        obtain ⟨n, hn_eq⟩ := (sameCycle_iff_exists_nat_pow _ d u).mp h
        -- Track by induction on n: if d is not in same (swap u b * vt)-cycle as u or b,
        -- then (vt ^ n) d = ((swap u b * vt) ^ n) d!
        have htrack : ∀ t, ((Equiv.swap u b * (Equiv.swap u b * vt)) ^ t) d =
            ((Equiv.swap u b * vt) ^ t) d := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [pow_succ', Perm.mul_apply, iht]
            have hsc1 : (Equiv.swap u b * vt).SameCycle d (((Equiv.swap u b * vt) ^ (t + 1)) d) :=
              (sameCycle_iff_exists_nat_pow _ d _).mpr ⟨t + 1, rfl⟩
            have hstep : (Equiv.swap u b * (Equiv.swap u b * vt)) (((Equiv.swap u b * vt) ^ t) d) =
                Equiv.swap u b (((Equiv.swap u b * vt) ^ (t + 1)) d) := by
              rw [Perm.mul_apply, ← Perm.mul_apply (Equiv.swap u b * vt), ← pow_succ']
            rw [hstep]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun he => hneither.2 ((sameCycle_iff_exists_nat_pow _ d u).mpr ⟨t + 1, he⟩))
              (fun he => hneither.1 ((sameCycle_iff_exists_nat_pow _ d b).mpr ⟨t + 1, he⟩))
        rw [htrack n] at hn_eq
        exact hneither.2 ((sameCycle_iff_exists_nat_pow _ d u).mpr ⟨n, hn_eq⟩)
      exact hnot_in hdu
    · intro hdb
      obtain ⟨n, hn_eq⟩ := (sameCycle_iff_exists_nat_pow vt' b d).mp hdb.symm
      have h2 : ∀ t, (vt' ^ t) b = if t % 2 = 0 then b else dip.x prevIdx := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', Perm.mul_apply, iht]
          split_ifs with hpar hpar2
          · omega
          · exact hvt'_b
          · exact hvt'_prev
          · omega
      rw [← hn_eq, h2 n]
      split_ifs <;> simp
    · rw [hcp_b u hcol_ra, hcp_b b rfl]
      exact cycleProd_swap_split vt corner hrne hcy_ub
  have hfor_a_away : ∀ d, isBlack d = isBlack a →
      ¬ vt.SameCycle d a → ¬ vt.SameCycle d v → cycleProd vt' corner d = cycleProd vt corner d := by
    intro d hd hna hnv
    rw [hcp_a d hd]
    exact cycleProd_swap_away vt corner hna hnv
  -- Now compare componentCount r' next vs componentCount r next!
  have hj : components r next = joinPair (components r' next) u b :=
    components_conjugate_swap r next (sameCycle_mul_le_components r next hcy_ub)
  have hcountR : cycleCount r' = cycleCount r := cycleCount_rePair r a b
  have hmid_ub : vt_mid.SameCycle u b :=
    (swap_sameCycle_away vt isBlack hvB a v u b
      (by rw [hcol_ra]; exact hcol_ab.symm) (by rw [← hcol_rb, hcol_ra]; exact hcol_ab.symm)).mpr hcy_ub
  have hsplit_ub : cycleCount vt' = cycleCount vt_mid + 1 := by
    have h := cycles_card_swap_of_same vt_mid hrne hmid_ub
    have heq : Equiv.swap u b * vt_mid = vt' := hvt_eq.symm
    rw [heq] at h
    simpa only [cycleCount, Nat.card_eq_fintype_card] using h
  refine ⟨hcy_ub, hrne, hvt'_b, hvt'_prev, hb_prev_ne, hfor_b, hfor_a_away, ?_⟩
  by_cases hcomp_ub : components r' next u b
  · left
    have hcomp1 : componentCount r' next = 1 := by
      have h : componentCount r next = componentCount r' next := by
        simp only [componentCount, hj, joinPair_eq_of_rel _ hcomp_ub]
      omega
    have hcv_eq : cycleCount vt' = cycleCount vt := by
      dsimp [PlanarMap] at hp hp'
      change cycleCount (r' * next) = cycleCount (r * next)
      omega
    have hnot_av : ¬ vt.SameCycle a v := by
      intro hsc
      have hs := cycles_card_swap_of_same vt ha_ne_v hsc
      have hs' : cycleCount vt_mid = cycleCount vt + 1 := by
        simpa only [vt_mid, cycleCount, Nat.card_eq_fintype_card] using hs
      omega
    refine ⟨hcomp1, hnot_av, ?_, ?_⟩
    · rw [hcp_a a rfl]
      exact cycleProd_swap_merge vt corner hnot_av
    · intro d hd hor
      rw [hsc_a_iff d a hd]
      have hsc_av : vt_mid.SameCycle a v := swap_merges vt hnot_av
      have htrack : ∀ z, ¬ vt_mid.SameCycle z a → ¬ vt_mid.SameCycle z v →
          ∀ t, (vt ^ t) z = (vt_mid ^ t) z := by
        intro z hza hzv t
        induction t with
        | zero => rfl
        | succ t iht =>
          have hret : Equiv.swap a v * vt_mid = vt := by
            dsimp [vt_mid]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [pow_succ', Perm.mul_apply, iht]
          have hstep : vt ((vt_mid ^ t) z) = Equiv.swap a v ((vt_mid ^ (t + 1)) z) := by
            conv_lhs => rw [← hret, Perm.mul_apply]
            rw [← Perm.mul_apply vt_mid, ← pow_succ']
          rw [hstep]
          have hsc1 : vt_mid.SameCycle z ((vt_mid ^ (t + 1)) z) :=
            (sameCycle_iff_exists_nat_pow vt_mid z _).mpr ⟨t + 1, rfl⟩
          exact Equiv.swap_apply_of_ne_of_ne
            (fun he => hza (he ▸ hsc1)) (fun he => hzv (he ▸ hsc1))
      by_contra hna
      have hnv : ¬ vt_mid.SameCycle d v := fun h => hna (h.trans hsc_av.symm)
      rcases hor with hda | hdv
      · obtain ⟨n, hn_eq⟩ := (sameCycle_iff_exists_nat_pow vt d a).mp hda
        rw [htrack d hna hnv n] at hn_eq
        exact hna ((sameCycle_iff_exists_nat_pow vt_mid d a).mpr ⟨n, hn_eq⟩)
      · obtain ⟨n, hn_eq⟩ := (sameCycle_iff_exists_nat_pow vt d v).mp hdv
        rw [htrack d hna hnv n] at hn_eq
        exact hnv ((sameCycle_iff_exists_nat_pow vt_mid d v).mpr ⟨n, hn_eq⟩)
  · right
    have hcomp2 : componentCount r' next = 2 := by
      have h : componentCount r next + 1 = componentCount r' next := by
        simpa only [componentCount, hj] using card_joinPair (components r' next) hcomp_ub
      omega
    have hcv_eq : cycleCount vt' = cycleCount vt + 2 := by
      dsimp [PlanarMap] at hp hp'
      change cycleCount (r' * next) = cycleCount (r * next) + 2
      omega
    have hsc_av : vt.SameCycle a v := by
      by_contra hns
      have hm := cycleCount_swap_of_not_same vt hns
      change cycleCount vt_mid + 1 = cycleCount vt at hm
      omega
    have hx0_a : components r' next a (dip.x 0) := by
      have hpow : (next ^ k) (dip.x 0) = a := by
        have hstep : ∀ t (ht : t < 64), (next ^ t) (dip.x 0) = dip.x ⟨t, ht⟩ := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht
            rw [pow_succ', Perm.mul_apply, iht (by omega), dip.hx_next]
            congr 1; apply Fin.ext; change (t + 1) % 64 = t + 1; omega
        exact hstep k hk64
      have h0a : components r' next (dip.x 0) a :=
        (show Perm.SameCycle.setoid next ≤ components r' next from le_sup_right)
          ((sameCycle_iff_exists_nat_pow next (dip.x 0) a).mpr ⟨k, hpow⟩)
      exact (components r' next).symm h0a
    have hab_comp : components r' next a b := by
      have hrab : r' a = b := rePair_apply_a r hn hab_ne
      exact (show Perm.SameCycle.setoid r' ≤ components r' next from le_sup_left)
        (hrab ▸ Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' a))
    have hx0_b : components r' next (dip.x 0) b :=
      (components r' next).trans ((components r' next).symm hx0_a) hab_comp
    have hnot_x0_u : ¬ components r' next (dip.x 0) u := fun h =>
      hcomp_ub ((components r' next).trans ((components r' next).symm h) hx0_b)
    have hvu : components r' next v u := by
      have hruv : r' u = v := rePair_apply_reverse_a r hn hab_ne
      have huv : components r' next u v :=
        (show Perm.SameCycle.setoid r' ≤ components r' next from le_sup_left)
          (hruv ▸ Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' u))
      exact (components r' next).symm huv
    have hcov : ∀ d, components r' next d (dip.x 0) ∨ components r' next d u := by
      intro d
      have hall : components r next d (dip.x 0) := (componentCount_eq_one_iff r next).mp hconn d (dip.x 0)
      rw [hj] at hall
      have hjp : ∀ x y, joinPair (components r' next) u b x y →
          components r' next x y ∨
          (components r' next x u ∧ components r' next b y) ∨
          (components r' next x b ∧ components r' next u y) := by
        let s := components r' next
        let hst : Setoid D :=
          { r := fun x y => s x y ∨ (s x u ∧ s b y) ∨ (s x b ∧ s u y)
            iseqv :=
              { refl := fun x => Or.inl (s.refl x)
                symm := fun {x y} h => by
                  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl (s.symm h)
                  · exact Or.inr (Or.inr ⟨s.symm h2, s.symm h1⟩)
                  · exact Or.inr (Or.inl ⟨s.symm h2, s.symm h1⟩)
                trans := fun {x y z} h1 h2 => by
                  rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
                  rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
                  · exact Or.inl (s.trans h1 h2)
                  · exact Or.inr (Or.inl ⟨s.trans h1 h2a, h2b⟩)
                  · exact Or.inr (Or.inr ⟨s.trans h1 h2a, h2b⟩)
                  · exact Or.inr (Or.inl ⟨h1a, s.trans h1b h2⟩)
                  · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
                  · exact Or.inl (s.trans h1a h2b)
                  · exact Or.inr (Or.inr ⟨h1a, s.trans h1b h2⟩)
                  · exact Or.inl (s.trans h1a h2b)
                  · exact Or.inr (Or.inr ⟨h1a, h2b⟩) } }
        have hle : joinPair s u b ≤ hst :=
          joinPair_le (fun _ _ h => Or.inl h) (Or.inr (Or.inl ⟨s.refl u, s.refl b⟩))
        exact fun x y h => hle h
      rcases hjp d (dip.x 0) hall with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inl ((components r' next).trans h1 ((components r' next).symm hx0_b))
    refine ⟨hcomp2, hsc_av, ha_ne_v, hnot_x0_u, hcov, hx0_a, hvu, ?_, ?_⟩
    · rw [hcp_a a rfl, hcp_a v hcol_rb.symm]
      exact cycleProd_swap_split vt corner ha_ne_v hsc_av
    · intro d hd hda
      rw [hsc_a_iff d a hd, hsc_a_iff d v hd]
      by_contra hneither
      push Not at hneither
      have hret : Equiv.swap a v * vt_mid = vt := by
        dsimp [vt_mid]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have htrack : ∀ t, (vt ^ t) d = (vt_mid ^ t) d := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [pow_succ', Perm.mul_apply, iht]
          have hstep : vt ((vt_mid ^ t) d) = Equiv.swap a v ((vt_mid ^ (t + 1)) d) := by
            conv_lhs => rw [← hret, Perm.mul_apply]
            rw [← Perm.mul_apply vt_mid, ← pow_succ']
          rw [hstep]
          have hsc1 : vt_mid.SameCycle d ((vt_mid ^ (t + 1)) d) :=
            (sameCycle_iff_exists_nat_pow vt_mid d _).mpr ⟨t + 1, rfl⟩
          exact Equiv.swap_apply_of_ne_of_ne
            (fun he => hneither.1 (he ▸ hsc1)) (fun he => hneither.2 (he ▸ hsc1))
      obtain ⟨n, hn_eq⟩ := (sameCycle_iff_exists_nat_pow vt d a).mp hda
      rw [htrack n] at hn_eq
      exact hneither.1 ((sameCycle_iff_exists_nat_pow vt_mid d a).mpr ⟨n, hn_eq⟩)

theorem dipole_repair_val {D : Type} [Fintype D]
    {r next : Perm D} {isBlack : D → Bool} {fac : D → V} {corner : D → A}
    {e : V → A →* Q} {val : D → Q}
    (hi : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (hrB : ∀ d, isBlack (r d) = !isBlack d)
    (hvB : ∀ d, isBlack ((r * next) d) = isBlack d)
    (hfacB : ∀ d, isBlack d = true → fac ((r * next) d) = fac d)
    (hvalW : ∀ d, isBlack d = false → val ((r * next) d) = val d)
    (hvalC : ∀ d, isBlack d = true → val (next d) = val (r d) * e (fac d) (corner d))
    (dip : DipoleData next isBlack fac corner)
    {k : ℕ} (hk1 : 1 ≤ k) (hk64 : k < 64)
    (hprev : ∀ j : Fin 64, j.val < k → r (dip.x j) = dip.y j) :
    let a := dip.x ⟨k, hk64⟩
    let b := dip.y ⟨k, hk64⟩
    let r' := rePair r a b
    (∀ d, isBlack d = false → val ((r' * next) d) = val d) ∧
    (∀ d, isBlack d = true → val (next d) = val (r' d) * e (fac d) (corner d)) := by
  intro a b r'
  have hab_ne : a ≠ b := dip.hxy_disj _ _
  let prevIdx : Fin 64 := ⟨k - 1, by omega⟩
  have hprev_succ : prevIdx + 1 = ⟨k, hk64⟩ := by
    apply Fin.ext; change (k - 1 + 1) % 64 = k; omega
  have hr_prev : r (dip.x prevIdx) = dip.y prevIdx := hprev prevIdx (by dsimp [prevIdx]; omega)
  have hvt_b : (r * next) b = dip.x prevIdx := by
    change r (next (dip.y ⟨k, hk64⟩)) = dip.x prevIdx
    rw [← hprev_succ, dip.hy_next prevIdx, ← hr_prev, hi]
  have hvt_prev : (r * next) (dip.x prevIdx) = r a := by
    change r (next (dip.x prevIdx)) = r (dip.x ⟨k, hk64⟩)
    rw [dip.hx_next prevIdx, hprev_succ]
  have hcol_ab : isBlack a ≠ isBlack b := by
    dsimp only [a, b]
    rw [dip.hx_black, dip.hy_black]
    cases hk2 : (k % 2 == 1) <;> simp at hk2 ⊢ <;> omega
  have hcol_rb : isBlack a = isBlack (r b) := by
    rw [hrB]; cases ha : isBlack a <;> cases hb : isBlack b <;> simp [ha, hb] at hcol_ab ⊢
  have hcol_ra : isBlack (r a) = isBlack b := by
    rw [hrB]; cases ha : isBlack a <;> cases hb : isBlack b <;> simp [ha, hb] at hcol_ab ⊢
  have hval_a_rb : isBlack a = false → val a = val (r b) := by
    intro haW
    have hk_even : k % 2 = 0 := by
      have := dip.hx_black ⟨k, hk64⟩
      dsimp only [a] at haW; rw [haW] at this; simp at this; omega
    have hbB : isBlack b = true := by
      dsimp only [b]; rw [dip.hy_black]; simp [hk_even]
    have hprevB : isBlack (dip.x prevIdx) = true := by
      rw [dip.hx_black]; dsimp [prevIdx]; simp [show (k - 1) % 2 = 1 by omega]
    have h1 := hvalC (dip.x prevIdx) hprevB
    have h2 := hvalC b hbB
    have hnx : next (dip.x prevIdx) = a := by rw [dip.hx_next prevIdx, hprev_succ]
    have hny : next b = dip.y prevIdx := by dsimp [b]; rw [← hprev_succ, dip.hy_next prevIdx]
    rw [hnx, hr_prev] at h1
    rw [hny] at h2
    have hfac_eq : fac (dip.x prevIdx) = fac b := by
      rw [← hvt_b]; exact hfacB b hbB
    have hmul : corner b * corner (dip.x prevIdx) = 1 := by
      have := dip.hxy_corner ⟨k, hk64⟩ hk_even
      have hsub : (⟨k, hk64⟩ : Fin 64) - 1 = prevIdx := by
        apply Fin.ext
        rw [Fin.val_sub]
        dsimp [prevIdx]
        omega
      rwa [hsub] at this
    rw [h1, h2, hfac_eq, mul_assoc, ← map_mul, hmul, map_one, mul_one]
  have hval_b_ra : isBlack b = false → val b = val (r a) := by
    intro hbW
    have h1 := hvalW b hbW
    have hprevW : isBlack (dip.x prevIdx) = false := by
      rw [← hvt_b, hvB, hbW]
    have h2 := hvalW (dip.x prevIdx) hprevW
    rw [hvt_b] at h1
    rw [hvt_prev] at h2
    exact (h2.trans h1).symm
  constructor
  · intro d hd
    have hvt_eq : r' * next = Equiv.swap (r a) b * (Equiv.swap a (r b) * (r * next)) :=
      rePair_vertex r next hi a b
    rw [hvt_eq, Perm.mul_apply, Perm.mul_apply]
    have hvd : isBlack ((r * next) d) = false := by rw [hvB, hd]
    have hstep1 : val (Equiv.swap a (r b) ((r * next) d)) = val ((r * next) d) := by
      by_cases haW : isBlack a = false
      · exact color_swap val (hval_a_rb haW) _
      · have hne1 : (r * next) d ≠ a := fun h => haW (h ▸ hvd)
        have hne2 : (r * next) d ≠ r b := fun h => haW (hcol_rb.trans (h ▸ hvd))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hstep2 : val (Equiv.swap (r a) b (Equiv.swap a (r b) ((r * next) d))) =
        val (Equiv.swap a (r b) ((r * next) d)) := by
      by_cases hbW : isBlack b = false
      · exact color_swap val (hval_b_ra hbW).symm _
      · have hmidW : isBlack (Equiv.swap a (r b) ((r * next) d)) = false := by
          rw [color_swap isBlack hcol_rb, hvd]
        have hne1 : Equiv.swap a (r b) ((r * next) d) ≠ b := fun h => hbW (h ▸ hmidW)
        have hne2 : Equiv.swap a (r b) ((r * next) d) ≠ r a :=
          fun h => hbW (hcol_ra.symm.trans (h ▸ hmidW))
        rw [Equiv.swap_apply_of_ne_of_ne hne2 hne1]
    rw [hstep2, hstep1, hvalW d hd]
  · intro d hd
    have hval_r' : val (r' d) = val (r d) := by
      have hrdW : isBlack (r d) = false := by rw [hrB, hd]; rfl
      by_cases h1 : d = a
      · subst h1
        rw [rePair_apply_a r hn hab_ne]
        exact hval_b_ra (hcol_ra.symm.trans hrdW)
      · by_cases h2 : d = b
        · subst h2
          have hr'b : r' b = a := by rw [← rePair_apply_a r hn hab_ne, rePair_involutive r hi]
          rw [hr'b]
          exact hval_a_rb (hcol_rb.trans hrdW)
        · by_cases h3 : r d = a
          · have hd_eq : d = r a := by rw [← h3, hi]
            rw [hd_eq, rePair_apply_reverse_a r hn hab_ne, hi]
            exact (hval_a_rb (h3 ▸ hrdW)).symm
          · by_cases h4 : r d = b
            · have hd_eq : d = r b := by rw [← h4, hi]
              have hr'rb : r' (r b) = r a := by
                rw [← rePair_apply_reverse_a r hn hab_ne, rePair_involutive r hi]
              rw [hd_eq, hr'rb, hi]
              exact (hval_b_ra (h4 ▸ hrdW)).symm
            · rw [rePair_other_edge r hi h1 h2 h3 h4]
    rw [hval_r']
    exact hvalC d hd

end DipoleRepair

end FreeProdSC

namespace FreeProdSC

open Equiv OAI.Release075 OAI.Release075.PermCycles
open scoped BigOperators Classical

section ClosedSphereSection

variable {A V R : Type} [Group A]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)

structure ClosedSphere where
  Dart : Type
  [finiteDart : Fintype Dart]
  reverse : Perm Dart
  next : Perm Dart
  reverse_involutive : Function.Involutive reverse
  reverse_ne : ∀ d, reverse d ≠ d
  planar : PlanarMap reverse next
  isBlack : Dart → Bool
  isBlack_reverse : ∀ d, isBlack (reverse d) = !isBlack d
  isBlack_vert : ∀ d, isBlack ((reverse * next) d) = isBlack d
  fac : Dart → V
  fac_reverse : ∀ d, fac (reverse d) = fac d
  fac_vert_black : ∀ d, isBlack d = true → fac ((reverse * next) d) = fac d
  corner : Dart → A
  faces : ∀ d, IsRFace tag letter next isBlack fac corner d

instance (S : ClosedSphere tag letter) : Fintype S.Dart := S.finiteDart

noncomputable def ClosedSphere.restrict {tag : R → Fin 32 → V} {letter : R → Fin 32 → A}
    (S : ClosedSphere tag letter) (p : S.Dart → Prop)
    (hr : ∀ d, p (S.reverse d) ↔ p d) (hn : ∀ d, p (S.next d) ↔ p d) :
    ClosedSphere tag letter where
  Dart := {d : S.Dart // p d}
  finiteDart := inferInstance
  reverse := S.reverse.subtypePerm hr
  next := S.next.subtypePerm hn
  reverse_involutive := fun x => Subtype.ext (S.reverse_involutive x.val)
  reverse_ne := fun x h => S.reverse_ne x.val (congrArg Subtype.val h)
  planar := S.planar.restrict p hr hn
  isBlack := fun x => S.isBlack x.val
  isBlack_reverse := fun x => S.isBlack_reverse x.val
  isBlack_vert := fun x => S.isBlack_vert x.val
  fac := fun x => S.fac x.val
  fac_reverse := fun x => S.fac_reverse x.val
  fac_vert_black := fun x hx => S.fac_vert_black x.val hx
  corner := fun x => S.corner x.val
  faces := fun x => (S.faces x.val).subtype tag letter hn

theorem subtype_vert_eq {D : Type*} (r next : Perm D) (p : D → Prop)
    (hr : ∀ d, p (r d) ↔ p d) (hn : ∀ d, p (next d) ↔ p d) :
    r.subtypePerm hr * next.subtypePerm hn =
      (r * next).subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hr (next d)).trans (hn d)) := by
  ext x; rfl

theorem cycleProd_subtype_vert {D : Type*} [Fintype D] (r next : Perm D) (p : D → Prop)
    (hr : ∀ d, p (r d) ↔ p d) (hn : ∀ d, p (next d) ↔ p d)
    (c : D → A) (x : {d : D // p d}) :
    cycleProd (r.subtypePerm hr * next.subtypePerm hn) (fun y => c y.val) x =
      cycleProd (r * next) c x.val := by
  rw [subtype_vert_eq r next p hr hn, cycleProd_subtypePerm]

theorem subtype_sameCycle_iff {D : Type*} [Fintype D] (f : Perm D) (p : D → Prop)
    (hp : ∀ d, p (f d) ↔ p d) (x y : {d : D // p d}) :
    (f.subtypePerm hp).SameCycle x y ↔ f.SameCycle x.val y.val := by
  have hpow : ∀ k, ((f.subtypePerm hp ^ k) x).val = (f ^ k) x.val := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]; exact congrArg f ih
  simp only [sameCycle_iff_exists_nat_pow, Subtype.ext_iff, hpow]

theorem sameCycle_subtype_vert {D : Type*} [Fintype D] (r next : Perm D) (p : D → Prop)
    (hr : ∀ d, p (r d) ↔ p d) (hn : ∀ d, p (next d) ↔ p d)
    (x y : {d : D // p d}) :
    (r.subtypePerm hr * next.subtypePerm hn).SameCycle x y ↔ (r * next).SameCycle x.val y.val := by
  rw [subtype_vert_eq r next p hr hn, subtype_sameCycle_iff]

theorem card_subtype_lt_of_not_mem {D : Type*} [Fintype D] (p : D → Prop)
    {d₁ : D} (hnot : ¬ p d₁) :
    Fintype.card {d : D // p d} < Fintype.card D := by
  have h1 := Fintype.card_subtype_compl p
  have h2 := Fintype.card_subtype_le p
  have hpos : 0 < Fintype.card {d : D // ¬ p d} := Fintype.card_pos_iff.mpr ⟨⟨d₁, hnot⟩⟩
  omega

theorem dipole_full_black_prod_one {D : Type*} [Fintype D]
    {r next : Perm D} {isBlack : D → Bool} {fac : D → V} {corner : D → A}
    (hi : Function.Involutive r)
    (dip : DipoleData next isBlack fac corner)
    (hfull : ∀ j : Fin 64, r (dip.x j) = dip.y j)
    {d : D} (hdB : isBlack d = true)
    (hmem : d ∈ Set.range dip.x ∨ d ∈ Set.range dip.y) :
    cycleProd (r * next) corner d = 1 := by
  rcases hmem with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj_odd : j.val % 2 = 1 := by
      have := dip.hx_black j; rw [hdB] at this; simp at this; exact this
    let k : Fin 64 := j + 1
    have hk_even : k.val % 2 = 0 := by
      change (j.val + 1) % 64 % 2 = 0; omega
    have hkj : k - 1 = j := by dsimp [k]; abel
    have h1 : (r * next) (dip.x j) = dip.y k := by
      change r (next (dip.x j)) = dip.y (j + 1)
      rw [dip.hx_next, hfull]
    have h2 : (r * next) (dip.y k) = dip.x j := by
      change r (next (dip.y (j + 1))) = dip.x j
      rw [dip.hy_next, ← hfull j, hi]
    have hne : dip.y k ≠ dip.x j := (dip.hxy_disj _ _).symm
    have hp := cycleProd_pair (r * next) corner hne h2 h1
    have hmul : corner (dip.y k) * corner (dip.x j) = 1 := by
      simpa [hkj] using dip.hxy_corner k hk_even
    rw [hmul] at hp
    exact (cycleProd_sameCycle_eq_one_iff (r * next) corner
      (h2 ▸ Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))).mp hp
  · have hj_even : j.val % 2 = 0 := by
      have := dip.hy_black j; rw [hdB] at this; simp at this; exact this
    let p : Fin 64 := j - 1
    have hp_succ : p + 1 = j := by dsimp [p]; abel
    have h1 : (r * next) (dip.y j) = dip.x p := by
      change r (next (dip.y j)) = dip.x p
      rw [← hp_succ, dip.hy_next, ← hfull p, hi]
    have h2 : (r * next) (dip.x p) = dip.y j := by
      change r (next (dip.x p)) = dip.y j
      rw [dip.hx_next, hp_succ, hfull]
    have hne : dip.y j ≠ dip.x p := (dip.hxy_disj _ _).symm
    rw [cycleProd_pair (r * next) corner hne h1 h2]
    exact dip.hxy_corner j hj_even

theorem no_one_defect_sphere
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1) :
    ∀ (N : ℕ) (S : ClosedSphere tag letter),
      Fintype.card S.Dart ≤ N →
      ∀ (z₀ : S.Dart), S.isBlack z₀ = true →
      cycleProd (S.reverse * S.next) S.corner z₀ ≠ 1 →
      (∀ d, S.isBlack d = true → ¬ (S.reverse * S.next).SameCycle d z₀ →
        cycleProd (S.reverse * S.next) S.corner d = 1) →
      False := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hN z₀ hz₀B hdef huniq
    haveI : Nonempty S.Dart := ⟨z₀⟩
    -- Step 1: ensure connected
    by_cases hconn_all : ∀ d : S.Dart, components S.reverse S.next d z₀
    · have hconn : componentCount S.reverse S.next = 1 := by
        rw [componentCount_eq_one_iff]
        intro a b
        exact (components S.reverse S.next).trans (hconn_all a)
          ((components S.reverse S.next).symm (hconn_all b))
      -- Step 2: check if all white vertices have degree ≥ 3
      by_cases hwhite3 : ∀ d : S.Dart, S.isBlack d = false →
          3 ≤ Function.minimalPeriod (S.reverse * S.next) d
      · apply closed_sphere_euler_contradiction S.reverse S.next
          S.reverse_involutive S.reverse_ne S.planar hconn
          S.isBlack S.isBlack_reverse S.isBlack_vert
        · intro d
          cases hb : S.isBlack d with
          | true => exact (S.faces d hb).1
          | false =>
            exact IsRFace.minimalPeriod_white tag letter S.isBlack_reverse S.isBlack_vert hb
              (S.faces (S.next.symm d))
        · exact hwhite3
        · exact hz₀B
        · intro d hdB hnot_z
          have hcp1 : cycleProd (S.reverse * S.next) S.corner d = 1 := huniq d hdB hnot_z
          have hcne : S.corner d ≠ 1 := IsRFace.corner_ne_one tag letter h_ne hdB (S.faces d)
          have hpos := minimalPeriod_perm_pos (S.reverse * S.next) d
          by_contra hlt
          have h1 : Function.minimalPeriod (S.reverse * S.next) d = 1 := by omega
          have hfix : (S.reverse * S.next) d = d := by
            have := iterate_minimalPeriod_perm (S.reverse * S.next) d
            rw [h1, pow_one] at this; exact this
          rw [cycleProd_fixed (S.reverse * S.next) S.corner hfix] at hcp1
          exact hcne hcp1
      · push Not at hwhite3
        obtain ⟨d₁, hd₁W, hdeg_lt⟩ := hwhite3
        have hdeg_ge : 2 ≤ Function.minimalPeriod (S.reverse * S.next) d₁ :=
          white_deg_ge_two tag letter h_inj S.isBlack_reverse S.isBlack_vert S.fac_reverse
            hd₁W (S.faces (S.next.symm d₁))
        have hdeg2 : Function.minimalPeriod (S.reverse * S.next) d₁ = 2 := by omega
        obtain ⟨dip, _, _, hdip0⟩ := dipole_of_white_deg_two tag letter h_inj h_meet
          S.reverse_involutive S.isBlack_reverse S.isBlack_vert S.fac_reverse
          hd₁W hdeg2 (S.faces (S.next.symm d₁)) (S.faces (S.next.symm ((S.reverse * S.next) d₁)))
        -- Helper to apply IH on a proper invariant subset of S.Dart with a new reverse r'
        have apply_ih_sub : ∀ (r' : Perm S.Dart)
            (hi' : Function.Involutive r') (hn' : ∀ d, r' d ≠ d) (hp' : PlanarMap r' S.next)
            (hrB' : ∀ d, S.isBlack (r' d) = !S.isBlack d)
            (hvB' : ∀ d, S.isBlack ((r' * S.next) d) = S.isBlack d)
            (hfacR' : ∀ d, S.fac (r' d) = S.fac d)
            (hfacB' : ∀ d, S.isBlack d = true → S.fac ((r' * S.next) d) = S.fac d)
            (p : S.Dart → Prop) (hpr : ∀ d, p (r' d) ↔ p d) (hpn : ∀ d, p (S.next d) ↔ p d)
            (d_out : S.Dart) (hout : ¬ p d_out)
            (z : S.Dart) (hzp : p z) (hzB : S.isBlack z = true)
            (hzdef : cycleProd (r' * S.next) S.corner z ≠ 1)
            (hzuniq : ∀ d, p d → S.isBlack d = true → ¬ (r' * S.next).SameCycle d z →
              cycleProd (r' * S.next) S.corner d = 1), False := by
          intro r' hi' hn' hp' hrB' hvB' hfacR' hfacB' p hpr hpn d_out hout z hzp hzB hzdef hzuniq
          let S' : ClosedSphere tag letter :=
            { Dart := S.Dart, finiteDart := S.finiteDart, reverse := r', next := S.next,
              reverse_involutive := hi', reverse_ne := hn', planar := hp',
              isBlack := S.isBlack, isBlack_reverse := hrB', isBlack_vert := hvB',
              fac := S.fac, fac_reverse := hfacR', fac_vert_black := hfacB',
              corner := S.corner, faces := S.faces }
          let Ssub := S'.restrict p hpr hpn
          have hcard_lt : Fintype.card Ssub.Dart < N :=
            (card_subtype_lt_of_not_mem p hout).trans_le hN
          have hveq : Ssub.reverse * Ssub.next =
              (r' * S.next).subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hpr (S.next d)).trans (hpn d)) :=
            subtype_vert_eq r' S.next p hpr hpn
          apply ih (Fintype.card Ssub.Dart) hcard_lt Ssub le_rfl ⟨z, hzp⟩ hzB
          · exact (cycleProd_subtype_vert r' S.next p hpr hpn S.corner ⟨z, hzp⟩).symm ▸ hzdef
          · intro x hxB hnot_sc
            have hnot_sc' : ¬ (r' * S.next).SameCycle x.val z :=
              fun h => hnot_sc ((sameCycle_subtype_vert r' S.next p hpr hpn x ⟨z, hzp⟩).mpr h)
            exact (cycleProd_subtype_vert r' S.next p hpr hpn S.corner x).trans
              (hzuniq x.val x.property hxB hnot_sc')
        -- Inner induction on steps left (64 - k)
        suffices hloop : ∀ (rem : ℕ) (k : ℕ), 1 ≤ k → k ≤ 64 → rem = 64 - k →
            ∀ (r : Perm S.Dart),
              Function.Involutive r → (∀ d, r d ≠ d) → PlanarMap r S.next →
              componentCount r S.next = 1 →
              (∀ d, S.isBlack (r d) = !S.isBlack d) →
              (∀ d, S.isBlack ((r * S.next) d) = S.isBlack d) →
              (∀ d, S.fac (r d) = S.fac d) →
              (∀ d, S.isBlack d = true → S.fac ((r * S.next) d) = S.fac d) →
              (∀ j : Fin 64, j.val < k → r (dip.x j) = dip.y j) →
              ∀ (z : S.Dart), S.isBlack z = true →
                cycleProd (r * S.next) S.corner z ≠ 1 →
                (∀ d, S.isBlack d = true → ¬ (r * S.next).SameCycle d z →
                  cycleProd (r * S.next) S.corner d = 1) →
                False by
          exact hloop 63 1 (by omega) (by omega) rfl S.reverse S.reverse_involutive S.reverse_ne
            S.planar hconn S.isBlack_reverse S.isBlack_vert S.fac_reverse S.fac_vert_black
            (fun j hj => by have hj0 : j = 0 := Fin.ext (by omega); rw [hj0]; exact hdip0)
            z₀ hz₀B hdef huniq
        intro rem
        induction rem with
        | zero =>
          intro k hk1 hk64 hrem r hi hn hp hc hrB hvB hfacR hfacB hprev z hzB hzdef hzuniq
          have hk_eq : k = 64 := by omega
          have hfull : ∀ j : Fin 64, r (dip.x j) = dip.y j := fun j => hprev j (by omega)
          let p : S.Dart → Prop := fun d => d ∉ Set.range dip.x ∧ d ∉ Set.range dip.y
          have hpr : ∀ d, p (r d) ↔ p d := by
            have h1 : ∀ d, (r d ∈ Set.range dip.x ∨ r d ∈ Set.range dip.y) ↔
                (d ∈ Set.range dip.x ∨ d ∈ Set.range dip.y) := by
              intro d; constructor
              · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
                · exact Or.inr ⟨j, by rw [← hfull j, hj, hi]⟩
                · exact Or.inl ⟨j, by rw [← hi (dip.x j), hfull j, hj, hi]⟩
              · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
                · exact Or.inr ⟨j, (hfull j).symm⟩
                · exact Or.inl ⟨j, by rw [← hfull j, hi]⟩
            intro d; have h1d := h1 d; dsimp only [p]; tauto
          have hpn : ∀ d, p (S.next d) ↔ p d := by
            have h1 : ∀ d, S.next d ∈ Set.range dip.x ↔ d ∈ Set.range dip.x := by
              intro d; constructor
              · rintro ⟨j, hj⟩; exact ⟨j - 1, S.next.injective (by rw [dip.hx_next, sub_add_cancel]; exact hj)⟩
              · rintro ⟨j, rfl⟩; exact ⟨j + 1, (dip.hx_next j).symm⟩
            have h2 : ∀ d, S.next d ∈ Set.range dip.y ↔ d ∈ Set.range dip.y := by
              intro d; constructor
              · rintro ⟨j, hj⟩; exact ⟨j + 1, S.next.injective (by rw [dip.hy_next]; exact hj)⟩
              · rintro ⟨j, rfl⟩
                exact ⟨j - 1, by symm; have := dip.hy_next (j - 1); rwa [sub_add_cancel] at this⟩
            intro d; dsimp only [p]; rw [h1, h2]
          have hzp : p z := by
            dsimp only [p]
            by_contra hnot
            have hmem : z ∈ Set.range dip.x ∨ z ∈ Set.range dip.y := by tauto
            exact hzdef (dipole_full_black_prod_one hi dip hfull hzB hmem)
          have hout : ¬ p (dip.x 0) := fun h => h.1 ⟨0, rfl⟩
          exact apply_ih_sub r hi hn hp hrB hvB hfacR hfacB p hpr hpn (dip.x 0) hout z hzp hzB
            hzdef (fun d _ hdB hns => hzuniq d hdB hns)
        | succ rem ih_rem =>
          intro k hk1 hk64 hrem r hi hn hp hc hrB hvB hfacR hfacB hprev z hzB hzdef hzuniq
          have hk_lt : k < 64 := by omega
          have hstep := dipole_repair_step hi hn hp hc hrB hvB hfacR hfacB dip hk1 hk_lt hprev
          let a := dip.x ⟨k, hk_lt⟩
          let b := dip.y ⟨k, hk_lt⟩
          let r' := rePair r a b
          let vt := r * S.next
          let vt' := r' * S.next
          obtain ⟨hi', hn', hp', hrB', hvB', hfacR', hfacB', hkeep, hsame, hdiff⟩ := hstep
          by_cases hab_r : r a = b
          · have hr_eq : r' = r := hsame hab_r
            exact ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp'
              (by rwa [hr_eq]) hrB' hvB' hfacR' hfacB'
              (fun j hj => hkeep j (by omega)) z hzB (by rwa [hr_eq])
              (fun d hdB hns => by rw [hr_eq] at hns ⊢; exact hzuniq d hdB hns)
          · obtain ⟨hcy_ub, hrne, hvt'_b, hvt'_prev, hb_prev_ne, hfor_b, hfor_a_away, hsplit⟩ := hdiff hab_r
            let u := r a
            let v := r b
            let prevIdx : Fin 64 := ⟨k - 1, by omega⟩
            -- Split on parity of k
            by_cases hk_even : k % 2 = 0
            · -- EVEN k: b and u are BLACK; {b, dip.x prevIdx} is a 2-cycle of product 1
              have hbB : S.isBlack b = true := by dsimp [b]; rw [dip.hy_black]; simp [hk_even]
              have huB : S.isBlack u = true := by
                have haW : S.isBlack a = false := by
                  dsimp [a]; rw [dip.hx_black]; simp [show k % 2 ≠ 1 by omega]
                dsimp [u]; rw [hrB, haW]; rfl
              have hpair1 : cycleProd vt' S.corner b = 1 := by
                rw [cycleProd_pair vt' S.corner hb_prev_ne hvt'_b hvt'_prev]
                have h := dip.hxy_corner ⟨k, hk_lt⟩ hk_even
                have hsub : (⟨k, hk_lt⟩ : Fin 64) - 1 = prevIdx := by
                  apply Fin.ext; rw [Fin.val_sub]; dsimp [prevIdx]; omega
                rwa [hsub] at h
              have hcpu : cycleProd vt' S.corner u = cycleProd vt S.corner u := by
                have h := (hfor_b u (huB.trans hbB.symm)).2.2.2
                rw [hpair1, mul_one] at h; exact h.symm
              -- Define new defect witness z'
              let z' : S.Dart := if vt.SameCycle z u then u else z
              have hz'B : S.isBlack z' = true := by dsimp [z']; split_ifs <;> assumption
              have hz'def : cycleProd vt' S.corner z' ≠ 1 := by
                dsimp [z']; split_ifs with hzu
                · rw [hcpu]
                  intro h1
                  exact hzdef ((cycleProd_sameCycle_eq_one_iff vt S.corner hzu).mp h1)
                · rw [(hfor_b z (hzB.trans hbB.symm)).1 hzu]
                  exact hzdef
              have hz'uniq : ∀ d, S.isBlack d = true → ¬ vt'.SameCycle d z' →
                  cycleProd vt' S.corner d = 1 := by
                intro d hdB hns
                by_cases hdu : vt.SameCycle d u
                · rcases (hfor_b d (hdB.trans hbB.symm)).2.1 hdu with hdb | hdu'
                  · exact (cycleProd_sameCycle_eq_one_iff vt' S.corner hdb).mp hpair1
                  · have hnu : ¬ vt.SameCycle z u := by
                      intro hzu
                      apply hns; dsimp [z']; rw [if_pos hzu]; exact hdu'
                    have hcpu1 : cycleProd vt' S.corner u = 1 :=
                      hcpu.trans (hzuniq u huB (fun h => hnu h.symm))
                    exact (cycleProd_sameCycle_eq_one_iff vt' S.corner hdu').mp hcpu1
                · rw [(hfor_b d (hdB.trans hbB.symm)).1 hdu]
                  apply hzuniq d hdB
                  intro hdz
                  apply hns
                  have hnz : ¬ vt.SameCycle z u := fun h => hdu (hdz.trans h)
                  dsimp [z']; rw [if_neg hnz]
                  -- Since d is not in same vt-cycle as u or b, vt' = vt on d's cycle!
                  have hpow_eq : ∀ t, (vt' ^ t) d = (vt ^ t) d := by
                    intro t; induction t with
                    | zero => rfl
                    | succ t iht =>
                      have hdt : ¬ vt.SameCycle ((vt ^ t) d) u := fun h =>
                        hdu (((sameCycle_iff_exists_nat_pow vt d _).mpr ⟨t, rfl⟩).trans h)
                      have hdB' : S.isBlack ((vt ^ t) d) = S.isBlack b := by
                        rw [hbB]; clear iht hdt; induction t with
                        | zero => exact hdB
                        | succ m ihm => rw [pow_succ', Perm.mul_apply, hvB, ihm]
                      have hstep_eq : vt' ((vt ^ t) d) = vt ((vt ^ t) d) := by
                        have hvt_eq : vt' = Equiv.swap u b * (Equiv.swap a v * vt) :=
                          rePair_vertex r S.next hi a b
                        rw [hvt_eq]
                        change Equiv.swap u b (Equiv.swap a v (vt ((vt ^ t) d))) = vt ((vt ^ t) d)
                        have haW : S.isBlack a = false := by
                          dsimp [a]; rw [dip.hx_black]; simp [show k % 2 ≠ 1 by omega]
                        have hvW : S.isBlack v = false := by dsimp [v]; rw [hrB, hbB]; rfl
                        have hvdB : S.isBlack (vt ((vt ^ t) d)) = true := by
                          rw [hvB, hdB', hbB]
                        have hsw1 : Equiv.swap a v (vt ((vt ^ t) d)) = vt ((vt ^ t) d) :=
                          Equiv.swap_apply_of_ne_of_ne
                            (fun h => by rw [h, haW] at hvdB; simp at hvdB)
                            (fun h => by rw [h, hvW] at hvdB; simp at hvdB)
                        rw [hsw1]
                        have hsc1 : vt.SameCycle d (vt ((vt ^ t) d)) :=
                          (sameCycle_iff_exists_nat_pow vt d _).mpr ⟨t + 1, by rw [pow_succ']; rfl⟩
                        exact Equiv.swap_apply_of_ne_of_ne
                          (fun h => hdu (by rw [← h]; exact hsc1))
                          (fun h => by
                            have hscb : vt.SameCycle d b := by rw [← h]; exact hsc1
                            exact hdu (hscb.trans hcy_ub.symm))
                      calc (vt' ^ (t + 1)) d = vt' ((vt' ^ t) d) := by rw [pow_succ']; rfl
                        _ = vt' ((vt ^ t) d) := congrArg vt' iht
                        _ = vt ((vt ^ t) d) := hstep_eq
                        _ = (vt ^ (t + 1)) d := by rw [pow_succ']; rfl
                  obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                  exact (sameCycle_iff_exists_nat_pow vt' d z).mpr ⟨t, by rw [hpow_eq, ht]⟩
              rcases hsplit with ⟨hcomp1, _, _, _⟩ | ⟨_, _, _, hnot_x0_u, hcov, _, _, _, _⟩
              · exact ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                  hrB' hvB' hfacR' hfacB' (fun j hj => hkeep j (by omega)) z' hz'B hz'def hz'uniq
              · rcases hcov z' with hz'A | hz'B_comp
                · exact apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                    (fun d => components r' S.next d (dip.x 0))
                    (fun d => components_r_inv r' S.next d (dip.x 0))
                    (fun d => components_f_inv r' S.next d (dip.x 0))
                    u (fun h => hnot_x0_u ((components r' S.next).symm h))
                    z' hz'A hz'B hz'def (fun d _ hdB hns => hz'uniq d hdB hns)
                · exact apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                    (fun d => components r' S.next d u)
                    (fun d => components_r_inv r' S.next d u)
                    (fun d => components_f_inv r' S.next d u)
                    (dip.x 0) hnot_x0_u
                    z' hz'B_comp hz'B hz'def (fun d _ hdB hns => hz'uniq d hdB hns)
            · -- ODD k: a and v are BLACK!
              have hk_odd : k % 2 = 1 := by omega
              have haB : S.isBlack a = true := by dsimp [a]; rw [dip.hx_black]; simp [hk_odd]
              have hbW : S.isBlack b = false := by dsimp [b]; rw [dip.hy_black]; simp [hk_even]
              have hvB_v : S.isBlack v = true := by dsimp [v]; rw [hrB, hbW]; rfl
              have huW : S.isBlack u = false := by dsimp [u]; rw [hrB, haB]; rfl
              have hpow_away : ∀ d, S.isBlack d = true → ¬ vt.SameCycle d a → ¬ vt.SameCycle d v →
                  ∀ t, (vt' ^ t) d = (vt ^ t) d := by
                intro d hdB hna hnv t
                induction t with
                | zero => rfl
                | succ t iht =>
                  have hstep_eq : vt' ((vt ^ t) d) = vt ((vt ^ t) d) := by
                    have hvt_eq : vt' = Equiv.swap u b * (Equiv.swap a v * vt) :=
                      rePair_vertex r S.next hi a b
                    rw [hvt_eq]
                    change Equiv.swap u b (Equiv.swap a v (vt ((vt ^ t) d))) = vt ((vt ^ t) d)
                    have hvdB : S.isBlack (vt ((vt ^ t) d)) = true := by
                      rw [hvB]; clear iht; induction t with
                      | zero => exact hdB
                      | succ m ihm => rw [pow_succ', Perm.mul_apply, hvB, ihm]
                    have hsc1 : vt.SameCycle d (vt ((vt ^ t) d)) :=
                      (sameCycle_iff_exists_nat_pow vt d _).mpr ⟨t + 1, by rw [pow_succ']; rfl⟩
                    have hsw1 : Equiv.swap a v (vt ((vt ^ t) d)) = vt ((vt ^ t) d) :=
                      Equiv.swap_apply_of_ne_of_ne
                        (fun h => hna (by rw [← h]; exact hsc1))
                        (fun h => hnv (by rw [← h]; exact hsc1))
                    rw [hsw1]
                    exact Equiv.swap_apply_of_ne_of_ne
                      (fun h => by rw [h, huW] at hvdB; simp at hvdB)
                      (fun h => by rw [h, hbW] at hvdB; simp at hvdB)
                  calc (vt' ^ (t + 1)) d = vt' ((vt' ^ t) d) := by rw [pow_succ']; rfl
                    _ = vt' ((vt ^ t) d) := congrArg vt' iht
                    _ = vt ((vt ^ t) d) := hstep_eq
                    _ = (vt ^ (t + 1)) d := by rw [pow_succ']; rfl
              rcases hsplit with
                ⟨hcomp1, hnot_av, hmerge_cp, hmerge_sc⟩ |
                ⟨_, hsc_av, _, hnot_x0_u, hcov, ha_comp, hv_comp, hsplit_cp, hsplit_sc⟩
              · -- Connected: cycles of a and v merged!
                by_cases hza : vt.SameCycle z a
                · have hnv : ¬ vt.SameCycle v z := fun h => hnot_av (hza.symm.trans h.symm)
                  have hcpv : cycleProd vt S.corner v = 1 := hzuniq v hvB_v hnv
                  have hcpa' : cycleProd vt' S.corner a ≠ 1 := by
                    rw [hmerge_cp, hcpv, mul_one]
                    intro h1; exact hzdef ((cycleProd_sameCycle_eq_one_iff vt S.corner hza).mp h1)
                  apply ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                    hrB' hvB' hfacR' hfacB' (fun j hj => hkeep j (by omega)) a haB hcpa'
                  intro d hdB hns
                  have hna : ¬ vt.SameCycle d a := fun h => hns (hmerge_sc d (hdB.trans haB.symm) (Or.inl h))
                  have hnv' : ¬ vt.SameCycle d v := fun h => hns (hmerge_sc d (hdB.trans haB.symm) (Or.inr h))
                  rw [hfor_a_away d (hdB.trans haB.symm) hna hnv']
                  exact hzuniq d hdB (fun h => hna (h.trans hza))
                · by_cases hzv : vt.SameCycle z v
                  · have hcpa : cycleProd vt S.corner a = 1 := hzuniq a haB (fun h => hza h.symm)
                    have hcpa' : cycleProd vt' S.corner a ≠ 1 := by
                      rw [hmerge_cp, hcpa, one_mul]
                      intro h1; exact hzdef ((cycleProd_sameCycle_eq_one_iff vt S.corner hzv).mp h1)
                    apply ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                      hrB' hvB' hfacR' hfacB' (fun j hj => hkeep j (by omega)) a haB hcpa'
                    intro d hdB hns
                    have hna : ¬ vt.SameCycle d a := fun h => hns (hmerge_sc d (hdB.trans haB.symm) (Or.inl h))
                    have hnv' : ¬ vt.SameCycle d v := fun h => hns (hmerge_sc d (hdB.trans haB.symm) (Or.inr h))
                    rw [hfor_a_away d (hdB.trans haB.symm) hna hnv']
                    exact hzuniq d hdB (fun h => hnv' (h.trans hzv))
                  · have hcpa : cycleProd vt S.corner a = 1 := hzuniq a haB (fun h => hza h.symm)
                    have hcpv : cycleProd vt S.corner v = 1 := hzuniq v hvB_v (fun h => hzv h.symm)
                    have hcpa' : cycleProd vt' S.corner a = 1 := by rw [hmerge_cp, hcpa, hcpv, mul_one]
                    have hzdef' : cycleProd vt' S.corner z ≠ 1 := by
                      rw [hfor_a_away z (hzB.trans haB.symm) hza hzv]; exact hzdef
                    apply ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                      hrB' hvB' hfacR' hfacB' (fun j hj => hkeep j (by omega)) z hzB hzdef'
                    intro d hdB hns
                    by_cases hda : vt.SameCycle d a ∨ vt.SameCycle d v
                    · exact (cycleProd_sameCycle_eq_one_iff vt' S.corner
                        (hmerge_sc d (hdB.trans haB.symm) hda)).mp hcpa'
                    · push Not at hda
                      rw [hfor_a_away d (hdB.trans haB.symm) hda.1 hda.2]
                      apply hzuniq d hdB
                      intro hdz
                      apply hns
                      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                      exact (sameCycle_iff_exists_nat_pow vt' d z).mpr ⟨t, by rw [hpow_away d hdB hda.1 hda.2, ht]⟩
              · -- SPLIT into 2 components: A (of dip.x 0, containing a) and B (of u, containing v)!
                have hnot_same_comp : ∀ d₁ d₂, components r' S.next d₁ (dip.x 0) →
                    components r' S.next d₂ u → ¬ vt'.SameCycle d₁ d₂ := by
                  intro d₁ d₂ h1 h2 hsc
                  have hc := sameCycle_mul_le_components r' S.next hsc
                  exact hnot_x0_u ((components r' S.next).trans ((components r' S.next).symm h1)
                    ((components r' S.next).trans hc h2))
                by_cases hza : vt.SameCycle z a
                · have hne_mul : cycleProd vt' S.corner a * cycleProd vt' S.corner v ≠ 1 := by
                    rw [← hsplit_cp]
                    intro h1; exact hzdef ((cycleProd_sameCycle_eq_one_iff vt S.corner hza).mp h1)
                  by_cases hcpa' : cycleProd vt' S.corner a ≠ 1
                  · apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                      (fun d => components r' S.next d (dip.x 0))
                      (fun d => components_r_inv r' S.next d (dip.x 0))
                      (fun d => components_f_inv r' S.next d (dip.x 0))
                      u (fun h => hnot_x0_u ((components r' S.next).symm h))
                      a ha_comp haB hcpa'
                    intro d hdA hdB hns
                    by_cases hda : vt.SameCycle d a
                    · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                      · exact absurd h1 hns
                      · exact absurd h2 (hnot_same_comp d v hdA hv_comp)
                    · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                      rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                      exact hzuniq d hdB (fun h => hda (h.trans hza))
                  · push Not at hcpa'
                    have hcpv' : cycleProd vt' S.corner v ≠ 1 := by
                      intro h1; exact hne_mul (by rw [hcpa', h1, mul_one])
                    apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                      (fun d => components r' S.next d u)
                      (fun d => components_r_inv r' S.next d u)
                      (fun d => components_f_inv r' S.next d u)
                      (dip.x 0) hnot_x0_u
                      v hv_comp hvB_v hcpv'
                    intro d hdB_comp hdB hns
                    by_cases hda : vt.SameCycle d a
                    · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                      · exact absurd h1.symm (hnot_same_comp a d ha_comp hdB_comp)
                      · exact absurd h2 hns
                    · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                      rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                      exact hzuniq d hdB (fun h => hda (h.trans hza))
                · have hzv : ¬ vt.SameCycle z v := fun h => hza (h.trans hsc_av.symm)
                  have hprod_av : cycleProd vt' S.corner a * cycleProd vt' S.corner v = 1 := by
                    rw [← hsplit_cp]
                    exact hzuniq a haB (fun h => hza h.symm)
                  have hzdef' : cycleProd vt' S.corner z ≠ 1 := by
                    rw [hfor_a_away z (hzB.trans haB.symm) hza hzv]; exact hzdef
                  rcases hcov z with hzA | hzB_comp
                  · by_cases hcpv' : cycleProd vt' S.corner v ≠ 1
                    · apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                        (fun d => components r' S.next d u)
                        (fun d => components_r_inv r' S.next d u)
                        (fun d => components_f_inv r' S.next d u)
                        (dip.x 0) hnot_x0_u
                        v hv_comp hvB_v hcpv'
                      intro d hdB_comp hdB hns
                      by_cases hda : vt.SameCycle d a
                      · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                        · exact absurd h1.symm (hnot_same_comp a d ha_comp hdB_comp)
                        · exact absurd h2 hns
                      · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                        apply hzuniq d hdB
                        intro hdz
                        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                        have hsc' : vt'.SameCycle d z :=
                          (sameCycle_iff_exists_nat_pow vt' d z).mpr ⟨t, by rw [hpow_away d hdB hda hdv, ht]⟩
                        exact hnot_same_comp z d hzA hdB_comp hsc'.symm
                    · push Not at hcpv'
                      have hcpa' : cycleProd vt' S.corner a = 1 := by
                        simpa [hcpv'] using hprod_av
                      apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                        (fun d => components r' S.next d (dip.x 0))
                        (fun d => components_r_inv r' S.next d (dip.x 0))
                        (fun d => components_f_inv r' S.next d (dip.x 0))
                        u (fun h => hnot_x0_u ((components r' S.next).symm h))
                        z hzA hzB hzdef'
                      intro d hdA hdB hns
                      by_cases hda : vt.SameCycle d a
                      · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                        · exact (cycleProd_sameCycle_eq_one_iff vt' S.corner h1).mp hcpa'
                        · exact absurd h2 (hnot_same_comp d v hdA hv_comp)
                      · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                        apply hzuniq d hdB
                        intro hdz
                        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                        exact hns ((sameCycle_iff_exists_nat_pow vt' d z).mpr
                          ⟨t, by rw [hpow_away d hdB hda hdv, ht]⟩)
                  · by_cases hcpa' : cycleProd vt' S.corner a ≠ 1
                    · apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                        (fun d => components r' S.next d (dip.x 0))
                        (fun d => components_r_inv r' S.next d (dip.x 0))
                        (fun d => components_f_inv r' S.next d (dip.x 0))
                        u (fun h => hnot_x0_u ((components r' S.next).symm h))
                        a ha_comp haB hcpa'
                      intro d hdA hdB hns
                      by_cases hda : vt.SameCycle d a
                      · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                        · exact absurd h1 hns
                        · exact absurd h2 (hnot_same_comp d v hdA hv_comp)
                      · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                        apply hzuniq d hdB
                        intro hdz
                        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                        have hsc' : vt'.SameCycle d z :=
                          (sameCycle_iff_exists_nat_pow vt' d z).mpr ⟨t, by rw [hpow_away d hdB hda hdv, ht]⟩
                        exact hnot_same_comp d z hdA hzB_comp hsc'
                    · push Not at hcpa'
                      have hcpv' : cycleProd vt' S.corner v = 1 := by
                        simpa [hcpa'] using hprod_av
                      apply apply_ih_sub r' hi' hn' hp' hrB' hvB' hfacR' hfacB'
                        (fun d => components r' S.next d u)
                        (fun d => components_r_inv r' S.next d u)
                        (fun d => components_f_inv r' S.next d u)
                        (dip.x 0) hnot_x0_u
                        z hzB_comp hzB hzdef'
                      intro d hdB_comp hdB hns
                      by_cases hda : vt.SameCycle d a
                      · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                        · exact absurd h1.symm (hnot_same_comp a d ha_comp hdB_comp)
                        · exact (cycleProd_sameCycle_eq_one_iff vt' S.corner h2).mp hcpv'
                      · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]
                        apply hzuniq d hdB
                        intro hdz
                        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d z).mp hdz
                        exact hns ((sameCycle_iff_exists_nat_pow vt' d z).mpr
                          ⟨t, by rw [hpow_away d hdB hda hdv, ht]⟩)
    · push Not at hconn_all
      obtain ⟨d_out, hout⟩ := hconn_all
      let p : S.Dart → Prop := fun d => components S.reverse S.next d z₀
      have hpr : ∀ d, p (S.reverse d) ↔ p d := fun d => components_r_inv S.reverse S.next d z₀
      have hpn : ∀ d, p (S.next d) ↔ p d := fun d => components_f_inv S.reverse S.next d z₀
      let Ssub := S.restrict p hpr hpn
      have hcard_lt : Fintype.card Ssub.Dart < N :=
        (card_subtype_lt_of_not_mem p hout).trans_le hN
      have hveq : Ssub.reverse * Ssub.next =
          (S.reverse * S.next).subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hpr (S.next d)).trans (hpn d)) :=
        subtype_vert_eq S.reverse S.next p hpr hpn
      apply ih (Fintype.card Ssub.Dart) hcard_lt Ssub le_rfl ⟨z₀, (components _ _).refl z₀⟩ hz₀B
      · exact (cycleProd_subtype_vert S.reverse S.next p hpr hpn S.corner ⟨z₀, (components _ _).refl z₀⟩).symm ▸ hdef
      · intro x hxB hns
        have hns' : ¬ (S.reverse * S.next).SameCycle x.val z₀ :=
          fun h => hns ((sameCycle_subtype_vert S.reverse S.next p hpr hpn x ⟨z₀, (components _ _).refl z₀⟩).mpr h)
        exact (cycleProd_subtype_vert S.reverse S.next p hpr hpn S.corner x).trans
          (huniq x.val hxB hns')

end ClosedSphereSection

section BipartiteFillingSection

variable {A V R Q : Type} [Group A] [Group Q]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (e : V → A →* Q)

structure BipartiteFilling (W : List (V × A)) where
  Dart : Type
  [finiteDart : Fintype Dart]
  reverse : Perm Dart
  next : Perm Dart
  reverse_involutive : Function.Involutive reverse
  reverse_ne : ∀ d, reverse d ≠ d
  planar : PlanarMap reverse next
  isBlack : Dart → Bool
  isBlack_reverse : ∀ d, isBlack (reverse d) = !isBlack d
  isBlack_vert : ∀ d, isBlack ((reverse * next) d) = isBlack d
  fac : Dart → V
  fac_reverse : ∀ d, fac (reverse d) = fac d
  fac_vert_black : ∀ d, isBlack d = true → fac ((reverse * next) d) = fac d
  corner : Dart → A
  black_monodromy : ∀ d, isBlack d = true → cycleProd (reverse * next) corner d = 1
  val : Dart → Q
  val_vert_white : ∀ d, isBlack d = false → val ((reverse * next) d) = val d
  val_corner : ∀ d, isBlack d = true → val (next d) = val (reverse d) * e (fac d) (corner d)
  boundary : List Dart
  boundary_cycle : IsBoundary next boundary
  boundary_even : boundary.length = 2 * W.length
  boundary_black_alt : ∀ (k : ℕ) (hk : k < boundary.length),
    isBlack boundary[k] = (k % 2 == 0)
  boundary_word : ∀ (k : ℕ) (hk : k < W.length),
    fac (boundary[2 * k]'(by omega)) = (W[k]).1 ∧
    corner (boundary[2 * k]'(by omega)) = (W[k]).2
  interior_faces : ∀ d, d ∉ boundary → IsRFace tag letter next isBlack fac corner d

instance {W : List (V × A)} (F : BipartiteFilling tag letter e W) : Fintype F.Dart := F.finiteDart

theorem boundary_filter_white_len {D : Type*} (isBlack : D → Bool) (bdry : List D) (B : ℕ)
    (hlen : bdry.length = 2 * B)
    (halt : ∀ (k : ℕ) (hk : k < bdry.length), isBlack bdry[k] = (k % 2 == 0)) :
    (bdry.filter (fun d => !isBlack d)).length = B := by
  have hgen : ∀ (m : ℕ) (l : List D), l.length = 2 * m →
      (∀ (k : ℕ) (hk : k < l.length), isBlack l[k] = (k % 2 == 0)) →
      (l.filter (fun d => !isBlack d)).length = m := by
    intro m
    induction m with
    | zero =>
      intro l hl _
      cases l with
      | nil => rfl
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl halt'
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp at hl
      · simp at hl; omega
      · have hx : isBlack x = true := by have h := halt' 0 (by simp); simpa using h
        have hy : isBlack y = false := by have h := halt' 1 (by simp); simpa using h
        have ht_len : t.length = 2 * m := by simp at hl; omega
        have ht_alt : ∀ (k : ℕ) (hk : k < t.length), isBlack t[k] = (k % 2 == 0) := by
          intro k hk
          have h := halt' (k + 2) (by simp; omega)
          simpa [Nat.add_mod] using h
        simp [List.filter_cons, hx, hy, ih t ht_len ht_alt]
  exact hgen B bdry hlen halt

noncomputable def BipartiteFilling.restrict {tag : R → Fin 32 → V} {letter : R → Fin 32 → A}
    {e : V → A →* Q} {W : List (V × A)}
    (F : BipartiteFilling tag letter e W) (p : F.Dart → Prop)
    (hr : ∀ d, p (F.reverse d) ↔ p d) (hn : ∀ d, p (F.next d) ↔ p d)
    (hbdry_p : ∀ d ∈ F.boundary, p d) :
    BipartiteFilling tag letter e W where
  Dart := {d : F.Dart // p d}
  finiteDart := inferInstance
  reverse := F.reverse.subtypePerm hr
  next := F.next.subtypePerm hn
  reverse_involutive := fun x => Subtype.ext (F.reverse_involutive x.val)
  reverse_ne := fun x h => F.reverse_ne x.val (congrArg Subtype.val h)
  planar := F.planar.restrict p hr hn
  isBlack := fun x => F.isBlack x.val
  isBlack_reverse := fun x => F.isBlack_reverse x.val
  isBlack_vert := fun x => F.isBlack_vert x.val
  fac := fun x => F.fac x.val
  fac_reverse := fun x => F.fac_reverse x.val
  fac_vert_black := fun x hx => F.fac_vert_black x.val hx
  corner := fun x => F.corner x.val
  black_monodromy := fun x hx => by
    rw [subtype_vert_eq, cycleProd_subtypePerm]
    exact F.black_monodromy x.val hx
  val := fun x => F.val x.val
  val_vert_white := fun x hx => F.val_vert_white x.val hx
  val_corner := fun x hx => F.val_corner x.val hx
  boundary := F.boundary.pmap (fun d hd => ⟨d, hbdry_p d hd⟩) (fun _ h => h)
  boundary_cycle := by
    have hmap : (F.boundary.pmap (fun d hd => (⟨d, hbdry_p d hd⟩ : {d // p d})) (fun _ h => h)).map Subtype.val =
        F.boundary := by
      simp [List.map_pmap]
    let emb : {d // p d} ↪ F.Dart := ⟨Subtype.val, Subtype.val_injective⟩
    have hnodup : (F.boundary.pmap (fun d hd => (⟨d, hbdry_p d hd⟩ : {d // p d})) (fun _ h => h)).Nodup := by
      have := F.boundary_cycle.1
      rw [← hmap] at this
      exact List.Nodup.of_map _ this
    refine ⟨hnodup, ?_⟩
    intro x hx
    apply Subtype.ext
    have hxv : x.val ∈ F.boundary := by
      rw [← hmap]; exact List.mem_map_of_mem hx
    have hfp := formPerm_embedding emb
      (F.boundary.pmap (fun d hd => (⟨d, hbdry_p d hd⟩ : {d // p d})) (fun _ h => h)) x
    simp only [emb, hmap, Function.Embedding.coeFn_mk] at hfp
    exact (F.boundary_cycle.2 x.val hxv).trans hfp
  boundary_even := by rw [List.length_pmap]; exact F.boundary_even
  boundary_black_alt := fun k hk => by
    have hk' : k < F.boundary.length := by simpa [List.length_pmap] using hk
    simpa [List.getElem_pmap] using F.boundary_black_alt k hk'
  boundary_word := fun k hk => by
    simpa [List.getElem_pmap] using F.boundary_word k hk
  interior_faces := fun x hx => by
    have hxv : x.val ∉ F.boundary := by
      intro hmem
      apply hx
      exact List.mem_pmap.mpr ⟨x.val, hmem, rfl⟩
    exact (F.interior_faces x.val hxv).subtype tag letter hn

theorem exists_reduced_filling
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {W : List (V × A)} (hWne : W ≠ []) (hW1 : ∀ p ∈ W, p.2 ≠ 1) :
    ∀ (N : ℕ) (F : BipartiteFilling tag letter e W),
      Fintype.card F.Dart ≤ N →
      ∃ F' : BipartiteFilling tag letter e W,
        componentCount F'.reverse F'.next = 1 ∧
        26 * (cycleCount F'.next - 1) + 6 ≤ 3 * W.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro F hN
    have hWpos : 0 < W.length := List.length_pos_of_ne_nil hWne
    have hbdry_pos : 0 < F.boundary.length := by rw [F.boundary_even]; omega
    let b₀ : F.Dart := F.boundary[0]
    have hb₀_mem : b₀ ∈ F.boundary := List.getElem_mem hbdry_pos
    haveI : Nonempty F.Dart := ⟨b₀⟩
    have hbdry_same_comp : ∀ (r' : Perm F.Dart),
        ∀ d ∈ F.boundary, components r' F.next d b₀ := by
      intro r' d hd
      have hsc_fp : F.boundary.formPerm.SameCycle d b₀ :=
        formPerm_sameCycle_of_nodup F.boundary_cycle.1 hd hb₀_mem
      have hsc_next : F.next.SameCycle d b₀ := by
        obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow F.boundary.formPerm d b₀).mp hsc_fp
        have hpow : ∀ m, (F.next ^ m) d = (F.boundary.formPerm ^ m) d := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ihm]
            have hmem : (F.boundary.formPerm ^ m) d ∈ F.boundary := by
              clear ihm; induction m with
              | zero => exact hd
              | succ j ihj =>
                rw [pow_succ', Perm.mul_apply]
                exact List.formPerm_apply_mem_of_mem ihj
            exact F.boundary_cycle.2 _ hmem
        exact (sameCycle_iff_exists_nat_pow F.next d b₀).mpr ⟨t, by rw [hpow, ht]⟩
      exact (show Perm.SameCycle.setoid F.next ≤ components r' F.next from le_sup_right) hsc_next
    by_cases hconn_all : ∀ d : F.Dart, components F.reverse F.next d b₀
    · have hconn : componentCount F.reverse F.next = 1 := by
        rw [componentCount_eq_one_iff]
        intro a b
        exact (components F.reverse F.next).trans (hconn_all a)
          ((components F.reverse F.next).symm (hconn_all b))
      -- Check if every interior white vertex has degree ≥ 3
      by_cases hwhite3 : ∀ d : F.Dart, F.isBlack d = false →
          (∀ b ∈ F.boundary, ¬ (F.reverse * F.next).SameCycle d b) →
          3 ≤ Function.minimalPeriod (F.reverse * F.next) d
      · refine ⟨F, hconn, ?_⟩
        apply disk_euler_bound F.reverse F.next F.reverse_involutive F.reverse_ne F.planar hconn
          F.isBlack F.isBlack_reverse F.isBlack_vert F.boundary F.boundary_cycle W.length hWpos
          F.boundary_even (boundary_filter_white_len F.isBlack F.boundary W.length F.boundary_even F.boundary_black_alt)
        · intro d hd_not
          cases hb : F.isBlack d with
          | true => exact (F.interior_faces d hd_not hb).1
          | false =>
            have hinv_not : F.next.symm d ∉ F.boundary := by
              intro hmem
              have := (F.boundary_cycle.mem_iff (F.next.symm d)).mpr hmem
              rw [F.next.apply_symm_apply] at this
              exact hd_not this
            exact IsRFace.minimalPeriod_white tag letter F.isBlack_reverse F.isBlack_vert hb
              (F.interior_faces (F.next.symm d) hinv_not)
        · intro d hdB
          have hcp1 := F.black_monodromy d hdB
          have hcne : F.corner d ≠ 1 := by
            by_cases hmem : d ∈ F.boundary
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
              have heven : idx % 2 = 0 := by
                have := F.boundary_black_alt idx hidx
                rw [hdB] at this; simp at this; exact this
              have hk_lt : idx / 2 < W.length := by rw [F.boundary_even] at hidx; omega
              have h2k : 2 * (idx / 2) = idx := by omega
              have hw := (F.boundary_word (idx / 2) hk_lt).2
              have hceq : F.corner F.boundary[idx] = (W[idx / 2]).2 := by
                simpa only [h2k] using hw
              rw [hceq]
              exact hW1 (W[idx / 2]) (List.getElem_mem hk_lt)
            · exact IsRFace.corner_ne_one tag letter h_ne hdB (F.interior_faces d hmem)
          have hpos := minimalPeriod_perm_pos (F.reverse * F.next) d
          by_contra hlt
          have h1 : Function.minimalPeriod (F.reverse * F.next) d = 1 := by omega
          have hfix : (F.reverse * F.next) d = d := by
            have := iterate_minimalPeriod_perm (F.reverse * F.next) d
            rw [h1, pow_one] at this; exact this
          rw [cycleProd_fixed (F.reverse * F.next) F.corner hfix] at hcp1
          exact hcne hcp1
        · exact hwhite3
      · push Not at hwhite3
        obtain ⟨d₁, hd₁W, hd₁_int, hdeg_lt⟩ := hwhite3
        have hd₁_not_bdry : d₁ ∉ F.boundary := fun h =>
          hd₁_int d₁ h (Perm.SameCycle.refl _ d₁)
        have hd₂_not_bdry : (F.reverse * F.next) d₁ ∉ F.boundary := fun h =>
          hd₁_int _ h (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ d₁))
        have hnot_inv : ∀ d, d ∉ F.boundary → F.next.symm d ∉ F.boundary := fun d hd hm =>
          hd (by have := (F.boundary_cycle.mem_iff (F.next.symm d)).mpr hm; rwa [F.next.apply_symm_apply] at this)
        have hdeg_ge : 2 ≤ Function.minimalPeriod (F.reverse * F.next) d₁ :=
          white_deg_ge_two tag letter h_inj F.isBlack_reverse F.isBlack_vert F.fac_reverse
            hd₁W (F.interior_faces (F.next.symm d₁) (hnot_inv d₁ hd₁_not_bdry))
        have hdeg2 : Function.minimalPeriod (F.reverse * F.next) d₁ = 2 := by omega
        obtain ⟨dip, hdipx0, hdipy0, hdip0⟩ := dipole_of_white_deg_two tag letter h_inj h_meet
          F.reverse_involutive F.isBlack_reverse F.isBlack_vert F.fac_reverse
          hd₁W hdeg2 (F.interior_faces (F.next.symm d₁) (hnot_inv d₁ hd₁_not_bdry))
          (F.interior_faces (F.next.symm ((F.reverse * F.next) d₁)) (hnot_inv _ hd₂_not_bdry))
        -- Helper: dip.x j and dip.y j are NOT in F.boundary
        have hdip_not_bdry : ∀ j : Fin 64, dip.x j ∉ F.boundary ∧ dip.y j ∉ F.boundary := by
          have hx_not : ∀ (t : ℕ) (ht : t < 64), dip.x ⟨t, ht⟩ ∉ F.boundary := by
            intro t; induction t with
            | zero => intro _; simpa [hdipx0] using hd₁_not_bdry
            | succ t iht =>
              intro ht hm
              apply iht (by omega)
              have h1 : F.next (dip.x ⟨t, by omega⟩) = dip.x ⟨t + 1, ht⟩ := by
                rw [dip.hx_next]; congr 1; apply Fin.ext; change (t + 1) % 64 = t + 1; omega
              rw [← h1] at hm
              exact (F.boundary_cycle.mem_iff _).mp hm
          have hy0_not : dip.y 0 ∉ F.boundary := by
            intro hm
            have hd2_eq : F.next ((F.reverse * F.next) d₁) = dip.y 0 := by
              have hv2 : F.reverse (F.next ((F.reverse * F.next) d₁)) = d₁ := by
                have := iterate_minimalPeriod_perm (F.reverse * F.next) d₁
                rw [hdeg2, pow_two, Perm.mul_apply] at this; exact this
              calc F.next ((F.reverse * F.next) d₁)
                  = F.reverse (F.reverse (F.next ((F.reverse * F.next) d₁))) := (F.reverse_involutive _).symm
                _ = F.reverse d₁ := congrArg F.reverse hv2
                _ = dip.y 0 := hdipy0.symm
            rw [← hd2_eq] at hm
            exact hd₂_not_bdry ((F.boundary_cycle.mem_iff _).mp hm)
          have hy_not : ∀ (t : ℕ) (ht : t < 64), dip.y ⟨t, ht⟩ ∉ F.boundary := by
            intro t; induction t with
            | zero => intro _; exact hy0_not
            | succ t iht =>
              intro ht hm
              apply iht (by omega)
              have h1 : F.next (dip.y ⟨t + 1, ht⟩) = dip.y ⟨t, by omega⟩ := by
                have h := dip.hy_next ⟨t, by omega⟩
                have heq : (⟨t, by omega⟩ : Fin 64) + 1 = ⟨t + 1, ht⟩ := by
                  apply Fin.ext; change (t + 1) % 64 = t + 1; omega
                rwa [heq] at h
              rw [← h1]
              exact (F.boundary_cycle.mem_iff _).mpr hm
          intro j
          exact ⟨hx_not j.val j.isLt, hy_not j.val j.isLt⟩
        -- Helper: apply IH to a strict invariant subset containing F.boundary
        have apply_ih_fill : ∀ (r' : Perm F.Dart)
            (hi' : Function.Involutive r') (hn' : ∀ d, r' d ≠ d) (hp' : PlanarMap r' F.next)
            (hrB' : ∀ d, F.isBlack (r' d) = !F.isBlack d)
            (hvB' : ∀ d, F.isBlack ((r' * F.next) d) = F.isBlack d)
            (hfacR' : ∀ d, F.fac (r' d) = F.fac d)
            (hfacB' : ∀ d, F.isBlack d = true → F.fac ((r' * F.next) d) = F.fac d)
            (hvalW' : ∀ d, F.isBlack d = false → F.val ((r' * F.next) d) = F.val d)
            (hvalC' : ∀ d, F.isBlack d = true → F.val (F.next d) = F.val (r' d) * e (F.fac d) (F.corner d))
            (p : F.Dart → Prop) (hpr : ∀ d, p (r' d) ↔ p d) (hpn : ∀ d, p (F.next d) ↔ p d)
            (hbm : ∀ d, p d → F.isBlack d = true → cycleProd (r' * F.next) F.corner d = 1)
            (hbp : ∀ d ∈ F.boundary, p d)
            (d_out : F.Dart) (hout : ¬ p d_out),
            ∃ F' : BipartiteFilling tag letter e W,
              componentCount F'.reverse F'.next = 1 ∧
              26 * (cycleCount F'.next - 1) + 6 ≤ 3 * W.length := by
          intro r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC' p hpr hpn hbm hbp d_out hout
          let Fsub : BipartiteFilling tag letter e W :=
            { Dart := {d : F.Dart // p d}
              finiteDart := inferInstance
              reverse := r'.subtypePerm hpr
              next := F.next.subtypePerm hpn
              reverse_involutive := fun x => Subtype.ext (hi' x.val)
              reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
              planar := hp'.restrict p hpr hpn
              isBlack := fun x => F.isBlack x.val
              isBlack_reverse := fun x => hrB' x.val
              isBlack_vert := fun x => hvB' x.val
              fac := fun x => F.fac x.val
              fac_reverse := fun x => hfacR' x.val
              fac_vert_black := fun x hx => hfacB' x.val hx
              corner := fun x => F.corner x.val
              black_monodromy := fun x hx => by
                rw [subtype_vert_eq, cycleProd_subtypePerm]
                exact hbm x.val x.property hx
              val := fun x => F.val x.val
              val_vert_white := fun x hx => hvalW' x.val hx
              val_corner := fun x hx => hvalC' x.val hx
              boundary := F.boundary.pmap (fun d hd => ⟨d, hbp d hd⟩) (fun _ h => h)
              boundary_cycle := by
                have hmap : (F.boundary.pmap (fun d hd => (⟨d, hbp d hd⟩ : {d // p d}))
                    (fun _ h => h)).map Subtype.val = F.boundary := by simp [List.map_pmap]
                let emb : {d // p d} ↪ F.Dart := ⟨Subtype.val, Subtype.val_injective⟩
                have hnodup : (F.boundary.pmap (fun d hd => (⟨d, hbp d hd⟩ : {d // p d}))
                    (fun _ h => h)).Nodup := by
                  have := F.boundary_cycle.1; rw [← hmap] at this; exact List.Nodup.of_map _ this
                refine ⟨hnodup, ?_⟩
                intro x hx
                apply Subtype.ext
                have hxv : x.val ∈ F.boundary := by rw [← hmap]; exact List.mem_map_of_mem hx
                have hfp := formPerm_embedding emb
                  (F.boundary.pmap (fun d hd => (⟨d, hbp d hd⟩ : {d // p d})) (fun _ h => h)) x
                simp only [emb, hmap, Function.Embedding.coeFn_mk] at hfp
                exact (F.boundary_cycle.2 x.val hxv).trans hfp
              boundary_even := by rw [List.length_pmap]; exact F.boundary_even
              boundary_black_alt := fun k hk => by
                have hk' : k < F.boundary.length := by simpa [List.length_pmap] using hk
                simpa [List.getElem_pmap] using F.boundary_black_alt k hk'
              boundary_word := fun k hk => by
                simpa [List.getElem_pmap] using F.boundary_word k hk
              interior_faces := fun x hx => by
                have hxv : x.val ∉ F.boundary := fun hm => hx (List.mem_pmap.mpr ⟨x.val, hm, rfl⟩)
                exact (F.interior_faces x.val hxv).subtype tag letter hpn }
          have hcard_lt : Fintype.card Fsub.Dart < N :=
            (card_subtype_lt_of_not_mem p hout).trans_le hN
          exact ih (Fintype.card Fsub.Dart) hcard_lt Fsub le_rfl
        -- Inner 63-step isolation loop
        suffices hloop : ∀ (rem : ℕ) (k : ℕ), 1 ≤ k → k ≤ 64 → rem = 64 - k →
            ∀ (r : Perm F.Dart),
              Function.Involutive r → (∀ d, r d ≠ d) → PlanarMap r F.next →
              componentCount r F.next = 1 →
              (∀ d, F.isBlack (r d) = !F.isBlack d) →
              (∀ d, F.isBlack ((r * F.next) d) = F.isBlack d) →
              (∀ d, F.fac (r d) = F.fac d) →
              (∀ d, F.isBlack d = true → F.fac ((r * F.next) d) = F.fac d) →
              (∀ d, F.isBlack d = true → cycleProd (r * F.next) F.corner d = 1) →
              (∀ d, F.isBlack d = false → F.val ((r * F.next) d) = F.val d) →
              (∀ d, F.isBlack d = true → F.val (F.next d) = F.val (r d) * e (F.fac d) (F.corner d)) →
              (∀ j : Fin 64, j.val < k → r (dip.x j) = dip.y j) →
              ∃ F' : BipartiteFilling tag letter e W,
                componentCount F'.reverse F'.next = 1 ∧
                26 * (cycleCount F'.next - 1) + 6 ≤ 3 * W.length by
          exact hloop 63 1 (by omega) (by omega) rfl F.reverse F.reverse_involutive F.reverse_ne
            F.planar hconn F.isBlack_reverse F.isBlack_vert F.fac_reverse F.fac_vert_black
            F.black_monodromy F.val_vert_white F.val_corner
            (fun j hj => by have hj0 : j = 0 := Fin.ext (by omega); rw [hj0]; exact hdip0)
        intro rem
        induction rem with
        | zero =>
          intro k hk1 hk64 hrem r hi hn hp hc hrB hvB hfacR hfacB hbm hvalW hvalC hprev
          have hfull : ∀ j : Fin 64, r (dip.x j) = dip.y j := fun j => hprev j (by omega)
          let p : F.Dart → Prop := fun d => d ∉ Set.range dip.x ∧ d ∉ Set.range dip.y
          have hpr : ∀ d, p (r d) ↔ p d := by
            have h1 : ∀ d, (r d ∈ Set.range dip.x ∨ r d ∈ Set.range dip.y) ↔
                (d ∈ Set.range dip.x ∨ d ∈ Set.range dip.y) := by
              intro d; constructor
              · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
                · exact Or.inr ⟨j, by rw [← hfull j, hj, hi]⟩
                · exact Or.inl ⟨j, by rw [← hi (dip.x j), hfull j, hj, hi]⟩
              · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
                · exact Or.inr ⟨j, (hfull j).symm⟩
                · exact Or.inl ⟨j, by rw [← hfull j, hi]⟩
            intro d; have h1d := h1 d; dsimp only [p]; tauto
          have hpn : ∀ d, p (F.next d) ↔ p d := by
            have h1 : ∀ d, F.next d ∈ Set.range dip.x ↔ d ∈ Set.range dip.x := by
              intro d; constructor
              · rintro ⟨j, hj⟩; exact ⟨j - 1, F.next.injective (by rw [dip.hx_next, sub_add_cancel]; exact hj)⟩
              · rintro ⟨j, rfl⟩; exact ⟨j + 1, (dip.hx_next j).symm⟩
            have h2 : ∀ d, F.next d ∈ Set.range dip.y ↔ d ∈ Set.range dip.y := by
              intro d; constructor
              · rintro ⟨j, hj⟩; exact ⟨j + 1, F.next.injective (by rw [dip.hy_next]; exact hj)⟩
              · rintro ⟨j, rfl⟩
                exact ⟨j - 1, by symm; have := dip.hy_next (j - 1); rwa [sub_add_cancel] at this⟩
            intro d; dsimp only [p]; rw [h1, h2]
          have hbp : ∀ d ∈ F.boundary, p d := by
            intro d hd
            exact ⟨fun ⟨j, hj⟩ => (hdip_not_bdry j).1 (hj ▸ hd),
                   fun ⟨j, hj⟩ => (hdip_not_bdry j).2 (hj ▸ hd)⟩
          exact apply_ih_fill r hi hn hp hrB hvB hfacR hfacB hvalW hvalC p hpr hpn
            (fun d _ hdB => hbm d hdB) hbp (dip.x 0) (fun h => h.1 ⟨0, rfl⟩)
        | succ rem ih_rem =>
          intro k hk1 hk64 hrem r hi hn hp hc hrB hvB hfacR hfacB hbm hvalW hvalC hprev
          have hk_lt : k < 64 := by omega
          have hstep := dipole_repair_step hi hn hp hc hrB hvB hfacR hfacB dip hk1 hk_lt hprev
          have hval' := dipole_repair_val hi hn hrB hvB hfacB hvalW hvalC dip hk1 hk_lt hprev
          let a := dip.x ⟨k, hk_lt⟩
          let b := dip.y ⟨k, hk_lt⟩
          let r' := rePair r a b
          let vt := r * F.next
          let vt' := r' * F.next
          obtain ⟨hi', hn', hp', hrB', hvB', hfacR', hfacB', hkeep, hsame, hdiff⟩ := hstep
          obtain ⟨hvalW', hvalC'⟩ := hval'
          by_cases hab_r : r a = b
          · have hr_eq : r' = r := hsame hab_r
            exact ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp'
              (by rwa [hr_eq]) hrB' hvB' hfacR' hfacB'
              (fun d hdB => by rw [hr_eq]; exact hbm d hdB) hvalW' hvalC'
              (fun j hj => hkeep j (by omega))
          · obtain ⟨hcy_ub, hrne, hvt'_b, hvt'_prev, hb_prev_ne, hfor_b, hfor_a_away, hsplit⟩ := hdiff hab_r
            let u := r a
            let v := r b
            let prevIdx : Fin 64 := ⟨k - 1, by omega⟩
            by_cases hk_even : k % 2 = 0
            · have hbB : F.isBlack b = true := by dsimp [b]; rw [dip.hy_black]; simp [hk_even]
              have huB : F.isBlack u = true := by
                have haW : F.isBlack a = false := by
                  dsimp [a]; rw [dip.hx_black]; simp [show k % 2 ≠ 1 by omega]
                dsimp [u]; rw [hrB, haW]; rfl
              have hpair1 : cycleProd vt' F.corner b = 1 := by
                rw [cycleProd_pair vt' F.corner hb_prev_ne hvt'_b hvt'_prev]
                have h := dip.hxy_corner ⟨k, hk_lt⟩ hk_even
                have hsub : (⟨k, hk_lt⟩ : Fin 64) - 1 = prevIdx := by
                  apply Fin.ext; rw [Fin.val_sub]; dsimp [prevIdx]; omega
                rwa [hsub] at h
              have hcpu : cycleProd vt' F.corner u = 1 := by
                have h := (hfor_b u (huB.trans hbB.symm)).2.2.2
                rw [hbm u huB, hpair1, mul_one] at h; exact h.symm
              have hbm' : ∀ d, F.isBlack d = true → cycleProd vt' F.corner d = 1 := by
                intro d hdB
                by_cases hdu : vt.SameCycle d u
                · rcases (hfor_b d (hdB.trans hbB.symm)).2.1 hdu with hdb | hdu'
                  · exact (cycleProd_sameCycle_eq_one_iff vt' F.corner hdb).mp hpair1
                  · exact (cycleProd_sameCycle_eq_one_iff vt' F.corner hdu').mp hcpu
                · rw [(hfor_b d (hdB.trans hbB.symm)).1 hdu]; exact hbm d hdB
              rcases hsplit with ⟨hcomp1, _, _, _⟩ | ⟨_, _, _, hnot_x0_u, hcov, _, _, _, _⟩
              · exact ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                  hrB' hvB' hfacR' hfacB' hbm' hvalW' hvalC' (fun j hj => hkeep j (by omega))
              · rcases hcov b₀ with hb₀A | hb₀B
                · exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
                    (fun d => components r' F.next d (dip.x 0))
                    (fun d => components_r_inv r' F.next d (dip.x 0))
                    (fun d => components_f_inv r' F.next d (dip.x 0))
                    (fun d _ hdB => hbm' d hdB)
                    (fun d hd => (components r' F.next).trans (hbdry_same_comp r' d hd) hb₀A)
                    u (fun h => hnot_x0_u ((components r' F.next).symm h))
                · exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
                    (fun d => components r' F.next d u)
                    (fun d => components_r_inv r' F.next d u)
                    (fun d => components_f_inv r' F.next d u)
                    (fun d _ hdB => hbm' d hdB)
                    (fun d hd => (components r' F.next).trans (hbdry_same_comp r' d hd) hb₀B)
                    (dip.x 0) hnot_x0_u
            · have hk_odd : k % 2 = 1 := by omega
              have haB : F.isBlack a = true := by dsimp [a]; rw [dip.hx_black]; simp [hk_odd]
              have hbW : F.isBlack b = false := by dsimp [b]; rw [dip.hy_black]; simp [hk_even]
              have hvB_v : F.isBlack v = true := by dsimp [v]; rw [hrB, hbW]; rfl
              rcases hsplit with
                ⟨hcomp1, _, hmerge_cp, hmerge_sc⟩ |
                ⟨_, hsc_av, _, hnot_x0_u, hcov, ha_comp, hv_comp, hsplit_cp, hsplit_sc⟩
              · have hcpa' : cycleProd vt' F.corner a = 1 := by
                  rw [hmerge_cp, hbm a haB, hbm v hvB_v, mul_one]
                have hbm' : ∀ d, F.isBlack d = true → cycleProd vt' F.corner d = 1 := by
                  intro d hdB
                  by_cases hor : vt.SameCycle d a ∨ vt.SameCycle d v
                  · exact (cycleProd_sameCycle_eq_one_iff vt' F.corner
                      (hmerge_sc d (hdB.trans haB.symm) hor)).mp hcpa'
                  · push Not at hor
                    rw [hfor_a_away d (hdB.trans haB.symm) hor.1 hor.2]
                    exact hbm d hdB
                exact ih_rem (k + 1) (by omega) (by omega) (by omega) r' hi' hn' hp' hcomp1
                  hrB' hvB' hfacR' hfacB' hbm' hvalW' hvalC' (fun j hj => hkeep j (by omega))
              · have hprod_av : cycleProd vt' F.corner a * cycleProd vt' F.corner v = 1 := by
                  rw [← hsplit_cp]; exact hbm a haB
                have hnot_same_comp : ∀ d₁ d₂, components r' F.next d₁ (dip.x 0) →
                    components r' F.next d₂ u → ¬ vt'.SameCycle d₁ d₂ := by
                  intro d₁ d₂ h1 h2 hsc
                  have hc := sameCycle_mul_le_components r' F.next hsc
                  exact hnot_x0_u ((components r' F.next).trans ((components r' F.next).symm h1)
                    ((components r' F.next).trans hc h2))
                rcases hcov b₀ with hb₀A | hb₀B
                · -- Component B (of u) is a CLOSED SPHERE with at most 1 defect (v)!
                  have hcpv' : cycleProd vt' F.corner v = 1 := by
                    by_contra hne1
                    let pB : F.Dart → Prop := fun d => components r' F.next d u
                    have hpBr : ∀ d, pB (r' d) ↔ pB d := fun d => components_r_inv r' F.next d u
                    have hpBn : ∀ d, pB (F.next d) ↔ pB d := fun d => components_f_inv r' F.next d u
                    let SB : ClosedSphere tag letter :=
                      { Dart := {d : F.Dart // pB d}
                        finiteDart := inferInstance
                        reverse := r'.subtypePerm hpBr
                        next := F.next.subtypePerm hpBn
                        reverse_involutive := fun x => Subtype.ext (hi' x.val)
                        reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
                        planar := hp'.restrict pB hpBr hpBn
                        isBlack := fun x => F.isBlack x.val
                        isBlack_reverse := fun x => hrB' x.val
                        isBlack_vert := fun x => hvB' x.val
                        fac := fun x => F.fac x.val
                        fac_reverse := fun x => hfacR' x.val
                        fac_vert_black := fun x hx => hfacB' x.val hx
                        corner := fun x => F.corner x.val
                        faces := fun x => by
                          have hnb : x.val ∉ F.boundary := fun hm =>
                            hnot_x0_u ((components r' F.next).trans ((components r' F.next).symm hb₀A)
                              ((components r' F.next).trans ((components r' F.next).symm (hbdry_same_comp r' x.val hm)) x.property))
                          exact (F.interior_faces x.val hnb).subtype tag letter hpBn }
                    have hveq : SB.reverse * SB.next =
                        (r' * F.next).subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hpBr (F.next d)).trans (hpBn d)) :=
                      subtype_vert_eq r' F.next pB hpBr hpBn
                    apply no_one_defect_sphere tag letter h_inj h_meet h_ne (Fintype.card SB.Dart)
                      SB le_rfl ⟨v, hv_comp⟩ hvB_v
                    · rw [cycleProd_subtype_vert r' F.next pB hpBr hpBn F.corner ⟨v, hv_comp⟩]; exact hne1
                    · intro x hxB hns
                      rw [cycleProd_subtype_vert r' F.next pB hpBr hpBn F.corner x]
                      rw [hveq, subtype_sameCycle_iff] at hns
                      by_cases hda : vt.SameCycle x.val a
                      · rcases hsplit_sc x.val (hxB.trans haB.symm) hda with h1 | h2
                        · exact absurd h1.symm (hnot_same_comp a x.val ha_comp x.property)
                        · exact absurd h2 hns
                      · have hdv : ¬ vt.SameCycle x.val v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away x.val (hxB.trans haB.symm) hda hdv]
                        exact hbm x.val hxB
                  have hcpa' : cycleProd vt' F.corner a = 1 := by simpa [hcpv'] using hprod_av
                  have hbm_A : ∀ d, components r' F.next d (dip.x 0) → F.isBlack d = true →
                      cycleProd vt' F.corner d = 1 := by
                    intro d hdA hdB
                    by_cases hda : vt.SameCycle d a
                    · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                      · exact (cycleProd_sameCycle_eq_one_iff vt' F.corner h1).mp hcpa'
                      · exact absurd h2 (hnot_same_comp d v hdA hv_comp)
                    · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                      rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]; exact hbm d hdB
                  exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
                    (fun d => components r' F.next d (dip.x 0))
                    (fun d => components_r_inv r' F.next d (dip.x 0))
                    (fun d => components_f_inv r' F.next d (dip.x 0))
                    hbm_A (fun d hd => (components r' F.next).trans (hbdry_same_comp r' d hd) hb₀A)
                    u (fun h => hnot_x0_u ((components r' F.next).symm h))
                · -- Component A (of dip.x 0) is a CLOSED SPHERE with at most 1 defect (a)!
                  have hcpa' : cycleProd vt' F.corner a = 1 := by
                    by_contra hne1
                    let pA : F.Dart → Prop := fun d => components r' F.next d (dip.x 0)
                    have hpAr : ∀ d, pA (r' d) ↔ pA d := fun d => components_r_inv r' F.next d (dip.x 0)
                    have hpAn : ∀ d, pA (F.next d) ↔ pA d := fun d => components_f_inv r' F.next d (dip.x 0)
                    let SA : ClosedSphere tag letter :=
                      { Dart := {d : F.Dart // pA d}
                        finiteDart := inferInstance
                        reverse := r'.subtypePerm hpAr
                        next := F.next.subtypePerm hpAn
                        reverse_involutive := fun x => Subtype.ext (hi' x.val)
                        reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
                        planar := hp'.restrict pA hpAr hpAn
                        isBlack := fun x => F.isBlack x.val
                        isBlack_reverse := fun x => hrB' x.val
                        isBlack_vert := fun x => hvB' x.val
                        fac := fun x => F.fac x.val
                        fac_reverse := fun x => hfacR' x.val
                        fac_vert_black := fun x hx => hfacB' x.val hx
                        corner := fun x => F.corner x.val
                        faces := fun x => by
                          have hnb : x.val ∉ F.boundary := fun hm =>
                            hnot_x0_u ((components r' F.next).trans ((components r' F.next).symm x.property)
                              ((components r' F.next).trans (hbdry_same_comp r' x.val hm) hb₀B))
                          exact (F.interior_faces x.val hnb).subtype tag letter hpAn }
                    have hveq : SA.reverse * SA.next =
                        (r' * F.next).subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hpAr (F.next d)).trans (hpAn d)) :=
                      subtype_vert_eq r' F.next pA hpAr hpAn
                    apply no_one_defect_sphere tag letter h_inj h_meet h_ne (Fintype.card SA.Dart)
                      SA le_rfl ⟨a, ha_comp⟩ haB
                    · rw [cycleProd_subtype_vert r' F.next pA hpAr hpAn F.corner ⟨a, ha_comp⟩]; exact hne1
                    · intro x hxB hns
                      rw [cycleProd_subtype_vert r' F.next pA hpAr hpAn F.corner x]
                      rw [hveq, subtype_sameCycle_iff] at hns
                      by_cases hda : vt.SameCycle x.val a
                      · rcases hsplit_sc x.val (hxB.trans haB.symm) hda with h1 | h2
                        · exact absurd h1 hns
                        · exact absurd h2 (hnot_same_comp x.val v x.property hv_comp)
                      · have hdv : ¬ vt.SameCycle x.val v := fun h => hda (h.trans hsc_av.symm)
                        rw [hfor_a_away x.val (hxB.trans haB.symm) hda hdv]
                        exact hbm x.val hxB
                  have hcpv' : cycleProd vt' F.corner v = 1 := by simpa [hcpa'] using hprod_av
                  have hbm_B : ∀ d, components r' F.next d u → F.isBlack d = true →
                      cycleProd vt' F.corner d = 1 := by
                    intro d hdB_comp hdB
                    by_cases hda : vt.SameCycle d a
                    · rcases hsplit_sc d (hdB.trans haB.symm) hda with h1 | h2
                      · exact absurd h1.symm (hnot_same_comp a d ha_comp hdB_comp)
                      · exact (cycleProd_sameCycle_eq_one_iff vt' F.corner h2).mp hcpv'
                    · have hdv : ¬ vt.SameCycle d v := fun h => hda (h.trans hsc_av.symm)
                      rw [hfor_a_away d (hdB.trans haB.symm) hda hdv]; exact hbm d hdB
                  exact apply_ih_fill r' hi' hn' hp' hrB' hvB' hfacR' hfacB' hvalW' hvalC'
                    (fun d => components r' F.next d u)
                    (fun d => components_r_inv r' F.next d u)
                    (fun d => components_f_inv r' F.next d u)
                    hbm_B (fun d hd => (components r' F.next).trans (hbdry_same_comp r' d hd) hb₀B)
                    (dip.x 0) hnot_x0_u
    · push Not at hconn_all
      obtain ⟨d_out, hout⟩ := hconn_all
      let p : F.Dart → Prop := fun d => components F.reverse F.next d b₀
      have hpr : ∀ d, p (F.reverse d) ↔ p d := fun d => components_r_inv F.reverse F.next d b₀
      have hpn : ∀ d, p (F.next d) ↔ p d := fun d => components_f_inv F.reverse F.next d b₀
      let Fsub := F.restrict p hpr hpn (hbdry_same_comp F.reverse)
      have hcard_lt : Fintype.card Fsub.Dart < N :=
        (card_subtype_lt_of_not_mem p hout).trans_le hN
      exact ih (Fintype.card Fsub.Dart) hcard_lt Fsub le_rfl

end BipartiteFillingSection

end FreeProdSC

namespace FreeProdSC

open Equiv Monoid OAI.Release075 OAI.Release075.PermCycles
open scoped BigOperators Classical

section QuotientDef

variable {A V R : Type} [Group A]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)

abbrev FreeProd (V A : Type) [Group A] := Monoid.CoprodI (fun _ : V => A)

def relWord (r : R) : List (V × A) :=
  List.ofFn fun j : Fin 32 => (tag r j, letter r j)

def relWordSigned (r : R) (ε : Bool) : List (V × A) :=
  List.ofFn fun j : Fin 32 =>
    (tag r (stepIdx ε 0 j), stepLetter letter r ε (stepIdx ε 0 j))

def wordEval (W : List (V × A)) : FreeProd V A :=
  (W.map fun p => Monoid.CoprodI.of (M := fun _ : V => A) (i := p.1) p.2).prod

theorem wordEval_nil : wordEval ([] : List (V × A)) = 1 := rfl

theorem wordEval_cons (p : V × A) (W : List (V × A)) :
    wordEval (p :: W) = Monoid.CoprodI.of (M := fun _ : V => A) (i := p.1) p.2 * wordEval W := rfl

theorem wordEval_append (W₁ W₂ : List (V × A)) :
    wordEval (W₁ ++ W₂) = wordEval W₁ * wordEval W₂ := by
  simp only [wordEval, List.map_append, List.prod_append]

def relSubgroup : Subgroup (FreeProd V A) :=
  Subgroup.normalClosure (Set.range fun r : R => wordEval (relWord tag letter r))

instance : (relSubgroup tag letter).Normal := by
  unfold relSubgroup; infer_instance

abbrev QuotGroup := FreeProd V A ⧸ relSubgroup tag letter

def factorHom (v : V) : A →* QuotGroup tag letter :=
  (QuotientGroup.mk' (relSubgroup tag letter)).comp
    (Monoid.CoprodI.of (M := fun _ : V => A) (i := v))

theorem factorHom_rel (r : R) :
    (List.ofFn fun j : Fin 32 => factorHom tag letter (tag r j) (letter r j)).prod = 1 := by
  have hmap : (List.ofFn fun j : Fin 32 => factorHom tag letter (tag r j) (letter r j)) =
      ((relWord tag letter r).map fun p =>
        Monoid.CoprodI.of (M := fun _ : V => A) (i := p.1) p.2).map
        (QuotientGroup.mk' (relSubgroup tag letter)) := by
    simp [relWord, factorHom, List.map_ofFn, Function.comp_def]
  rw [hmap, ← map_list_prod]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r, rfl⟩)

theorem factorHom_iSup_eq_top :
    (⨆ v : V, (factorHom tag letter v).range) = (⊤ : Subgroup (QuotGroup tag letter)) := by
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (relSubgroup tag letter) q
  induction x using Monoid.CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | of v a =>
    exact Subgroup.mem_iSup_of_mem v ⟨a, rfl⟩
  | mul x y ihx ihy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ (ihx trivial) (ihy trivial)

theorem relWordSigned_true (r : R) :
    relWordSigned tag letter r true = relWord tag letter r := by
  unfold relWordSigned relWord
  congr 1; ext j <;> simp [stepIdx, stepLetter]

theorem wordEval_relWordSigned_false (r : R) :
    wordEval (relWordSigned tag letter r false) =
      (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0))⁻¹ *
      (wordEval (relWord tag letter r))⁻¹ *
      Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0) := by
  let L : List (FreeProd V A) := List.ofFn fun j : Fin 32 =>
    Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r j) (letter r j)
  have hL : wordEval (relWord tag letter r) = L.prod := by
    unfold wordEval relWord
    rw [List.map_ofFn]; rfl
  have hrev : (wordEval (relWord tag letter r))⁻¹ = (L.reverse.map Inv.inv).prod := by
    rw [hL, List.prod_inv_reverse, List.map_reverse]
  have h1 : wordEval (relWordSigned tag letter r false) =
      (List.ofFn fun j : Fin 32 =>
        (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r (-j)) (letter r (-j)))⁻¹).prod := by
    unfold wordEval relWordSigned
    rw [List.map_ofFn]
    simp only [Function.comp_def, stepIdx, stepLetter, Bool.false_eq_true, ↓reduceIte, zero_sub, map_inv]
  have h2 : (List.ofFn fun j : Fin 32 =>
        (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r (-j)) (letter r (-j)))⁻¹) =
      (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0))⁻¹ ::
      (List.ofFn fun j : Fin 31 =>
        (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r ⟨31 - j.val, by omega⟩)
          (letter r ⟨31 - j.val, by omega⟩))⁻¹) := by
    rw [List.ofFn_succ]
    simp only [neg_zero, List.cons.injEq, true_and]
    congr 1; ext j
    have hneg : -(j.succ : Fin 32) = ⟨31 - j.val, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_neg']
      simp only [Fin.val_succ]
      omega
    rw [hneg]
  have h3 : (L.reverse.map Inv.inv) =
      (List.ofFn fun j : Fin 31 =>
        (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r ⟨31 - j.val, by omega⟩)
          (letter r ⟨31 - j.val, by omega⟩))⁻¹) ++
      [(Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0))⁻¹] := by
    apply List.ext_getElem (by simp [L])
    intro i hi1 hi2
    simp only [L, List.length_map, List.length_reverse, List.length_ofFn] at hi1
    simp only [L, List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    by_cases hlt : i < 31
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_ofFn]
    · have hi31 : i = 31 := by omega
      subst hi31
      rw [List.getElem_append_right (by simp)]
      simp
  rw [h1, h2, hrev, h3, List.prod_cons, List.prod_append, List.prod_singleton]
  group

theorem wordEval_relWordSigned_mem (r : R) (ε : Bool) :
    wordEval (relWordSigned tag letter r ε) ∈ relSubgroup tag letter := by
  cases ε with
  | true =>
    rw [relWordSigned_true]
    exact Subgroup.subset_normalClosure ⟨r, rfl⟩
  | false =>
    rw [wordEval_relWordSigned_false]
    have hmem : (wordEval (relWord tag letter r))⁻¹ ∈ relSubgroup tag letter :=
      (relSubgroup tag letter).inv_mem (Subgroup.subset_normalClosure ⟨r, rfl⟩)
    have hnorm : (relSubgroup tag letter).Normal := inferInstance
    have := hnorm.conj_mem _ hmem
      (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0))⁻¹
    simpa [inv_inv] using this

end QuotientDef

section FillingConstructors

variable {A V R Q : Type} [Group A] [Group Q]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (e : V → A →* Q)

noncomputable def BipartiteFilling.empty : BipartiteFilling tag letter e [] where
  Dart := Fin 0
  finiteDart := inferInstance
  reverse := 1
  next := 1
  reverse_involutive := fun d => Fin.elim0 d
  reverse_ne := fun d => Fin.elim0 d
  planar := by simp [PlanarMap, cycleCount_one, componentCount_one]
  isBlack := fun d => Fin.elim0 d
  isBlack_reverse := fun d => Fin.elim0 d
  isBlack_vert := fun d => Fin.elim0 d
  fac := fun d => Fin.elim0 d
  fac_reverse := fun d => Fin.elim0 d
  fac_vert_black := fun d => Fin.elim0 d
  corner := fun d => Fin.elim0 d
  black_monodromy := fun d => Fin.elim0 d
  val := fun d => Fin.elim0 d
  val_vert_white := fun d => Fin.elim0 d
  val_corner := fun d => Fin.elim0 d
  boundary := []
  boundary_cycle := ⟨by simp, by simp⟩
  boundary_even := rfl
  boundary_black_alt := fun k hk => by simp at hk
  boundary_word := fun k hk => by simp at hk
  interior_faces := fun d => Fin.elim0 d

noncomputable def BipartiteFilling.shiftVal {W : List (V × A)}
    (F : BipartiteFilling tag letter e W) (g : Q) : BipartiteFilling tag letter e W where
  Dart := F.Dart
  finiteDart := F.finiteDart
  reverse := F.reverse
  next := F.next
  reverse_involutive := F.reverse_involutive
  reverse_ne := F.reverse_ne
  planar := F.planar
  isBlack := F.isBlack
  isBlack_reverse := F.isBlack_reverse
  isBlack_vert := F.isBlack_vert
  fac := F.fac
  fac_reverse := F.fac_reverse
  fac_vert_black := F.fac_vert_black
  corner := F.corner
  black_monodromy := F.black_monodromy
  val := fun d => g * F.val d
  val_vert_white := fun d hd => by rw [F.val_vert_white d hd]
  val_corner := fun d hd => by rw [F.val_corner d hd, mul_assoc]
  boundary := F.boundary
  boundary_cycle := F.boundary_cycle
  boundary_even := F.boundary_even
  boundary_black_alt := F.boundary_black_alt
  boundary_word := F.boundary_word
  interior_faces := F.interior_faces

noncomputable def BipartiteFilling.rotate {W : List (V × A)}
    (F : BipartiteFilling tag letter e W) (m : ℕ) :
    BipartiteFilling tag letter e (W.rotate m) where
  Dart := F.Dart
  finiteDart := F.finiteDart
  reverse := F.reverse
  next := F.next
  reverse_involutive := F.reverse_involutive
  reverse_ne := F.reverse_ne
  planar := F.planar
  isBlack := F.isBlack
  isBlack_reverse := F.isBlack_reverse
  isBlack_vert := F.isBlack_vert
  fac := F.fac
  fac_reverse := F.fac_reverse
  fac_vert_black := F.fac_vert_black
  corner := F.corner
  black_monodromy := F.black_monodromy
  val := F.val
  val_vert_white := F.val_vert_white
  val_corner := F.val_corner
  boundary := F.boundary.rotate (2 * m)
  boundary_cycle := F.boundary_cycle.rotate (2 * m)
  boundary_even := by rw [List.length_rotate, List.length_rotate, F.boundary_even]
  boundary_black_alt := fun k hk => by
    rw [List.length_rotate] at hk
    have hne : 0 < F.boundary.length := by omega
    rw [List.getElem_rotate]
    have hidx : (k + 2 * m) % F.boundary.length < F.boundary.length := Nat.mod_lt _ hne
    rw [F.boundary_black_alt _ hidx]
    have hpar : ((k + 2 * m) % F.boundary.length) % 2 = k % 2 := by
      rw [F.boundary_even, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 W.length)]
      omega
    rw [hpar]
  boundary_word := fun k hk => by
    rw [List.length_rotate] at hk
    have hWpos : 0 < W.length := by omega
    have hBpos : 0 < F.boundary.length := by rw [F.boundary_even]; omega
    have h2k : 2 * k < F.boundary.length := by rw [F.boundary_even]; omega
    rw [List.getElem_rotate, List.getElem_rotate]
    have hmod : (2 * k + 2 * m) % F.boundary.length = 2 * ((k + m) % W.length) := by
      rw [F.boundary_even, ← mul_add, Nat.mul_mod_mul_left]
    have hkm : (k + m) % W.length < W.length := Nat.mod_lt _ hWpos
    have h1 := F.boundary_word ((k + m) % W.length) hkm
    simpa only [hmod] using h1
  interior_faces := fun d hd => F.interior_faces d (by simpa [List.mem_rotate] using hd)

theorem isBoundary_ofFn_fin {α : Type*} {n : ℕ} (hn : 0 < n) (f : Perm α) (g : Fin n → α)
    (hg : Function.Injective g)
    (hstep : ∀ k : Fin n, f (g k) = g ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩) :
    IsBoundary f (List.ofFn g) := by
  have hnd : (List.ofFn g).Nodup := List.nodup_ofFn.mpr hg
  refine ⟨hnd, ?_⟩
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
  rw [hstep k]
  by_cases hk : k.val + 1 < n
  · have h1 := List.formPerm_apply_lt_getElem (List.ofFn g) hnd k.val (by rw [List.length_ofFn]; exact hk)
    have hmod : (⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨k.val + 1, hk⟩ := by
      apply Fin.ext; exact Nat.mod_eq_of_lt hk
    rw [hmod]
    simpa only [List.getElem_ofFn] using h1.symm
  · have hklast : k.val + 1 = n := by have := k.isLt; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcons : List.ofFn g = g 0 :: List.ofFn (fun i : Fin m => g i.succ) := List.ofFn_succ
    have h1 := List.formPerm_apply_getLast (g 0) (List.ofFn fun i : Fin m => g i.succ)
    have hlast : (g 0 :: List.ofFn fun i : Fin m => g i.succ).getLast (List.cons_ne_nil _ _) = g k := by
      have hne : List.ofFn g ≠ [] := by rw [hcons]; exact List.cons_ne_nil _ _
      have hgl : (g 0 :: List.ofFn fun i : Fin m => g i.succ).getLast (List.cons_ne_nil _ _) =
          (List.ofFn g).getLast hne := by
        simp only [← hcons]
      rw [hgl, List.getLast_eq_getElem]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1; apply Fin.ext; change m = k.val; omega
    have hmod0 : (⟨(k.val + 1) % (m + 1), Nat.mod_lt _ hn⟩ : Fin (m + 1)) = 0 := by
      apply Fin.ext; change (k.val + 1) % (m + 1) = 0; rw [hklast, Nat.mod_self]
    rw [hmod0, hcons]
    rw [hlast] at h1
    exact h1.symm

theorem isBoundary_ofFn_fin64 {α : Type*} (f : Perm α) (g : Fin 64 → α)
    (hg : Function.Injective g) (hstep : ∀ k : Fin 64, f (g k) = g (k + 1)) :
    IsBoundary f (List.ofFn g) :=
  isBoundary_ofFn_fin (by omega : 0 < 64) f g hg fun k => by
    rw [hstep k]
    congr 1

noncomputable def BipartiteFilling.ofRelator
    (he_rel : ∀ r : R, (List.ofFn fun j : Fin 32 => e (tag r j) (letter r j)).prod = 1)
    (r : R) (ε : Bool) : BipartiteFilling tag letter e (relWordSigned tag letter r ε) := by
  let revP : Perm (Bool × Fin 64) :=
    { toFun := fun p => (!p.1, (63 : Fin 64) - p.2)
      invFun := fun p => (!p.1, (63 : Fin 64) - p.2)
      left_inv := fun ⟨s, k⟩ => by
        ext
        · simp
        · simp [sub_sub_cancel]
      right_inv := fun ⟨s, k⟩ => by
        ext
        · simp
        · simp [sub_sub_cancel] }
  let nxtP : Perm (Bool × Fin 64) :=
    { toFun := fun p => (p.1, p.2 + 1)
      invFun := fun p => (p.1, p.2 - 1)
      left_inv := fun ⟨s, k⟩ => by ext <;> simp
      right_inv := fun ⟨s, k⟩ => by ext <;> simp }
  have hrev_inv : Function.Involutive revP := fun p => revP.left_inv p
  have hrev_ne : ∀ p, revP p ≠ p := fun ⟨s, k⟩ h => by
    have := congrArg Prod.fst h; cases s <;> simp [revP] at this
  have hvt_eq : ∀ p : Bool × Fin 64, (revP * nxtP) p = (!p.1, (62 : Fin 64) - p.2) := by
    rintro ⟨s, k⟩
    change (!s, (63 : Fin 64) - (k + 1)) = (!s, (62 : Fin 64) - k)
    congr 1; apply Fin.ext
    rw [Fin.val_sub, Fin.val_sub, Fin.val_add]
    have := k.isLt; change (64 - (k.val + 1) % 64 + 63) % 64 = (64 - k.val + 62) % 64; omega
  have hvt_inv : Function.Involutive (revP * nxtP) := by
    intro ⟨s, k⟩
    rw [hvt_eq, hvt_eq]
    ext
    · simp
    · simp [sub_sub_cancel]
  have hvt_ne : ∀ p, (revP * nxtP) p ≠ p := fun ⟨s, k⟩ h => by
    rw [hvt_eq] at h
    have := congrArg Prod.fst h; cases s <;> simp at this
  have hcard : Fintype.card (Bool × Fin 64) = 128 := by simp
  have hcc_rev : cycleCount revP = 64 := by
    have h := card_eq_mul_cycles revP 2 (fun p => orbit_card_involution revP hrev_inv hrev_ne p)
    rw [hcard, ← cycleCount_eq_card] at h; omega
  have hcc_vt : cycleCount (revP * nxtP) = 64 := by
    have h := card_eq_mul_cycles (revP * nxtP) 2 (fun p => orbit_card_involution _ hvt_inv hvt_ne p)
    rw [hcard, ← cycleCount_eq_card] at h; omega
  have hnxt_pow : ∀ (t : ℕ) (s : Bool) (k : Fin 64), (nxtP ^ t) (s, k) = (s, k + Fin.ofNat 64 t) := by
    intro t; induction t with
    | zero => intro s k; simp
    | succ t iht =>
      intro s k
      rw [pow_succ', Perm.mul_apply, iht]
      change (s, k + Fin.ofNat 64 t + 1) = (s, k + Fin.ofNat 64 (t + 1))
      congr 1; apply Fin.ext; simp [Fin.val_add]; omega
  have hnxt_per : ∀ p : Bool × Fin 64, Function.minimalPeriod nxtP p = 64 := by
    rintro ⟨s, k⟩
    apply minimalPeriod_eq_of_pow nxtP (s, k) (by omega)
    · rw [hnxt_pow]; simp
    · intro t ht0 ht64 heq
      rw [hnxt_pow] at heq
      have h1 := congrArg Prod.snd heq
      have h2 : Fin.ofNat 64 t = 0 := by
        have := congrArg (fun z => z - k) h1; simpa using this
      have h3 : t % 64 = 0 := by simpa using congrArg Fin.val h2
      omega
  have hcc_nxt : cycleCount nxtP = 2 := by
    have h := card_eq_mul_cycles nxtP 64 (fun p => by rw [orbit_card_eq_minimalPeriod]; exact hnxt_per p)
    rw [hcard, ← cycleCount_eq_card] at h; omega
  have hcomp1 : componentCount revP nxtP = 1 := by
    rw [componentCount_eq_one_iff]
    have hsame_side : ∀ (s : Bool) (k₁ k₂ : Fin 64), components revP nxtP (s, k₁) (s, k₂) := by
      intro s k₁ k₂
      apply (show Perm.SameCycle.setoid nxtP ≤ components revP nxtP from le_sup_right)
      refine (sameCycle_iff_exists_nat_pow nxtP (s, k₁) (s, k₂)).mpr ⟨(k₂ - k₁).val, ?_⟩
      rw [hnxt_pow]
      ext
      · rfl
      · simp
    intro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩
    cases s₁ <;> cases s₂
    · exact hsame_side false k₁ k₂
    · have h1 := hsame_side false k₁ 0
      have h2 : components revP nxtP (false, 0) (true, 63) :=
        (show Perm.SameCycle.setoid revP ≤ components revP nxtP from le_sup_left)
          (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl revP (false, 0)))
      exact (components revP nxtP).trans h1 ((components revP nxtP).trans h2 (hsame_side true 63 k₂))
    · have h1 := hsame_side true k₁ 63
      have h2 : components revP nxtP (true, 63) (false, 0) :=
        (components revP nxtP).symm
          ((show Perm.SameCycle.setoid revP ≤ components revP nxtP from le_sup_left)
            (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl revP (false, 0))))
      exact (components revP nxtP).trans h1 ((components revP nxtP).trans h2 (hsame_side false 0 k₂))
    · exact hsame_side true k₁ k₂
  have hplanar : PlanarMap revP nxtP := by
    dsimp [PlanarMap]; omega
  let isBlk : Bool × Fin 64 → Bool := fun p => (p.2.val % 2 == 0)
  have h63_sub : ∀ k : Fin 64, ((63 : Fin 64) - k).val = 63 - k.val := by
    intro k
    rw [Fin.val_sub]
    have hk := k.isLt
    change (64 - k.val + 63) % 64 = 63 - k.val
    omega
  have h62_sub : ∀ k : Fin 64, ((62 : Fin 64) - k).val = if k.val ≤ 62 then 62 - k.val else 63 := by
    intro k
    rw [Fin.val_sub]
    have hk := k.isLt
    change (64 - k.val + 62) % 64 = if k.val ≤ 62 then 62 - k.val else 63
    split_ifs <;> omega
  let half : Fin 64 → Fin 32 := fun k => ⟨k.val / 2, by omega⟩
  let j₀_int : Fin 32 := if ε then 31 else 1
  have hidx_match : ∀ k : Fin 64,
      stepIdx (!ε) j₀_int (half k) = stepIdx ε 0 (half ((63 : Fin 64) - k)) := by
    intro k
    have hval : (half ((63 : Fin 64) - k)).val = 31 - (half k).val := by
      dsimp [half]; rw [h63_sub]; omega
    have heq : half ((63 : Fin 64) - k) = (31 : Fin 32) - half k := by
      apply Fin.ext; rw [hval, Fin.val_sub]
      have := (half k).isLt
      change 31 - (half k).val = (32 - (half k).val + 31) % 32; omega
    rw [heq]
    cases ε <;> simp [stepIdx, j₀_int]
    apply Fin.ext; rw [Fin.val_add, Fin.val_sub]
    have := (half k).isLt
    change (1 + (half k).val) % 32 = (32 - 31 + (half k).val) % 32; omega
  let facFn : Bool × Fin 64 → V := fun p =>
    if p.1 then tag r (stepIdx (!ε) j₀_int (half p.2))
    else tag r (stepIdx ε 0 (half p.2))
  let corFn : Bool × Fin 64 → A := fun p =>
    if p.1 then stepLetter letter r (!ε) (stepIdx (!ε) j₀_int (half p.2))
    else stepLetter letter r ε (stepIdx ε 0 (half p.2))
  -- Partial products along the exterior boundary (in Q)
  let extLetter : Fin 32 → Q := fun m =>
    e (tag r (stepIdx ε 0 m)) (stepLetter letter r ε (stepIdx ε 0 m))
  have hext_prod_one : (List.ofFn extLetter).prod = 1 := by
    cases ε with
    | true =>
      have h1 : (List.ofFn extLetter) = List.ofFn (fun j : Fin 32 => e (tag r j) (letter r j)) := by
        congr 1; ext j; simp [extLetter, stepIdx, stepLetter]
      rw [h1]; exact he_rel r
    | false =>
      have h1 : (List.ofFn extLetter) =
          (e (tag r 0) (letter r 0))⁻¹ ::
          (List.ofFn fun j : Fin 31 => (e (tag r ⟨31 - j.val, by omega⟩) (letter r ⟨31 - j.val, by omega⟩))⁻¹) := by
        rw [List.ofFn_succ]
        congr 1
        · simp [extLetter, stepIdx, stepLetter]
        · congr 1; ext j
          have hneg : -(j.succ : Fin 32) = ⟨31 - j.val, by omega⟩ := by
            apply Fin.ext; rw [Fin.val_neg']; simp only [Fin.val_succ]; omega
          simp [extLetter, stepIdx, stepLetter, hneg]
      have h2 : (List.ofFn fun j : Fin 32 => e (tag r j) (letter r j)).reverse.map Inv.inv =
          (List.ofFn fun j : Fin 31 => (e (tag r ⟨31 - j.val, by omega⟩) (letter r ⟨31 - j.val, by omega⟩))⁻¹) ++
          [(e (tag r 0) (letter r 0))⁻¹] := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_reverse, List.length_ofFn] at hi1
        simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
        by_cases hlt : i < 31
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · have hi31 : i = 31 := by omega
          subst hi31
          rw [List.getElem_append_right (by simp)]
          simp
      have hrev := List.prod_inv_reverse (List.ofFn fun j : Fin 32 => e (tag r j) (letter r j))
      rw [he_rel r, inv_one, ← List.map_reverse, h2, List.prod_append, List.prod_singleton] at hrev
      rw [h1, List.prod_cons]
      have : (List.ofFn fun j : Fin 31 =>
          (e (tag r ⟨31 - j.val, by omega⟩) (letter r ⟨31 - j.val, by omega⟩))⁻¹).prod =
          e (tag r 0) (letter r 0) :=
        eq_inv_of_mul_eq_one_left hrev.symm |> fun h => by simpa using h
      rw [this, inv_mul_cancel]
  let prefProd : ℕ → Q := fun t => ((List.ofFn extLetter).take t).prod
  have hpref32 : prefProd 32 = 1 := by
    dsimp [prefProd]
    rw [List.take_of_length_le (by simp)]
    exact hext_prod_one
  have hpref_succ : ∀ (m : Fin 32), prefProd (m.val + 1) = prefProd m.val * extLetter m := by
    intro m
    dsimp [prefProd]
    rw [List.take_succ_eq_append_getElem (by simp), List.prod_append, List.prod_singleton,
        List.getElem_ofFn]
  -- Value on white darts: for (false, 2m + 1), prefProd (m + 1); for (true, k), same as (false, 62 - k)
  let valExt : Fin 64 → Q := fun k => prefProd (((k.val + 1) / 2) % 32)
  let valFn : Bool × Fin 64 → Q := fun p =>
    if p.1 then valExt ((62 : Fin 64) - p.2) else valExt p.2
  let bdryList : List (Bool × Fin 64) := List.ofFn fun k : Fin 64 => (false, k)
  refine
    { Dart := Bool × Fin 64
      finiteDart := inferInstance
      reverse := revP
      next := nxtP
      reverse_involutive := hrev_inv
      reverse_ne := hrev_ne
      planar := hplanar
      isBlack := isBlk
      isBlack_reverse := fun ⟨s, k⟩ => by
        dsimp [isBlk, revP]; rw [h63_sub]
        have := k.isLt; cases h : (k.val % 2 == 0) <;> simp at h ⊢ <;> omega
      isBlack_vert := fun ⟨s, k⟩ => by
        rw [hvt_eq]; dsimp [isBlk]; rw [h62_sub]
        have := k.isLt; split_ifs <;> cases h : (k.val % 2 == 0) <;> simp at h ⊢ <;> omega
      fac := facFn
      fac_reverse := fun ⟨s, k⟩ => by
        cases s
        · dsimp [facFn, revP]
          exact congrArg (tag r) ((hidx_match ((63 : Fin 64) - k)).trans (by simp [sub_sub_cancel]))
        · dsimp [facFn, revP]
          exact congrArg (tag r) (hidx_match k).symm
      fac_vert_black := fun ⟨s, k⟩ hk => by
        rw [hvt_eq]
        have hpar : k.val % 2 = 0 := by simpa [isBlk] using hk
        have hle62 : k.val ≤ 62 := by have := k.isLt; omega
        have h62 : ((62 : Fin 64) - k).val = 62 - k.val := by rw [h62_sub, if_pos hle62]
        have hhalf_eq : half ((63 : Fin 64) - ((62 : Fin 64) - k)) = half k := by
          apply Fin.ext; dsimp [half]; rw [h63_sub, h62]; omega
        cases s
        · dsimp [facFn]
          rw [hidx_match ((62 : Fin 64) - k), hhalf_eq]
        · dsimp [facFn]
          have hhalf_eq2 : half ((63 : Fin 64) - k) = half ((62 : Fin 64) - k) := by
            apply Fin.ext; dsimp [half]; rw [h63_sub, h62]; omega
          rw [hidx_match k, hhalf_eq2]
      corner := corFn
      black_monodromy := fun ⟨s, k⟩ hk => by
        have hpar : k.val % 2 = 0 := by simpa [isBlk] using hk
        have hle62 : k.val ≤ 62 := by have := k.isLt; omega
        have h62 : ((62 : Fin 64) - k).val = 62 - k.val := by rw [h62_sub, if_pos hle62]
        rw [cycleProd_pair (revP * nxtP) corFn (hvt_ne (s, k)).symm rfl (hvt_inv (s, k)), hvt_eq]
        have hhalf_eq : half ((63 : Fin 64) - ((62 : Fin 64) - k)) = half k := by
          apply Fin.ext; dsimp [half]; rw [h63_sub, h62]; omega
        have hhalf_eq2 : half ((63 : Fin 64) - k) = half ((62 : Fin 64) - k) := by
          apply Fin.ext; dsimp [half]; rw [h63_sub, h62]; omega
        cases s
        · dsimp [corFn]
          rw [hidx_match ((62 : Fin 64) - k), hhalf_eq]
          have h := stepLetter_mul_not letter r (!ε) (stepIdx ε 0 (half k))
          simpa using h
        · dsimp [corFn]
          rw [hidx_match k, hhalf_eq2]
          exact stepLetter_mul_not letter r ε (stepIdx ε 0 (half ((62 : Fin 64) - k)))
      val := valFn
      val_vert_white := fun ⟨s, k⟩ _ => by
        rw [hvt_eq]; cases s <;> simp [valFn, sub_sub_cancel]
      val_corner := fun ⟨s, k⟩ hk => by
        have hpar : k.val % 2 = 0 := by simpa [isBlk] using hk
        have hle62 : k.val ≤ 62 := by have := k.isLt; omega
        have h62 : ((62 : Fin 64) - k).val = 62 - k.val := by rw [h62_sub, if_pos hle62]
        have h63 : ((63 : Fin 64) - k).val = 63 - k.val := h63_sub k
        cases s
        · -- Exterior black dart (false, k)
          dsimp [valFn, valExt, nxtP, revP, facFn, corFn]
          have hk1 : (k + 1).val = k.val + 1 := by
            change (k.val + 1) % 64 = k.val + 1; omega
          have h62_63 : (62 : Fin 64) - ((63 : Fin 64) - k) = k - 1 := by
            apply Fin.ext; rw [Fin.val_sub, Fin.val_sub, Fin.val_sub]
            have := k.isLt; change (64 - (64 - k.val + 63) % 64 + 62) % 64 = (64 - 1 + k.val) % 64; omega
          rw [h62_63, hk1]
          let m : Fin 32 := half k
          have hm_val : m.val = k.val / 2 := rfl
          have hleft : ((k.val + 1 + 1) / 2) % 32 = (m.val + 1) % 32 := by omega
          have hright : (((k - 1).val + 1) / 2) % 32 = m.val := by
            rw [Fin.val_sub]
            have := k.isLt
            change (((64 - 1 + k.val) % 64 + 1) / 2) % 32 = k.val / 2
            by_cases hk0 : k.val = 0 <;> omega
          rw [hleft, hright]
          by_cases hm31 : m.val < 31
          · rw [Nat.mod_eq_of_lt (by omega : m.val + 1 < 32)]
            exact hpref_succ m
          · have hm_eq : m.val = 31 := by have := m.isLt; omega
            rw [hm_eq, show (31 + 1) % 32 = 0 by decide]
            have h0 : prefProd 0 = 1 := rfl
            have h32 := hpref_succ m
            rw [hm_eq, hpref32] at h32
            rw [h0]; exact h32
        · -- Interior black dart (true, k)
          dsimp [valFn, valExt, nxtP, revP, facFn, corFn]
          have h62_k1 : ((62 : Fin 64) - (k + 1)).val = if k.val = 62 then 63 else 61 - k.val := by
            rw [Fin.val_sub]
            have hk1 : (k + 1).val = k.val + 1 := by change (k.val + 1) % 64 = k.val + 1; omega
            rw [hk1]
            change (64 - (k.val + 1) + 62) % 64 = _; split_ifs <;> omega
          rw [hidx_match k, h62_k1, h63]
          let m : Fin 32 := half ((63 : Fin 64) - k)
          have hm_val : m.val = (63 - k.val) / 2 := by dsimp [m, half]; rw [h63]
          have hright : ((63 - k.val + 1) / 2) % 32 = (m.val + 1) % 32 := by omega
          have hleft : ((if k.val = 62 then 63 else 61 - k.val) + 1) / 2 % 32 = m.val := by
            split_ifs with hk62 <;> omega
          rw [hleft, hright]
          have hinv_step : e (tag r (stepIdx ε 0 m)) (stepLetter letter r (!ε) (stepIdx ε 0 m)) =
              (extLetter m)⁻¹ := by
            dsimp [extLetter]
            rw [← map_inv]
            congr 1; cases ε <;> simp [stepLetter]
          rw [hinv_step]
          by_cases hm31 : m.val < 31
          · rw [Nat.mod_eq_of_lt (by omega : m.val + 1 < 32), hpref_succ m]
            group
          · have hm_eq : m.val = 31 := by have := m.isLt; omega
            rw [hm_eq, show (31 + 1) % 32 = 0 by decide]
            have h0 : prefProd 0 = 1 := rfl
            have h32 := hpref_succ m
            rw [hm_eq, hpref32] at h32
            rw [h0, h32]; group
      boundary := bdryList
      boundary_cycle := isBoundary_ofFn_fin64 nxtP (fun k => (false, k))
        (fun _ _ h => congrArg Prod.snd h) (fun _ => rfl)
      boundary_even := by simp [bdryList, relWordSigned]
      boundary_black_alt := fun k hk => by
        simp only [bdryList, List.getElem_ofFn, isBlk]
      boundary_word := fun k hk => by
        have hk32 : k < 32 := by simpa [relWordSigned] using hk
        simp only [bdryList, relWordSigned, List.getElem_ofFn, facFn, corFn, Bool.false_eq_true,
          ↓reduceIte]
        have hhalf2k : half ⟨2 * k, by omega⟩ = ⟨k, hk32⟩ := by
          apply Fin.ext; dsimp [half]; omega
        rw [hhalf2k]
        exact ⟨rfl, rfl⟩
      interior_faces := fun ⟨s, k⟩ hnot hk => by
        have hs : s = true := by
          cases s
          · exfalso; exact hnot (List.mem_ofFn.mpr ⟨k, rfl⟩)
          · rfl
        subst hs
        have hpar : k.val % 2 = 0 := by simpa [isBlk] using hk
        refine ⟨hnxt_per (true, k), r, !ε, stepIdx (!ε) j₀_int (half k), ?_⟩
        intro m
        rw [hnxt_pow, hnxt_pow]
        have hval0 : (k + Fin.ofNat 64 (2 * m.val)).val = (k.val + 2 * m.val) % 64 := by
          simp [Fin.val_add]
        have hval1 : (k + Fin.ofNat 64 (2 * m.val + 1)).val = (k.val + 2 * m.val + 1) % 64 := by
          simp [Fin.val_add, Nat.add_assoc]
        have hh0 : half (k + Fin.ofNat 64 (2 * m.val)) = half k + m := by
          apply Fin.ext; dsimp only [half]; rw [hval0]
          change (k.val + 2 * m.val) % 64 / 2 = (k.val / 2 + m.val) % 32
          omega
        have hh1 : half (k + Fin.ofNat 64 (2 * m.val + 1)) = half k + m := by
          apply Fin.ext; dsimp only [half]; rw [hval1]
          change (k.val + 2 * m.val + 1) % 64 / 2 = (k.val / 2 + m.val) % 32
          omega
        have hstep_add : stepIdx (!ε) j₀_int (half k + m) =
            stepIdx (!ε) (stepIdx (!ε) j₀_int (half k)) m := by
          cases ε <;> simp [stepIdx] <;> abel
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [isBlk]; rw [hval0]; simp [show (k.val + 2 * m.val) % 64 % 2 = 0 by omega]
        · dsimp only [isBlk]; rw [hval1]
          have h1 : (k.val + 2 * m.val + 1) % 64 % 2 = 1 := by omega
          simp [h1]
        · dsimp only [facFn]; rw [if_pos rfl, hh0, hstep_add]
        · dsimp only [facFn]; rw [if_pos rfl, hh1, hstep_add]
        · dsimp only [corFn]; rw [if_pos rfl, hh0, hstep_add] }

noncomputable def BipartiteFilling.whisker (v : V) (a : A) :
    BipartiteFilling tag letter e [(v, a), (v, a⁻¹)] := by
  let revP : Perm (Fin 4) :=
    { toFun := fun k => (3 : Fin 4) - k
      invFun := fun k => (3 : Fin 4) - k
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun k => by fin_cases k <;> decide }
  let nxtP : Perm (Fin 4) :=
    { toFun := fun k => k + 1
      invFun := fun k => k - 1
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun k => by fin_cases k <;> decide }
  have hrev_inv : Function.Involutive revP := fun k => revP.left_inv k
  have hrev_ne : ∀ k, revP k ≠ k := fun k => by fin_cases k <;> decide
  have hcc_rev : cycleCount revP = 2 := by
    have h := card_eq_mul_cycles revP 2 (fun k => orbit_card_involution revP hrev_inv hrev_ne k)
    rw [Fintype.card_fin, ← cycleCount_eq_card] at h; omega
  have hnxt_per : ∀ k : Fin 4, Function.minimalPeriod nxtP k = 4 := by
    intro k
    apply minimalPeriod_eq_of_pow nxtP k (by omega)
    · fin_cases k <;> decide
    · intro t ht0 ht4
      have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl <;> fin_cases k <;> decide
  have hcc_nxt : cycleCount nxtP = 1 := by
    have h := card_eq_mul_cycles nxtP 4 (fun k => by rw [orbit_card_eq_minimalPeriod]; exact hnxt_per k)
    rw [Fintype.card_fin, ← cycleCount_eq_card] at h; omega
  have hvt0 : (revP * nxtP) 0 = 2 := by decide
  have hvt2 : (revP * nxtP) 2 = 0 := by decide
  have hvt1 : (revP * nxtP) 1 = 1 := by decide
  have hvt3 : (revP * nxtP) 3 = 3 := by decide
  have hcc_vt : cycleCount (revP * nxtP) = 3 := by
    let q : Fin 4 → Prop := fun k => k = 0 ∨ k = 2
    have hp : ∀ k : Fin 4, q ((revP * nxtP) k) ↔ q k := by
      intro k; dsimp [q]; fin_cases k <;> decide
    have hpart := cycleCount_partition (revP * nxtP) q hp
    have h1 : cycleCount ((revP * nxtP).subtypePerm hp) = 1 := by
      have hcard : Fintype.card {k : Fin 4 // q k} = 2 := by
        convert (by decide : Fintype.card {k : Fin 4 // k = 0 ∨ k = 2} = 2)
      have h2 := card_eq_mul_cycles ((revP * nxtP).subtypePerm hp) 2 (fun x => by
        rw [orbit_card_eq_minimalPeriod]
        apply minimalPeriod_eq_of_pow _ x (by omega)
        · rcases x with ⟨k, hk⟩; dsimp [q] at hk
          apply Subtype.ext; fin_cases k <;> simp at hk ⊢ <;> decide
        · intro t ht0 ht2
          have ht1 : t = 1 := by omega
          rcases x with ⟨k, hk⟩; dsimp [q] at hk
          intro h; rw [ht1, pow_one] at h; have h' := congrArg Subtype.val h
          change (revP * nxtP) k = k at h'
          fin_cases k <;> simp [hvt0, hvt2] at hk h')
      rw [hcard, ← cycleCount_eq_card] at h2; omega
    let q' : Fin 4 → Prop := fun k => ¬ q k
    have hp' : ∀ k : Fin 4, q' ((revP * nxtP) k) ↔ q' k := fun k => not_congr (hp k)
    have h2 : cycleCount ((revP * nxtP).subtypePerm hp') = 2 := by
      have hcard : Fintype.card {k : Fin 4 // q' k} = 2 := by
        convert (by decide : Fintype.card {k : Fin 4 // ¬ (k = 0 ∨ k = 2)} = 2)
      have hf := card_eq_mul_cycles ((revP * nxtP).subtypePerm hp') 1 (fun x => by
        rw [orbit_card_eq_minimalPeriod]
        apply minimalPeriod_eq_of_pow _ x Nat.one_pos
        · rcases x with ⟨k, hk⟩; dsimp [q', q] at hk
          apply Subtype.ext; rw [pow_one]; change (revP * nxtP) k = k
          fin_cases k <;> simp [hvt1, hvt3] at hk ⊢
        · intro t ht0 ht1; omega)
      rw [hcard, ← cycleCount_eq_card] at hf; omega
    omega
  have hcomp1 : componentCount revP nxtP = 1 := by
    rw [componentCount_eq_one_iff]
    intro x y
    have hall : ∀ k : Fin 4, components revP nxtP 0 k := by
      intro k
      apply (show Perm.SameCycle.setoid nxtP ≤ components revP nxtP from le_sup_right)
      refine (sameCycle_iff_exists_nat_pow nxtP 0 k).mpr ⟨k.val, ?_⟩
      fin_cases k <;> decide
    exact (components revP nxtP).trans ((components revP nxtP).symm (hall x)) (hall y)
  have hplanar : PlanarMap revP nxtP := by
    dsimp [PlanarMap]; rw [Fintype.card_fin]; omega
  let isBlk : Fin 4 → Bool := fun k => (k.val % 2 == 0)
  let corFn : Fin 4 → A := fun k => if k = 0 then a else a⁻¹
  let valFn : Fin 4 → Q := fun k => if k = 1 then e v a else 1
  refine
    { Dart := Fin 4
      finiteDart := inferInstance
      reverse := revP
      next := nxtP
      reverse_involutive := hrev_inv
      reverse_ne := hrev_ne
      planar := hplanar
      isBlack := isBlk
      isBlack_reverse := fun k => by fin_cases k <;> decide
      isBlack_vert := fun k => by fin_cases k <;> decide
      fac := fun _ => v
      fac_reverse := fun _ => rfl
      fac_vert_black := fun _ _ => rfl
      corner := corFn
      black_monodromy := fun k hk => by
        fin_cases k
        · change cycleProd (revP * nxtP) corFn 0 = 1
          rw [cycleProd_pair (revP * nxtP) corFn (by decide) hvt0 hvt2]
          simp [corFn]
        · simp [isBlk] at hk
        · change cycleProd (revP * nxtP) corFn 2 = 1
          rw [cycleProd_pair (revP * nxtP) corFn (by decide) hvt2 hvt0]
          simp [corFn]
        · simp [isBlk] at hk
      val := valFn
      val_vert_white := fun k hk => by fin_cases k <;> simp [isBlk, valFn, hvt1, hvt3] at hk ⊢
      val_corner := fun k hk => by
        fin_cases k
        · change valFn 1 = valFn 3 * e v a; simp [valFn]
        · simp [isBlk] at hk
        · change valFn 3 = valFn 1 * e v a⁻¹; simp [valFn]
        · simp [isBlk] at hk
      boundary := [0, 1, 2, 3]
      boundary_cycle := by
        have hnd : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
        refine ⟨hnd, ?_⟩
        intro k _
        have h0 := @List.formPerm_apply_lt_getElem (Fin 4) (Classical.decEq _) [0, 1, 2, 3] hnd 0 (by decide)
        have h1 := @List.formPerm_apply_lt_getElem (Fin 4) (Classical.decEq _) [0, 1, 2, 3] hnd 1 (by decide)
        have h2 := @List.formPerm_apply_lt_getElem (Fin 4) (Classical.decEq _) [0, 1, 2, 3] hnd 2 (by decide)
        have h3 := @List.formPerm_apply_getLast (Fin 4) (Classical.decEq _) 0 [1, 2, 3]
        fin_cases k
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
      boundary_even := rfl
      boundary_black_alt := fun k hk => by simp at hk; interval_cases k <;> rfl
      boundary_word := fun k hk => by simp at hk; interval_cases k <;> simp [corFn]
      interior_faces := fun k hk => by fin_cases k <;> simp at hk }

noncomputable def BipartiteFilling.append {W₁ W₂ : List (V × A)}
    (F₁ : BipartiteFilling tag letter e W₁) (F₂ : BipartiteFilling tag letter e W₂) :
    BipartiteFilling tag letter e (W₁ ++ W₂) := by
  by_cases hW₁ : W₁ = []
  · subst hW₁; simpa using F₂
  · by_cases hW₂ : W₂ = []
    · subst hW₂; simpa using F₁
    · have h1pos : 0 < F₁.boundary.length := by rw [F₁.boundary_even]; have := List.length_pos_of_ne_nil hW₁; omega
      have h2pos : 0 < F₂.boundary.length := by rw [F₂.boundary_even]; have := List.length_pos_of_ne_nil hW₂; omega
      let x : F₁.Dart := F₁.boundary[0]
      let y : F₂.Dart := F₂.boundary[0]
      let g : Q := F₁.val (F₁.reverse x) * (F₂.val (F₂.reverse y))⁻¹
      let val2 : F₂.Dart → Q := fun d => g * F₂.val d
      have hval_match : F₁.val (F₁.reverse x) = val2 (F₂.reverse y) := by
        dsimp only [val2, g]; group
      have hxB : F₁.isBlack x = true := by simpa [x] using F₁.boundary_black_alt 0 h1pos
      have hyB : F₂.isBlack y = true := by simpa [y] using F₂.boundary_black_alt 0 h2pos
      have hrxW : F₁.isBlack (F₁.reverse x) = false := by rw [F₁.isBlack_reverse, hxB]; rfl
      have hryW : F₂.isBlack (F₂.reverse y) = false := by rw [F₂.isBlack_reverse, hyB]; rfl
      let revS : Perm (F₁.Dart ⊕ F₂.Dart) := Perm.sumCongr F₁.reverse F₂.reverse
      let nxt0 : Perm (F₁.Dart ⊕ F₂.Dart) := Perm.sumCongr F₁.next F₂.next
      let sw : Perm (F₁.Dart ⊕ F₂.Dart) :=
        @Equiv.swap (F₁.Dart ⊕ F₂.Dart) (Classical.decEq _) (Sum.inl x) (Sum.inr y)
      let nxtS : Perm (F₁.Dart ⊕ F₂.Dart) := sw * nxt0
      have hrev_inv : Function.Involutive revS := by
        rintro (d | d)
        · exact congrArg Sum.inl (F₁.reverse_involutive d)
        · exact congrArg Sum.inr (F₂.reverse_involutive d)
      have hrev_ne : ∀ d, revS d ≠ d := by
        rintro (d | d) h
        · exact F₁.reverse_ne d (Sum.inl.inj h)
        · exact F₂.reverse_ne d (Sum.inr.inj h)
      have hp0 : PlanarMap revS nxt0 := PlanarMap.sum F₁.planar F₂.planar
      have hnot_comp : ¬ components revS nxt0 (Sum.inl x) (Sum.inr y) := by
        intro hc
        have hpred := components_pred revS nxt0 leftPred
          (fun z => by rcases z with d | d <;> simp [revS, leftPred])
          (fun z => by rcases z with d | d <;> simp [nxt0, leftPred]) hc
        exact hpred.mp trivial
      have hpS : PlanarMap revS nxtS := hp0.join_right hnot_comp
      let swR : Perm (F₁.Dart ⊕ F₂.Dart) :=
        @Equiv.swap (F₁.Dart ⊕ F₂.Dart) (Classical.decEq _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y))
      have hvt_eq : revS * nxtS = swR * (revS * nxt0) := by
        ext z
        dsimp only [nxtS, sw, swR, Perm.mul_apply]
        by_cases h1 : nxt0 z = Sum.inl x
        · rw [h1, @Equiv.swap_apply_left _ (Classical.decEq _)]
          change Sum.inr (F₂.reverse y) =
            (@Equiv.swap _ (Classical.decEq _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y)))
              (Sum.inl (F₁.reverse x))
          rw [@Equiv.swap_apply_left _ (Classical.decEq _)]
        · by_cases h2 : nxt0 z = Sum.inr y
          · rw [h2, @Equiv.swap_apply_right _ (Classical.decEq _)]
            change Sum.inl (F₁.reverse x) =
              (@Equiv.swap _ (Classical.decEq _) (Sum.inl (F₁.reverse x)) (Sum.inr (F₂.reverse y)))
                (Sum.inr (F₂.reverse y))
            rw [@Equiv.swap_apply_right _ (Classical.decEq _)]
          · rw [@Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) _ _ _ h1 h2]
            symm
            apply @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _)
            · intro h; exact h1 (revS.injective h)
            · intro h; exact h2 (revS.injective h)
      let isBlkS : F₁.Dart ⊕ F₂.Dart → Bool := Sum.elim F₁.isBlack F₂.isBlack
      let facS : F₁.Dart ⊕ F₂.Dart → V := Sum.elim F₁.fac F₂.fac
      let corS : F₁.Dart ⊕ F₂.Dart → A := Sum.elim F₁.corner F₂.corner
      let valS : F₁.Dart ⊕ F₂.Dart → Q := Sum.elim F₁.val val2
      have hvt_black : ∀ d, isBlkS d = true → (revS * nxtS) d = (revS * nxt0) d := by
        intro d hd
        rw [hvt_eq, Perm.mul_apply]
        have h0B : isBlkS ((revS * nxt0) d) = true := by
          rcases d with d | d
          · exact (F₁.isBlack_vert d).trans hd
          · exact (F₂.isBlack_vert d).trans hd
        dsimp only [swR]
        apply @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _)
        · intro h; rw [h] at h0B; change F₁.isBlack (F₁.reverse x) = true at h0B; rw [hrxW] at h0B; simp at h0B
        · intro h; rw [h] at h0B; change F₂.isBlack (F₂.reverse y) = true at h0B; rw [hryW] at h0B; simp at h0B
      have hnxt_black : ∀ d, isBlkS d = true → nxtS d = nxt0 d := by
        intro d hd
        have h1 := hvt_black d hd
        exact revS.injective h1
      -- Boundary list
      let xs : List F₁.Dart := F₁.boundary.tail
      let ys : List F₂.Dart := F₂.boundary.tail
      have hxs : F₁.boundary = x :: xs := by
        cases h : F₁.boundary with
        | nil => rw [h] at h1pos; simp at h1pos
        | cons a t => simp [x, xs, h]
      have hys : F₂.boundary = y :: ys := by
        cases h : F₂.boundary with
        | nil => rw [h] at h2pos; simp at h2pos
        | cons b t => simp [y, ys, h]
      let bdry1 : List (F₁.Dart ⊕ F₂.Dart) := F₁.boundary.map Sum.inl
      let bdry2 : List (F₁.Dart ⊕ F₂.Dart) := F₂.boundary.map Sum.inr
      have hbd1 : IsBoundary nxt0 bdry1 :=
        F₁.boundary_cycle.conjugate ⟨Sum.inl, Sum.inl_injective⟩ (fun _ => rfl)
      have hbd2 : IsBoundary nxt0 bdry2 :=
        F₂.boundary_cycle.conjugate ⟨Sum.inr, Sum.inr_injective⟩ (fun _ => rfl)
      have hdisj : List.Disjoint bdry1 bdry2 := by
        intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz1
        obtain ⟨b, _, h⟩ := List.mem_map.mp hz2
        exact Sum.inl_ne_inr h.symm
      have hbdryS : IsBoundary nxtS (bdry1 ++ bdry2) := by
        have h1 : bdry1 = Sum.inl x :: xs.map Sum.inl := by simp [bdry1, hxs]
        have h2 : bdry2 = Sum.inr y :: ys.map Sum.inr := by simp [bdry2, hys]
        rw [h1, h2]
        exact IsBoundary.join (h1 ▸ hbd1) (h2 ▸ hbd2) (by rw [← h1, ← h2]; exact hdisj)
      refine
        { Dart := F₁.Dart ⊕ F₂.Dart
          finiteDart := inferInstance
          reverse := revS
          next := nxtS
          reverse_involutive := hrev_inv
          reverse_ne := hrev_ne
          planar := hpS
          isBlack := isBlkS
          isBlack_reverse := by rintro (d | d) <;> [exact F₁.isBlack_reverse d; exact F₂.isBlack_reverse d]
          isBlack_vert := fun d => by
            rw [hvt_eq, Perm.mul_apply]
            dsimp only [swR]
            have hcol : isBlkS (Sum.inl (F₁.reverse x)) = isBlkS (Sum.inr (F₂.reverse y)) :=
              hrxW.trans hryW.symm
            rw [color_swap isBlkS hcol]
            rcases d with d | d
            · exact F₁.isBlack_vert d
            · exact F₂.isBlack_vert d
          fac := facS
          fac_reverse := by rintro (d | d) <;> [exact F₁.fac_reverse d; exact F₂.fac_reverse d]
          fac_vert_black := fun d hd => by
            rw [hvt_black d hd]
            rcases d with d | d
            · exact F₁.fac_vert_black d hd
            · exact F₂.fac_vert_black d hd
          corner := corS
          black_monodromy := fun d hd => by
            have hpow : ∀ t, ((revS * nxtS) ^ t) d = ((revS * nxt0) ^ t) d := by
              intro t; induction t with
              | zero => rfl
              | succ t iht =>
                rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, iht]
                have hB : isBlkS (((revS * nxt0) ^ t) d) = true := by
                  clear iht; induction t with
                  | zero => exact hd
                  | succ m ihm =>
                    rw [pow_succ', Perm.mul_apply]
                    rcases h : ((revS * nxt0) ^ m) d with a | a
                    · rw [h] at ihm; exact (F₁.isBlack_vert a).trans ihm
                    · rw [h] at ihm; exact (F₂.isBlack_vert a).trans ihm
                exact hvt_black _ hB
            have hpow_inl : ∀ t a, ((revS * nxt0) ^ t) (Sum.inl a) = Sum.inl (((F₁.reverse * F₁.next) ^ t) a) := by
              intro t a; induction t with
              | zero => rfl
              | succ t iht => rw [pow_succ', Perm.mul_apply, iht, pow_succ', Perm.mul_apply]; rfl
            have hpow_inr : ∀ t b, ((revS * nxt0) ^ t) (Sum.inr b) = Sum.inr (((F₂.reverse * F₂.next) ^ t) b) := by
              intro t b; induction t with
              | zero => rfl
              | succ t iht => rw [pow_succ', Perm.mul_apply, iht, pow_succ', Perm.mul_apply]; rfl
            rcases d with a | b
            · have hm : Function.minimalPeriod (revS * nxtS) (Sum.inl a) =
                  Function.minimalPeriod (F₁.reverse * F₁.next) a := by
                apply minimalPeriod_eq_of_pow _ _ (minimalPeriod_perm_pos _ a)
                · rw [hpow, hpow_inl, iterate_minimalPeriod_perm]
                · intro t ht0 htm heq
                  rw [hpow, hpow_inl] at heq
                  exact perm_pow_ne_self_of_lt_minimalPeriod _ a ht0 htm (Sum.inl.inj heq)
              have hlist : cycleList (revS * nxtS) corS (Sum.inl a) =
                  cycleList (F₁.reverse * F₁.next) F₁.corner a := by
                unfold cycleList
                apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm)
                intro i hi1 hi2
                simp only [List.getElem_ofFn]
                rw [hpow, hpow_inl]; rfl
              unfold cycleProd; rw [hlist]; exact F₁.black_monodromy a hd
            · have hm : Function.minimalPeriod (revS * nxtS) (Sum.inr b) =
                  Function.minimalPeriod (F₂.reverse * F₂.next) b := by
                apply minimalPeriod_eq_of_pow _ _ (minimalPeriod_perm_pos _ b)
                · rw [hpow, hpow_inr, iterate_minimalPeriod_perm]
                · intro t ht0 htm heq
                  rw [hpow, hpow_inr] at heq
                  exact perm_pow_ne_self_of_lt_minimalPeriod _ b ht0 htm (Sum.inr.inj heq)
              have hlist : cycleList (revS * nxtS) corS (Sum.inr b) =
                  cycleList (F₂.reverse * F₂.next) F₂.corner b := by
                unfold cycleList
                apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm)
                intro i hi1 hi2
                simp only [List.getElem_ofFn]
                rw [hpow, hpow_inr]; rfl
              unfold cycleProd; rw [hlist]; exact F₂.black_monodromy b hd
          val := valS
          val_vert_white := fun d hd => by
            rw [hvt_eq, Perm.mul_apply]; dsimp only [swR]
            have hvm : valS (Sum.inl (F₁.reverse x)) = valS (Sum.inr (F₂.reverse y)) := hval_match
            rw [color_swap valS hvm]
            rcases d with a | b
            · exact F₁.val_vert_white a hd
            · exact congrArg (g * ·) (F₂.val_vert_white b hd)
          val_corner := fun d hd => by
            rw [hnxt_black d hd]
            rcases d with a | b
            · exact F₁.val_corner a hd
            · change g * F₂.val (F₂.next b) = g * F₂.val (F₂.reverse b) * e (F₂.fac b) (F₂.corner b)
              rw [F₂.val_corner b hd, ← mul_assoc]
          boundary := bdry1 ++ bdry2
          boundary_cycle := hbdryS
          boundary_even := by
            simp only [List.length_append, bdry1, bdry2, List.length_map,
              F₁.boundary_even, F₂.boundary_even]
            omega
          boundary_black_alt := fun k hk => by
            by_cases hlt : k < bdry1.length
            · rw [List.getElem_append_left hlt]
              simp only [bdry1, List.getElem_map, isBlkS, Sum.elim_inl]
              exact F₁.boundary_black_alt k (by simpa [bdry1] using hlt)
            · rw [List.getElem_append_right (by omega)]
              simp only [bdry2, List.getElem_map, isBlkS, Sum.elim_inr]
              have hlen1 : bdry1.length = 2 * W₁.length := by simp [bdry1, F₁.boundary_even]
              have hk2 : k - bdry1.length < F₂.boundary.length := by
                simp only [List.length_append, bdry2, List.length_map] at hk; omega
              rw [F₂.boundary_black_alt _ hk2]
              have hpar : (k - bdry1.length) % 2 = k % 2 := by omega
              rw [hpar]
          boundary_word := fun k hk => by
            by_cases hlt : k < W₁.length
            · have h2k : 2 * k < bdry1.length := by simp [bdry1, F₁.boundary_even]; omega
              rw [List.getElem_append_left h2k, List.getElem_append_left hlt]
              simpa [bdry1, facS, corS] using F₁.boundary_word k hlt
            · have hlen1 : bdry1.length = 2 * W₁.length := by simp [bdry1, F₁.boundary_even]
              have h2k : bdry1.length ≤ 2 * k := by omega
              rw [List.getElem_append_right h2k, List.getElem_append_right (by omega)]
              have hk2 : k - W₁.length < W₂.length := by rw [List.length_append] at hk; omega
              have hsub : 2 * k - bdry1.length = 2 * (k - W₁.length) := by omega
              simpa [bdry2, facS, corS, hsub] using F₂.boundary_word (k - W₁.length) hk2
          interior_faces := fun d hd => by
            have hout : ∀ z, z ∉ bdry1 ++ bdry2 → nxtS z = nxt0 z := fun z hz => by
              have h1 : bdry1 = Sum.inl x :: xs.map Sum.inl := by simp [bdry1, hxs]
              have h2 : bdry2 = Sum.inr y :: ys.map Sum.inr := by simp [bdry2, hys]
              exact IsBoundary.swap_outside (h1 ▸ hbd1) (h2 ▸ hbd2) z (by rwa [← h1, ← h2])
            have hnot_pow : ∀ t, (nxt0 ^ t) d ∉ bdry1 ++ bdry2 := by
              intro t; induction t with
              | zero => exact hd
              | succ t iht =>
                rw [pow_succ', Perm.mul_apply, List.mem_append, not_or]
                rw [List.mem_append, not_or] at iht
                exact ⟨(hbd1.not_mem_iff _).mpr iht.1, (hbd2.not_mem_iff _).mpr iht.2⟩
            have hpow : ∀ t, (nxtS ^ t) d = (nxt0 ^ t) d := by
              intro t; induction t with
              | zero => rfl
              | succ t iht =>
                rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, iht]
                exact hout _ (hnot_pow t)
            intro hdB
            rcases d with a | b
            · have ha_not : a ∉ F₁.boundary := fun hm => hd (List.mem_append_left _ (List.mem_map_of_mem hm))
              obtain ⟨hper, r₀, ε₀, j₀, hspec⟩ := F₁.interior_faces a ha_not hdB
              have hpow_a : ∀ t, (nxtS ^ t) (Sum.inl a) = Sum.inl ((F₁.next ^ t) a) := by
                intro t; rw [hpow t]
                clear hpow; induction t with
                | zero => rfl
                | succ t iht => rw [pow_succ', Perm.mul_apply, iht, pow_succ', Perm.mul_apply]; rfl
              refine ⟨?_, r₀, ε₀, j₀, ?_⟩
              · apply minimalPeriod_eq_of_pow nxtS (Sum.inl a) (by omega)
                · rw [hpow_a, ← hper, iterate_minimalPeriod_perm]
                · intro t ht0 ht64 heq
                  rw [hpow_a] at heq
                  exact perm_pow_ne_self_of_lt_minimalPeriod F₁.next a ht0 (by omega) (Sum.inl.inj heq)
              · intro m; simpa only [hpow_a, isBlkS, facS, corS, Sum.elim_inl] using hspec m
            · have hb_not : b ∉ F₂.boundary := fun hm => hd (List.mem_append_right _ (List.mem_map_of_mem hm))
              obtain ⟨hper, r₀, ε₀, j₀, hspec⟩ := F₂.interior_faces b hb_not hdB
              have hpow_b : ∀ t, (nxtS ^ t) (Sum.inr b) = Sum.inr ((F₂.next ^ t) b) := by
                intro t; rw [hpow t]
                clear hpow; induction t with
                | zero => rfl
                | succ t iht => rw [pow_succ', Perm.mul_apply, iht, pow_succ', Perm.mul_apply]; rfl
              refine ⟨?_, r₀, ε₀, j₀, ?_⟩
              · apply minimalPeriod_eq_of_pow nxtS (Sum.inr b) (by omega)
                · rw [hpow_b, ← hper, iterate_minimalPeriod_perm]
                · intro t ht0 ht64 heq
                  rw [hpow_b] at heq
                  exact perm_pow_ne_self_of_lt_minimalPeriod F₂.next b ht0 (by omega) (Sum.inr.inj heq)
              · intro m; simpa only [hpow_b, isBlkS, facS, corS, Sum.elim_inr] using hspec m }

noncomputable def BipartiteFilling.conjugate {W : List (V × A)}
    (v : V) (a : A) (F : BipartiteFilling tag letter e W) :
    BipartiteFilling tag letter e (((v, a) :: W) ++ [(v, a⁻¹)]) := by
  have hrot1 : ([(v, a), (v, a⁻¹)] : List (V × A)).rotate 1 = [(v, a⁻¹), (v, a)] := rfl
  have hrot2 : (([(v, a⁻¹), (v, a)] ++ W) : List (V × A)).rotate 1 = ((v, a) :: W) ++ [(v, a⁻¹)] := by
    simp [List.rotate_cons_succ]
  have Fw : BipartiteFilling tag letter e [(v, a⁻¹), (v, a)] :=
    hrot1 ▸ (BipartiteFilling.whisker tag letter e v a).rotate tag letter e 1
  have Fapp := Fw.append tag letter e F
  exact hrot2 ▸ Fapp.rotate tag letter e 1

end FillingConstructors

end FreeProdSC

namespace FreeProdSC

open Equiv Monoid OAI.Release075 OAI.Release075.PermCycles
open scoped BigOperators Classical

section SkipMerge

variable {A D : Type*} [Group A] [Fintype D]

theorem perm_apply_swap {D : Type*} (g : Perm D) (x y z : D) :
    g (Equiv.swap x y z) = Equiv.swap (g x) (g y) (g z) := by
  by_cases h1 : z = x
  · subst h1; simp
  · by_cases h2 : z = y
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (g.injective h)) (fun h => h2 (g.injective h))]

theorem rePair_eq_self {D : Type*} [Fintype D] (r : Perm D) (hi : Function.Involutive r) {a b : D}
    (h : r a = b) : rePair r a b = r := by
  ext z
  have hrb : r b = a := by rw [← h, hi]
  simp [rePair, h, hrb]

theorem cycleProd_skip_merge (vt : Perm D) (c : D → A) {b₁ a : D}
    (hb₁a : b₁ ≠ a) (hstep : vt b₁ = a) :
    let vt' := Equiv.swap a (vt a) * vt
    let c' : D → A := fun d => if d = b₁ then c b₁ * c a else c d
    cycleProd vt' c' b₁ = cycleProd vt c b₁ ∧
    (∀ d, d ≠ a → vt.SameCycle d b₁ → vt'.SameCycle d b₁) ∧
    (∀ d, d ≠ a → ¬ vt.SameCycle d b₁ → cycleProd vt' c' d = cycleProd vt c d) := by
  intro vt' c'
  have hva_ne : vt a ≠ a := fun h => hb₁a (vt.injective (hstep.trans h.symm))
  have hvt'_b₁ : vt' b₁ = vt a := by
    dsimp only [vt']; rw [Perm.mul_apply, hstep, Equiv.swap_apply_left]
  have hvt'_other : ∀ d, d ≠ b₁ → d ≠ a → vt' d = vt d := by
    intro d hd1 hda
    dsimp only [vt']; rw [Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hd1 (vt.injective (h.trans hstep.symm)))
      (fun h => hda (vt.injective h))
  let m := Function.minimalPeriod vt b₁
  have hm_ge2 : 2 ≤ m := by
    have hpos := minimalPeriod_perm_pos vt b₁
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hfix : vt b₁ = b₁ := by
      have := iterate_minimalPeriod_perm vt b₁
      change (vt ^ m) b₁ = b₁ at this
      rw [hm1, pow_one] at this; exact this
    exact hb₁a (hfix.symm.trans hstep)
  have hpow_b₁ : ∀ k, 1 ≤ k → k < m → (vt' ^ k) b₁ = (vt ^ (k + 1)) b₁ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      cases k with
      | zero =>
        rw [pow_one, hvt'_b₁, pow_two, Perm.mul_apply, hstep]
      | succ k =>
        have hk' := ih (by omega) (by omega)
        rw [pow_succ', Perm.mul_apply, hk']
        have hne_b₁ : (vt ^ (k + 2)) b₁ ≠ b₁ :=
          perm_pow_ne_self_of_lt_minimalPeriod vt b₁ (by omega) (by omega)
        have hne_a : (vt ^ (k + 2)) b₁ ≠ a := by
          intro h
          have h1 : (vt ^ (k + 1)) b₁ = b₁ := vt.injective (by
            rw [← Perm.mul_apply, ← pow_succ', h, hstep])
          exact perm_pow_ne_self_of_lt_minimalPeriod vt b₁ (by omega) (by omega) h1
        rw [hvt'_other _ hne_b₁ hne_a, ← Perm.mul_apply, ← pow_succ']
  have hm' : Function.minimalPeriod vt' b₁ = m - 1 := by
    apply minimalPeriod_eq_of_pow vt' b₁ (by omega)
    · rw [hpow_b₁ (m - 1) (by omega) (by omega), show m - 1 + 1 = m by omega]
      exact iterate_minimalPeriod_perm vt b₁
    · intro k hk0 hkm1
      rw [hpow_b₁ k (by omega) (by omega)]
      exact perm_pow_ne_self_of_lt_minimalPeriod vt b₁ (by omega) (by omega)
  have hcp_b₁ : cycleProd vt' c' b₁ = cycleProd vt c b₁ := by
    have hlist_vt : cycleList vt c b₁ =
        c b₁ :: c a :: List.ofFn (fun j : Fin (m - 2) => c ((vt ^ (j.val + 2)) b₁)) := by
      unfold cycleList
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_cons]; change m = (m - 2) + 1 + 1; omega
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        cases i with
        | zero => simp
        | succ i =>
          cases i with
          | zero => simp [hstep]
          | succ i =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
    have hlist_vt' : cycleList vt' c' b₁ =
        (c b₁ * c a) :: List.ofFn (fun j : Fin (m - 2) => c ((vt ^ (j.val + 2)) b₁)) := by
      unfold cycleList
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_cons, hm']; omega
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        cases i with
        | zero => simp [c']
        | succ i =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          have hi_lt : i + 1 < m := by
            rw [List.length_ofFn, hm'] at hi1; omega
          rw [hpow_b₁ (i + 1) (by omega) hi_lt]
          have hne : (vt ^ (i + 2)) b₁ ≠ b₁ :=
            perm_pow_ne_self_of_lt_minimalPeriod vt b₁ (by omega) (by
              rw [List.length_ofFn, hm'] at hi1; omega)
          simp only [c', if_neg hne]
    unfold cycleProd
    rw [hlist_vt, hlist_vt', List.prod_cons, List.prod_cons, List.prod_cons, mul_assoc]
  refine ⟨hcp_b₁, ?_, ?_⟩
  · intro d hda hsc
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt b₁ d).mp hsc.symm
    have ht_mod : (vt ^ (t % m)) b₁ = d := by
      have hdiv : t = t % m + m * (t / m) := (Nat.mod_add_div t m).symm
      have hmul : ∀ q, (vt ^ (m * q)) b₁ = b₁ := by
        intro q; induction q with
        | zero => simp
        | succ q ihq =>
          rw [Nat.mul_succ, pow_add, Perm.mul_apply, iterate_minimalPeriod_perm, ihq]
      rw [hdiv, pow_add, Perm.mul_apply, hmul] at ht
      exact ht
    have htm_lt : t % m < m := Nat.mod_lt t (by omega)
    by_cases h0 : t % m = 0
    · rw [h0, pow_zero, Perm.one_apply] at ht_mod
      rw [← ht_mod]
    · have hne1 : t % m ≠ 1 := by
        intro h1; rw [h1, pow_one, hstep] at ht_mod; exact hda ht_mod.symm
      have hge2 : 2 ≤ t % m := by omega
      have hpow' : (vt' ^ (t % m - 1)) b₁ = d := by
        rw [hpow_b₁ (t % m - 1) (by omega) (by omega), show t % m - 1 + 1 = t % m by omega, ht_mod]
      exact ((sameCycle_iff_exists_nat_pow vt' b₁ d).mpr ⟨t % m - 1, hpow'⟩).symm
  · intro d hda hns
    have hpow_d : ∀ k, (vt' ^ k) d = (vt ^ k) d := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ihk]
        have h1 : (vt ^ k) d ≠ b₁ := fun h => hns ((sameCycle_iff_exists_nat_pow vt d b₁).mpr ⟨k, h⟩)
        have h2 : (vt ^ k) d ≠ a := fun h =>
          hns (((sameCycle_iff_exists_nat_pow vt d a).mpr ⟨k, h⟩).trans
            ((sameCycle_iff_exists_nat_pow vt b₁ a).mpr ⟨1, by rw [pow_one, hstep]⟩).symm)
        exact hvt'_other _ h1 h2
    have hm_d : Function.minimalPeriod vt' d = Function.minimalPeriod vt d := by
      apply minimalPeriod_eq_of_pow vt' d (minimalPeriod_perm_pos vt d)
      · rw [hpow_d, iterate_minimalPeriod_perm]
      · intro k hk0 hkm heq
        rw [hpow_d] at heq
        exact perm_pow_ne_self_of_lt_minimalPeriod vt d hk0 hkm heq
    have hlist : cycleList vt' c' d = cycleList vt c d := by
      unfold cycleList
      apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm_d)
      intro i hi1 hi2
      simp only [List.getElem_ofFn, hpow_d]
      have hne : (vt ^ i) d ≠ b₁ := fun h => hns ((sameCycle_iff_exists_nat_pow vt d b₁).mpr ⟨i, h⟩)
      simp only [c', if_neg hne]
    unfold cycleProd; rw [hlist]

end SkipMerge

section FillingFolds

variable {A V R Q : Type} [Group A] [Group Q]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (e : V → A →* Q)

theorem BipartiteFilling.connected_component_contains_boundary {W : List (V × A)}
    (F : BipartiteFilling tag letter e W) (b₀ : F.Dart) (hb₀ : b₀ ∈ F.boundary)
    (r' : Perm F.Dart) :
    ∀ d ∈ F.boundary, components r' F.next d b₀ := by
  intro d hd
  have hsc_fp : F.boundary.formPerm.SameCycle d b₀ :=
    formPerm_sameCycle_of_nodup F.boundary_cycle.1 hd hb₀
  have hsc_next : F.next.SameCycle d b₀ := by
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow F.boundary.formPerm d b₀).mp hsc_fp
    have hpow : ∀ m, (F.next ^ m) d = (F.boundary.formPerm ^ m) d := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ihm]
        have hmem : (F.boundary.formPerm ^ m) d ∈ F.boundary := by
          clear ihm; induction m with
          | zero => exact hd
          | succ j ihj =>
            rw [pow_succ', Perm.mul_apply]
            exact List.formPerm_apply_mem_of_mem ihj
        exact F.boundary_cycle.2 _ hmem
    exact (sameCycle_iff_exists_nat_pow F.next d b₀).mpr ⟨t, by rw [hpow, ht]⟩
  exact (show Perm.SameCycle.setoid F.next ≤ components r' F.next from le_sup_right) hsc_next

noncomputable def BipartiteFilling.foldOne {v : V} {W : List (V × A)}
    (F : BipartiteFilling tag letter e ((v, 1) :: W)) :
    BipartiteFilling tag letter e W := by
  by_cases hW : W = []
  · subst hW; exact BipartiteFilling.empty tag letter e
  · have hWpos : 0 < W.length := List.length_pos_of_ne_nil hW
    have hblen : F.boundary.length = 2 * (W.length + 1) := by simpa using F.boundary_even
    let b := F.boundary[0]'(by omega)
    let a := F.boundary[1]'(by omega)
    let rest := F.boundary.drop 2
    have hbdry_eq : F.boundary = b :: a :: rest := by
      match h : F.boundary with
      | [] => rw [h] at hblen; simp at hblen
      | [_] => rw [h] at hblen; simp at hblen; omega
      | x :: y :: t => simp [b, a, rest, h]
    have hbB : F.isBlack b = true := by simpa [b] using F.boundary_black_alt 0 (by omega)
    have haW : F.isBlack a = false := by simpa [a] using F.boundary_black_alt 1 (by omega)
    have hab : a ≠ b := fun h => by rw [h, hbB] at haW; simp at haW
    let r := F.reverse
    let f := F.next
    have hnext_ba : f b = a := F.boundary_cycle.step 0 (by omega)
    have hbw0 : F.fac b = v ∧ F.corner b = 1 := by
      have h := F.boundary_word 0 (by simp)
      simpa [b] using h
    have hfac_ab : F.fac a = F.fac b := by
      have h1 := F.fac_vert_black b hbB
      change F.fac (r (f b)) = F.fac b at h1
      rw [hnext_ba, F.fac_reverse] at h1
      exact h1
    let hi := F.reverse_involutive
    let hn := F.reverse_ne
    let r' := rePair r a b
    let f' := Equiv.swap b (f a) * f
    let label : F.Dart → Bool × V := fun d => (F.isBlack d, F.fac d)
    let flip : Bool × V → Bool × V := fun p => (!p.1, p.2)
    have hcol_ab : F.isBlack a ≠ F.isBlack b := by rw [haW, hbB]; decide
    have hleft : F.isBlack (r a) = F.isBlack b := by rw [F.isBlack_reverse, haW, hbB]; rfl
    have hright : F.isBlack a = F.isBlack (r b) := by rw [F.isBlack_reverse, haW, hbB]; rfl
    have hcy_rab : (r * f).SameCycle (r a) b := by
      have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl (r * f) b)
      change (r * f).SameCycle b (r (f b)) at h
      rw [hnext_ba] at h
      exact h.symm
    have hi' : Function.Involutive r' := rePair_involutive r hi a b
    have hn' : ∀ z, r' z ≠ z := rePair_ne r hn a b
    have hp_mid : PlanarMap r' f :=
      planar_rePair_allow r f hi hn F.isBlack F.isBlack_vert hcol_ab hleft hright hcy_rab F.planar
    have hcy_f : f.SameCycle b (f a) := by
      have hh : f.SameCycle b a := by
        have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f b)
        rwa [hnext_ba] at h
      exact Perm.sameCycle_apply_right.mpr hh
    have hp' : PlanarMap r' f' := hp_mid.swap_right hcy_f
    have hr'a : r' a = b := rePair_apply_a r hn hab
    have hr'b : r' b = a := by rw [← hr'a, hi']
    have hf'a : f' a = b := Equiv.swap_apply_right b (f a)
    have hf'b : f' b = a := by
      dsimp only [f']; rw [Perm.mul_apply, hnext_ba]
      exact Equiv.swap_apply_of_ne_of_ne hab (fun h => hab (f.injective (h.symm.trans hnext_ba.symm)))
    have hlabel_r' : ∀ z, label (r' z) = flip (label z) :=
      rePair_labels r label flip (fun z => by ext; exact F.isBlack_reverse z; exact F.fac_reverse z)
        (by ext
            · dsimp only [label, flip]; rw [F.isBlack_reverse, haW, hbB]; rfl
            · dsimp only [label, flip]; rw [F.fac_reverse]; exact hfac_ab)
    have hrB' : ∀ z, F.isBlack (r' z) = !F.isBlack z := fun z => congrArg Prod.fst (hlabel_r' z)
    have hfacR' : ∀ z, F.fac (r' z) = F.fac z := fun z => congrArg Prod.snd (hlabel_r' z)
    have hvB_mid : ∀ z, F.isBlack ((r' * f) z) = F.isBlack z :=
      rePair_color r f hi F.isBlack F.isBlack_vert hleft hright
    have hvB' : ∀ z, F.isBlack ((r' * f') z) = F.isBlack z :=
      swap_color_preserving r' f F.isBlack hvB_mid (by rw [hr'b]; exact (hvB_mid a).symm)
    -- Compute r' * f' vs r' * f: they agree on ALL black darts!
    have hvt_eq_mid : r' * f = Equiv.swap (r a) b * (Equiv.swap a (r b) * (r * f)) :=
      rePair_vertex r f hi a b
    have hvt_eq' : r' * f' = Equiv.swap a (r' (f a)) * (r' * f) := by
      ext z
      change r' (Equiv.swap b (f a) (f z)) = Equiv.swap a (r' (f a)) (r' (f z))
      have hconj := perm_apply_swap r' b (f a) (f z)
      rw [hr'b] at hconj
      exact hconj
    have hfa_black : F.isBlack (f a) = true := by
      have h := F.isBlack_vert a
      change F.isBlack (r (f a)) = F.isBlack a at h
      rw [F.isBlack_reverse, haW] at h
      cases hfa : F.isBlack (f a) <;> rw [hfa] at h <;> simp at h ⊢
    have hr'fa_white : F.isBlack (r' (f a)) = false := by rw [hrB', hfa_black]; rfl
    have hvt'_black_eq : ∀ z, F.isBlack z = true → (r' * f') z = Equiv.swap (r a) b ((r * f) z) := by
      intro z hz
      rw [hvt_eq', Perm.mul_apply, hvt_eq_mid, Perm.mul_apply, Perm.mul_apply]
      have hz1 : F.isBlack ((r * f) z) = true := (F.isBlack_vert z).trans hz
      have hsw1 : Equiv.swap a (r b) ((r * f) z) = (r * f) z :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h, haW] at hz1; simp at hz1)
          (fun h => by rw [h, ← hright, haW] at hz1; simp at hz1)
      rw [hsw1]
      have hz2 : F.isBlack (Equiv.swap (r a) b ((r * f) z)) = true := by
        rw [color_swap F.isBlack hleft]; exact hz1
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by rw [h, haW] at hz2; simp at hz2)
        (fun h => by rw [h, hr'fa_white] at hz2; simp at hz2)
    have hfacB' : ∀ z, F.isBlack z = true → F.fac ((r' * f') z) = F.fac z := by
      intro z hz
      rw [hvt'_black_eq z hz]
      have hfac_rab : F.fac (r a) = F.fac b := by rw [F.fac_reverse, hfac_ab]
      rw [color_swap F.fac hfac_rab]
      exact F.fac_vert_black z hz
    have hbm' : ∀ z, F.isBlack z = true → z ≠ b → cycleProd (r' * f') F.corner z = 1 := by
      have hvt_all_eq : ∀ z, F.isBlack z = true →
          ∀ t, ((r' * f') ^ t) z = ((Equiv.swap (r a) b * (r * f)) ^ t) z := by
        intro z hz t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, iht]
          have hBt : F.isBlack (((Equiv.swap (r a) b * (r * f)) ^ t) z) = true := by
            clear iht; induction t with
            | zero => exact hz
            | succ m ihm =>
              rw [pow_succ', Perm.mul_apply, Perm.mul_apply, color_swap F.isBlack hleft]
              exact (F.isBlack_vert _).trans ihm
          exact hvt'_black_eq _ hBt
      have hcp_eq : ∀ z, F.isBlack z = true →
          cycleProd (r' * f') F.corner z = cycleProd (Equiv.swap (r a) b * (r * f)) F.corner z := by
        intro z hz
        have hm : Function.minimalPeriod (r' * f') z =
            Function.minimalPeriod (Equiv.swap (r a) b * (r * f)) z := by
          apply minimalPeriod_eq_of_pow _ _ (minimalPeriod_perm_pos _ z)
          · rw [hvt_all_eq z hz, iterate_minimalPeriod_perm]
          · intro t ht0 htm heq
            rw [hvt_all_eq z hz] at heq
            exact perm_pow_ne_self_of_lt_minimalPeriod _ z ht0 htm heq
        unfold cycleProd cycleList
        congr 1
        apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm)
        intro i hi1 hi2
        simp only [List.getElem_ofFn, hvt_all_eq z hz]
      intro z hz hzb
      rw [hcp_eq z hz]
      by_cases hu : r a = b
      · rw [hu, Equiv.swap_self, show Equiv.refl F.Dart = (1 : Perm F.Dart) from rfl, one_mul]
        exact F.black_monodromy z hz
      · let b₁ := (r * f).symm b
        have hstep : (r * f) b₁ = b := (r * f).apply_symm_apply b
        have hrf_b : (r * f) b = r a := by change r (f b) = r a; rw [hnext_ba]
        have hb₁b : b₁ ≠ b := fun h => hu (by rw [← hrf_b, ← h, hstep, h])
        have hsw_comm : Equiv.swap (r a) b = Equiv.swap b ((r * f) b) := by
          rw [hrf_b, Equiv.swap_comm]
        rw [hsw_comm]
        have hskip := cycleProd_skip_merge (r * f) F.corner hb₁b hstep
        have hc'_eq : (fun d => if d = b₁ then F.corner b₁ * F.corner b else F.corner d) = F.corner := by
          funext d; split_ifs with hd
          · rw [hd, hbw0.2, mul_one]
          · rfl
        rw [hc'_eq] at hskip
        have hb₁B : F.isBlack b₁ = true := by
          have := F.isBlack_vert b₁; rw [hstep, hbB] at this; exact this.symm
        by_cases hsc : (r * f).SameCycle z b₁
        · have hsc' := hskip.2.1 z hzb hsc
          have h1 : cycleProd (Equiv.swap b ((r * f) b) * (r * f)) F.corner b₁ = 1 :=
            hskip.1.trans (F.black_monodromy b₁ hb₁B)
          exact (cycleProd_sameCycle_eq_one_iff _ F.corner hsc').mp h1
        · rw [hskip.2.2 z hzb hsc]
          exact F.black_monodromy z hz
    -- Val invariants!
    have hval_av : F.val a = F.val (r b) := by
      have h := F.val_corner b hbB
      rw [hnext_ba, hbw0.2, map_one, mul_one] at h
      exact h
    have hval_r'_black : ∀ z, F.isBlack z = true → F.val (r' z) = F.val (r z) := by
      intro z hz
      by_cases hzb : z = b
      · rw [hzb, hr'b]; exact hval_av
      · by_cases hzu : z = r a
        · by_cases hu : r a = b
          · exact absurd (hzu.trans hu) hzb
          · have hne_ab : a ≠ b := hab
            have hr'u : r' (r a) = r b := rePair_apply_reverse_a r hn hne_ab
            rw [hzu, hr'u, hi]
            exact hval_av.symm
        · have hza : z ≠ a := fun h => by rw [h, haW] at hz; simp at hz
          have hzv : r z ≠ b := fun h => by
            have h1 : z = r b := by rw [← h, hi]
            rw [h1, ← hright, haW] at hz; simp at hz
          have hra : r z ≠ a := fun h => hzu (by rw [← h, hi])
          rw [rePair_other_edge r hi hza hzb hra hzv]
    have hvalW' : ∀ z, F.isBlack z = false → F.val ((r' * f') z) = F.val z := by
      intro z hz
      rw [hvt_eq', Perm.mul_apply, hvt_eq_mid, Perm.mul_apply, Perm.mul_apply]
      have hz1 : F.isBlack ((r * f) z) = false := (F.isBlack_vert z).trans hz
      have hval_r'fa : F.val a = F.val (r' (f a)) := by
        rw [hval_r'_black (f a) hfa_black]
        exact (F.val_vert_white a haW).symm
      rw [color_swap F.val hval_r'fa]
      have hsw_ub : Equiv.swap (r a) b (Equiv.swap a (r b) ((r * f) z)) = Equiv.swap a (r b) ((r * f) z) := by
        have hW2 : F.isBlack (Equiv.swap a (r b) ((r * f) z)) = false := by
          rw [color_swap F.isBlack hright]; exact hz1
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h, hleft, hbB] at hW2; simp at hW2)
          (fun h => by rw [h, hbB] at hW2; simp at hW2)
      rw [hsw_ub, color_swap F.val hval_av]
      exact F.val_vert_white z hz
    have hf'_black_eq : ∀ z, F.isBlack z = true → f' z = f z := by
      intro z hz
      dsimp only [f']; rw [Perm.mul_apply]
      have hfzW : F.isBlack (f z) = false := by
        have h := F.isBlack_vert z
        change F.isBlack (r (f z)) = F.isBlack z at h
        rw [F.isBlack_reverse, hz] at h
        cases hfz : F.isBlack (f z) <;> rw [hfz] at h <;> simp at h ⊢
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by rw [h, hbB] at hfzW; simp at hfzW)
        (fun h => by rw [h, hfa_black] at hfzW; simp at hfzW)
    have hvalC' : ∀ z, F.isBlack z = true → F.val (f' z) = F.val (r' z) * e (F.fac z) (F.corner z) := by
      intro z hz
      rw [hf'_black_eq z hz, hval_r'_black z hz]
      exact F.val_corner z hz
    -- Erase boundary pair (b, a) and restrict to p z := z ≠ a ∧ z ≠ b
    have herase := (hbdry_eq ▸ F.boundary_cycle).erase_pair
    let p : F.Dart → Prop := fun z => z ≠ a ∧ z ≠ b
    have hpr : ∀ z, p (r' z) ↔ p z := fun z => by
      have h := pair_invariant r' hr'a hr'b z
      dsimp only [p]; tauto
    have hpf : ∀ z, p (f' z) ↔ p z := fun z => by
      have h := pair_invariant f' hf'a hf'b z
      dsimp only [p]; tauto
    have hrest_p : ∀ z ∈ rest, p z := by
      intro z hz
      have hnd := F.boundary_cycle.1
      rw [hbdry_eq, List.nodup_cons, List.nodup_cons] at hnd
      exact ⟨fun h => hnd.2.1 (h ▸ hz), fun h => hnd.1 (List.mem_cons_of_mem a (h ▸ hz))⟩
    let bdrySub : List {z : F.Dart // p z} := rest.pmap (fun z hz => ⟨z, hrest_p z hz⟩) (fun _ h => h)
    have hmap : bdrySub.map Subtype.val = rest := by simp [bdrySub]
    refine
      { Dart := {z : F.Dart // p z}
        finiteDart := @Subtype.fintype F.Dart p (fun z => Classical.propDecidable (p z)) F.finiteDart
        reverse := r'.subtypePerm hpr
        next := f'.subtypePerm hpf
        reverse_involutive := fun x => Subtype.ext (hi' x.val)
        reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
        planar := hp'.restrict p hpr hpf
        isBlack := fun x => F.isBlack x.val
        isBlack_reverse := fun x => hrB' x.val
        isBlack_vert := fun x => hvB' x.val
        fac := fun x => F.fac x.val
        fac_reverse := fun x => hfacR' x.val
        fac_vert_black := fun x hx => hfacB' x.val hx
        corner := fun x => F.corner x.val
        black_monodromy := fun x hx => by
          rw [cycleProd_subtype_vert r' f' p hpr hpf F.corner x]
          exact hbm' x.val hx x.property.2
        val := fun x => F.val x.val
        val_vert_white := fun x hx => hvalW' x.val hx
        val_corner := fun x hx => hvalC' x.val hx
        boundary := bdrySub
        boundary_cycle := by
          let emb : {z // p z} ↪ F.Dart := ⟨Subtype.val, Subtype.val_injective⟩
          have hnd : bdrySub.Nodup := by
            have := herase.1.1; rw [← hmap] at this; exact List.Nodup.of_map _ this
          refine ⟨hnd, ?_⟩
          intro x hx
          apply Subtype.ext
          have hxv : x.val ∈ rest := by rw [← hmap]; exact List.mem_map_of_mem hx
          have hfp := formPerm_embedding emb bdrySub x
          simp only [emb, hmap, Function.Embedding.coeFn_mk] at hfp
          exact (herase.1.2 x.val hxv).trans hfp
        boundary_even := by
          simp only [bdrySub, List.length_pmap, rest, List.length_drop, hblen]; omega
        boundary_black_alt := fun k hk => by
          have hk' : k < rest.length := by simpa [bdrySub] using hk
          have hk2 : k + 2 < F.boundary.length := by
            simp only [rest, List.length_drop] at hk'; omega
          have hget : bdrySub[k].val = F.boundary[k + 2]'hk2 := by
            simp [bdrySub, rest, Nat.add_comm]
          rw [hget, F.boundary_black_alt (k + 2) hk2]
          simp [Nat.add_mod]
        boundary_word := fun k hk => by
          have hk2 : 2 * (k + 1) < F.boundary.length := by omega
          have hget : (bdrySub[2 * k]'(by simp [bdrySub, rest, hblen]; omega)).val =
              F.boundary[2 * (k + 1)]'hk2 := by
            simp only [bdrySub, List.getElem_pmap, rest, List.getElem_drop]
            congr 1; omega
          have hw := F.boundary_word (k + 1) (by simp; exact hk)
          simpa only [hget, List.getElem_cons_succ] using hw
        interior_faces := fun x hx => by
          have hx_not_full : x.val ∉ F.boundary := by
            rw [hbdry_eq, List.mem_cons, List.mem_cons]
            rintro (h1 | h2 | h3)
            · exact x.property.2 h1
            · exact x.property.1 h2
            · exact hx (List.mem_pmap.mpr ⟨x.val, h3, rfl⟩)
          have hpow : ∀ t, (f' ^ t) x.val = (f ^ t) x.val := fun t =>
            same_outside_boundary_pow (f := f) (g := f') (l := b :: a :: rest)
              (hbdry_eq ▸ F.boundary_cycle) herase.2 (hbdry_eq ▸ hx_not_full) t
          have hf_int : IsRFace tag letter f' F.isBlack F.fac F.corner x.val := by
            intro hxB
            obtain ⟨hper, r₀, ε₀, j₀, hspec⟩ := F.interior_faces x.val hx_not_full hxB
            change Function.minimalPeriod f x.val = 64 at hper
            refine ⟨?_, r₀, ε₀, j₀, ?_⟩
            · apply minimalPeriod_eq_of_pow f' x.val (by omega)
              · rw [hpow, ← hper, iterate_minimalPeriod_perm]
              · intro t ht0 ht64 heq
                rw [hpow] at heq
                exact perm_pow_ne_self_of_lt_minimalPeriod f x.val ht0 (by omega) heq
            · intro m; simpa only [hpow] using hspec m
          exact hf_int.subtype tag letter hpf }

noncomputable def BipartiteFilling.foldMergeConnected
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {v : V} {a₁ a₂ : A} {W : List (V × A)}
    (F : BipartiteFilling tag letter e ((v, a₁) :: (v, a₂) :: W))
    (hconn : componentCount F.reverse F.next = 1) :
    BipartiteFilling tag letter e ((v, a₁ * a₂) :: W) := by
  have hblen : F.boundary.length = 2 * (W.length + 2) := by simpa using F.boundary_even
  let b₁ := F.boundary[0]'(by omega)
  let b := F.boundary[1]'(by omega)
  let a := F.boundary[2]'(by omega)
  let w₂ := F.boundary[3]'(by omega)
  let rest := F.boundary.drop 4
  have hbdry_eq : F.boundary = b₁ :: b :: a :: w₂ :: rest := by
    match h : F.boundary with
    | [] => rw [h] at hblen; simp at hblen
    | [_] => rw [h] at hblen; simp at hblen; omega
    | [_, _] => rw [h] at hblen; simp at hblen
    | [_, _, _] => rw [h] at hblen; simp at hblen; omega
    | d0 :: d1 :: d2 :: d3 :: t => simp [b₁, b, a, w₂, rest, h]
  have hb₁B : F.isBlack b₁ = true := by simpa [b₁] using F.boundary_black_alt 0 (by omega)
  have hbW : F.isBlack b = false := by simpa [b] using F.boundary_black_alt 1 (by omega)
  have haB : F.isBlack a = true := by simpa [a] using F.boundary_black_alt 2 (by omega)
  have hw₂W : F.isBlack w₂ = false := by simpa [w₂] using F.boundary_black_alt 3 (by omega)
  have hab : a ≠ b := fun h => by rw [h, hbW] at haB; simp at haB
  let r := F.reverse
  let f := F.next
  have hconn' : componentCount r f = 1 := hconn
  have hnext_b₁b : f b₁ = b := F.boundary_cycle.step 0 (by omega)
  have hnext_ba : f b = a := F.boundary_cycle.step 1 (by omega)
  have hnext_aw₂ : f a = w₂ := F.boundary_cycle.step 2 (by omega)
  have hbw0 : F.fac b₁ = v ∧ F.corner b₁ = a₁ := by
    have h := F.boundary_word 0 (by simp); simpa [b₁] using h
  have hbw1 : F.fac a = v ∧ F.corner a = a₂ := by
    have h := F.boundary_word 1 (by simp); simpa [a] using h
  have hfac_bb₁ : F.fac b = F.fac b₁ := by
    have h1 := F.fac_vert_black b₁ hb₁B
    change F.fac (r (f b₁)) = F.fac b₁ at h1
    rw [hnext_b₁b, F.fac_reverse] at h1
    exact h1
  have hfac_ab : F.fac a = F.fac b := by rw [hbw1.1, hfac_bb₁, hbw0.1]
  have hnd_bdry := F.boundary_cycle.1
  rw [hbdry_eq] at hnd_bdry
  have hb₁_ne_a : b₁ ≠ a := by
    intro h; rw [List.nodup_cons] at hnd_bdry; exact hnd_bdry.1 (by simp [h])
  have hb₁_ne_b : b₁ ≠ b := fun h => by rw [h, hbW] at hb₁B; simp at hb₁B
  let hi := F.reverse_involutive
  let hn := F.reverse_ne
  let r' := rePair r a b
  let f' := Equiv.swap b w₂ * f
  let u := r a
  let v₁ := r b
  let vt := r * f
  let vt₁ := r' * f
  let vt' := r' * f'
  have hcol_ab : F.isBlack a ≠ F.isBlack b := by rw [haB, hbW]; decide
  have hleft : F.isBlack u = F.isBlack b := by dsimp [u]; rw [F.isBlack_reverse, haB, hbW]; rfl
  have hright : F.isBlack a = F.isBlack v₁ := by dsimp [v₁]; rw [F.isBlack_reverse, haB, hbW]; rfl
  have hcy_ub : vt.SameCycle u b := by
    have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl vt b)
    change vt.SameCycle b (r (f b)) at h
    rw [hnext_ba] at h
    exact h.symm
  have hi' : Function.Involutive r' := rePair_involutive r hi a b
  have hn' : ∀ z, r' z ≠ z := rePair_ne r hn a b
  have hp₁ : PlanarMap r' f :=
    planar_rePair_allow r f hi hn F.isBlack F.isBlack_vert hcol_ab hleft hright hcy_ub F.planar
  have hcy_f : f.SameCycle b w₂ := by
    have h1 : f.SameCycle b a := by
      have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f b)
      rwa [hnext_ba] at h
    have h2 := Perm.sameCycle_apply_right.mpr h1
    rwa [hnext_aw₂] at h2
  have hp' : PlanarMap r' f' := hp₁.swap_right hcy_f
  have hr'a : r' a = b := rePair_apply_a r hn hab
  have hr'b : r' b = a := by rw [← hr'a, hi']
  have hf'a : f' a = b := by
    dsimp only [f']; rw [Perm.mul_apply, hnext_aw₂, Equiv.swap_apply_right]
  have hf'b : f' b = a := by
    dsimp only [f']; rw [Perm.mul_apply, hnext_ba]
    exact Equiv.swap_apply_of_ne_of_ne hab (fun h => by rw [h, hw₂W] at haB; simp at haB)
  let label : F.Dart → Bool × V := fun d => (F.isBlack d, F.fac d)
  let flip : Bool × V → Bool × V := fun p => (!p.1, p.2)
  have hlabel_r' : ∀ z, label (r' z) = flip (label z) :=
    rePair_labels r label flip (fun z => by ext; exact F.isBlack_reverse z; exact F.fac_reverse z)
      (by ext
          · dsimp only [label, flip]; rw [F.isBlack_reverse, haB, hbW]; rfl
          · dsimp only [label, flip]; rw [F.fac_reverse]; exact hfac_ab)
  have hrB' : ∀ z, F.isBlack (r' z) = !F.isBlack z := fun z => congrArg Prod.fst (hlabel_r' z)
  have hfacR' : ∀ z, F.fac (r' z) = F.fac z := fun z => congrArg Prod.snd (hlabel_r' z)
  have hvB₁ : ∀ z, F.isBlack (vt₁ z) = F.isBlack z :=
    rePair_color r f hi F.isBlack F.isBlack_vert hleft hright
  have hvB' : ∀ z, F.isBlack (vt' z) = F.isBlack z :=
    swap_color_preserving r' f F.isBlack hvB₁ (by rw [hr'b, ← hnext_aw₂]; exact (hvB₁ a).symm)
  have hvt₁_eq : vt₁ = Equiv.swap u b * (Equiv.swap a v₁ * vt) := rePair_vertex r f hi a b
  have hfacB₁ : ∀ z, F.isBlack z = true → F.fac (vt₁ z) = F.fac z := by
    intro z hz
    rw [hvt₁_eq, Perm.mul_apply, Perm.mul_apply]
    have hfac_av : F.fac a = F.fac v₁ := by dsimp [v₁]; rw [F.fac_reverse]; exact hfac_ab
    have hB1 : F.isBlack (Equiv.swap a v₁ (vt z)) = true := by
      rw [color_swap F.isBlack hright]; exact (F.isBlack_vert z).trans hz
    rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h, hleft, hbW] at hB1; simp at hB1)
          (fun h => by rw [h, hbW] at hB1; simp at hB1),
        color_swap F.fac hfac_av]
    exact F.fac_vert_black z hz
  -- STEP B: Prove black_monodromy for vt₁ = r' * f!
  have hbm₁ : ∀ z, F.isBlack z = true → cycleProd vt₁ F.corner z = 1 := by
    by_cases hu_eq : u = b
    · have hr_eq : r' = r := rePair_eq_self r hi hu_eq
      intro z hz; change cycleProd (r' * f) F.corner z = 1; rw [hr_eq]; exact F.black_monodromy z hz
    · have ha_ne_v₁ : a ≠ v₁ := fun h => hu_eq (by dsimp [u]; rw [h]; exact hi b)
      let vt_mid := Equiv.swap a v₁ * vt
      have hvt₁_black : ∀ z, F.isBlack z = true → vt₁ z = vt_mid z := by
        intro z hz
        rw [hvt₁_eq, Perm.mul_apply]
        have hB1 : F.isBlack (vt_mid z) = true := by
          dsimp [vt_mid]; rw [Perm.mul_apply, color_swap F.isBlack hright]
          exact (F.isBlack_vert z).trans hz
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h, hleft, hbW] at hB1; simp at hB1)
          (fun h => by rw [h, hbW] at hB1; simp at hB1)
      have hcp_mid : ∀ z, F.isBlack z = true → cycleProd vt₁ F.corner z = cycleProd vt_mid F.corner z := by
        intro z hz
        have hpow : ∀ t, (vt₁ ^ t) z = (vt_mid ^ t) z := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, iht]
            have hBt : F.isBlack ((vt_mid ^ t) z) = true := by
              clear iht; induction t with
              | zero => exact hz
              | succ m ihm =>
                rw [pow_succ', Perm.mul_apply]; dsimp [vt_mid]; rw [Perm.mul_apply, color_swap F.isBlack hright]
                exact (F.isBlack_vert _).trans ihm
            exact hvt₁_black _ hBt
        have hm : Function.minimalPeriod vt₁ z = Function.minimalPeriod vt_mid z := by
          apply minimalPeriod_eq_of_pow _ _ (minimalPeriod_perm_pos _ z)
          · rw [hpow, iterate_minimalPeriod_perm]
          · intro t ht0 htm heq; rw [hpow] at heq
            exact perm_pow_ne_self_of_lt_minimalPeriod _ z ht0 htm heq
        unfold cycleProd cycleList; congr 1
        apply List.ext_getElem (by simp only [List.length_ofFn]; exact hm)
        intro i _ _; simp only [List.getElem_ofFn, hpow]
      have hsc_mid : ∀ z w, F.isBlack z = true → (vt₁.SameCycle z w ↔ vt_mid.SameCycle z w) := by
        intro z w hz
        have hpow : ∀ t, (vt₁ ^ t) z = (vt_mid ^ t) z := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, iht]
            have hBt : F.isBlack ((vt_mid ^ t) z) = true := by
              clear iht; induction t with
              | zero => exact hz
              | succ m ihm =>
                rw [pow_succ', Perm.mul_apply]; dsimp [vt_mid]; rw [Perm.mul_apply, color_swap F.isBlack hright]
                exact (F.isBlack_vert _).trans ihm
            exact hvt₁_black _ hBt
        simp only [sameCycle_iff_exists_nat_pow, hpow]
      have haway : ∀ z, F.isBlack z = true → ¬ vt.SameCycle z a → ¬ vt.SameCycle z v₁ →
          cycleProd vt₁ F.corner z = 1 := by
        intro z hz hna hnv
        rw [hcp_mid z hz, cycleProd_swap_away vt F.corner hna hnv]
        exact F.black_monodromy z hz
      by_cases hsc_av : vt.SameCycle a v₁
      · -- SPLIT CASE: componentCount r' f = 2, component of u is a ClosedSphere with ≤ 1 defect (v₁)!
        have hcountR : cycleCount r' = cycleCount r := cycleCount_rePair r a b
        have hmid_ub : vt_mid.SameCycle u b :=
          (swap_sameCycle_away vt F.isBlack F.isBlack_vert a v₁ u b
            (by rw [hleft, haB, hbW]; decide) (by rw [← hright, hleft, haB, hbW]; decide)).mpr hcy_ub
        have hcv1 : cycleCount vt_mid = cycleCount vt + 1 := by
          have h := cycles_card_swap_of_same vt ha_ne_v₁ hsc_av
          simpa only [vt_mid, cycleCount, Nat.card_eq_fintype_card] using h
        have hcv2 : cycleCount vt₁ = cycleCount vt_mid + 1 := by
          have h := cycles_card_swap_of_same vt_mid hu_eq hmid_ub
          have heq : Equiv.swap u b * vt_mid = vt₁ := hvt₁_eq.symm
          rw [heq] at h
          simpa only [cycleCount, Nat.card_eq_fintype_card] using h
        have hcomp2 : componentCount r' f = 2 := by
          dsimp [PlanarMap] at hp₁; have hpf0 := F.planar; dsimp [PlanarMap] at hpf0
          change cycleCount r' + cycleCount f + cycleCount vt₁ = Fintype.card F.Dart + 2 * componentCount r' f at hp₁
          change cycleCount r + cycleCount f + cycleCount vt = Fintype.card F.Dart + 2 * componentCount r f at hpf0
          omega
        have hj : components r f = joinPair (components r' f) u b :=
          components_conjugate_swap r f (sameCycle_mul_le_components r f hcy_ub)
        have hnot_ub : ¬ components r' f u b := by
          intro hrel
          have : componentCount r f = componentCount r' f := by
            simp only [componentCount, hj, joinPair_eq_of_rel _ hrel]
          omega
        have hab_comp : components r' f a b :=
          (show Perm.SameCycle.setoid r' ≤ components r' f from le_sup_left)
            (hr'a ▸ Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' a))
        have hvu_comp : components r' f v₁ u := by
          have hruv : r' u = v₁ := rePair_apply_reverse_a r hn hab
          exact (components r' f).symm
            ((show Perm.SameCycle.setoid r' ≤ components r' f from le_sup_left)
              (hruv ▸ Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl r' u)))
        have hnot_same_comp : ∀ d₁ d₂, components r' f d₁ b → components r' f d₂ u → ¬ vt₁.SameCycle d₁ d₂ := by
          intro d₁ d₂ h1 h2 hsc
          have hc := sameCycle_mul_le_components r' f hsc
          exact hnot_ub ((components r' f).trans ((components r' f).symm h2)
            ((components r' f).trans ((components r' f).symm hc) h1))
        have hsplit_sc : ∀ d, F.isBlack d = true → vt.SameCycle d a →
            vt₁.SameCycle d a ∨ vt₁.SameCycle d v₁ := by
          intro d hd hda
          rw [hsc_mid d a hd, hsc_mid d v₁ hd]
          by_contra hnot; push Not at hnot
          have htrack : ∀ t, (vt ^ t) d = (vt_mid ^ t) d := by
            intro t; induction t with
            | zero => rfl
            | succ t iht =>
              have hret : Equiv.swap a v₁ * vt_mid = vt := by
                dsimp [vt_mid]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
              rw [pow_succ', Perm.mul_apply, iht]
              have hstep : vt ((vt_mid ^ t) d) = Equiv.swap a v₁ ((vt_mid ^ (t + 1)) d) := by
                conv_lhs => rw [← hret, Perm.mul_apply]
                rw [← Perm.mul_apply vt_mid, ← pow_succ']
              rw [hstep]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun he => hnot.1 ((sameCycle_iff_exists_nat_pow vt_mid d a).mpr ⟨t + 1, he⟩))
                (fun he => hnot.2 ((sameCycle_iff_exists_nat_pow vt_mid d v₁).mpr ⟨t + 1, he⟩))
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt d a).mp hda
          rw [htrack t] at ht
          exact hnot.1 ((sameCycle_iff_exists_nat_pow vt_mid d a).mpr ⟨t, ht⟩)
        have hbdry_in_b : ∀ d ∈ F.boundary, components r' f d b :=
          F.connected_component_contains_boundary tag letter e b (by rw [hbdry_eq]; simp) r'
        -- Component of u is a ClosedSphere with at most 1 defect (v₁)!
        have hcpv₁ : cycleProd vt₁ F.corner v₁ = 1 := by
          by_contra hne1
          let pB : F.Dart → Prop := fun d => components r' f d u
          have hpBr : ∀ d, pB (r' d) ↔ pB d := fun d => components_r_inv r' f d u
          have hpBn : ∀ d, pB (f d) ↔ pB d := fun d => components_f_inv r' f d u
          let SB : ClosedSphere tag letter :=
            { Dart := {d : F.Dart // pB d}
              finiteDart := inferInstance
              reverse := r'.subtypePerm hpBr
              next := f.subtypePerm hpBn
              reverse_involutive := fun x => Subtype.ext (hi' x.val)
              reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
              planar := hp₁.restrict pB hpBr hpBn
              isBlack := fun x => F.isBlack x.val
              isBlack_reverse := fun x => hrB' x.val
              isBlack_vert := fun x => hvB₁ x.val
              fac := fun x => F.fac x.val
              fac_reverse := fun x => hfacR' x.val
              fac_vert_black := fun x hx => hfacB₁ x.val hx
              corner := fun x => F.corner x.val
              faces := fun x => by
                have hnb : x.val ∉ F.boundary := fun hm =>
                  hnot_ub ((components r' f).trans ((components r' f).symm x.property) (hbdry_in_b x.val hm))
                exact (F.interior_faces x.val hnb).subtype tag letter hpBn }
          have hveq : SB.reverse * SB.next =
              vt₁.subtypePerm (fun d => by rw [Perm.mul_apply]; exact (hpBr (f d)).trans (hpBn d)) :=
            subtype_vert_eq r' f pB hpBr hpBn
          apply no_one_defect_sphere tag letter h_inj h_meet h_ne (Fintype.card SB.Dart)
            SB le_rfl ⟨v₁, hvu_comp⟩ (hright.symm.trans haB)
          · rw [cycleProd_subtype_vert r' f pB hpBr hpBn F.corner ⟨v₁, hvu_comp⟩]; exact hne1
          · intro x hxB hns
            rw [cycleProd_subtype_vert r' f pB hpBr hpBn F.corner x]
            have hns' : ¬ vt₁.SameCycle x.val v₁ :=
              fun h => hns ((sameCycle_subtype_vert r' f pB hpBr hpBn x ⟨v₁, hvu_comp⟩).mpr h)
            by_cases hda : vt.SameCycle x.val a
            · rcases hsplit_sc x.val hxB hda with h1 | h2
              · exact absurd h1.symm (hnot_same_comp a x.val hab_comp x.property)
              · exact absurd h2 hns'
            · exact haway x.val hxB hda (fun h => hda (h.trans hsc_av.symm))
        have hprod_av : cycleProd vt₁ F.corner a * cycleProd vt₁ F.corner v₁ = 1 := by
          rw [hcp_mid a haB, hcp_mid v₁ (hright.symm.trans haB),
              ← cycleProd_swap_split vt F.corner ha_ne_v₁ hsc_av]
          exact F.black_monodromy a haB
        have hcpa₁ : cycleProd vt₁ F.corner a = 1 := by simpa [hcpv₁] using hprod_av
        intro z hz
        by_cases hza : vt.SameCycle z a
        · rcases hsplit_sc z hz hza with h1 | h2
          · exact (cycleProd_sameCycle_eq_one_iff vt₁ F.corner h1).mp hcpa₁
          · exact (cycleProd_sameCycle_eq_one_iff vt₁ F.corner h2).mp hcpv₁
        · exact haway z hz hza (fun h => hza (h.trans hsc_av.symm))
      · -- MERGE CASE: ¬ vt.SameCycle a v₁!
        have hcpa₁ : cycleProd vt₁ F.corner a = 1 := by
          rw [hcp_mid a haB, cycleProd_swap_merge vt F.corner hsc_av,
              F.black_monodromy a haB, F.black_monodromy v₁ (hright.symm.trans haB), mul_one]
        intro z hz
        by_cases hor : vt.SameCycle z a ∨ vt.SameCycle z v₁
        · have hsc_za : vt₁.SameCycle z a := by
            rw [hsc_mid z a hz]
            have hsc_av' : vt_mid.SameCycle a v₁ := swap_merges vt hsc_av
            by_contra hna
            have hnv : ¬ vt_mid.SameCycle z v₁ := fun h => hna (h.trans hsc_av'.symm)
            have htrack : ∀ t, (vt ^ t) z = (vt_mid ^ t) z := by
              intro t; induction t with
              | zero => rfl
              | succ t iht =>
                have hret : Equiv.swap a v₁ * vt_mid = vt := by
                  dsimp [vt_mid]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
                rw [pow_succ', Perm.mul_apply, iht]
                have hstep : vt ((vt_mid ^ t) z) = Equiv.swap a v₁ ((vt_mid ^ (t + 1)) z) := by
                  conv_lhs => rw [← hret, Perm.mul_apply]
                  rw [← Perm.mul_apply vt_mid, ← pow_succ']
                rw [hstep]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun he => hna ((sameCycle_iff_exists_nat_pow vt_mid z a).mpr ⟨t + 1, he⟩))
                  (fun he => hnv ((sameCycle_iff_exists_nat_pow vt_mid z v₁).mpr ⟨t + 1, he⟩))
            rcases hor with hza | hzv
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt z a).mp hza
              rw [htrack t] at ht; exact hna ((sameCycle_iff_exists_nat_pow vt_mid z a).mpr ⟨t, ht⟩)
            · obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vt z v₁).mp hzv
              rw [htrack t] at ht; exact hnv ((sameCycle_iff_exists_nat_pow vt_mid z v₁).mpr ⟨t, ht⟩)
          exact (cycleProd_sameCycle_eq_one_iff vt₁ F.corner hsc_za).mp hcpa₁
        · push Not at hor
          exact haway z hz hor.1 hor.2
  -- STEP C: vt₁ b₁ = a, vt' = Equiv.swap a (vt₁ a) * vt₁, and corner' b₁ := a₁ * a₂!
  have hvt₁_b₁ : vt₁ b₁ = a := by
    rw [hvt₁_eq, Perm.mul_apply, Perm.mul_apply]
    have hvt_b₁ : vt b₁ = v₁ := by change r (f b₁) = r b; rw [hnext_b₁b]
    rw [hvt_b₁, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => by rw [h, hleft, hbW] at haB; simp at haB)
      (fun h => by rw [h, hbW] at haB; simp at haB)
  have hvt'_eq : vt' = Equiv.swap a (vt₁ a) * vt₁ := by
    ext z
    change r' (Equiv.swap b w₂ (f z)) = Equiv.swap a (r' (f a)) (r' (f z))
    rw [← hnext_aw₂]
    have hconj := perm_apply_swap r' b (f a) (f z)
    rwa [hr'b] at hconj
  let corner' : F.Dart → A := fun d => if d = b₁ then a₁ * a₂ else F.corner d
  have hfacB' : ∀ z, F.isBlack z = true → F.fac (vt' z) = F.fac z := by
    intro z hz
    rw [hvt'_eq, Perm.mul_apply, color_swap F.fac (hfacB₁ a haB).symm]
    exact hfacB₁ z hz
  have hbm' : ∀ z, F.isBlack z = true → z ≠ a → cycleProd vt' corner' z = 1 := by
    have hskip := cycleProd_skip_merge vt₁ F.corner hb₁_ne_a hvt₁_b₁
    have hc'_eq : (fun d => if d = b₁ then F.corner b₁ * F.corner a else F.corner d) = corner' := by
      funext d; dsimp only [corner']; rw [hbw0.2, hbw1.2]
    rw [hc'_eq, ← hvt'_eq] at hskip
    intro z hz hza
    by_cases hsc : vt₁.SameCycle z b₁
    · have hsc' := hskip.2.1 z hza hsc
      have h1 : cycleProd vt' corner' b₁ = 1 := hskip.1.trans (hbm₁ b₁ hb₁B)
      exact (cycleProd_sameCycle_eq_one_iff vt' corner' hsc').mp h1
    · rw [hskip.2.2 z hza hsc]
      exact hbm₁ z hz
  -- VAL invariants: F.val is COMPLETELY UNCHANGED!
  have hval_ub : F.val u = F.val b := by
    have h := F.val_vert_white b hbW
    change F.val (r (f b)) = F.val b at h
    rw [hnext_ba] at h; exact h
  have hvalW' : ∀ z, F.isBlack z = false → F.val (vt' z) = F.val z := by
    intro z hz
    rw [hvt'_eq, Perm.mul_apply]
    have hW1 : F.isBlack (vt₁ z) = false := (hvB₁ z).trans hz
    have hB_vt₁a : F.isBlack (vt₁ a) = true := (hvB₁ a).trans haB
    rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h, haB] at hW1; simp at hW1)
          (fun h => by rw [h, hB_vt₁a] at hW1; simp at hW1)]
    rw [hvt₁_eq, Perm.mul_apply, Perm.mul_apply]
    have hW0 : F.isBlack (vt z) = false := (F.isBlack_vert z).trans hz
    have hsw : Equiv.swap a v₁ (vt z) = vt z :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by rw [h, haB] at hW0; simp at hW0)
        (fun h => by rw [h, ← hright, haB] at hW0; simp at hW0)
    rw [hsw, color_swap F.val hval_ub]
    exact F.val_vert_white z hz
  have hval_r'_black : ∀ z, F.isBlack z = true → z ≠ a → F.val (r' z) = F.val (r z) := by
    intro z hz hza
    by_cases hzv : z = v₁
    · by_cases hu : u = b
      · change F.val (rePair r a b z) = F.val (r z)
        rw [rePair_eq_self r hi hu]
      · have hr'u : r' u = v₁ := rePair_apply_reverse_a r hn hab
        have hr'v : r' v₁ = u := by rw [← hr'u, hi']
        rw [hzv, hr'v]; dsimp [v₁]; rw [hi]; exact hval_ub
    · have hzb : z ≠ b := fun h => by rw [h, hbW] at hz; simp at hz
      have hru : r z ≠ a := fun h => by
        have h1 : z = u := by dsimp [u]; rw [← h, hi]
        rw [h1, hleft, hbW] at hz; simp at hz
      have hrb : r z ≠ b := fun h => hzv (by dsimp [v₁]; rw [← h, hi])
      rw [rePair_other_edge r hi hza hzb hru hrb]
  have hvalC' : ∀ z, F.isBlack z = true → z ≠ a →
      F.val (f' z) = F.val (r' z) * e (F.fac z) (corner' z) := by
    intro z hz hza
    rw [hval_r'_black z hz hza]
    by_cases hzb₁ : z = b₁
    · subst hzb₁
      have hf'b₁ : f' b₁ = w₂ := by
        dsimp only [f']; rw [Perm.mul_apply, hnext_b₁b, Equiv.swap_apply_left]
      rw [hf'b₁]; simp only [corner', ↓reduceIte, hbw0.1, map_mul, ← mul_assoc]
      have h1 := F.val_corner b₁ hb₁B
      change F.val (f b₁) = F.val (r b₁) * e (F.fac b₁) (F.corner b₁) at h1
      rw [hnext_b₁b, hbw0.1, hbw0.2] at h1
      have h2 := F.val_corner a haB
      change F.val (f a) = F.val (r a) * e (F.fac a) (F.corner a) at h2
      rw [hnext_aw₂, hbw1.1, hbw1.2] at h2
      rw [h2, show r a = u from rfl, hval_ub, h1]
    · have hf'z : f' z = f z := by
        dsimp only [f']; rw [Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => hzb₁ (f.injective (h.trans hnext_b₁b.symm)))
          (fun h => hza (f.injective (h.trans hnext_aw₂.symm)))
      rw [hf'z]; simp only [corner', if_neg hzb₁]
      exact F.val_corner z hz
  -- STEP D: Erase (b, a) via rotate + erase_pair + rotate, and restrict to p z := z ≠ a ∧ z ≠ b!
  have hrot1 : F.boundary.rotate 1 = b :: a :: (w₂ :: rest ++ [b₁]) := by
    rw [hbdry_eq]; simp [List.rotate_cons_succ]
  have herase := (hrot1 ▸ F.boundary_cycle.rotate 1).erase_pair
  have hrot_back : (w₂ :: rest ++ [b₁]).rotate (rest.length + 1) = b₁ :: w₂ :: rest := by
    have h : (w₂ :: rest ++ [b₁]).rotate (w₂ :: rest).length = [b₁] ++ (w₂ :: rest) :=
      List.rotate_append_length_eq (w₂ :: rest) [b₁]
    simpa [List.length_cons] using h
  have hbdry_new : IsBoundary f' (b₁ :: w₂ :: rest) := by
    rw [← hrot_back]
    have h1 := herase.1.rotate (rest.length + 1)
    change IsBoundary (Equiv.swap b (f a) * f) _ at h1
    rwa [hnext_aw₂] at h1
  let p : F.Dart → Prop := fun z => z ≠ a ∧ z ≠ b
  have hpr : ∀ z, p (r' z) ↔ p z := fun z => by
    have h := pair_invariant r' hr'a hr'b z; dsimp only [p]; tauto
  have hpf : ∀ z, p (f' z) ↔ p z := fun z => by
    have h := pair_invariant f' hf'a hf'b z; dsimp only [p]; tauto
  let bdryList : List F.Dart := b₁ :: w₂ :: rest
  have hbdry_p : ∀ z ∈ bdryList, p z := by
    intro z hz
    simp only [bdryList, List.mem_cons] at hz
    have hnd := hnd_bdry
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
    rcases hz with rfl | rfl | hrest
    · exact ⟨hb₁_ne_a, hb₁_ne_b⟩
    · exact ⟨fun h => by rw [h, haB] at hw₂W; simp at hw₂W,
             fun h => hnd.2.1 (by simp [h])⟩
    · exact ⟨fun h => hnd.2.2.1 (by subst h; simp [hrest]),
             fun h => hnd.2.1 (by subst h; simp [hrest])⟩
  let bdrySub : List {z : F.Dart // p z} := bdryList.pmap (fun z hz => ⟨z, hbdry_p z hz⟩) (fun _ h => h)
  have hmap : bdrySub.map Subtype.val = bdryList := by simp [bdrySub]
  refine
    { Dart := {z : F.Dart // p z}
      finiteDart := @Subtype.fintype F.Dart p (fun z => Classical.propDecidable (p z)) F.finiteDart
      reverse := r'.subtypePerm hpr
      next := f'.subtypePerm hpf
      reverse_involutive := fun x => Subtype.ext (hi' x.val)
      reverse_ne := fun x h => hn' x.val (congrArg Subtype.val h)
      planar := hp'.restrict p hpr hpf
      isBlack := fun x => F.isBlack x.val
      isBlack_reverse := fun x => hrB' x.val
      isBlack_vert := fun x => hvB' x.val
      fac := fun x => F.fac x.val
      fac_reverse := fun x => hfacR' x.val
      fac_vert_black := fun x hx => hfacB' x.val hx
      corner := fun x => corner' x.val
      black_monodromy := fun x hx => by
        rw [cycleProd_subtype_vert r' f' p hpr hpf corner' x]
        exact hbm' x.val hx x.property.1
      val := fun x => F.val x.val
      val_vert_white := fun x hx => hvalW' x.val hx
      val_corner := fun x hx => hvalC' x.val hx x.property.1
      boundary := bdrySub
      boundary_cycle := by
        let emb : {z // p z} ↪ F.Dart := ⟨Subtype.val, Subtype.val_injective⟩
        have hnd : bdrySub.Nodup := by
          have h1 : bdryList.Nodup := hbdry_new.1
          rw [← hmap] at h1; exact List.Nodup.of_map _ h1
        refine ⟨hnd, ?_⟩
        intro x hx
        apply Subtype.ext
        have hxv : x.val ∈ bdryList := by rw [← hmap]; exact List.mem_map_of_mem hx
        have hfp := formPerm_embedding emb bdrySub x
        simp only [emb, hmap, Function.Embedding.coeFn_mk] at hfp
        exact (hbdry_new.2 x.val hxv).trans hfp
      boundary_even := by
        simp only [bdrySub, List.length_pmap, bdryList, List.length_cons, rest, List.length_drop, hblen]
        omega
      boundary_black_alt := fun k hk => by
        have hk' : k < bdryList.length := by simpa [bdrySub] using hk
        have hget : bdrySub[k].val = bdryList[k]'hk' := by simp [bdrySub]
        rw [hget]
        cases k with
        | zero => simpa [bdryList] using hb₁B
        | succ k =>
          cases k with
          | zero => simpa [bdryList] using hw₂W
          | succ k =>
            have hk4 : k + 4 < F.boundary.length := by
              simp only [bdryList, List.length_cons, rest, List.length_drop] at hk'; omega
            have hget2 : bdryList[k + 2]'hk' = F.boundary[k + 4]'hk4 := by
              simp [bdryList, rest, Nat.add_comm]
            rw [hget2, F.boundary_black_alt (k + 4) hk4]
            have hpar : (k + 4) % 2 = (k + 1 + 1) % 2 := by omega
            rw [hpar]
      boundary_word := fun k hk => by
        cases k with
        | zero =>
          have hget : (bdrySub[0]'(by simp [bdrySub, bdryList])).val = b₁ := by
            simp [bdrySub, bdryList]
          simp only [Nat.mul_zero, List.getElem_cons_zero]
          rw [hget]
          exact ⟨hbw0.1, by simp [corner']⟩
        | succ k =>
          have hk' : k < W.length := by simp at hk; exact hk
          have hk_orig : k + 2 < ((v, a₁) :: (v, a₂) :: W).length := by simp; omega
          have h2k_lt : 2 * (k + 2) < F.boundary.length := by omega
          have hget : (bdrySub[2 * (k + 1)]'(by simp [bdrySub, bdryList, rest, hblen]; omega)).val =
              F.boundary[2 * (k + 2)]'h2k_lt := by
            simp only [bdrySub, List.getElem_pmap, bdryList, rest]
            have hidx : 2 * (k + 1) = (2 * k) + 2 := by omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
          have hne_b₁ : F.boundary[2 * (k + 2)]'h2k_lt ≠ b₁ := by
            intro h
            have hnd := F.boundary_cycle.1
            have := (List.Nodup.getElem_inj_iff hnd).mp h
            omega
          have hw := F.boundary_word (k + 2) hk_orig
          simp only [List.getElem_cons_succ] at hw ⊢
          rw [hget]
          exact ⟨hw.1, by simp only [corner', if_neg hne_b₁]; exact hw.2⟩
      interior_faces := fun x hx => by
        have hx_not_full : x.val ∉ F.boundary := by
          rw [hbdry_eq, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons]
          rintro (h1 | h2 | h3 | h4 | h5)
          · exact hx (List.mem_pmap.mpr ⟨x.val, by simp [bdryList, h1], rfl⟩)
          · exact x.property.2 h2
          · exact x.property.1 h3
          · exact hx (List.mem_pmap.mpr ⟨x.val, by simp [bdryList, h4], rfl⟩)
          · exact hx (List.mem_pmap.mpr ⟨x.val, by simp [bdryList, h5], rfl⟩)
        have hx_not_rot : x.val ∉ b :: a :: (w₂ :: rest ++ [b₁]) := by
          rw [← hrot1, List.mem_rotate]; exact hx_not_full
        have hpow : ∀ t, (f' ^ t) x.val = (f ^ t) x.val := fun t =>
          same_outside_boundary_pow (f := f) (g := f') (l := b :: a :: (w₂ :: rest ++ [b₁]))
            (hrot1 ▸ F.boundary_cycle.rotate 1) (by
              have h2 := herase.2
              intro z hz; change (Equiv.swap b w₂ * f) z = f z
              rw [← hnext_aw₂]; exact h2 z hz) hx_not_rot t
        have hf_int : IsRFace tag letter f' F.isBlack F.fac corner' x.val := by
          intro hxB
          obtain ⟨hper, r₀, ε₀, j₀, hspec⟩ := F.interior_faces x.val hx_not_full hxB
          change Function.minimalPeriod f x.val = 64 at hper
          refine ⟨?_, r₀, ε₀, j₀, ?_⟩
          · apply minimalPeriod_eq_of_pow f' x.val (by omega)
            · rw [hpow, ← hper, iterate_minimalPeriod_perm]
            · intro t ht0 ht64 heq
              rw [hpow] at heq
              exact perm_pow_ne_self_of_lt_minimalPeriod f x.val ht0 (by omega) heq
          · intro m
            have hm := hspec m
            have hne_b₁ : (f ^ (2 * m.val)) x.val ≠ b₁ := by
              intro h
              have hnot_m : (f ^ (2 * m.val)) x.val ∉ F.boundary := by
                have := hx_not_full
                clear hm h; induction (2 * m.val) with
                | zero => exact this
                | succ t iht =>
                  rw [pow_succ', Perm.mul_apply]
                  exact (F.boundary_cycle.not_mem_iff _).mpr iht
              exact hnot_m (h.symm ▸ (by rw [hbdry_eq]; simp))
            simpa only [hpow, corner', if_neg hne_b₁] using hm
        exact hf_int.subtype tag letter hpf }

noncomputable def BipartiteFilling.foldMerge
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {v : V} {a₁ a₂ : A} {W : List (V × A)}
    (F_in : BipartiteFilling tag letter e ((v, a₁) :: (v, a₂) :: W)) :
    BipartiteFilling tag letter e ((v, a₁ * a₂) :: W) := by
  have hblen_in : F_in.boundary.length = 2 * (W.length + 2) := by simpa using F_in.boundary_even
  let b_seed := F_in.boundary[0]'(by omega)
  let pC : F_in.Dart → Prop := fun d => components F_in.reverse F_in.next d b_seed
  have hpCr : ∀ d, pC (F_in.reverse d) ↔ pC d := fun d => components_r_inv F_in.reverse F_in.next d b_seed
  have hpCn : ∀ d, pC (F_in.next d) ↔ pC d := fun d => components_f_inv F_in.reverse F_in.next d b_seed
  let F := F_in.restrict pC hpCr hpCn
    (F_in.connected_component_contains_boundary tag letter e b_seed (List.getElem_mem _) F_in.reverse)
  exact F.foldMergeConnected tag letter e h_inj h_meet h_ne
    (componentCount_subtype_comp F_in.reverse F_in.next b_seed)

noncomputable def BipartiteFilling.foldOneAt {v : V} {W₁ W₂ : List (V × A)}
    (F : BipartiteFilling tag letter e (W₁ ++ (v, 1) :: W₂)) :
    BipartiteFilling tag letter e (W₁ ++ W₂) := by
  have h1 : (W₁ ++ (v, 1) :: W₂).rotate W₁.length = (v, 1) :: (W₂ ++ W₁) := by
    rw [List.rotate_append_length_eq]; rfl
  have h2 : (W₂ ++ W₁).rotate W₂.length = W₁ ++ W₂ := List.rotate_append_length_eq W₂ W₁
  have F1 : BipartiteFilling tag letter e ((v, 1) :: (W₂ ++ W₁)) :=
    h1 ▸ F.rotate tag letter e W₁.length
  have F2 : BipartiteFilling tag letter e (W₂ ++ W₁) := F1.foldOne tag letter e
  exact h2 ▸ F2.rotate tag letter e W₂.length

noncomputable def BipartiteFilling.foldMergeAt
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {v : V} {a₁ a₂ : A} {W₁ W₂ : List (V × A)}
    (F : BipartiteFilling tag letter e (W₁ ++ (v, a₁) :: (v, a₂) :: W₂)) :
    BipartiteFilling tag letter e (W₁ ++ (v, a₁ * a₂) :: W₂) := by
  have h1 : (W₁ ++ (v, a₁) :: (v, a₂) :: W₂).rotate W₁.length = (v, a₁) :: (v, a₂) :: (W₂ ++ W₁) := by
    rw [List.rotate_append_length_eq]; rfl
  have h2 : (((v, a₁ * a₂) :: W₂) ++ W₁).rotate (W₂.length + 1) = W₁ ++ (v, a₁ * a₂) :: W₂ := by
    simpa [List.length_cons] using List.rotate_append_length_eq ((v, a₁ * a₂) :: W₂) W₁
  have F1 : BipartiteFilling tag letter e ((v, a₁) :: (v, a₂) :: (W₂ ++ W₁)) :=
    h1 ▸ F.rotate tag letter e W₁.length
  have F2 : BipartiteFilling tag letter e (((v, a₁ * a₂) :: W₂) ++ W₁) :=
    F1.foldMerge tag letter e h_inj h_meet h_ne
  exact h2 ▸ F2.rotate tag letter e (W₂.length + 1)

end FillingFolds

section ReducedWordsAndInjectivity

variable {A V R : Type} [Group A]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)

def IsReducedWord (W : List (V × A)) : Prop :=
  (∀ p ∈ W, p.2 ≠ 1) ∧ W.IsChain (fun p q => p.1 ≠ q.1)

theorem exists_same_adj_of_not_isChain {W : List (V × A)}
    (h : ¬ W.IsChain (fun p q => p.1 ≠ q.1)) :
    ∃ W₁ W₂ v a₁ a₂, W = W₁ ++ (v, a₁) :: (v, a₂) :: W₂ := by
  induction W with
  | nil => exact absurd List.isChain_nil h
  | cons p t ih =>
    cases t with
    | nil => exact absurd (List.isChain_singleton p) h
    | cons q t' =>
      rw [List.isChain_cons_cons] at h
      by_cases hpq : p.1 = q.1
      · exact ⟨[], t', p.1, p.2, q.2, by rcases p with ⟨v, a₁⟩; rcases q with ⟨v', a₂⟩; dsimp at hpq; subst hpq; rfl⟩
      · have hnot : ¬ (q :: t').IsChain (fun x y => x.1 ≠ y.1) := fun hc => h ⟨hpq, hc⟩
        obtain ⟨W₁, W₂, v, a₁, a₂, heq⟩ := ih hnot
        exact ⟨p :: W₁, W₂, v, a₁, a₂, by rw [heq]; rfl⟩

theorem exists_reduced_filling_of_raw {Q : Type} [Group Q] {e : V → A →* Q}
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1) :
    ∀ (n : ℕ) (W : List (V × A)), W.length ≤ n →
      Nonempty (BipartiteFilling tag letter e W) →
      ∃ W', IsReducedWord W' ∧ wordEval W' = wordEval W ∧
        Nonempty (BipartiteFilling tag letter e W') := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hlen ⟨F⟩
    by_cases h1 : ∃ p ∈ W, p.2 = 1
    · obtain ⟨⟨v, a⟩, hmem, ha1⟩ := h1
      dsimp at ha1; subst ha1
      obtain ⟨W₁, W₂, rfl⟩ := List.append_of_mem hmem
      have hF' : BipartiteFilling tag letter e (W₁ ++ W₂) := F.foldOneAt tag letter e
      have hlen' : (W₁ ++ W₂).length < n := by simp at hlen ⊢; omega
      obtain ⟨W', hred, heval, hfill⟩ := ih (W₁ ++ W₂).length hlen' (W₁ ++ W₂) le_rfl ⟨hF'⟩
      refine ⟨W', hred, ?_, hfill⟩
      rw [heval, wordEval_append, wordEval_append, wordEval_cons, map_one, one_mul]
    · push Not at h1
      by_cases hc : W.IsChain (fun p q => p.1 ≠ q.1)
      · exact ⟨W, ⟨h1, hc⟩, rfl, ⟨F⟩⟩
      · obtain ⟨W₁, W₂, v, a₁, a₂, rfl⟩ := exists_same_adj_of_not_isChain hc
        have hF' : BipartiteFilling tag letter e (W₁ ++ (v, a₁ * a₂) :: W₂) :=
          F.foldMergeAt tag letter e h_inj h_meet h_ne
        have hlen' : (W₁ ++ (v, a₁ * a₂) :: W₂).length < n := by simp at hlen ⊢; omega
        obtain ⟨W', hred, heval, hfill⟩ :=
          ih (W₁ ++ (v, a₁ * a₂) :: W₂).length hlen' (W₁ ++ (v, a₁ * a₂) :: W₂) le_rfl ⟨hF'⟩
        refine ⟨W', hred, ?_, hfill⟩
        rw [heval, wordEval_append, wordEval_append, wordEval_cons, wordEval_cons, wordEval_cons,
            map_mul, mul_assoc]

theorem reduced_word_unique {W₁ W₂ : List (V × A)}
    (h1 : IsReducedWord W₁) (h2 : IsReducedWord W₂) (heq : wordEval W₁ = wordEval W₂) :
    W₁ = W₂ := by
  let toWord : (W : List (V × A)) → IsReducedWord W → Monoid.CoprodI.Word (fun _ : V => A) :=
    fun W hW =>
      { toList := W.map fun p => ⟨p.1, p.2⟩
        ne_one := fun l hl => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
          exact hW.1 p hp
        chain_ne := List.isChain_map_of_isChain (fun p : V × A => (⟨p.1, p.2⟩ : Σ _ : V, A))
          (fun _ _ h => h) hW.2 }
  have hprod : ∀ W hW, (toWord W hW).prod = wordEval W := fun W hW => by
    unfold Monoid.CoprodI.Word.prod wordEval
    simp [toWord, List.map_map, Function.comp_def]
  have hw_eq : toWord W₁ h1 = toWord W₂ h2 :=
    Monoid.CoprodI.Word.equiv.symm.injective (by
      change (toWord W₁ h1).prod = (toWord W₂ h2).prod
      rw [hprod W₁ h1, hprod W₂ h2, heq])
  have hlist_eq : (W₁.map fun p => (⟨p.1, p.2⟩ : Σ _ : V, A)) =
      (W₂.map fun p => (⟨p.1, p.2⟩ : Σ _ : V, A)) := congrArg Monoid.CoprodI.Word.toList hw_eq
  have hinj : Function.Injective (fun p : V × A => (⟨p.1, p.2⟩ : Σ _ : V, A)) := by
    rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ h
    cases h; rfl
  exact List.map_injective_iff.mpr hinj hlist_eq

theorem raw_fillable_of_mem_relSubgroup {x : FreeProd V A}
    (hx : x ∈ relSubgroup tag letter) :
    ∃ W : List (V × A), wordEval W = x ∧
      Nonempty (BipartiteFilling tag letter (factorHom tag letter) W) := by
  let P : FreeProd V A → Prop := fun y =>
    ∃ W : List (V × A), wordEval W = y ∧
      Nonempty (BipartiteFilling tag letter (factorHom tag letter) W)
  have hconj_P : ∀ g y, P y → P (g * y * g⁻¹) := by
    intro g
    induction g using Monoid.CoprodI.induction_on with
    | one => intro y hy; simpa using hy
    | of v a =>
      intro y ⟨W, hW, ⟨F⟩⟩
      refine ⟨((v, a) :: W) ++ [(v, a⁻¹)], ?_, ⟨F.conjugate tag letter (factorHom tag letter) v a⟩⟩
      rw [wordEval_append, wordEval_cons, hW]
      simp [wordEval, mul_assoc]
    | mul g₁ g₂ ih₁ ih₂ =>
      intro y hy
      have h := ih₁ (g₂ * y * g₂⁻¹) (ih₂ y hy)
      simpa [mul_assoc, mul_inv_rev] using h
  let H : Subgroup (FreeProd V A) :=
    { carrier := {y | P y ∧ P y⁻¹}
      one_mem' := ⟨⟨[], rfl, ⟨BipartiteFilling.empty tag letter (factorHom tag letter)⟩⟩,
                   ⟨[], by simp [wordEval], ⟨BipartiteFilling.empty tag letter (factorHom tag letter)⟩⟩⟩
      mul_mem' := fun ⟨⟨W₁, h₁, ⟨F₁⟩⟩, ⟨W₁', h₁', ⟨F₁'⟩⟩⟩ ⟨⟨W₂, h₂, ⟨F₂⟩⟩, ⟨W₂', h₂', ⟨F₂'⟩⟩⟩ =>
        ⟨⟨W₁ ++ W₂, by rw [wordEval_append, h₁, h₂],
          ⟨F₁.append tag letter (factorHom tag letter) F₂⟩⟩,
         ⟨W₂' ++ W₁', by rw [wordEval_append, h₂', h₁', mul_inv_rev],
          ⟨F₂'.append tag letter (factorHom tag letter) F₁'⟩⟩⟩
      inv_mem' := fun ⟨h1, h2⟩ => ⟨h2, by simpa [inv_inv] using h1⟩ }
  have hH_norm : H.Normal :=
    { conj_mem := fun y ⟨h1, h2⟩ g =>
        ⟨hconj_P g y h1, by
          have := hconj_P g y⁻¹ h2
          simpa [mul_inv_rev, mul_assoc] using this⟩ }
  have hle : relSubgroup tag letter ≤ H := by
    unfold relSubgroup
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, rfl⟩
    refine ⟨⟨relWord tag letter r, rfl, ?_⟩, ?_⟩
    · rw [← relWordSigned_true tag letter r]
      exact ⟨BipartiteFilling.ofRelator tag letter (factorHom tag letter) (factorHom_rel tag letter) r true⟩
    · have hF_false := BipartiteFilling.ofRelator tag letter (factorHom tag letter)
        (factorHom_rel tag letter) r false
      have hinv_eq : (wordEval (relWord tag letter r))⁻¹ =
          Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0) *
          wordEval (relWordSigned tag letter r false) *
          (Monoid.CoprodI.of (M := fun _ : V => A) (i := tag r 0) (letter r 0))⁻¹ := by
        rw [wordEval_relWordSigned_false]; group
      rw [hinv_eq]
      exact hconj_P _ _ ⟨relWordSigned tag letter r false, rfl, ⟨hF_false⟩⟩
  exact (hle hx).1

theorem fillable_of_reduced_mem
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {W : List (V × A)} (hred : IsReducedWord W) (hmem : wordEval W ∈ relSubgroup tag letter) :
    Nonempty (BipartiteFilling tag letter (factorHom tag letter) W) := by
  obtain ⟨W_raw, hraw_eq, hraw_fill⟩ := raw_fillable_of_mem_relSubgroup tag letter hmem
  obtain ⟨W', hred', heq', hfill'⟩ :=
    exists_reduced_filling_of_raw tag letter h_inj h_meet h_ne W_raw.length W_raw le_rfl hraw_fill
  have hW_eq : W' = W := reduced_word_unique hred' hred (heq'.trans hraw_eq)
  exact hW_eq ▸ hfill'

theorem factorHom_injective
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    (v : V) : Function.Injective (factorHom tag letter v) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  by_contra ha1
  have hmem : wordEval [(v, a)] ∈ relSubgroup tag letter := by
    have h1 : wordEval [(v, a)] = Monoid.CoprodI.of (M := fun _ : V => A) (i := v) a := by
      simp [wordEval]
    rw [h1]
    exact (QuotientGroup.eq_one_iff _).mp ha
  have hred : IsReducedWord [(v, a)] :=
    ⟨fun p hp => by simp at hp; rw [hp]; exact ha1, List.isChain_singleton _⟩
  obtain ⟨F⟩ := fillable_of_reduced_mem tag letter h_inj h_meet h_ne hred hmem
  obtain ⟨F', _, hbound⟩ := exists_reduced_filling tag letter (factorHom tag letter)
    h_inj h_meet h_ne (by simp) hred.1 (Fintype.card F.Dart) F le_rfl
  simp only [List.length_singleton] at hbound
  omega

end ReducedWordsAndInjectivity

end FreeProdSC

namespace FreeProdSC

open Equiv Monoid SimpleGraph OAI.Release075 OAI.Release075.PermCycles OAI.Release075.Discrete
open scoped BigOperators Classical

section CochainToHyperbolic

theorem wordHyperbolic_of_cochainBound {G : Type} [Group G] {S : Set G}
    (hS : S.Finite) (hconn : (mulCayley S).Connected) {B : ℕ}
    (hB : CochainBound (graphMetric (mulCayley S) hconn) B) :
    WordHyperbolic G := by
  refine ⟨S, hS, hconn, 10000 * (B + 1), ?_⟩
  intro x y z p q r hp hq hr
  let M := graphMetric (mulCayley S) hconn
  let hgeo : GeodesicSpace M := graphMetric_geodesicSpace (mulCayley S) hconn
  have hthin := Path.triangleNear_of_cochainBound hgeo hB
    (p := walkPath (mulCayley S) hconn p)
    (q := walkPath (mulCayley S) hconn q)
    (s := walkPath (mulCayley S) hconn r.reverse)
    hp hq (by change r.reverse.length = (mulCayley S).dist x z; rw [Walk.length_reverse, SimpleGraph.dist_comm]; exact hr)
  have hmem_rev : ∀ w, (walkPath (mulCayley S) hconn r.reverse).Mem w ↔ w ∈ r.support := by
    intro w
    rw [walkPath_mem, Walk.support_reverse, List.mem_reverse]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have ha' : (walkPath (mulCayley S) hconn p).Mem a := (walkPath_mem _ _ p).mpr ha
    obtain ⟨b, hb, hd⟩ := hthin.1 a ha'
    rcases hb with hbq | hbr
    · exact ⟨b, Or.inl ((walkPath_mem _ _ q).mp hbq), hd⟩
    · exact ⟨b, Or.inr ((hmem_rev b).mp hbr), hd⟩
  · intro a ha
    have ha' : (walkPath (mulCayley S) hconn q).Mem a := (walkPath_mem _ _ q).mpr ha
    obtain ⟨b, hb, hd⟩ := hthin.2.1 a ha'
    rcases hb with hbr | hbp
    · exact ⟨b, Or.inl ((hmem_rev b).mp hbr), hd⟩
    · exact ⟨b, Or.inr ((walkPath_mem _ _ p).mp hbp), hd⟩
  · intro a ha
    have ha' : (walkPath (mulCayley S) hconn r.reverse).Mem a := (hmem_rev a).mpr ha
    obtain ⟨b, hb, hd⟩ := hthin.2.2 a ha'
    rcases hb with hbp | hbq
    · exact ⟨b, Or.inl ((walkPath_mem _ _ p).mp hbp), hd⟩
    · exact ⟨b, Or.inr ((walkPath_mem _ _ q).mp hbq), hd⟩

theorem isHyperbolic_punit : Group.IsHyperbolic PUnit.{1} := by
  apply OAIBridge.hyper_of_word
  have hconn : (mulCayley (∅ : Set PUnit.{1})).Connected :=
    SimpleGraph.Connected.mk fun a b => by
      have hab : a = b := Subsingleton.elim a b
      subst hab; exact ⟨Walk.nil⟩
  refine ⟨∅, Set.finite_empty, hconn, 0, ?_⟩
  intro x y z p q r _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro a _; exact ⟨y, Or.inl (Walk.start_mem_support q), by rw [Subsingleton.elim a y, SimpleGraph.dist_self]⟩
  · intro a _; exact ⟨z, Or.inl (Walk.start_mem_support r), by rw [Subsingleton.elim a z, SimpleGraph.dist_self]⟩
  · intro a _; exact ⟨x, Or.inl (Walk.start_mem_support p), by rw [Subsingleton.elim a x, SimpleGraph.dist_self]⟩

theorem mulCayley_adj_mul_left {G : Type} [Group G] (S : Set G) (g a b : G)
    (h : (mulCayley S).Adj a b) : (mulCayley S).Adj (g * a) (g * b) := by
  rw [OAIBridge.adj_iff] at h ⊢
  refine ⟨fun heq => h.1 (mul_left_cancel heq), ?_⟩
  rcases h.2 with h1 | h1
  · left; convert h1 using 1; group
  · right; convert h1 using 1; group

theorem mulCayley_reachable_mul_left {G : Type} [Group G] (S : Set G) (g a b : G)
    (h : (mulCayley S).Reachable a b) : (mulCayley S).Reachable (g * a) (g * b) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    exact (SimpleGraph.Adj.reachable (mulCayley_adj_mul_left S g u v hadj)).trans ih

theorem mulCayley_connected_of_closure_eq_top {G : Type} [Group G] {S : Set G}
    (hcl : Subgroup.closure S = ⊤) : (mulCayley S).Connected := by
  have h1 : ∀ g : G, (mulCayley S).Reachable 1 g := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hcl]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      by_cases hx1 : x = 1
      · subst hx1; exact SimpleGraph.Reachable.refl 1
      · apply SimpleGraph.Adj.reachable
        rw [OAIBridge.adj_iff]
        exact ⟨fun h => hx1 h.symm, Or.inl (by simpa using hx)⟩
    | one => exact SimpleGraph.Reachable.refl 1
    | mul x y _ _ ihx ihy =>
      have hy' := mulCayley_reachable_mul_left S x 1 y ihy
      rw [mul_one] at hy'
      exact ihx.trans hy'
    | inv x _ ihx =>
      have hinv := mulCayley_reachable_mul_left S x⁻¹ 1 x ihx
      rw [mul_one, inv_mul_cancel] at hinv
      exact hinv.symm
  exact SimpleGraph.Connected.mk fun a b => (h1 a).symm.trans (h1 b)

end CochainToHyperbolic

section WordPathHelpers

variable {A ι : Type} [Group A] (P : Group.Generators A ι)

noncomputable def transPath (x₀ : A) {a b : A} (p : Path (wordMetric P) a b) :
    Path (wordMetric P) (x₀ * a) (x₀ * b) where
  length := p.length
  point k := x₀ * p.point k
  zero := by rw [p.zero]
  stable k hk := by rw [p.stable k hk]
  step k hk := by
    rw [wordMetric_dist]
    have hm : (x₀ * p.point k)⁻¹ * (x₀ * p.point (k + 1)) = (p.point k)⁻¹ * p.point (k + 1) := by group
    rw [hm]
    exact p.step k hk

@[simp] theorem transPath_length (x₀ : A) {a b : A} (p : Path (wordMetric P) a b) :
    (transPath P x₀ p).length = p.length := rfl

theorem transPath_integral (x₀ : A) {a b : A} (p : Path (wordMetric P) a b) (F : A → A → ℤ) :
    (transPath P x₀ p).integral F = p.integral (fun x y => F (x₀ * x) (x₀ * y)) := rfl

noncomputable def transChainPath : (l : List A) → Path (wordMetric P) 1 l.prod
  | [] => Path.nil 1
  | a :: l =>
      (geoWordPath P 1 a).append
        ((transPath P a (transChainPath l)).castEnds (mul_one a) List.prod_cons.symm)

theorem transChainPath_length (l : List A) :
    (transChainPath P l).length = (l.map P.wordLength).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (geoWordPath P 1 a).length + (transChainPath P l).length =
      P.wordLength a + (l.map P.wordLength).sum
    rw [geoWordPath_length, inv_one, one_mul, ih]

theorem transChainPath_integral (l : List A) (F : A → A → ℤ) :
    (transChainPath P l).integral F =
      ∑ k : Fin l.length,
        (geoWordPath P 1 l[k.val]).integral
          (fun x y => F ((l.take k.val).prod * x) ((l.take k.val).prod * y)) := by
  induction l generalizing F with
  | nil =>
    change (Path.nil (M := wordMetric P) 1).integral F = 0
    exact Path.integral_nil 1 F
  | cons a l ih =>
    change ((geoWordPath P 1 a).append
      ((transPath P a (transChainPath P l)).castEnds _ _)).integral F = _
    rw [Path.integral_append, Path.castEnds_integral, transPath_integral, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, List.take_zero, List.prod_nil, one_mul]
      rfl
    · apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, List.take_succ_cons, List.prod_cons, mul_assoc, List.getElem_cons_succ]

noncomputable def liftPath {Q : Type} {M_Q : Discrete.Metric Q} (φ : A → Q)
    (hφ : ∀ x y, M_Q.dist (φ x) (φ y) ≤ (wordMetric P).dist x y)
    {a b : A} (p : Path (wordMetric P) a b) : Path M_Q (φ a) (φ b) where
  length := p.length
  point k := φ (p.point k)
  zero := by rw [p.zero]
  stable k hk := by rw [p.stable k hk]
  step k hk := (hφ _ _).trans (p.step k hk)

@[simp] theorem liftPath_length {Q : Type} {M_Q : Discrete.Metric Q} (φ : A → Q)
    (hφ : ∀ x y, M_Q.dist (φ x) (φ y) ≤ (wordMetric P).dist x y)
    {a b : A} (p : Path (wordMetric P) a b) :
    (liftPath P φ hφ p).length = p.length := rfl

theorem liftPath_integral {Q : Type} {M_Q : Discrete.Metric Q} (φ : A → Q)
    (hφ : ∀ x y, M_Q.dist (φ x) (φ y) ≤ (wordMetric P).dist x y)
    {a b : A} (p : Path (wordMetric P) a b) (ω : Q → Q → ℤ) :
    (liftPath P φ hφ p).integral ω = p.integral (fun x y => ω (φ x) (φ y)) := rfl

theorem wordLength_eq_zero_iff (a : A) : P.wordLength a = 0 ↔ a = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl, hprod⟩ := (P.wordLength_le_iff a).mp h.le
    cases l with
    | nil => exact hprod.symm
    | cons _ _ => simp at hl
  · rintro rfl
    have h0 : P.wordLength 1 ≤ 0 := (P.wordLength_le_iff 1).mpr ⟨[], le_rfl, rfl⟩
    omega

theorem wordLength_pos_of_ne_one {a : A} (ha : a ≠ 1) : 1 ≤ P.wordLength a := by
  by_contra hlt
  exact ha ((wordLength_eq_zero_iff P a).mp (by omega))

theorem wordLength_inv_eq (a : A) : P.wordLength a⁻¹ = P.wordLength a := by
  have h := (wordMetric P).symm 1 a
  simpa [wordMetric_dist] using h.symm

end WordPathHelpers

section QuotCochainBound

variable {A V R : Type} [Group A] [Fintype V] [Fintype R]
  (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)

structure Seg {n : ℕ} (P : Group.Generators A (Fin n)) (V : Type) where
  v : V
  a : A
  path : Path (wordMetric P) 1 a

def segWord {n : ℕ} {P : Group.Generators A (Fin n)} (L : List (Seg P V)) : List (V × A) :=
  L.map fun s => (s.v, s.a)

def segLen {n : ℕ} {P : Group.Generators A (Fin n)} (L : List (Seg P V)) : ℕ :=
  (L.map fun s => s.path.length).sum

def evalWordInQ (W : List (V × A)) : QuotGroup tag letter :=
  (W.map fun p => factorHom tag letter p.1 p.2).prod

theorem evalWordInQ_eq_mk (W : List (V × A)) :
    evalWordInQ tag letter W = QuotientGroup.mk' (relSubgroup tag letter) (wordEval W) := by
  unfold evalWordInQ wordEval
  rw [map_list_prod, List.map_map]
  rfl

theorem evalWordInQ_nil : evalWordInQ tag letter [] = 1 := rfl

theorem evalWordInQ_cons (p : V × A) (W : List (V × A)) :
    evalWordInQ tag letter (p :: W) = factorHom tag letter p.1 p.2 * evalWordInQ tag letter W := rfl

theorem evalWordInQ_append (W₁ W₂ : List (V × A)) :
    evalWordInQ tag letter (W₁ ++ W₂) = evalWordInQ tag letter W₁ * evalWordInQ tag letter W₂ := by
  simp only [evalWordInQ, List.map_append, List.prod_append]

noncomputable def segInt {n : ℕ} {P : Group.Generators A (Fin n)}
    (ω : QuotGroup tag letter → QuotGroup tag letter → ℤ) :
    QuotGroup tag letter → List (Seg P V) → ℤ
  | _, [] => 0
  | x, s :: L =>
      s.path.integral (fun a₁ a₂ => ω (x * factorHom tag letter s.v a₁) (x * factorHom tag letter s.v a₂)) +
      segInt ω (x * factorHom tag letter s.v s.a) L

private theorem list_sum_eq_fin_sum {M : Type} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ k : Fin l.length, l[k.val] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, ih]

theorem segInt_append {n : ℕ} {P : Group.Generators A (Fin n)}
    (ω : QuotGroup tag letter → QuotGroup tag letter → ℤ)
    (x : QuotGroup tag letter) (L₁ L₂ : List (Seg P V)) :
    segInt tag letter ω x (L₁ ++ L₂) =
      segInt tag letter ω x L₁ + segInt tag letter ω (x * evalWordInQ tag letter (segWord L₁)) L₂ := by
  induction L₁ generalizing x with
  | nil => simp [segInt, segWord, evalWordInQ]
  | cons s L₁ ih =>
    rw [List.cons_append, segInt, segInt, ih,
      show segWord (s :: L₁) = (s.v, s.a) :: segWord L₁ from rfl,
      evalWordInQ_cons, ← mul_assoc, add_assoc]

noncomputable def wordCornerInt {n : ℕ} (P : Group.Generators A (Fin n))
    (ω : QuotGroup tag letter → QuotGroup tag letter → ℤ) :
    QuotGroup tag letter → List (V × A) → ℤ
  | _, [] => 0
  | x, (v, a) :: W =>
      (geoWordPath P 1 a).integral
        (fun a₁ a₂ => ω (x * factorHom tag letter v a₁) (x * factorHom tag letter v a₂)) +
      wordCornerInt P ω (x * factorHom tag letter v a) W

theorem wordCornerInt_eq_sum {n : ℕ} (P : Group.Generators A (Fin n))
    (ω : QuotGroup tag letter → QuotGroup tag letter → ℤ)
    (x : QuotGroup tag letter) (W : List (V × A)) :
    wordCornerInt tag letter P ω x W =
      ∑ k : Fin W.length,
        (geoWordPath P 1 (W[k.val]).2).integral
          (fun a₁ a₂ =>
            ω (x * evalWordInQ tag letter (W.take k.val) * factorHom tag letter (W[k.val]).1 a₁)
              (x * evalWordInQ tag letter (W.take k.val) * factorHom tag letter (W[k.val]).1 a₂)) := by
  induction W generalizing x with
  | nil => simp [wordCornerInt]
  | cons p W ih =>
    rcases p with ⟨v, a⟩
    simp only [wordCornerInt, List.length_cons, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, List.take_zero, evalWordInQ_nil, mul_one, List.getElem_cons_zero]
      rfl
    · rw [ih]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, List.take_succ_cons, evalWordInQ_cons, mul_assoc, List.getElem_cons_succ]

theorem exists_same_adj_seg {n : ℕ} {P : Group.Generators A (Fin n)} {L : List (Seg P V)}
    (h : ¬ (segWord L).IsChain (fun p q => p.1 ≠ q.1)) :
    ∃ (L₁ L₂ : List (Seg P V)) (s₁ s₂ : Seg P V),
      L = L₁ ++ s₁ :: s₂ :: L₂ ∧ s₁.v = s₂.v := by
  induction L with
  | nil => exact absurd List.isChain_nil h
  | cons s t ih =>
    cases t with
    | nil => exact absurd (List.isChain_singleton _) h
    | cons s' t' =>
      simp only [segWord, List.map_cons, List.isChain_cons_cons] at h
      by_cases hv : s.v = s'.v
      · exact ⟨[], t', s, s', rfl, hv⟩
      · have hnot : ¬ (segWord (s' :: t')).IsChain (fun p q => p.1 ≠ q.1) := by
          simp only [segWord, List.map_cons]
          exact fun hc => h ⟨hv, hc⟩
        obtain ⟨L₁, L₂, s₁, s₂, heq, hv'⟩ := ih hnot
        exact ⟨s :: L₁, L₂, s₁, s₂, by rw [heq]; rfl, hv'⟩

theorem quotGroup_cochainBound
    (h_inj : ∀ s, Function.Injective (tag s))
    (h_meet : ∀ s₁ s₂ j k u v, j ≠ k → tag s₁ j = tag s₂ u → tag s₁ k = tag s₂ v → s₁ = s₂)
    (h_ne : ∀ s j, letter s j ≠ 1)
    {n : ℕ} (P : Group.Generators A (Fin n)) {δ : ℝ} (hP : P.IsHyperbolicWith δ) :
    let S_Q : Set (QuotGroup tag letter) :=
      Set.range fun p : V × Fin n => factorHom tag letter p.1 (P.val p.2)
    ∃ (hS_fin : S_Q.Finite) (hS_conn : (mulCayley S_Q).Connected) (B_Q : ℕ),
      CochainBound (graphMetric (mulCayley S_Q) hS_conn) B_Q := by
  intro S_Q
  let Q := QuotGroup tag letter
  let e := factorHom tag letter
  have hS_fin : S_Q.Finite := Set.finite_range _
  have hcl_Q : Subgroup.closure S_Q = ⊤ := by
    rw [eq_top_iff, ← factorHom_iSup_eq_top tag letter]
    refine iSup_le fun v => ?_
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Subgroup.closure (Set.range P.val) := by
      have := P.closure_eq_top; rw [this]; trivial
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨(v, i), rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul x y _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx => rw [map_inv]; exact Subgroup.inv_mem _ ihx
  have hS_conn : (mulCayley S_Q).Connected := mulCayley_connected_of_closure_eq_top hcl_Q
  let M_Q := graphMetric (mulCayley S_Q) hS_conn
  -- Factor embeddings are 1-Lipschitz from wordMetric P to M_Q
  have hLip_e : ∀ (v : V) (q : Q) (x y : A),
      M_Q.dist (q * e v x) (q * e v y) ≤ (wordMetric P).dist x y := by
    intro v q x y
    obtain ⟨l, hl, hprod⟩ := (P.wordLength_le_iff (x⁻¹ * y)).mp le_rfl
    have hxy : x * P.wordProd l = y := by rw [hprod]; group
    have hwalk : ∀ (z : Q) (ls : List (Fin n × Bool)),
        M_Q.dist z (z * e v (P.wordProd ls)) ≤ ls.length := by
      intro z ls; induction ls generalizing z with
      | nil => rw [Group.Generators.wordProd_nil, map_one, mul_one, M_Q.self]; exact Nat.zero_le _
      | cons hd tl ih =>
        rcases hd with ⟨i, b⟩
        rw [Group.Generators.wordProd_cons, map_mul, ← mul_assoc]
        have hstep : M_Q.dist z (z * e v (cond b (P.val i) (P.val i)⁻¹)) ≤ 1 := by
          by_cases h1 : z = z * e v (cond b (P.val i) (P.val i)⁻¹)
          · rw [← h1, M_Q.self]; exact Nat.zero_le _
          · apply le_of_eq
            change (mulCayley S_Q).dist z _ = 1
            rw [SimpleGraph.dist_eq_one_iff_adj, OAIBridge.adj_iff]
            refine ⟨h1, ?_⟩
            cases b
            · right
              simp only [Bool.cond_false]
              have hm : (z * e v (P.val i)⁻¹)⁻¹ * z = e v (P.val i) := by
                rw [map_inv]; group
              rw [hm]; exact ⟨(v, i), rfl⟩
            · left
              simp only [Bool.cond_true]
              have hm : z⁻¹ * (z * e v (P.val i)) = e v (P.val i) := by group
              rw [hm]; exact ⟨(v, i), rfl⟩
        have h2 := ih (z * e v (cond b (P.val i) (P.val i)⁻¹))
        have htri := M_Q.triangle z (z * e v (cond b (P.val i) (P.val i)⁻¹))
          (z * e v (cond b (P.val i) (P.val i)⁻¹) * e v (P.wordProd tl))
        simp only [List.length_cons]
        omega
    have h := hwalk (q * e v x) l
    rw [mul_assoc, ← map_mul, hxy] at h
    exact h.trans hl
  -- Pulled-back tent and dist functions are 1-Lipschitz on wordMetric P
  let t : ℕ := max 1 (Nat.ceil (2 * δ) + 1)
  let C_A : ℕ := 32 * t * t
  have hloop_A : ∀ (o b : Q) (T : ℕ) (v : V) (q : Q) (x₀ : A) (γ : Path (wordMetric P) x₀ x₀),
      |γ.integral (fun a₁ a₂ => M_Q.form o b T (q * e v a₁) (q * e v a₂))| ≤
        (C_A : ℤ) * γ.length := by
    intro o b T v q x₀ γ
    let F : A → ℤ := fun a => M_Q.tent o T (q * e v a)
    let G : A → ℤ := fun a => (M_Q.dist b (q * e v a) : ℤ)
    have hF : ∀ x y, |F x - F y| ≤ (wordMetric P).dist x y := fun x y =>
      (M_Q.tent_lipschitz o T (q * e v x) (q * e v y)).trans (by exact_mod_cast hLip_e v q x y)
    have hG : ∀ x y, |G x - G y| ≤ (wordMetric P).dist x y := fun x y =>
      (M_Q.int_dist_sub_le b (q * e v x) (q * e v y)).trans (by exact_mod_cast hLip_e v q x y)
    exact hyperbolic_lipForm_linear P hP F G hF hG x₀ γ
  -- Maximum generator word length of relator letters
  let M : ℕ := Finset.univ.sup (fun p : R × Fin 32 => P.wordLength (letter p.1 p.2))
  have hM_bound : ∀ (r : R) (ε : Bool) (j : Fin 32), P.wordLength (stepLetter letter r ε j) ≤ M := by
    intro r ε j
    cases ε
    · simp only [stepLetter, Bool.false_eq_true, ↓reduceIte, wordLength_inv_eq]
      exact Finset.le_sup (f := fun p : R × Fin 32 => P.wordLength (letter p.1 p.2)) (Finset.mem_univ (r, j))
    · simp only [stepLetter, ↓reduceIte]
      exact Finset.le_sup (f := fun p : R × Fin 32 => P.wordLength (letter p.1 p.2)) (Finset.mem_univ (r, j))
  let B_Q : ℕ := 3 * C_A + 32 * M * C_A + 2 * (32 * M) * (32 * M)
  refine ⟨hS_fin, hS_conn, B_Q, ?_⟩
  intro o b x T p
  let ω : Q → Q → ℤ := M_Q.form o b T
  -- STEP 1: Decompose p into a segment list L₀
  have hdecomp : ∀ (m : ℕ), m ≤ p.length →
      ∃ L : List (Seg P V),
        segLen L ≤ m ∧
        x * evalWordInQ tag letter (segWord L) = p.point m ∧
        segInt tag letter ω x L = ∑ i ∈ Finset.range m, ω (p.point i) (p.point (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], le_rfl, by simp [segWord, evalWordInQ, p.zero], by simp [segInt]⟩
    | succ m ih =>
      intro hm
      obtain ⟨L, hlen, hend, hint⟩ := ih (by omega)
      have hstep_dist : M_Q.dist (p.point m) (p.point (m + 1)) ≤ 1 := p.step m (by omega)
      by_cases heq : p.point m = p.point (m + 1)
      · refine ⟨L, by omega, by rw [hend, heq], ?_⟩
        rw [Finset.sum_range_succ, ← hint, ← heq]
        have h0 : ω (p.point m) (p.point m) = 0 := M_Q.form_self o b (p.point m) T
        omega
      · have hadj : (mulCayley S_Q).Adj (p.point m) (p.point (m + 1)) := by
          rw [← SimpleGraph.dist_eq_one_iff_adj]
          have hpos : 0 < (mulCayley S_Q).dist (p.point m) (p.point (m + 1)) := by
            by_contra h0
            have h0' : (mulCayley S_Q).dist (p.point m) (p.point (m + 1)) = 0 := by omega
            exact heq ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0').resolve_right
              (fun h => h (hS_conn (p.point m) (p.point (m + 1)))))
          change (mulCayley S_Q).dist _ _ ≤ 1 at hstep_dist
          omega
        rw [OAIBridge.adj_iff] at hadj
        have hex_seg : ∃ (v : V) (a : A) (γ : Path (wordMetric P) 1 a),
            γ.length = 1 ∧ p.point m * e v a = p.point (m + 1) ∧
            γ.integral (fun a₁ a₂ => ω (p.point m * e v a₁) (p.point m * e v a₂)) =
              ω (p.point m) (p.point (m + 1)) := by
          rcases hadj.2 with ⟨⟨v, i⟩, hvi⟩ | ⟨⟨v, i⟩, hvi⟩
          · dsimp only at hvi
            let γ0 := wordPathOfList P 1 [(i, true)]
            have hprod0 : 1 * P.wordProd [(i, true)] = P.val i := by
              simp [Group.Generators.wordProd_cons]
            let γ : Path (wordMetric P) 1 (P.val i) := γ0.castEnds rfl hprod0
            have hpm : p.point m * e v (P.val i) = p.point (m + 1) := by
              dsimp only [e]; rw [hvi]; group
            refine ⟨v, P.val i, γ, rfl, hpm, ?_⟩
            rw [Path.castEnds_integral]
            unfold Path.integral
            change ∑ k ∈ Finset.range 1, ω (p.point m * e v (γ0.point k)) (p.point m * e v (γ0.point (k + 1))) = _
            rw [Finset.sum_range_one]
            have hp0 : γ0.point 0 = 1 := γ0.zero
            have hp1 : γ0.point 1 = P.val i := by
              change γ0.point γ0.length = P.val i; rw [γ0.last, hprod0]
            rw [hp0, hp1, map_one, mul_one, hpm]
          · dsimp only at hvi
            let γ0 := wordPathOfList P 1 [(i, false)]
            have hprod0 : 1 * P.wordProd [(i, false)] = (P.val i)⁻¹ := by
              simp [Group.Generators.wordProd_cons]
            let γ : Path (wordMetric P) 1 (P.val i)⁻¹ := γ0.castEnds rfl hprod0
            have hpm : p.point m * e v (P.val i)⁻¹ = p.point (m + 1) := by
              dsimp only [e]; rw [map_inv, hvi]; group
            refine ⟨v, (P.val i)⁻¹, γ, rfl, hpm, ?_⟩
            rw [Path.castEnds_integral]
            unfold Path.integral
            change ∑ k ∈ Finset.range 1, ω (p.point m * e v (γ0.point k)) (p.point m * e v (γ0.point (k + 1))) = _
            rw [Finset.sum_range_one]
            have hp0 : γ0.point 0 = 1 := γ0.zero
            have hp1 : γ0.point 1 = (P.val i)⁻¹ := by
              change γ0.point γ0.length = (P.val i)⁻¹; rw [γ0.last, hprod0]
            rw [hp0, hp1, map_one, mul_one, hpm]
        obtain ⟨v, a, γ, hγlen, hpm, hγint⟩ := hex_seg
        let s : Seg P V := ⟨v, a, γ⟩
        refine ⟨L ++ [s], ?_, ?_, ?_⟩
        · simp only [segLen, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          change segLen L + γ.length ≤ m + 1
          omega
        · have hsw : segWord (L ++ [s]) = segWord L ++ [(s.v, s.a)] := by
            simp only [segWord, List.map_append, List.map_singleton]
          rw [hsw, evalWordInQ_append, evalWordInQ_cons, evalWordInQ_nil, mul_one, ← mul_assoc, hend]
          exact hpm
        · rw [segInt_append, hint, hend, Finset.sum_range_succ]
          simp only [segInt, add_zero, s]
          rw [hγint]
  obtain ⟨L₀, hL₀len, hL₀end, hL₀int⟩ := hdecomp p.length le_rfl
  rw [p.last] at hL₀end
  have hL₀int' : segInt tag letter ω x L₀ = p.integral ω := hL₀int
  -- STEP 2: Reduce L₀ to a reduced segment list L with bounded integral error
  have hreduce : ∀ (k : ℕ) (L : List (Seg P V)), L.length ≤ k →
      ∃ L' : List (Seg P V),
        IsReducedWord (segWord L') ∧
        wordEval (segWord L') = wordEval (segWord L) ∧
        segLen L' ≤ segLen L ∧
        |segInt tag letter ω x L - segInt tag letter ω x L'| ≤
          (C_A : ℤ) * ((segLen L : ℤ) - (segLen L' : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro L hLlen
      by_cases h1 : ∃ s ∈ L, s.a = 1
      · obtain ⟨s, hs_mem, hsa⟩ := h1
        obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hs_mem
        let L_mid := L₁ ++ L₂
        have hlen_lt : L_mid.length < k := by simp [L_mid] at hLlen ⊢; omega
        have hsegLen_eq : segLen (L₁ ++ s :: L₂) = segLen L_mid + s.path.length := by
          simp only [segLen, L_mid, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have hwordEval_eq : wordEval (segWord L_mid) = wordEval (segWord (L₁ ++ s :: L₂)) := by
          simp only [segWord, L_mid, List.map_append, List.map_cons, wordEval_append, wordEval_cons,
            hsa, map_one, one_mul]
        have hdiff_s : |segInt tag letter ω x (L₁ ++ s :: L₂) - segInt tag letter ω x L_mid| ≤
            (C_A : ℤ) * (s.path.length : ℤ) := by
          rw [segInt_append, segInt_append]
          simp only [segInt, hsa, map_one, mul_one]
          have hsub : (segInt tag letter ω x L₁ +
              (s.path.integral (fun a₁ a₂ =>
                ω (x * evalWordInQ tag letter (segWord L₁) * e s.v a₁)
                  (x * evalWordInQ tag letter (segWord L₁) * e s.v a₂)) +
              segInt tag letter ω (x * evalWordInQ tag letter (segWord L₁)) L₂)) -
              (segInt tag letter ω x L₁ + segInt tag letter ω (x * evalWordInQ tag letter (segWord L₁)) L₂) =
              (s.path.castEnds rfl hsa).integral (fun a₁ a₂ =>
                ω (x * evalWordInQ tag letter (segWord L₁) * e s.v a₁)
                  (x * evalWordInQ tag letter (segWord L₁) * e s.v a₂)) := by
            rw [Path.castEnds_integral]; ring
          rw [hsub]
          have hbd := hloop_A o b T s.v (x * evalWordInQ tag letter (segWord L₁)) 1 (s.path.castEnds rfl hsa)
          simpa only [Path.castEnds_length] using hbd
        obtain ⟨L', hred', heval', hle', hdiff'⟩ := ih L_mid.length hlen_lt L_mid le_rfl
        refine ⟨L', hred', heval'.trans hwordEval_eq, by omega, ?_⟩
        have htri : |segInt tag letter ω x (L₁ ++ s :: L₂) - segInt tag letter ω x L'| ≤
            |segInt tag letter ω x (L₁ ++ s :: L₂) - segInt tag letter ω x L_mid| +
            |segInt tag letter ω x L_mid - segInt tag letter ω x L'| := by
          have := abs_add_le (segInt tag letter ω x (L₁ ++ s :: L₂) - segInt tag letter ω x L_mid)
            (segInt tag letter ω x L_mid - segInt tag letter ω x L')
          simpa using this
        have hcast : (segLen (L₁ ++ s :: L₂) : ℤ) = (segLen L_mid : ℤ) + (s.path.length : ℤ) := by
          exact_mod_cast hsegLen_eq
        rw [hcast]
        linarith
      · push Not at h1
        by_cases hc : (segWord L).IsChain (fun p q => p.1 ≠ q.1)
        · refine ⟨L, ⟨?_, hc⟩, rfl, le_rfl, by simp⟩
          intro p hp
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
          exact h1 s hs
        · obtain ⟨L₁, L₂, s₁, s₂, rfl, hv⟩ := exists_same_adj_seg hc
          let γ₁₂ : Path (wordMetric P) 1 (s₁.a * s₂.a) :=
            s₁.path.append ((transPath P s₁.a s₂.path).castEnds (mul_one s₁.a) rfl)
          let s₁₂ : Seg P V := ⟨s₁.v, s₁.a * s₂.a, γ₁₂⟩
          let L_mid := L₁ ++ s₁₂ :: L₂
          have hlen_lt : L_mid.length < k := by simp [L_mid] at hLlen ⊢; omega
          have hsegLen_eq : segLen L_mid = segLen (L₁ ++ s₁ :: s₂ :: L₂) := by
            simp only [segLen, L_mid, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            change (L₁.map _).sum + ((s₁.path.length + s₂.path.length) + (L₂.map _).sum) = _
            omega
          have hwordEval_eq : wordEval (segWord L_mid) = wordEval (segWord (L₁ ++ s₁ :: s₂ :: L₂)) := by
            simp only [segWord, L_mid, s₁₂, List.map_append, List.map_cons, wordEval_append,
              wordEval_cons, hv, map_mul, mul_assoc]
          have hint_eq : segInt tag letter ω x L_mid = segInt tag letter ω x (L₁ ++ s₁ :: s₂ :: L₂) := by
            rw [segInt_append, segInt_append]
            simp only [segInt, s₁₂, γ₁₂, Path.integral_append, Path.castEnds_integral,
              transPath_integral, map_mul, ← mul_assoc, hv, add_assoc]
          obtain ⟨L', hred', heval', hle', hdiff'⟩ := ih L_mid.length hlen_lt L_mid le_rfl
          refine ⟨L', hred', heval'.trans hwordEval_eq, by omega, ?_⟩
          rw [← hint_eq, ← hsegLen_eq]
          exact hdiff'
  obtain ⟨L, hred, heval_L, hLlen_le, hdiff_12⟩ := hreduce L₀.length L₀ le_rfl
  -- STEP 3: Replace each segment path in L by geoWordPath P 1 s.a
  have hgeo_diff : ∀ (z : Q) (Ls : List (Seg P V)),
      |segInt tag letter ω z Ls - wordCornerInt tag letter P ω z (segWord Ls)| ≤
        2 * (C_A : ℤ) * (segLen Ls : ℤ) := by
    intro z Ls
    induction Ls generalizing z with
    | nil => simp [segInt, segWord, wordCornerInt, segLen]
    | cons s Ls ih =>
      simp only [segInt, segWord, List.map_cons, wordCornerInt, segLen, List.sum_cons]
      have h1 : |s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) -
          (geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂))| ≤
          2 * (C_A : ℤ) * (s.path.length : ℤ) := by
        let loop : Path (wordMetric P) 1 1 := s.path.append (geoWordPath P 1 s.a).reverse
        have hlen_geo : (geoWordPath P 1 s.a).length ≤ s.path.length := by
          rw [geoWordPath_length, inv_one, one_mul]
          have hd := s.path.dist_le_length
          simpa [wordMetric_dist] using hd
        have hlen_loop : loop.length ≤ 2 * s.path.length := by
          change s.path.length + (geoWordPath P 1 s.a).length ≤ 2 * s.path.length
          omega
        have hint_loop : loop.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) =
            s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) -
            (geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) := by
          dsimp only [loop]
          rw [Path.integral_append]
          have hrev := integral_reverse_lipForm
            (fun a => M_Q.tent o T (z * e s.v a))
            (fun a => (M_Q.dist b (z * e s.v a) : ℤ))
            (geoWordPath P 1 s.a)
          have hrev' : (geoWordPath P 1 s.a).reverse.integral
              (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) =
              -((geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂))) := hrev
          rw [hrev']; ring
        rw [← hint_loop]
        calc |loop.integral _| ≤ (C_A : ℤ) * (loop.length : ℤ) := hloop_A o b T s.v z 1 loop
          _ ≤ (C_A : ℤ) * (2 * (s.path.length : ℤ)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_loop) (Nat.cast_nonneg _)
          _ = 2 * (C_A : ℤ) * (s.path.length : ℤ) := by ring
      have h2 := ih (z * e s.v s.a)
      have htri : |(s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) +
            segInt tag letter ω (z * e s.v s.a) Ls) -
            ((geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) +
            wordCornerInt tag letter P ω (z * e s.v s.a) (segWord Ls))| ≤
          |s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) -
            (geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂))| +
          |segInt tag letter ω (z * e s.v s.a) Ls -
            wordCornerInt tag letter P ω (z * e s.v s.a) (segWord Ls)| := by
        have := abs_add_le
          (s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) -
            (geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)))
          (segInt tag letter ω (z * e s.v s.a) Ls -
            wordCornerInt tag letter P ω (z * e s.v s.a) (segWord Ls))
        simpa [sub_add_sub_comm] using this
      rw [Nat.cast_add]
      change |(s.path.integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) +
            segInt tag letter ω (z * e s.v s.a) Ls) -
            ((geoWordPath P 1 s.a).integral (fun a₁ a₂ => ω (z * e s.v a₁) (z * e s.v a₂)) +
            wordCornerInt tag letter P ω (z * e s.v s.a) (segWord Ls))| ≤
          2 * (C_A : ℤ) * ((s.path.length : ℤ) + (segLen Ls : ℤ))
      linarith
  let W := segWord L
  have hW_wl_sum : (W.map fun s => P.wordLength s.2).sum ≤ segLen L := by
    have hgen : ∀ Ls : List (Seg P V), ((segWord Ls).map fun s => P.wordLength s.2).sum ≤ segLen Ls := by
      intro Ls; induction Ls with
      | nil => simp [segWord, segLen]
      | cons s Ls ih =>
        simp only [segWord, segLen, List.map_cons, List.sum_cons] at ih ⊢
        have hs_le : P.wordLength s.a ≤ s.path.length := by
          have h := s.path.dist_le_length
          simpa [wordMetric_dist] using h
        omega
    exact hgen L
  have hW_len_le : W.length ≤ (W.map fun s => P.wordLength s.2).sum := by
    have hgen : ∀ (Ws : List (V × A)), (∀ q ∈ Ws, q.2 ≠ 1) →
        Ws.length ≤ (Ws.map fun s => P.wordLength s.2).sum := by
      intro Ws; induction Ws with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hne1
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 : 1 ≤ P.wordLength hd.2 :=
          wordLength_pos_of_ne_one P (hne1 hd List.mem_cons_self)
        have h2 := ih (fun q hq => hne1 q (List.mem_cons_of_mem hd hq))
        omega
    exact hgen W hred.1
  have hW_mem : wordEval W ∈ relSubgroup tag letter := by
    rw [heval_L, ← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (relSubgroup tag letter) (wordEval (segWord L₀)) = 1
    rw [← evalWordInQ_eq_mk]
    exact mul_left_cancel (a := x) (by rw [hL₀end, mul_one])
  -- STEP 4: Bound |wordCornerInt tag letter P ω x W| using a reduced BipartiteFilling!
  have hW_int_bound : |wordCornerInt tag letter P ω x W| ≤
      ((C_A + 32 * M * C_A + 2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by
    by_cases hWnil : W = []
    · rw [hWnil]; simp [wordCornerInt]; positivity
    · obtain ⟨F₀⟩ := fillable_of_reduced_mem tag letter h_inj h_meet h_ne hred hW_mem
      obtain ⟨F₁, _, heuler⟩ := exists_reduced_filling tag letter e h_inj h_meet h_ne hWnil hred.1
        (Fintype.card F₀.Dart) F₀ le_rfl
      have hWpos : 0 < W.length := List.length_pos_of_ne_nil hWnil
      have hb1pos : 0 < F₁.boundary.length := by rw [F₁.boundary_even]; omega
      let g_shift : Q := x * (F₁.val (F₁.reverse (F₁.boundary[0]'hb1pos)))⁻¹
      let F := F₁.shiftVal tag letter e g_shift
      have hF_cc : cycleCount F.next = cycleCount F₁.next := rfl
      have hfR_le : cycleCount F.next - 1 ≤ p.length := by omega
      have hbpos : 0 < F.boundary.length := hb1pos
      have hval_start : F.val (F.reverse (F.boundary[0]'hbpos)) = x := by
        change (x * (F₁.val (F₁.reverse (F₁.boundary[0]'hb1pos)))⁻¹) *
          F₁.val (F₁.reverse (F₁.boundary[0]'hb1pos)) = x
        group
      let Blk := {d : F.Dart // F.isBlack d = true}
      let Φ : Blk → ℤ := fun d =>
        (geoWordPath P 1 (F.corner d.val)).integral
          (fun a₁ a₂ => ω (F.val (F.reverse d.val) * e (F.fac d.val) a₁)
            (F.val (F.reverse d.val) * e (F.fac d.val) a₂))
      let WL : Blk → ℕ := fun d => P.wordLength (F.corner d.val)
      -- PART A: Group ∑ d : Blk, Φ d by black vertices (orbits of F.reverse * F.next on Blk)
      have hvt_blk : ∀ d : F.Dart, (F.isBlack ((F.reverse * F.next) d) = true) ↔ (F.isBlack d = true) :=
        fun d => by rw [F.isBlack_vert d]
      let vtBlk : Perm Blk := (F.reverse * F.next).subtypePerm hvt_blk
      have hsum_A : |∑ d : Blk, Φ d| ≤ (C_A : ℤ) * ((∑ d : Blk, WL d : ℕ) : ℤ) := by
        have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cl vtBlk) (f := Φ) (fun _ _ => Finset.mem_univ _)).symm
        have hpartW := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cl vtBlk) (f := WL) (fun _ _ => Finset.mem_univ _)).symm
        rw [hpart, hpartW, Nat.cast_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        obtain ⟨d₀, rfl⟩ := cl_surjective vtBlk c
        let m := Function.minimalPeriod (F.reverse * F.next) d₀.val
        have hm_eq : Function.minimalPeriod vtBlk d₀ = m := by
          have hpow : ∀ k, ((vtBlk ^ k) d₀).val = ((F.reverse * F.next) ^ k) d₀.val := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
              change (F.reverse * F.next) ((vtBlk ^ k) d₀).val = _
              exact congrArg (F.reverse * F.next) ihk
          apply minimalPeriod_eq_of_pow vtBlk d₀ (minimalPeriod_perm_pos _ d₀.val)
          · apply Subtype.ext; rw [hpow, iterate_minimalPeriod_perm]
          · intro k hk0 hkm heq
            exact perm_pow_ne_self_of_lt_minimalPeriod _ d₀.val hk0 hkm
              ((hpow k).symm.trans (congrArg Subtype.val heq))
        -- Bijection Fin m ≃ {d : Blk // cl vtBlk d = cl vtBlk d₀}
        have hfib_sum : ∀ {β : Type} [AddCommMonoid β] (f : Blk → β),
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl vtBlk d = cl vtBlk d₀), f d =
              ∑ k : Fin m, f ((vtBlk ^ k.val) d₀) := by
          intro β _ f_fn
          symm
          apply Finset.sum_nbij (fun k : Fin m => (vtBlk ^ k.val) d₀)
          · intro k _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Quotient.sound ((sameCycle_iff_exists_nat_pow vtBlk d₀ _).mpr ⟨k.val, rfl⟩).symm
          · intro k₁ _ k₂ _ heq
            change (vtBlk ^ k₁.val) d₀ = (vtBlk ^ k₂.val) d₀ at heq
            apply Fin.ext
            by_contra hne
            have hlt_imp : ∀ (a b : Fin m), a.val < b.val → (vtBlk ^ a.val) d₀ = (vtBlk ^ b.val) d₀ → False := by
              intro a b hab heq'
              have hdiff : (vtBlk ^ (b.val - a.val)) d₀ = d₀ := by
                apply (vtBlk ^ a.val).injective
                rw [← Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega, heq']
              exact perm_pow_ne_self_of_lt_minimalPeriod vtBlk d₀ (by omega) (by rw [hm_eq]; omega) hdiff
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hlt_imp k₁ k₂ hlt heq
            · exact hlt_imp k₂ k₁ hgt heq.symm
          · intro d hd
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            have hsc : vtBlk.SameCycle d₀ d := (Quotient.exact hd).symm
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow vtBlk d₀ d).mp hsc
            have hpos_m : 0 < m := minimalPeriod_perm_pos _ d₀.val
            refine ⟨⟨t % m, Nat.mod_lt t hpos_m⟩, Finset.mem_univ _, ?_⟩
            have hdiv : t = t % m + m * (t / m) := (Nat.mod_add_div t m).symm
            have hmul : ∀ q, (vtBlk ^ (m * q)) d₀ = d₀ := by
              intro q; induction q with
              | zero => simp
              | succ q ihq =>
                have hm_fix : (vtBlk ^ m) d₀ = d₀ := by rw [← hm_eq, iterate_minimalPeriod_perm]
                rw [Nat.mul_succ, pow_add, Perm.mul_apply, hm_fix, ihq]
            rw [hdiv, pow_add, Perm.mul_apply, hmul] at ht
            exact ht
          · intro _ _; rfl
        rw [hfib_sum Φ, hfib_sum WL]
        let clist := cycleList (F.reverse * F.next) F.corner d₀.val
        have hclist_len : clist.length = m := List.length_ofFn
        have hclist_prod : clist.prod = 1 := F.black_monodromy d₀.val d₀.property
        have hpow_val : ∀ k, ((vtBlk ^ k) d₀).val = ((F.reverse * F.next) ^ k) d₀.val := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
            exact congrArg (F.reverse * F.next) ihk
        have hfac_const : ∀ k, F.fac ((vtBlk ^ k) d₀).val = F.fac d₀.val := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ', Perm.mul_apply]
            have h1 := F.fac_vert_black ((vtBlk ^ k) d₀).val ((vtBlk ^ k) d₀).property
            exact h1.trans ihk
        have hval_k : ∀ (k : ℕ), k < m → F.val (F.reverse ((vtBlk ^ k) d₀).val) =
            F.val (F.reverse d₀.val) * e (F.fac d₀.val) ((clist.take k).prod) := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hk
            have hnext_eq : F.reverse ((vtBlk ^ (k + 1)) d₀).val = F.next ((vtBlk ^ k) d₀).val := by
              rw [hpow_val (k + 1), pow_succ', Perm.mul_apply, Perm.mul_apply,
                  F.reverse_involutive, ← hpow_val k]
            rw [hnext_eq, F.val_corner _ ((vtBlk ^ k) d₀).property, ihk (by omega), hfac_const k,
                mul_assoc, ← map_mul]
            congr 2
            rw [List.take_succ_eq_append_getElem (by omega), List.prod_append, List.prod_singleton]
            congr 1
            simp only [clist, cycleList, List.getElem_ofFn, hpow_val]
        let γ_loop : Path (wordMetric P) 1 1 := (transChainPath P clist).castEnds rfl hclist_prod
        have hγ_int : γ_loop.integral (fun a₁ a₂ =>
            ω (F.val (F.reverse d₀.val) * e (F.fac d₀.val) a₁)
              (F.val (F.reverse d₀.val) * e (F.fac d₀.val) a₂)) =
            ∑ k : Fin m, Φ ((vtBlk ^ k.val) d₀) := by
          rw [Path.castEnds_integral, transChainPath_integral]
          rw [← Fin.sum_congr' _ hclist_len]
          apply Finset.sum_congr rfl
          intro k _
          have hget : clist[k.val]'(by omega) = F.corner ((vtBlk ^ k.val) d₀).val := by
            simp only [clist, cycleList, List.getElem_ofFn, hpow_val]
          have hcong : ∀ a₁ a₂ : A, a₁ = a₂ →
              (geoWordPath P 1 a₁).integral (fun u₁ u₂ =>
                ω (F.val (F.reverse d₀.val) * e (F.fac d₀.val) ((clist.take k.val).prod * u₁))
                  (F.val (F.reverse d₀.val) * e (F.fac d₀.val) ((clist.take k.val).prod * u₂))) =
              (geoWordPath P 1 a₂).integral (fun u₁ u₂ =>
                ω (F.val (F.reverse ((vtBlk ^ k.val) d₀).val) * e (F.fac ((vtBlk ^ k.val) d₀).val) u₁)
                  (F.val (F.reverse ((vtBlk ^ k.val) d₀).val) * e (F.fac ((vtBlk ^ k.val) d₀).val) u₂)) := by
            rintro _ _ rfl
            congr 1; funext u₁ u₂
            rw [hval_k k.val (by omega), hfac_const k.val, map_mul, mul_assoc, map_mul, mul_assoc]
          exact hcong _ _ hget
        have hγ_len : γ_loop.length = ∑ k : Fin m, WL ((vtBlk ^ k.val) d₀) := by
          rw [Path.castEnds_length, transChainPath_length, list_sum_eq_fin_sum]
          have hlen_eq : (clist.map P.wordLength).length = m := by rw [List.length_map, hclist_len]
          refine Fintype.sum_equiv (finCongr hlen_eq) _ _ fun k => ?_
          simp only [List.getElem_map, clist, cycleList, List.getElem_ofFn, WL, hpow_val]
          rfl
        rw [← hγ_int, ← hγ_len]
        exact hloop_A o b T (F.fac d₀.val) (F.val (F.reverse d₀.val)) 1 γ_loop
      -- PART B: Group ∑ d : Blk, Φ d and ∑ d : Blk, WL d by faces (Cycles F.next)!
      let b₀ := F.boundary[0]'hbpos
      let c_bdry : Cycles F.next := cl F.next b₀
      have hface_bdry : ∀ d : Blk, cl F.next d.val = c_bdry ↔ d.val ∈ F.boundary := by
        intro d
        constructor
        · intro h
          have hsc : F.next.SameCycle d.val b₀ := Quotient.exact h
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow F.next b₀ d.val).mp hsc.symm
          rw [← ht]
          have hb₀m : b₀ ∈ F.boundary := List.getElem_mem hbpos
          clear ht hsc h
          induction t with
          | zero => exact hb₀m
          | succ t iht =>
            rw [pow_succ', Perm.mul_apply]
            exact (F.boundary_cycle.mem_iff _).mpr iht
        · intro hd
          have hsc_fp := formPerm_sameCycle_of_nodup F.boundary_cycle.1 hd (List.getElem_mem hbpos)
          obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow F.boundary.formPerm d.val b₀).mp hsc_fp
          have hpow : ∀ k, (F.next ^ k) d.val = (F.boundary.formPerm ^ k) d.val := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ihk]
              have hm : (F.boundary.formPerm ^ k) d.val ∈ F.boundary := by
                clear ihk; induction k with
                | zero => exact hd
                | succ j ihj => rw [pow_succ', Perm.mul_apply]; exact List.formPerm_apply_mem_of_mem ihj
              exact F.boundary_cycle.2 _ hm
          exact Quotient.sound ((sameCycle_iff_exists_nat_pow F.next d.val b₀).mpr ⟨t, by rw [hpow, ht]⟩)
      -- Boundary fiber sum = wordCornerInt x W and WL sum = (W.map wordLength).sum
      let bdryBlk := Finset.univ.filter (fun d : Blk => cl F.next d.val = c_bdry)
      have hbdry_blk_sum : ∀ {β : Type} [AddCommMonoid β] (f : Blk → β),
          ∑ d ∈ bdryBlk, f d =
            ∑ k : Fin W.length,
              f ⟨F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega),
                by simpa using F.boundary_black_alt (2 * k.val) (by rw [F.boundary_even]; omega)⟩ := by
        intro β _ f_fn
        symm
        apply Finset.sum_nbij (fun k : Fin W.length =>
          ⟨F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega),
            by simpa using F.boundary_black_alt (2 * k.val) (by rw [F.boundary_even]; omega)⟩)
        · intro k _
          simp only [bdryBlk, Finset.mem_filter, Finset.mem_univ, true_and, hface_bdry]
          exact List.getElem_mem _
        · intro k₁ _ k₂ _ heq
          have hv : F.boundary[2 * k₁.val]'(by rw [F.boundary_even]; omega) =
              F.boundary[2 * k₂.val]'(by rw [F.boundary_even]; omega) := congrArg Subtype.val heq
          have hidx := (List.Nodup.getElem_inj_iff F.boundary_cycle.1).mp hv
          apply Fin.ext; omega
        · intro d hd
          simp only [Finset.mem_coe, bdryBlk, Finset.mem_filter, Finset.mem_univ, true_and, hface_bdry] at hd
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hd
          have heven : idx % 2 = 0 := by
            have := F.boundary_black_alt idx hidx
            rw [hget, d.property] at this; simp at this; exact this
          have hk_lt : idx / 2 < W.length := by rw [F.boundary_even] at hidx; omega
          refine ⟨⟨idx / 2, hk_lt⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          have h2 : 2 * (idx / 2) = idx := by omega
          simpa only [h2] using hget
        · intro _ _; rfl
      have hbdry_val : ∀ (k : ℕ) (hk : k < W.length),
          F.val (F.reverse (F.boundary[2 * k]'(by rw [F.boundary_even]; omega))) =
            x * evalWordInQ tag letter (W.take k) := by
        intro k
        induction k with
        | zero => intro _; simpa [evalWordInQ] using hval_start
        | succ k ihk =>
          intro hk
          have hlenB : F.boundary.length = 2 * W.length := F.boundary_even
          have h2k : 2 * k < F.boundary.length := by omega
          have h2k1 : 2 * k + 1 < F.boundary.length := by omega
          have h2k2 : 2 * k + 2 < F.boundary.length := by omega
          have hstep1 : F.next (F.boundary[2 * k]'h2k) = F.boundary[2 * k + 1]'h2k1 :=
            F.boundary_cycle.step (2 * k) h2k1
          have hstep2 : F.next (F.boundary[2 * k + 1]'h2k1) = F.boundary[2 * k + 2]'h2k2 :=
            F.boundary_cycle.step (2 * k + 1) h2k2
          have hbB : F.isBlack (F.boundary[2 * k]'h2k) = true := by
            simpa using F.boundary_black_alt (2 * k) h2k
          have hwW : F.isBlack (F.boundary[2 * k + 1]'h2k1) = false := by
            simpa [Nat.add_mod] using F.boundary_black_alt (2 * k + 1) h2k1
          have hv1 := F.val_vert_white (F.boundary[2 * k + 1]'h2k1) hwW
          rw [Perm.mul_apply, hstep2] at hv1
          have hv2 := F.val_corner (F.boundary[2 * k]'h2k) hbB
          rw [hstep1] at hv2
          have hbw := F.boundary_word k (by omega)
          have h2s : 2 * (k + 1) = 2 * k + 2 := by omega
          simp only [h2s]
          rw [hv1, hv2, ihk (by omega), hbw.1, hbw.2,
              List.take_succ_eq_append_getElem (by omega), evalWordInQ_append,
              evalWordInQ_cons, evalWordInQ_nil, mul_one, mul_assoc]
      have hbdry_Φ : ∑ d ∈ bdryBlk, Φ d = wordCornerInt tag letter P ω x W := by
        rw [hbdry_blk_sum Φ, wordCornerInt_eq_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hbw := F.boundary_word k.val k.isLt
        have hvk := hbdry_val k.val k.isLt
        dsimp only [Φ]
        have hcong : ∀ a₁ a₂ : A, a₁ = a₂ →
            (geoWordPath P 1 a₁).integral (fun u₁ u₂ =>
              ω (F.val (F.reverse (F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega))) *
                  e (F.fac (F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega))) u₁)
                (F.val (F.reverse (F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega))) *
                  e (F.fac (F.boundary[2 * k.val]'(by rw [F.boundary_even]; omega))) u₂)) =
            (geoWordPath P 1 a₂).integral (fun u₁ u₂ =>
              ω (x * evalWordInQ tag letter (W.take k.val) * e (W[k.val]).1 u₁)
                (x * evalWordInQ tag letter (W.take k.val) * e (W[k.val]).1 u₂)) := by
          rintro _ _ rfl
          congr 1; funext u₁ u₂
          rw [hvk, hbw.1]
        exact hcong _ _ hbw.2
      have hbdry_WL : ∑ d ∈ bdryBlk, WL d = (W.map fun s => P.wordLength s.2).sum := by
        rw [hbdry_blk_sum WL, list_sum_eq_fin_sum]
        refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun k => ?_
        simp only [finCongr_apply, Fin.val_cast, WL, List.getElem_map, (F.boundary_word k.val k.isLt).2]
      -- Interior face bound for every c ≠ c_bdry!
      have hint_face : ∀ c : Cycles F.next, c ≠ c_bdry →
          |∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d| ≤
            2 * ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ) ∧
          (∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), WL d) ≤ 32 * M := by
        intro c hc
        obtain ⟨z₀, rfl⟩ := cl_surjective F.next c
        let d₀ : F.Dart := if F.isBlack z₀ then z₀ else F.next z₀
        have hd₀B : F.isBlack d₀ = true := by
          dsimp only [d₀]
          cases hzb : F.isBlack z₀ with
          | true => simp [hzb]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [isBlack_next_of_bipartite F.reverse F.next F.isBlack F.isBlack_reverse F.isBlack_vert, hzb]
            rfl
        have hd₀_cl : cl F.next d₀ = cl F.next z₀ := by
          dsimp only [d₀]
          cases hzb : F.isBlack z₀ with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl F.next z₀))
        have hd₀_not : d₀ ∉ F.boundary := fun hm =>
          hc (hd₀_cl.symm.trans ((hface_bdry ⟨d₀, hd₀B⟩).mpr hm))
        obtain ⟨hper, r₀, ε₀, j₀, hspec⟩ := F.interior_faces d₀ hd₀_not hd₀B
        let faceBlk := Finset.univ.filter (fun d : Blk => cl F.next d.val = cl F.next z₀)
        have hface_sum : ∀ {β : Type} [AddCommMonoid β] (f : Blk → β),
            ∑ d ∈ faceBlk, f d =
              ∑ k : Fin 32, f ⟨(F.next ^ (2 * k.val)) d₀, (hspec k).1⟩ := by
          intro β _ f_fn
          symm
          apply Finset.sum_nbij (fun k : Fin 32 => ⟨(F.next ^ (2 * k.val)) d₀, (hspec k).1⟩)
          · intro k _
            simp only [faceBlk, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Quotient.sound ((sameCycle_iff_exists_nat_pow F.next d₀ _).mpr ⟨2 * k.val, rfl⟩).symm).trans hd₀_cl
          · intro k₁ _ k₂ _ heq
            have hv : (F.next ^ (2 * k₁.val)) d₀ = (F.next ^ (2 * k₂.val)) d₀ := congrArg Subtype.val heq
            have hlt_imp : ∀ a b : Fin 32, a.val < b.val →
                (F.next ^ (2 * a.val)) d₀ = (F.next ^ (2 * b.val)) d₀ → False := by
              intro a b hlt hab
              have hdiff : (F.next ^ (2 * b.val - 2 * a.val)) d₀ = d₀ := by
                apply (F.next ^ (2 * a.val)).injective
                rw [← Perm.mul_apply, ← pow_add, show 2 * a.val + (2 * b.val - 2 * a.val) = 2 * b.val by omega, hab]
              exact perm_pow_ne_self_of_lt_minimalPeriod F.next d₀ (by omega) (by rw [hper]; omega) hdiff
            apply Fin.ext
            rcases lt_trichotomy k₁.val k₂.val with hlt | heq' | hgt
            · exact False.elim (hlt_imp k₁ k₂ hlt hv)
            · exact heq'
            · exact False.elim (hlt_imp k₂ k₁ hgt hv.symm)
          · intro d hd
            simp only [Finset.mem_coe, faceBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            have hsc : F.next.SameCycle d₀ d.val := (Quotient.exact (hd.trans hd₀_cl.symm)).symm
            obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow F.next d₀ d.val).mp hsc
            rw [perm_pow_mod_64 hper t] at ht
            have ht64 : t % 64 < 64 := Nat.mod_lt t (by omega)
            have ht_even : (t % 64) % 2 = 0 := by
              by_contra hodd
              let k : Fin 32 := ⟨(t % 64) / 2, by omega⟩
              have h2k1 : 2 * k.val + 1 = t % 64 := by dsimp [k]; omega
              have hW := (hspec k).2.1
              rw [h2k1, ht, d.property] at hW
              simp at hW
            refine ⟨⟨(t % 64) / 2, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
            have h2k : 2 * ((t % 64) / 2) = t % 64 := by omega
            simpa only [h2k] using ht
          · intro _ _; rfl
        have hface_WL : ∑ d ∈ faceBlk, WL d ≤ 32 * M := by
          rw [hface_sum WL]
          calc ∑ k : Fin 32, WL ⟨(F.next ^ (2 * k.val)) d₀, (hspec k).1⟩
              ≤ ∑ _k : Fin 32, M := by
                apply Finset.sum_le_sum
                intro k _
                dsimp only [WL]
                rw [(hspec k).2.2.2.2]
                exact hM_bound r₀ ε₀ (stepIdx ε₀ j₀ k)
            _ = 32 * M := by simp
        -- Build the closed M_Q-loop around this interior 64-gon of length ≤ 32 * M
        have hstep_val : ∀ k : Fin 32,
            F.val (F.reverse ((F.next ^ (2 * k.val)) d₀)) *
              e (F.fac ((F.next ^ (2 * k.val)) d₀)) (F.corner ((F.next ^ (2 * k.val)) d₀)) =
            F.val (F.reverse ((F.next ^ (2 * (k.val + 1))) d₀)) := by
          intro k
          have hv1 := F.val_corner ((F.next ^ (2 * k.val)) d₀) (hspec k).1
          rw [← hv1]
          have hnxt1 : F.next ((F.next ^ (2 * k.val)) d₀) = (F.next ^ (2 * k.val + 1)) d₀ := by
            rw [pow_succ', Perm.mul_apply]
          have hnxt2 : F.next ((F.next ^ (2 * k.val + 1)) d₀) = (F.next ^ (2 * (k.val + 1))) d₀ := by
            rw [show 2 * (k.val + 1) = (2 * k.val + 1) + 1 by omega, pow_succ' F.next (2 * k.val + 1), Perm.mul_apply]
          rw [hnxt1]
          have hv2 := F.val_vert_white ((F.next ^ (2 * k.val + 1)) d₀) (hspec k).2.1
          rw [Perm.mul_apply, hnxt2] at hv2
          exact hv2.symm
        have hbuild_loop : ∀ (m : ℕ) (hm : m ≤ 32),
            ∃ (lp : Path M_Q (F.val (F.reverse d₀)) (F.val (F.reverse ((F.next ^ (2 * m)) d₀)))),
              lp.length ≤ m * M ∧
              lp.integral ω = ∑ i ∈ Finset.range m,
                if hi : i < 32 then Φ ⟨(F.next ^ (2 * i)) d₀, (hspec ⟨i, hi⟩).1⟩ else 0 := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨(Path.nil _).castEnds rfl (by simp),
              by rw [Path.castEnds_length]; change 0 ≤ 0 * M; omega,
              by rw [Path.castEnds_integral, Path.integral_nil]; simp⟩
          | succ m ihm =>
            intro hm
            obtain ⟨lp, hlen, hint⟩ := ihm (by omega)
            let km : Fin 32 := ⟨m, by omega⟩
            let dm := (F.next ^ (2 * m)) d₀
            let qm := F.val (F.reverse dm)
            let vm := F.fac dm
            let cm := F.corner dm
            let seg := liftPath P (fun a => qm * e vm a) (hLip_e vm qm) (geoWordPath P 1 cm)
            have hseg_start : qm * e vm 1 = qm := by rw [map_one, mul_one]
            have hseg_end : qm * e vm cm = F.val (F.reverse ((F.next ^ (2 * (m + 1))) d₀)) :=
              hstep_val km
            let lp' := lp.append (seg.castEnds hseg_start hseg_end)
            have hcm_le : P.wordLength cm ≤ M := by
              change P.wordLength (F.corner ((F.next ^ (2 * km.val)) d₀)) ≤ M
              rw [(hspec km).2.2.2.2]
              exact hM_bound r₀ ε₀ (stepIdx ε₀ j₀ km)
            refine ⟨lp', ?_, ?_⟩
            · change lp.length + seg.length ≤ (m + 1) * M
              have hseglen : seg.length = P.wordLength cm := by
                rw [liftPath_length, geoWordPath_length, inv_one, one_mul]
              rw [hseglen, Nat.add_mul, one_mul]; omega
            · rw [Path.integral_append, hint, Path.castEnds_integral, liftPath_integral,
                  Finset.sum_range_succ, dif_pos (by omega : m < 32)]
        obtain ⟨lp, hlp_len, hlp_int⟩ := hbuild_loop 32 le_rfl
        have h64 : (F.next ^ (2 * 32)) d₀ = d₀ := by
          change (F.next ^ 64) d₀ = d₀; rw [← hper, iterate_minimalPeriod_perm]
        let closedLp : Path M_Q (F.val (F.reverse d₀)) (F.val (F.reverse d₀)) :=
          lp.castEnds rfl (congrArg (fun z => F.val (F.reverse z)) h64)
        have hclosed_int : closedLp.integral ω = ∑ d ∈ faceBlk, Φ d := by
          rw [Path.castEnds_integral, hlp_int, hface_sum Φ]
          rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < 32 then Φ ⟨(F.next ^ (2 * i)) d₀, (hspec ⟨i, hi⟩).1⟩ else 0) 32]
          apply Finset.sum_congr rfl
          intro k _
          simp only [dif_pos k.isLt]
        have hquad := integral_loop_quad (M := M_Q)
          (M_Q.tent o T) (fun z => (M_Q.dist b z : ℤ))
          (M_Q.tent_lipschitz o T) (M_Q.int_dist_sub_le b) closedLp
        have hcl_len : (closedLp.length : ℤ) ≤ ((32 * M : ℕ) : ℤ) := by exact_mod_cast hlp_len
        have hface_Φ : |∑ d ∈ faceBlk, Φ d| ≤ 2 * ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ) := by
          rw [← hclosed_int]
          have h1 : |closedLp.integral ω| ≤ 2 * (closedLp.length : ℤ) * (closedLp.length : ℤ) := hquad
          have h2 : (closedLp.length : ℤ) * (closedLp.length : ℤ) ≤
              ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ) :=
            mul_le_mul hcl_len hcl_len (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith
        exact ⟨hface_Φ, hface_WL⟩
      -- Combine PART A and PART B!
      have hsum_faces_Φ : ∑ d : Blk, Φ d =
          wordCornerInt tag letter P ω x W +
          ∑ c ∈ Finset.univ.erase c_bdry,
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d := by
        have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun d : Blk => cl F.next d.val) (f := Φ) (fun _ _ => Finset.mem_univ _)).symm
        rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c_bdry), hbdry_Φ]
      have hsum_faces_WL : ∑ d : Blk, WL d =
          (W.map fun s => P.wordLength s.2).sum +
          ∑ c ∈ Finset.univ.erase c_bdry,
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), WL d := by
        have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun d : Blk => cl F.next d.val) (f := WL) (fun _ _ => Finset.mem_univ _)).symm
        rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c_bdry), hbdry_WL]
      have herase_card : (Finset.univ.erase c_bdry).card = cycleCount F.next - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c_bdry), Finset.card_univ, cycleCount_eq_card]
      have hWL_tot : ∑ d : Blk, WL d ≤ p.length + 32 * M * p.length := by
        rw [hsum_faces_WL]
        have hint_sum : ∑ c ∈ Finset.univ.erase c_bdry,
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), WL d ≤
            (cycleCount F.next - 1) * (32 * M) := by
          calc ∑ c ∈ Finset.univ.erase c_bdry,
                ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), WL d
              ≤ ∑ _c ∈ Finset.univ.erase c_bdry, (32 * M) :=
                Finset.sum_le_sum fun c hc => (hint_face c (Finset.ne_of_mem_erase hc)).2
            _ = (cycleCount F.next - 1) * (32 * M) := by
                rw [Finset.sum_const, smul_eq_mul, herase_card]
        have hmul_le : (cycleCount F.next - 1) * (32 * M) ≤ p.length * (32 * M) :=
          Nat.mul_le_mul_right (32 * M) hfR_le
        have hW_p : (W.map fun s => P.wordLength s.2).sum ≤ p.length := by omega
        linarith
      have hint_Φ_tot : |∑ c ∈ Finset.univ.erase c_bdry,
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d| ≤
          ((2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by
        calc |∑ c ∈ Finset.univ.erase c_bdry,
              ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d|
            ≤ ∑ c ∈ Finset.univ.erase c_bdry,
                |∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c ∈ Finset.univ.erase c_bdry, (2 * ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ)) :=
              Finset.sum_le_sum fun c hc => (hint_face c (Finset.ne_of_mem_erase hc)).1
          _ = ((cycleCount F.next - 1 : ℕ) : ℤ) * (2 * ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, herase_card]
          _ ≤ (p.length : ℤ) * (2 * ((32 * M : ℕ) : ℤ) * ((32 * M : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hfR_le) (by positivity)
          _ = ((2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by push_cast; ring
      have hW_eq_sub : wordCornerInt tag letter P ω x W =
          (∑ d : Blk, Φ d) -
          ∑ c ∈ Finset.univ.erase c_bdry,
            ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d := by
        linarith
      have hWL_cast : ((∑ d : Blk, WL d : ℕ) : ℤ) ≤ (p.length : ℤ) + ((32 * M : ℕ) : ℤ) * (p.length : ℤ) := by
        exact_mod_cast hWL_tot
      have hA_bound : |∑ d : Blk, Φ d| ≤
          (C_A : ℤ) * ((p.length : ℤ) + ((32 * M : ℕ) : ℤ) * (p.length : ℤ)) :=
        hsum_A.trans (mul_le_mul_of_nonneg_left hWL_cast (Nat.cast_nonneg _))
      calc |wordCornerInt tag letter P ω x W|
          ≤ |∑ d : Blk, Φ d| + |∑ c ∈ Finset.univ.erase c_bdry,
              ∑ d ∈ Finset.univ.filter (fun d : Blk => cl F.next d.val = c), Φ d| := by
            rw [hW_eq_sub]; exact abs_sub _ _
        _ ≤ (C_A : ℤ) * ((p.length : ℤ) + ((32 * M : ℕ) : ℤ) * (p.length : ℤ)) +
            ((2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := add_le_add hA_bound hint_Φ_tot
        _ = ((C_A + 32 * M * C_A + 2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by
            push_cast; ring
  -- Combine Steps 1-4!
  have hgeo_L : |segInt tag letter ω x L - wordCornerInt tag letter P ω x W| ≤
      2 * (C_A : ℤ) * (segLen L : ℤ) := hgeo_diff x L
  have hL0_p : (segLen L₀ : ℤ) ≤ (p.length : ℤ) := by exact_mod_cast hL₀len
  have hL_L0 : (segLen L : ℤ) ≤ (segLen L₀ : ℤ) := by exact_mod_cast hLlen_le
  have htri_all : |p.integral ω| ≤
      |segInt tag letter ω x L₀ - segInt tag letter ω x L| +
      |segInt tag letter ω x L - wordCornerInt tag letter P ω x W| +
      |wordCornerInt tag letter P ω x W| := by
    rw [← hL₀int']
    have h1 := abs_add_le (segInt tag letter ω x L₀ - segInt tag letter ω x L)
      (segInt tag letter ω x L)
    have h2 := abs_add_le (segInt tag letter ω x L - wordCornerInt tag letter P ω x W)
      (wordCornerInt tag letter P ω x W)
    have he1 : (segInt tag letter ω x L₀ - segInt tag letter ω x L) + segInt tag letter ω x L =
        segInt tag letter ω x L₀ := by ring
    have he2 : (segInt tag letter ω x L - wordCornerInt tag letter P ω x W) +
        wordCornerInt tag letter P ω x W = segInt tag letter ω x L := by ring
    rw [he1] at h1; rw [he2] at h2; linarith
  have hC_nonneg : (0 : ℤ) ≤ (C_A : ℤ) := Nat.cast_nonneg _
  have hstep13 : (C_A : ℤ) * ((segLen L₀ : ℤ) - (segLen L : ℤ)) + 2 * (C_A : ℤ) * (segLen L : ℤ) ≤
      2 * (C_A : ℤ) * (p.length : ℤ) := by
    have h1 : (segLen L₀ : ℤ) + (segLen L : ℤ) ≤ 2 * (p.length : ℤ) := by linarith
    calc (C_A : ℤ) * ((segLen L₀ : ℤ) - (segLen L : ℤ)) + 2 * (C_A : ℤ) * (segLen L : ℤ)
        = (C_A : ℤ) * ((segLen L₀ : ℤ) + (segLen L : ℤ)) := by ring
      _ ≤ (C_A : ℤ) * (2 * (p.length : ℤ)) := mul_le_mul_of_nonneg_left h1 hC_nonneg
      _ = 2 * (C_A : ℤ) * (p.length : ℤ) := by ring
  calc |p.integral ω|
      ≤ (C_A : ℤ) * ((segLen L₀ : ℤ) - (segLen L : ℤ)) + 2 * (C_A : ℤ) * (segLen L : ℤ) +
        ((C_A + 32 * M * C_A + 2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by
        linarith
    _ ≤ 2 * (C_A : ℤ) * (p.length : ℤ) +
        ((C_A + 32 * M * C_A + 2 * (32 * M) * (32 * M) : ℕ) : ℤ) * (p.length : ℤ) := by
        linarith
    _ = (B_Q : ℤ) * (p.length : ℤ) := by
        dsimp only [B_Q]; push_cast; ring

end QuotCochainBound

theorem sparse_free_product_small_cancellation :
    ∀ (A : Type) [Group A] [Group.IsHyperbolic A]
      (V R : Type) [Finite V] [Finite R] (tag : R → Fin 32 → V) (letter : R → Fin 32 → A),
      (∀ r, Function.Injective (tag r)) →
      (∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s) →
      (∀ r j, letter r j ≠ 1) →
      ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q) (e : V → A →* Q),
        (∀ v, Function.Injective (e v)) ∧ (⨆ v, (e v).range) = ⊤ ∧
        ∀ r, (List.ofFn fun j => e (tag r j) (letter r j)).prod = 1 := by
  intro A _ _ V R _ _ tag letter h_inj h_meet h_ne
  by_cases hV : IsEmpty V
  · refine ⟨PUnit, inferInstance, isHyperbolic_punit, fun v => hV.elim v,
      fun v => hV.elim v, ?_, fun r => hV.elim (tag r 0)⟩
    apply top_unique
    intro x _
    have hx : x = 1 := Subsingleton.elim x 1
    rw [hx]; exact Subgroup.one_mem _
  · haveI : Fintype V := Fintype.ofFinite V
    haveI : Fintype R := Fintype.ofFinite R
    obtain ⟨n, P, δ, hP⟩ := Group.IsHyperbolic.exists_isHyperbolicWith A
    obtain ⟨hS_fin, hS_conn, B_Q, hCB⟩ :=
      quotGroup_cochainBound tag letter h_inj h_meet h_ne P hP
    have hhyp : Group.IsHyperbolic (QuotGroup tag letter) :=
      OAIBridge.hyper_of_word (wordHyperbolic_of_cochainBound hS_fin hS_conn hCB)
    exact ⟨QuotGroup tag letter, inferInstance, hhyp, factorHom tag letter,
      factorHom_injective tag letter h_inj h_meet h_ne,
      factorHom_iSup_eq_top tag letter,
      factorHom_rel tag letter⟩

end FreeProdSC

namespace FreeProdSC

private lemma affine_line_rigidity {K : Type} [Field K] (x y : K × K × K) (i l t u v w : K)
    (hne : t ≠ u)
    (h₁ : (x.1 + t, x.2.1 + x.1 * t, x.2.2 + i * t) = (y.1 + v, y.2.1 + y.1 * v, y.2.2 + l * v))
    (h₂ : (x.1 + u, x.2.1 + x.1 * u, x.2.2 + i * u) = (y.1 + w, y.2.1 + y.1 * w, y.2.2 + l * w)) :
    x = y ∧ i = l := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  obtain ⟨h₁a, h₁b, h₁c⟩ := Prod.mk.inj h₁ |>.imp_right Prod.mk.inj
  obtain ⟨h₂a, h₂b, h₂c⟩ := Prod.mk.inj h₂ |>.imp_right Prod.mk.inj
  dsimp at *
  have had : (a - d) * (t - u) = 0 := by linear_combination h₁b - h₂b - d * (h₁a - h₂a)
  have hil : (i - l) * (t - u) = 0 := by linear_combination h₁c - h₂c - l * (h₁a - h₂a)
  obtain rfl : a = d := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : i = l := sub_eq_zero.mp ((mul_eq_zero.mp hil).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : t = v := add_left_cancel h₁a
  exact ⟨by rw [add_right_cancel h₁b, add_right_cancel h₁c], rfl⟩

private lemma zmod_cast_injective {p n : ℕ} (hn : n ≤ p) :
    Function.Injective (fun j : Fin n => (j.val : ZMod p)) := by
  intro j k h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (j.isLt.trans_le hn),
    ZMod.val_natCast_of_lt (k.isLt.trans_le hn)] using congrArg ZMod.val h

theorem residuallyFinite_of_forall_finiteIndex_ne_top :
    (∀ (G : Type) [Group G] [Group.IsHyperbolic G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.FiniteIndex) →
    ∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G := by
  classical
  intro hProper A _ _
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro a ha
  by_contra hUndetected
  have killed (F : Type) [Group F] [Finite F] (f : A →* F) : f a = 1 := by
    by_contra h
    exact hUndetected ⟨F, inferInstance, inferInstance, f, h⟩
  obtain ⟨n, P, _, _⟩ := Group.IsHyperbolic.exists_isHyperbolicWith A
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max n 32)
  have : Fact p.Prime := ⟨hprime⟩
  have hn : n ≤ p := (le_max_left ..).trans hp
  have h32 : 32 ≤ p := (le_max_right ..).trans hp
  let V := ZMod p × ZMod p × ZMod p
  let R := V × {i : Fin n // P.val i ≠ 1}
  let tag (r : R) (j : Fin 32) : V :=
    let x := r.1
    let t : ZMod p := j.val
    (x.1 + t, x.2.1 + x.1 * t, x.2.2 + (r.2.val.val : ZMod p) * t)
  let letter (r : R) : Fin 32 → A := Fin.cases (P.val r.2.val) (fun _ => a)
  have injTag (r : R) : Function.Injective (tag r) := by
    intro j k h
    exact zmod_cast_injective h32 (add_left_cancel (congrArg Prod.fst h))
  have meet (r s : R) (j k u v : Fin 32) (hne : j ≠ k)
      (h₁ : tag r j = tag s u) (h₂ : tag r k = tag s v) : r = s := by
    obtain ⟨hx, hi⟩ := affine_line_rigidity r.1 s.1 (r.2.val.val : ZMod p) (s.2.val.val : ZMod p)
      j.val k.val u.val v.val (fun h => hne (zmod_cast_injective h32 h)) h₁ h₂
    exact Prod.ext hx (Subtype.ext (zmod_cast_injective hn hi))
  have nonunit (r : R) (j : Fin 32) : letter r j ≠ 1 := by
    cases j using Fin.cases with
    | zero => exact r.2.property
    | succ k => exact ha
  obtain ⟨Q, _, _, e, he, hGen, hRel⟩ :=
    sparse_free_product_small_cancellation A V R tag letter injTag meet nonunit
  let origin : V := (0, 0, 0)
  have : Nontrivial Q := ⟨⟨e origin a, e origin 1, (he origin).ne ha⟩⟩
  obtain ⟨H, hProperH, hFinite⟩ := hProper Q
  have : H.FiniteIndex := hFinite
  let f := MulAction.toPermHom Q (Q ⧸ H)
  have factor (x : V) : f.comp (e x) = 1 := by
    apply P.hom_ext
    intro i
    by_cases hi : P.val i = 1
    · simp [hi]
    let r : R := (x, ⟨i, hi⟩)
    have h := congrArg f (hRel r)
    rw [map_one, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod] at h
    have hTail : (List.map f (List.ofFn fun j : Fin 31 =>
        e (tag r j.succ) (letter r j.succ))).prod = 1 := by
      apply List.prod_eq_one
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact killed _ (f.comp (e (tag r j.succ)))
    rw [hTail, mul_one] at h
    simpa [tag, letter, r] using h
  have hAll : (⊤ : Subgroup Q) ≤ f.ker := by
    rw [← hGen]
    refine iSup_le fun x q hq => ?_
    obtain ⟨b, rfl⟩ := hq
    exact MonoidHom.mem_ker.mpr (DFunLike.congr_fun (factor x) b)
  apply hProperH
  apply top_unique
  intro q hq
  apply H.normalCore_le
  rw [Subgroup.normalCore_eq_ker]
  exact hAll hq

end FreeProdSC

theorem OMA.solution :
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1.H2 :=
  FreeProdSC.residuallyFinite_of_forall_finiteIndex_ne_top
