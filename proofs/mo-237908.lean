import OMAStatements.S_mo_237908

/-
Generating-bijective groups, MathOverflow 237908
Credit: @trogus

Use two quotients of a free group to obtain groups mapping onto each other.
One admits only a single conjugacy class of cyclic lamp generators,
while the other has two distinct classes.
-/

/- A finite portion of the regular action separates each nonidentity word.
This gives the Hopf property for the free group on our three letters. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
abbrev I := Fin 3
abbrev F := FreeGroup I
abbrev X (i : I) := FreeGroup.of i

lemma stepPerm (s : Finset F) (i : I) :
    ∃ p : Equiv.Perm ↥s, ∀ x y : ↥s, y.val = X i * x.val → p x = y := by
  classical
  let A := fun x : ↥s => X i * x.val ∈ s
  let B := fun y : ↥s => (X i)⁻¹ * y.val ∈ s
  let e : {x // A x} ≃ {y // B y} :=
    { toFun := fun x => ⟨⟨X i * x.val.val, x.property⟩, by simp [B]⟩
      invFun := fun y => ⟨⟨(X i)⁻¹ * y.val.val, y.property⟩, by simp [A]⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  refine ⟨e.extendSubtype, fun x y h => ?_⟩
  have hx : A x := by unfold A; rw [← h]; exact y.property
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  exact Subtype.ext h.symm

lemma finitePath (g x : F) :
    ∃ t : Finset F, x ∈ t ∧ g * x ∈ t ∧
      ∀ (s : Finset F), t ⊆ s → ∀ (p : I → Equiv.Perm ↥s),
      (∀ (i : I) (a b : ↥s), b.val = X i * a.val → p i a = b) →
      ∀ a b : ↥s, a.val = x → b.val = g * x → FreeGroup.lift p g a = b := by
  classical
  induction g using FreeGroup.induction_on generalizing x with
  | C1 =>
    refine ⟨{x}, by simp, by simp, fun s _ p _ a b ha hb => ?_⟩
    rw [map_one]
    exact Subtype.ext (show a.val = b.val by rw [ha, hb, one_mul])
  | of i =>
    refine ⟨{x, X i * x}, by simp, by simp [X], fun s _ p hp a b ha hb => ?_⟩
    rw [FreeGroup.lift_apply_of]
    exact hp i a b (by rw [ha, hb])
  | inv_of i _ =>
    refine ⟨{x, (X i)⁻¹ * x}, by simp, by simp [X], fun s _ p hp a b ha hb => ?_⟩
    rw [map_inv, FreeGroup.lift_apply_of]
    exact (p i).symm_apply_eq.mpr (hp i b a (by rw [ha, hb]; simp [X])).symm
  | mul g h ig ih =>
    obtain ⟨u, hu, hgu, pu⟩ := ig (h * x)
    obtain ⟨v, hv, _, pv⟩ := ih x
    refine ⟨u ∪ v, Finset.mem_union_right _ hv, Finset.mem_union_left _ (by rwa [mul_assoc]),
      fun s hs p hp a b ha hb => ?_⟩
    obtain ⟨us,vs⟩ := Finset.union_subset_iff.mp hs
    let c : ↥s := ⟨h * x, us hu⟩
    rw [map_mul, Equiv.Perm.mul_apply, pv s vs p hp a c ha rfl]
    exact pu s us p hp c b rfl (hb.trans (mul_assoc _ _ _))

lemma hopf (f : F →* F) (hf : Function.Surjective f) (g : F) (hg : f g = 1) :
    g = 1 := by
  classical
  obtain ⟨s,h1,hg1,h⟩ := finitePath g 1
  choose p hp using stepPerm s
  let U := fun a : I → Equiv.Perm ↥s => fun i => FreeGroup.lift a (f (X i))
  have hi : Function.Injective U := by
    intro a b hab
    have he : (FreeGroup.lift a).comp f = (FreeGroup.lift b).comp f := by
      apply FreeGroup.ext_hom
      intro i
      exact congrFun hab i
    have ho : FreeGroup.lift a = FreeGroup.lift b := by
      apply DFunLike.ext
      intro u
      obtain ⟨v,rfl⟩ := hf u
      exact DFunLike.congr_fun he v
    exact FreeGroup.lift.injective ho
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi p
  have he : FreeGroup.lift p = (FreeGroup.lift a).comp f := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    exact (congrFun ha i).symm
  have heq := h s (by rfl) p hp ⟨1,h1⟩ ⟨g * 1,hg1⟩ rfl rfl
  rw [he, MonoidHom.comp_apply, hg, map_one] at heq
  simpa using (congrArg Subtype.val heq).symm

end
end Trogus

/- The free group acts on the additive group of the binary group algebra
by left translation through the prescribed quotient. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
abbrev K := ZMod 2
abbrev Rg (A : Type) := MonoidAlgebra K A
variable {A B : Type} [Group A] [Group B]

abbrev pt (a : A) := MonoidAlgebra.of K A a

lemma bit (a : K) : a = 0 ∨ a = 1 := by
  revert a
  decide

structure Lamp (p : F →* A) where
  v : Rg A
  w : F

namespace Lamp
variable {p : F →* A} {q : F →* B}

lemma extL {x y : Lamp p} (h : x.v = y.v) (k : x.w = y.w) : x = y := by
  cases x; cases y; congr

instance (p : F →* A) : Group (Lamp p) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.v + pt (p a.w) * b.v, a.w * b.w⟩
  inv a := ⟨-(pt (p a.w⁻¹) * a.v), a.w⁻¹⟩
  one_mul a := by
    apply extL
    · change 0 + pt (p 1) * a.v = a.v
      simp only [pt,map_one,one_mul,zero_add]
    · exact one_mul _
  mul_one a := by
    apply extL
    · change a.v + pt (p a.w) * 0 = a.v
      simp
    · exact mul_one _
  mul_assoc a b c := by
    apply extL
    · change a.v + pt (p a.w) * b.v + pt (p (a.w * b.w)) * c.v =
        a.v + pt (p a.w) * (b.v + pt (p b.w) * c.v)
      simp only [pt, map_mul, mul_add, mul_assoc, add_assoc]
    · exact mul_assoc _ _ _
  inv_mul_cancel a := by
    apply extL
    · exact neg_add_cancel _
    · exact inv_mul_cancel _

def proj (p : F →* A) : Lamp p →* F where
  toFun := fun a => a.w
  map_one' := rfl
  map_mul' _ _ := rfl

def sec (p : F →* A) : F →* Lamp p where
  toFun w := ⟨0, w⟩
  map_one' := rfl
  map_mul' x y := by
    apply extL
    · change (0 : Rg A) = 0 + pt (p x) * 0
      simp
    · rfl

def lamp (p : F →* A) (v : Rg A) : Lamp p := ⟨v, 1⟩

lemma lamp_zero : lamp p 0 = 1 := rfl
lemma lamp_add (u v : Rg A) : lamp p (u + v) = lamp p u * lamp p v := by
  apply extL
  · change u + v = u + pt (p 1) * v
    simp only [pt,map_one,one_mul]
  · exact (one_mul _).symm

lemma lamp_mul (u : Rg A) (b : Lamp p) :
    (lamp p u * b).v = u + b.v := by
  change u + pt (p 1) * b.v = _
  simp only [pt,map_one,one_mul]

lemma commL (a : Lamp p) (u : Rg A) :
    a * lamp p u = lamp p (pt (p a.w) * u) * a := by
  apply extL
  · rw [lamp_mul]
    exact add_comm _ _
  · exact (mul_one _).trans (one_mul _).symm

lemma conjugate (a : Lamp p) (u : Rg A) :
    a * lamp p u * a⁻¹ = lamp p (pt (p a.w) * u) := by
  rw [commL, mul_inv_cancel_right]

lemma splitL (a : Lamp p) : lamp p a.v * sec p a.w = a := by
  apply extL
  · rw [lamp_mul]; exact add_zero _
  · exact one_mul _

def marks (p : F →* A) (u : Rg A) : Set (Lamp p) :=
  insert (lamp p u) (Set.range fun i => sec p (X i))

lemma gen (hp : Function.Surjective p) (u : Rg A) (hu : ∃ r, r * u = 1) :
    Subgroup.closure (marks p u) = ⊤ := by
  let M := Subgroup.closure (marks p u)
  have hw (w : F) : sec p w ∈ M := by
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact M.one_mem
    | of i => exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
    | inv_of i ih => rw [map_inv]; exact M.inv_mem ih
    | mul a b i j => rw [map_mul]; exact M.mul_mem i j
  have hv (r : Rg A) : lamp p (r * u) ∈ M := by
    induction r using MonoidAlgebra.induction_on with
    | of a =>
      obtain ⟨w,rfl⟩ := hp a
      have h : lamp p u ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
      have ht := M.mul_mem (M.mul_mem (hw w) h) (M.inv_mem (hw w))
      rw [conjugate] at ht
      exact ht
    | add a b ha hb => rw [add_mul, lamp_add]; exact M.mul_mem ha hb
    | smul k r hr =>
      rcases bit k with rfl|rfl
      · rw [zero_smul, zero_mul, lamp_zero]; exact M.one_mem
      · rwa [one_smul]
  obtain ⟨r,hr⟩ := hu
  apply top_unique
  intro a _
  have h := hv (a.v * r)
  rw [mul_assoc, hr, mul_one] at h
  exact (splitL a) ▸ M.mul_mem h (hw a.w)

lemma fg (hp : Function.Surjective p) : Group.FG (Lamp p) := by
  classical
  have h : (marks p 1).Finite := (Set.finite_range _).insert _
  exact ⟨⟨h.toFinset, by rw [h.coe_toFinset]; exact gen hp 1 ⟨1,one_mul _⟩⟩⟩

def transport (p : F →* A) (q : F →* B) (d : F →* F) (f : A →* B)
    (e : ∀ w, f (p w) = q (d w)) : Lamp p →* Lamp q where
  toFun a := ⟨MonoidAlgebra.mapDomain f a.v, d a.w⟩
  map_one' := extL (MonoidAlgebra.mapDomain_zero _) (map_one d)
  map_mul' a b := by
    apply extL
    · change MonoidAlgebra.mapDomain f (a.v + pt (p a.w) * b.v) =
        MonoidAlgebra.mapDomain f a.v + pt (q (d a.w)) * MonoidAlgebra.mapDomain f b.v
      rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_mul f]
      change _ + MonoidAlgebra.mapDomain f (MonoidAlgebra.single _ 1) * _ = _
      rw [MonoidAlgebra.mapDomain_single, e]
      rfl
    · exact map_mul d _ _

lemma onto (hq : Function.Surjective q) (d : F →* F) (hd : Function.Surjective d)
    (f : A →* B) (e : ∀ w, f (p w) = q (d w)) :
    Function.Surjective (transport p q d f e) := by
  rw [← MonoidHom.range_eq_top]
  refine top_unique ?_
  rw [← gen hq 1 ⟨1,one_mul _⟩, Subgroup.closure_le]
  rintro b (rfl | ⟨i,rfl⟩)
  · exact ⟨lamp p 1, extL (MonoidAlgebra.mapDomain_one f) (map_one d)⟩
  · obtain ⟨w,hw⟩ := hd (X i)
    exact ⟨sec p w, extL (MonoidAlgebra.mapDomain_zero f) hw⟩
end Lamp

end
end Trogus

/- A generating lift of a free basis and one lamp must lift that lamp to a
cyclic vector. Two unique products force such vectors to be monomials. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
variable {A B : Type} [Group A] [Group B]

lemma unitPt [UniqueProds A] (u : Rg A) (hu : ∃ r, r * u = 1) : ∃ a, u = pt a := by
  classical
  obtain ⟨r,hr⟩ := hu
  have ur : u ≠ 0 := by intro h; rw [h,mul_zero] at hr; exact zero_ne_one hr
  have rr : r ≠ 0 := by intro h; rw [h,zero_mul] at hr; exact zero_ne_one hr
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr
    (show u.coeff ≠ 0 by simpa using ur)
  obtain ⟨b,hb⟩ := Finsupp.support_nonempty_iff.mpr
    (show r.coeff ≠ 0 by simpa using rr)
  let _ : TwoUniqueProds A := UniqueProds.toTwoUniqueProds_of_group
  have hsingle (i : A) (hi : i ∈ u.coeff.support) : i = a := by
    by_contra hn
    have hcard : 1 < r.coeff.support.card * u.coeff.support.card := by
      rw [← Finset.card_product]
      exact Finset.one_lt_card_iff_nontrivial.mpr
        ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩,(b,i),Finset.mem_product.mpr ⟨hb,hi⟩,
          fun h => hn (congrArg Prod.snd h.symm)⟩
    obtain ⟨c,hc,d,hd,ne,uc,ud⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hcard
    have hprod (t : A × A) (ht : t ∈ r.coeff.support ×ˢ u.coeff.support)
        (ut : UniqueMul r.coeff.support u.coeff.support t.1 t.2) : t.1 * t.2 = 1 := by
      have h := MonoidAlgebra.coeff_mul_mul_of_uniqueMul ut
      rw [hr] at h
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp ht
      have nz : ∀ x y : K, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
      have ht' := nz _ _ (Finsupp.mem_support_iff.mp h1) (Finsupp.mem_support_iff.mp h2)
      by_contra hne
      apply ht'
      rw [← h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
    exact ne (Prod.ext_iff.mpr (ud (Finset.mem_product.mp hc).1 (Finset.mem_product.mp hc).2
      ((hprod c hc uc).trans (hprod d hd ud).symm)))
  refine ⟨a, ?_⟩
  change u = MonoidAlgebra.single a (1 : K)
  ext i
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : a = i
  · subst i
    exact (bit _).resolve_left (Finsupp.mem_support_iff.mp ha) |>.trans (if_pos rfl).symm
  · rw [if_neg h]
    exact Finsupp.notMem_support_iff.mp fun hi => h (hsingle i hi).symm

namespace Lamp
variable {p : F →* A} {q : F →* B}

lemma lamp_sq (p : F →* A) (u : Rg A) : lamp p u * lamp p u = 1 := by
  have h : u + u = 0 := by
    ext i
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have v : ∀ x : K, x + x = 0 := by decide
    exact v _
  rw [← lamp_add, h, lamp_zero]

lemma kill (f : Lamp p →* F) (u : Rg A) : f (lamp p u) = 1 := by
  apply pow_left_injective (show (2 : ℕ) ≠ 0 by decide)
  change f (lamp p u) ^ 2 = (1 : F) ^ 2
  rw [pow_two, ← map_mul, lamp_sq, map_one, one_pow]

lemma project (f : Lamp p →* F) (x : Lamp p) : f x = f (sec p x.w) := by
  conv => lhs; rw [← splitL x, map_mul, kill, one_mul]

lemma decomp {T : Set (Lamp p)} (genT : Subgroup.closure T = ⊤) (m : Rg A)
    (s : F →* Lamp p) (h : ∀ a ∈ T, a = lamp p m ∨ ∃ i : I, a = s (X i))
    (y : Lamp p) : ∃ (r : Rg A) (w : F), y = lamp p (r * m) * s w := by
  have hy : y ∈ Subgroup.closure T := genT.symm ▸ Subgroup.mem_top _
  induction hy using Subgroup.closure_induction with
  | mem a ha =>
    rcases h a ha with rfl | ⟨i,rfl⟩
    · exact ⟨1,1,by rw [one_mul,map_one,mul_one]⟩
    · exact ⟨0,X i,by rw [zero_mul,lamp_zero,one_mul]⟩
  | one => exact ⟨0,1,by rw [zero_mul,lamp_zero,map_one,one_mul]⟩
  | mul a b _ _ ia ib =>
    obtain ⟨r,w,rfl⟩ := ia
    obtain ⟨t,v,rfl⟩ := ib
    refine ⟨r + pt (p (s w).w) * t,w*v,?_⟩
    rw [add_mul, mul_assoc (pt _) t m, lamp_add, map_mul, mul_assoc, ← mul_assoc (s w),
      commL, mul_assoc, mul_assoc]
  | inv a _ ia =>
    obtain ⟨r,w,rfl⟩ := ia
    refine ⟨pt (p (s w⁻¹).w) * r, w⁻¹, ?_⟩
    have hi : (lamp p (r * m))⁻¹ = lamp p (r * m) :=
      inv_eq_of_mul_eq_one_right (lamp_sq p _)
    rw [mul_inv_rev, hi, ← map_inv, commL, mul_assoc]

lemma liftPt [UniqueProds A] (hq : Function.Surjective q)
    {f : Lamp p →* Lamp q} (hf : LiftsGeneratingSets f)
    (u : Rg B) (hu : ∃ r, r * u = 1) : ∃ a, f (lamp p (pt a)) = lamp q u := by
  classical
  obtain ⟨T,hT,hin,himg⟩ := hf (marks q u) (gen hq u hu)
  have hh : ∀ b ∈ marks q u, ∃ a ∈ T, f a = b := fun b hb => by
    rw [← himg] at hb
    exact hb
  obtain ⟨z,hz,hzu⟩ := hh (lamp q u) (Set.mem_insert _ _)
  choose g hg he using (fun i : I => hh (sec q (X i)) (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
  let s := FreeGroup.lift g
  let j := (proj q).comp f
  have js : j.comp s = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    change proj q (f (FreeGroup.lift g (FreeGroup.of i))) = X i
    rw [FreeGroup.lift_apply_of,he]
    rfl
  have js' (w : F) : j (s w) = w := DFunLike.congr_fun js w
  have hor : Function.Surjective (j.comp (sec p)) :=
    fun w => ⟨(s w).w, (project j (s w)).symm.trans (js' w)⟩
  have hw : z.w = 1 := hopf _ hor _ (by
    change j (sec p z.w) = 1
    rw [← project]
    change proj q (f z) = 1
    rw [hzu]; rfl)
  have hz' : z = lamp p z.v := extL rfl hw
  have hm (a) (ha : a ∈ T) : a = lamp p z.v ∨ ∃ i, a = s (X i) := by
    have hfa : f a ∈ marks q u := by rw [← himg]; exact Set.mem_image_of_mem f ha
    rcases hfa with h | ⟨i,h⟩
    · exact Or.inl ((hin ha hz (h.trans hzu.symm)).trans hz')
    · exact Or.inr ⟨i, (hin ha (hg i) (h.symm.trans (he i).symm)).trans
        (FreeGroup.lift_apply_of.symm)⟩
  obtain ⟨r,w,hw'⟩ := decomp hT _ s hm (lamp p 1)
  have hw1 := congrArg j hw'
  rw [map_mul, kill, kill, one_mul, js'] at hw1
  rw [← hw1, map_one, mul_one] at hw'
  obtain ⟨a,ha⟩ := unitPt z.v ⟨r, congrArg Lamp.v hw'.symm⟩
  exact ⟨a, by rw [← ha, ← hz']; exact hzu⟩
end Lamp

end
end Trogus

/- An element of order four gives a unit with three terms. This and the
identity cannot both be images of monomials under the same lifting map. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
variable {A B : Type} [Group A] [Group B]
lemma double0 (u : Rg B) : u + u = 0 := by
  have h := Lamp.lamp_sq (FreeGroup.lift (fun _ : I => (1 : B))) u
  rw [← Lamp.lamp_add] at h
  exact congrArg Lamp.v h

lemma oddUnit (b : B) (h4 : b ^ 4 = 1) (h2 : b ^ 2 ≠ 1) :
    ∃ u : Rg B, (∃ r, r * u = 1) ∧ ∀ a, u ≠ pt a := by
  classical
  have h1 : b ≠ 1 := fun h => h2 (by rw [h,one_pow])
  have h3 : b ^ 2 ≠ b := fun h => h1 (mul_left_cancel (a := b)
    ((pow_two b).symm.trans (h.trans (mul_one _).symm)))
  let x : Rg B := pt b
  have hx : x ^ 4 = 1 := by simp only [x,pt, ← map_pow, h4,map_one]
  let u := 1 + x + x ^ 2
  have sq : u * u = x ^ 2 := by
    calc
      _ = x ^ 2 + (1 + x ^ 4) + (x + x) + (x ^ 2 + x ^ 2) + (x ^ 3 + x ^ 3) := by
        unfold u
        noncomm_ring
      _ = x ^ 2 := by rw [hx, double0, double0, double0, double0]; simp
  refine ⟨u, ⟨u * u * u, ?_⟩, ?_⟩
  · rw [mul_assoc (u * u), sq, ← pow_add]; exact hx
  · have form : u = MonoidAlgebra.single 1 1 + MonoidAlgebra.single b 1 +
        MonoidAlgebra.single (b ^ 2) 1 := by
      unfold u x pt
      rw [← map_pow]
      rfl
    intro a ha
    change u = MonoidAlgebra.single a 1 at ha
    rw [form] at ha
    have H0 := congrArg (fun y : Rg B => y.coeff 1) ha
    have H1 := congrArg (fun y : Rg B => y.coeff b) ha
    by_cases hh : a = 1
    · subst a
      simp [h1.symm, h3] at H1
    · simp [h1,h2,hh] at H0

open Lamp in
lemma obstruct [UniqueProds A] {p : F →* A} {q : F →* B}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (b : B) (h4 : b ^ 4 = 1) (h2 : b ^ 2 ≠ 1) :
    ¬ GeneratingBijective (Lamp p) (Lamp q) := by
  rintro ⟨f,_,hf,_⟩
  obtain ⟨u,hu,nu⟩ := oddUnit b h4 h2
  obtain ⟨c,hc⟩ := liftPt hq hf 1 ⟨1,one_mul _⟩
  obtain ⟨a,ha⟩ := liftPt hq hf u hu
  obtain ⟨w,hw⟩ := hp (a * c⁻¹)
  have eq : sec p w * lamp p (pt c) * (sec p w)⁻¹ = lamp p (pt a) := by
    rw [conjugate]
    change lamp p (pt (p w) * pt c) = _
    rw [hw, pt, pt, ← map_mul, inv_mul_cancel_right]
  have he := congrArg f eq
  rw [map_mul, map_mul, map_inv, hc, ha, conjugate, mul_one] at he
  exact nu _ (congrArg Lamp.v he.symm)

end
end Trogus

/- Shifted sequences of Heisenberg coordinates. Over the integers, isolate
a unique product successively in the shift, the two horizontal coordinates,
and the central coordinate. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
structure Window (R : Type) where
  n : ℤ
  x : ℤ → R
  y : ℤ → R
  z : ℤ → R

namespace Window
variable {R : Type}

def sh (n : ℤ) (x : ℤ → R) : ℤ → R := fun i => x (i - n)

lemma sh_inj (n : ℤ) : Function.Injective (sh (R := R) n) := by
  intro x y h
  funext i
  simpa [sh] using congrFun h (i + n)

lemma extW {a b : Window R} (hn : a.n = b.n) (hx : a.x = b.x)
    (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; congr

variable [CommRing R]

def times (a b : Window R) : Window R :=
  ⟨a.n + b.n, a.x + sh a.n b.x, a.y + sh a.n b.y,
    a.z + sh a.n b.z + a.x * sh a.n b.y⟩

def neutral (R : Type) [CommRing R] : Window R := ⟨0,0,0,0⟩
def back (a : Window R) : Window R :=
  ⟨-a.n, -sh (-a.n) a.x, -sh (-a.n) a.y, sh (-a.n) (a.x * a.y - a.z)⟩

instance : Group (Window R) where
  mul := times
  one := neutral R
  inv := back
  one_mul a := by
    change times (neutral R) a = a
    apply extW
    · simp [times, neutral]
    all_goals funext i; simp [times, neutral, sh]
  mul_one a := by
    change times a (neutral R) = a
    apply extW
    · simp [times, neutral]
    all_goals funext i; simp [times, neutral, sh]
  inv_mul_cancel a := by
    change times (back a) a = neutral R
    apply extW
    · simp [times, back, neutral]
    all_goals funext i; simp [times, back, neutral, sh]
  mul_assoc a b c := by
    change times (times a b) c = times a (times b c)
    apply extW
    · simp [times, add_assoc]
    all_goals funext i; simp only [times, sh, Pi.add_apply, Pi.mul_apply, ← sub_sub]; ring

lemma peel {U D : Type} [Add D] [UniqueSums D] (f g : U → D)
    {s t : Finset U} (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ (u v : Finset U) (r l : D), u.Nonempty ∧ v.Nonempty ∧
    (∀ a, a ∈ u ↔ a ∈ s ∧ f a = r) ∧ (∀ b, b ∈ v ↔ b ∈ t ∧ g b = l) ∧
    (∀ a ∈ s, ∀ b ∈ t, f a + g b = r + l → a ∈ u ∧ b ∈ v) := by
  classical
  obtain ⟨r,hr,l,hl,h⟩ := UniqueSums.uniqueAdd_of_nonempty (hs.image f) (ht.image g)
  obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hr
  obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hl
  refine ⟨s.filter fun x => f x = r, t.filter fun x => g x = l, r,l,
    ⟨a,Finset.mem_filter.mpr ⟨ha,ha'⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,hb'⟩⟩,
    fun _ => Finset.mem_filter, fun _ => Finset.mem_filter, ?_⟩
  intro c hc d hd he
  obtain ⟨h1,h2⟩ := h (Finset.mem_image_of_mem f hc) (Finset.mem_image_of_mem g hd) he
  exact ⟨Finset.mem_filter.mpr ⟨hc,h1⟩,Finset.mem_filter.mpr ⟨hd,h2⟩⟩

lemma uniqueW : UniqueProds (Window ℤ) where
  uniqueMul_of_nonempty {s t} hs ht := by
    obtain ⟨u,v,n,m,hu,hv,us,vt,first⟩ := peel Window.n Window.n hs ht
    obtain ⟨j,k,r,l,hj,hk,ju,kv,second⟩ := peel (fun a : Window ℤ => (a.x,a.y))
      (fun b => (sh n b.x, sh n b.y)) hu hv
    obtain ⟨o,p,f,g,⟨a,ha⟩,⟨b,hb⟩,oj,pk,third⟩ := peel Window.z (fun b => sh n b.z) hj hk
    obtain ⟨aj,az⟩ := (oj a).mp ha
    obtain ⟨bk,bz⟩ := (pk b).mp hb
    obtain ⟨au,axy⟩ := (ju a).mp aj
    obtain ⟨bv,bxy⟩ := (kv b).mp bk
    obtain ⟨as',an⟩ := (us a).mp au
    obtain ⟨bt,bn⟩ := (vt b).mp bv
    refine ⟨a,as',b,bt,?_⟩
    intro c d cs dt he
    change times c d = times a b at he
    obtain ⟨cu,dv⟩ := first c cs d dt (by simpa only [times, an,bn] using congrArg Window.n he)
    have cn := ((us c).mp cu).2
    have dn := ((vt d).mp dv).2
    obtain ⟨cj,dk⟩ := second c cu d dv (by
      rw [← axy, ← bxy]
      apply Prod.ext
      · change c.x + sh n d.x = a.x + sh n b.x
        simpa only [times,an,cn] using congrArg Window.x he
      · change c.y + sh n d.y = a.y + sh n b.y
        simpa only [times,an,cn] using congrArg Window.y he)
    obtain ⟨cx,cy⟩ := Prod.mk.inj (((ju c).mp cj).2.trans axy.symm)
    obtain ⟨dx,dy⟩ := Prod.mk.inj (((kv d).mp dk).2.trans bxy.symm)
    obtain ⟨co,dp⟩ := third c cj d dk (by
      rw [← az, ← bz]
      suffices h : c.z + sh n d.z + a.x * sh n b.y = a.z + sh n b.z + a.x * sh n b.y from add_right_cancel h
      simpa only [times,an,cn,cx,dy] using congrArg Window.z he)
    exact ⟨extW (cn.trans an.symm) cx cy (((oj c).mp co).2.trans az.symm),
      extW (dn.trans bn.symm) (sh_inj n dx) (sh_inj n dy)
        (sh_inj n (((pk d).mp dp).2.trans bz.symm))⟩
end Window

end
end Trogus

/- In channel k the two lamps start k places apart. Conjugating the second
by the shift increments k. We add a channel at zero reduced modulo four,
where the commutator survives. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
namespace Window
variable (R : Type) [CommRing R]

def dot (k : ℤ) : ℤ → R := fun i => if i = k then 1 else 0

def east : Window R := ⟨0,dot R 0,0,0⟩
def north (k : ℤ) : Window R := ⟨0,0,dot R k,0⟩
def turn : Window R := ⟨1,0,0,0⟩

lemma twist (k : ℤ) :
    turn R * north R k * (turn R)⁻¹ = north R (k + 1) := by
  change times (times (turn R) (north R k)) (back (turn R)) = _
  apply extW
  · simp [times,turn,north,back]
  all_goals
    funext i
    simp [times,turn,north,back,sh,dot,sub_eq_iff_eq_add]

def center (f : ℤ → R) : Window R := ⟨0,0,0,f⟩

lemma swap (k : ℤ) :
    east R * north R k * (east R)⁻¹ * (north R k)⁻¹ =
      center R (dot R 0 * dot R k) := by
  change times (times (times (east R) (north R k)) (back (east R))) (back (north R k)) = _
  apply extW
  · simp [times,east,north,back,center]
  all_goals funext i; simp [times,east,north,back,sh,center]

lemma away (k : ℕ) :
    east R * north R (↑k + 1) * (east R)⁻¹ * (north R (↑k + 1))⁻¹ = 1 := by
  rw [swap]
  have h : dot R 0 * dot R (↑k + 1) = 0 := by
    funext i
    by_cases hi : i = 0
    · have hk : (0 : ℤ) ≠ ↑k + 1 := by omega
      simp [hi,dot,hk]
    · simp [hi,dot]
  rw [h]
  rfl

def chan (k : ℤ) : F →* Window R :=
  FreeGroup.lift (fun i : I => if i = 0 then east R else if i = 1 then north R k else turn R)

def shiftF : F →* F :=
  FreeGroup.lift (fun i : I => if i = 1 then X 2 * X 1 * (X 2)⁻¹ else X i)
def revF : F →* F :=
  FreeGroup.lift (fun i : I => if i = 1 then (X 2)⁻¹ * X 1 * X 2 else X i)

lemma shiftOnto : Function.Surjective shiftF := by
  have h : shiftF.comp revF = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    by_cases hi : i = 1
    · subst i
      simp [shiftF,revF,X, mul_assoc]
    · simp [shiftF,revF,hi,X]
  exact fun w => ⟨revF w,DFunLike.congr_fun h w⟩

lemma shiftChan (k : ℤ) (w : F) :
    chan R k (shiftF w) = chan R (k + 1) w := by
  have h : (chan R k).comp shiftF = chan R (k+1) := by
    apply FreeGroup.ext_hom
    intro i
    by_cases hi : i = 1
    · subst i
      simp [shiftF,chan,X,twist]
    · simp [shiftF,chan,X,hi]
  exact DFunLike.congr_fun h w

def reduce : Window ℤ →* Window R where
  toFun a := ⟨a.n, fun i => a.x i, fun i => a.y i, fun i => a.z i⟩
  map_one' := by
    change (⟨0, fun _ => ((0 : ℤ) : R), fun _ => ((0 : ℤ) : R),
      fun _ => ((0 : ℤ) : R)⟩ : Window R) = neutral R
    simp [neutral]
    rfl
  map_mul' a b := by
    apply extW
    · rfl
    all_goals
      funext i
      simp [show ∀ a b : Window ℤ, a * b = times a b from fun _ _ => rfl,
        show ∀ a b : Window R, a * b = times a b from fun _ _ => rfl, times, sh]

lemma redChan (k : ℤ) (w : F) : reduce R (chan ℤ k w) = chan R k w := by
  have h : (reduce R).comp (chan ℤ k) = chan R k := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, chan, FreeGroup.lift_apply_of]
    split_ifs <;> apply extW
    all_goals first | rfl | (funext j; simp [reduce,turn,east,north,dot])
  exact DFunLike.congr_fun h w

abbrev C4 := ZMod 4
def allPos : F →* (ℕ → Window ℤ) where
  toFun w k := chan ℤ (↑k+1) w
  map_one' := by funext k; exact map_one _
  map_mul' a b := by funext k; exact map_mul _ _ _

def extra : F →* ((ℕ → Window ℤ) × Window C4) := allPos.prod (chan C4 0)

abbrev P := allPos.rangeRestrict
abbrev Q := extra.rangeRestrict

lemma pq : P.ker ≤ (Q.comp shiftF).ker := by
  intro w hw
  have h : allPos w = 1 := congrArg Subtype.val (show P w = 1 from hw)
  have he (k : ℕ) : chan ℤ (↑k+1) w = 1 := congrFun h k
  change Q (shiftF w) = 1
  apply Subtype.ext
  change (allPos (shiftF w),chan C4 0 (shiftF w)) = (1,1)
  apply Prod.ext
  · funext k
    change chan ℤ (↑k+1) (shiftF w) = 1
    rw [shiftChan]
    simpa only [Nat.cast_add,Nat.cast_one] using he (k+1)
  · change chan C4 0 (shiftF w) = 1
    rw [shiftChan, ← redChan, ← Nat.cast_zero (R := ℤ), he 0, map_one]

lemma qp : Q.ker ≤ P.ker := by
  intro w hw
  have h : extra w = 1 := congrArg Subtype.val (show Q w = 1 from hw)
  exact Subtype.ext (congrArg Prod.fst h)

def commWord : F := X 0 * X 1 * (X 0)⁻¹ * (X 1)⁻¹

lemma wordEval (k : ℤ) : chan R k commWord =
    east R * north R k * (east R)⁻¹ * (north R k)⁻¹ := by
  simp [commWord,chan,X]

lemma evComm : extra commWord = (1, center C4 (dot C4 0 * dot C4 0)) := by
  apply Prod.ext
  · funext k
    change chan ℤ (↑k+1) commWord = 1
    rw [wordEval,away]
  · change chan C4 0 commWord = _
    rw [wordEval,swap]

lemma center_add (f g : ℤ → R) : center R f * center R g = center R (f+g) := by
  change times (center R f) (center R g) = _
  apply extW
  · simp [times,center]
  all_goals funext i; simp [times,center,sh]

lemma four : Q commWord ^ 4 = 1 := by
  apply Subtype.ext
  change extra commWord ^ 4 = 1
  change extra commWord ^ (2 + 2) = 1
  rw [evComm, pow_add,pow_two,Prod.mk_mul_mk,
      Prod.mk_mul_mk,one_mul,one_mul,center_add,center_add]
  have h : ∀ x : C4, x + x + (x + x) = 0 := by decide
  have hh (f : ℤ → C4) : f + f + (f + f) = 0 := funext fun i => h (f i)
  rw [hh]
  rfl

lemma two : Q commWord ^ 2 ≠ 1 := by
  intro h
  have he : extra commWord ^ 2 = 1 := congrArg Subtype.val h
  rw [evComm, pow_two, Prod.mk_mul_mk, center_add] at he
  have h0 := congrArg (fun a : (ℕ → Window ℤ) × Window C4 => a.2.z 0) he
  change (dot C4 0 0 * dot C4 0 0 + dot C4 0 0 * dot C4 0 0 : C4) = 0 at h0
  exact (by decide : (1 + 1 : C4) ≠ 0) (by simpa [dot] using h0)

end Window

end
end Trogus

/- Pass from the channel maps to the two epimorphisms of lamp groups. -/
namespace Trogus
open OMA.S_mo_237908
noncomputable section
lemma induced {A B : Type} [Group A] [Group B] {p : F →* A} {q : F →* B}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (d : F →* F) (hd : Function.Surjective d) (h : p.ker ≤ (q.comp d).ker) :
    ∃ f : Lamp p →* Lamp q, Function.Surjective f := by
  let f := p.liftOfSurjective hp ⟨q.comp d, h⟩
  have he (w : F) : f (p w) = q (d w) :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨q.comp d,h⟩ w
  exact ⟨_, Lamp.onto hq d hd f he⟩

open Window in
theorem construct : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Group.FG G ∧ Group.FG H ∧
      (∃ φ : G →* H, Function.Surjective φ) ∧ (∃ ψ : H →* G, Function.Surjective ψ) ∧
      ¬ GeneratingBijective G H := by
  let _ := uniqueW
  let _ : UniqueProds allPos.range :=
    UniqueProds.of_injective_mulHom allPos.range.subtype.toMulHom
      Subtype.val_injective inferInstance
  have hp : Function.Surjective P := allPos.rangeRestrict_surjective
  have hq : Function.Surjective Q := extra.rangeRestrict_surjective
  exact ⟨Lamp P,Lamp Q,inferInstance,inferInstance,Lamp.fg hp,Lamp.fg hq,
    induced hp hq shiftF shiftOnto pq, induced hq hp (MonoidHom.id F) (fun x => ⟨x,rfl⟩) qp,
    obstruct hp hq (Q commWord) four two⟩

end
end Trogus

theorem OMA.solution : type_of% @OMA.S_mo_237908.main := by
  exact Trogus.construct

