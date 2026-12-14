import OMAReductions.R_mo_223642_R1

/-! Moved rotation cycles in Perles's problem. A permutation can be restricted to
an invariant part of its moved support. If no proper face joins that part to the
remaining moved vertices, the restricted permutation still preserves every face.
It fixes the star of any moved vertex in the other part. Flag rigidity therefore
forces the moved cycles to be joined by cofacial incidences. Opposite cycles do
not share a proper face, so a moved cycle needs a second pair of prime cycles.
Credit to @UlteriorAI for the reversed odd rotation and paired-cycle reduction. -/

namespace OrbitFaces
open Set
open scoped Classical

theorem cannot_split {V : Type*} (F : Set V → Prop) (c : Equiv.Perm V)
    (aut : ∀ s, F s ↔ F (c '' s))
    (rigid : ∀ q : Equiv.Perm V, (∀ s, F s ↔ F (q '' s)) →
      (∃ w, ∀ s, F s → s≠univ → w∈s → ∀ x∈s,q x=x) → q=1)
    (U : Set V) (stable : ∀ x, c x∈U ↔ x∈U)
    (occupied : ∃ u∈U,c u≠u) (other : ∃ w∉U,c w≠w) :
    ∃ s, F s ∧ s≠univ ∧ ∃ x∈s, x∈U ∧ c x≠x ∧ ∃ y∈s,y∉U ∧ c y≠y := by
  classical
  by_contra absent
  obtain ⟨u,uu,move⟩ := occupied
  obtain ⟨w,wu,wm⟩ := other
  have invstable (x : V) : c.symm x∈U ↔ x∈U := by simpa using (stable (c.symm x)).symm
  let q : Equiv.Perm V := {
    toFun := fun x => if x∈U then c x else x
    invFun := fun x => if x∈U then c.symm x else x
    left_inv := fun x => by by_cases h : x∈U <;> simp [h,(stable x).mpr]
    right_inv := fun x => by by_cases h : x∈U <;> simp [h,(invstable x).mpr] }
  have forward (g b : Equiv.Perm V) (patch : ∀ x,g x=if x∈U then b x else x)
      (fixed : ∀ x,c x=x → b x=x) (pres : ∀ s, F s → F (b '' s)) (s : Set V) (fs : F s) :
      F (g '' s) := by
    by_cases full : s=univ
    · simpa [full] using fs
    by_cases yes : ∃ x∈s,x∈U ∧ c x≠x
    · obtain ⟨x,xs,xu,xm⟩ := yes
      have eq : g '' s=b '' s := Set.image_congr (fun z hz => by
        rw [patch];split
        next => rfl
        next no =>
          apply (fixed z _).symm
          by_contra m
          exact absent ⟨s,fs,full,x,xs,xu,xm,z,hz,no,m⟩)
      exact eq.symm ▸ pres s fs
    · have eq : g '' s=id '' s := Set.image_congr (fun z hz => by
        rw [patch];split
        next zu => exact fixed z (by by_contra m;exact yes ⟨z,hz,zu,m⟩)
        next => rfl)
      simpa only [eq,image_id] using fs
  have qa (s : Set V) : F s ↔ F (q '' s) := by
    constructor
    · exact forward q c (fun _ => rfl) (fun _ h => h) (fun t => (aut t).mp) s
    · intro h
      have f : ∀ t, F t → F (c.symm '' t) := fun t ht => (aut _).mpr (by simpa using ht)
      have back := forward q.symm c.symm (fun _ => rfl) (fun z hz => c.symm_apply_eq.mpr hz.symm)
        f (q '' s) h
      simpa using back
  have eq := rigid q qa ⟨w,by
    intro s fs proper ws x xs
    change (if x∈U then c x else x)=x
    split
    next xu =>
      by_contra m
      exact absent ⟨s,fs,proper,x,xs,xu,m,w,ws,wu,wm⟩
    next => rfl⟩
  have fix : q u=u := eq ▸ rfl
  change (if u∈U then c u else u)=u at fix
  exact move (by simpa [uu] using fix)

theorem four_cycles {V : Type*} [Finite V] (F : Set V → Prop) (a c : Equiv.Perm V)
    (aa : a*a=1) (rev : a*c*a=c⁻¹) (prime : (orderOf c).Prime)
    (aut : ∀ s,F s ↔ F (c '' s))
    (rigid : ∀ q : Equiv.Perm V, (∀ s, F s ↔ F (q '' s)) →
      (∃ w, ∀ s, F s → s≠univ → w∈s → ∀ x∈s,q x=x) → q=1)
    (opposite : ∀ s,F s → s.Nonempty → s≠univ → ∀ k : ℕ,Disjoint s ((c^k*a) '' s)) :
    4*orderOf c ≤ Nat.card {x : V // c x≠x} := by
  classical
  have inv : a⁻¹=a := inv_eq_of_mul_eq_one_left aa
  have invol (v : V) : a (a v)=v := Equiv.congr_fun aa v
  have conm : c*a=a*c⁻¹ := by rw [←rev,←mul_assoc,←mul_assoc,aa,one_mul]
  have reflmove {v : V} (h : c v≠v) : c (a v)≠a v := by
    intro eq
    have e : c (a v)=a (c.symm v) := Equiv.congr_fun conm v
    exact h (c.symm_apply_eq.mp (a.injective (e.symm.trans eq))).symm
  have reflects (x y : V) (sc : c.SameCycle x y) : c.SameCycle (a x) (a y) := by
    have sc' := sc.conj (g := a)
    rwa [inv,rev,Equiv.Perm.sameCycle_inv] at sc'
  have nz : c≠1 := fun e => prime.ne_one (e ▸ orderOf_one)
  have facet (v : V) : ∃ s,F s ∧ s≠univ ∧ v∈s := by
    by_contra absent
    exact nz (rigid c aut ⟨v,fun s fs proper hv => (absent ⟨s,fs,proper,hv⟩).elim⟩)
  have separate {s : Set V} (fs : F s) (proper : s≠univ) {v u : V} (hv : v∈s) (hu : u∈s) :
      ¬c.SameCycle (a v) u := by
    intro cy
    obtain ⟨k,_,eq⟩ := cy.exists_pow_eq'
    exact Set.disjoint_left.mp (opposite s fs ⟨v,hv⟩ proper k) hu ⟨v,hv,eq⟩
  have different (v : V) : ¬c.SameCycle (a v) v := by
    obtain ⟨s,fs,proper,vs⟩ := facet v
    exact separate fs proper vs vs
  have exists_moved : ∃ v,c v≠v := by
    by_contra! fix
    exact nz (Equiv.ext fix)
  obtain ⟨v,mv⟩ := exists_moved
  let U := {z : V | c.SameCycle v z}
  obtain ⟨s,fs,proper,x,xs,vx,mx,y,ys,vy,my⟩ := cannot_split F c aut rigid U
    (fun z => Equiv.Perm.sameCycle_apply_right) ⟨v,Equiv.Perm.SameCycle.rfl,mv⟩
    ⟨a v,fun h => different v h.symm,reflmove mv⟩
  have xy : ¬c.SameCycle x y := fun h => vy (vx.trans h)
  have ax_y : ¬c.SameCycle (a x) y := separate fs proper xs ys
  have x_ay : ¬c.SameCycle x (a y) := fun h => separate fs proper ys xs h.symm
  have ax_ay : ¬c.SameCycle (a x) (a y) := fun h => xy (by simpa only [invol] using reflects _ _ h)
  let root : Fin 4 → V := ![x,a x,y,a y]
  have moved (i : Fin 4) : c (root i) ≠ root i := by
    fin_cases i <;> first | exact mx | exact my | exact reflmove mx | exact reflmove my
  have roots {i j : Fin 4} (eq : c.SameCycle (root i) (root j)) : i=j := by
    by_contra ne
    fin_cases i <;> fin_cases j <;> first
      | exact ne rfl
      | exact different x eq
      | exact different x eq.symm
      | exact different y eq
      | exact different y eq.symm
      | exact xy eq
      | exact xy eq.symm
      | exact ax_y eq
      | exact ax_y eq.symm
      | exact x_ay eq
      | exact x_ay eq.symm
      | exact ax_ay eq
      | exact ax_ay eq.symm
  have cy (z : V) (i : ℕ) : c.SameCycle z ((c^i) z) :=
    Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  let e (ij : Fin 4 × Fin (orderOf c)) : {z : V // c z≠z} :=
    ⟨(c^ij.2.val) (root ij.1),fun fix => moved _ ((cy _ _).apply_eq_self_iff.mpr fix)⟩
  have inject : Function.Injective e := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    have same := congrArg Subtype.val eq
    change (c^k.val) (root i)=(c^l.val) (root j) at same
    have ij := roots ((cy (root i) k.val).trans (same ▸ (cy (root j) l.val).symm))
    subst j
    have per : MulAction.period c (root i)=orderOf c :=
      ((Nat.dvd_prime prime).mp (MulAction.period_dvd_orderOf c (root i))).resolve_left
        (fun h => moved i (MulAction.period_eq_one_iff.mp h))
    rw [MulAction.period_eq_minimalPeriod] at per
    have kl : k.val=l.val := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := fun z : V => c • z) (x := root i) (by rw [per];exact k.isLt) (by rw [per];exact l.isLt)).mp (by
        simp only [smul_iterate_apply]
        exact same)
    exact Prod.ext rfl (Fin.ext kl)
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective e inject

end OrbitFaces

namespace OMA.R_mo_223642_R1_H2_R1
open Set OMA.S_mo_223642 OrbitFaces

/-- Rigidity at a vertex star: an automorphism fixing the vertices of each proper
incident face pointwise fixes the whole polytope. -/
def H1 : Prop :=
  ∀ (d : ℕ) (P : Set (Space d)),
    (∃ S : Finset (Space d), S.Nonempty ∧ P=convexHull ℝ (S : Set (Space d))) →
    ∀ q : Equiv.Perm (P.extremePoints ℝ),
    (∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (q '' s)) →
    (∃ w, ∀ s, IsFaceVertexSet P s → s≠univ → w∈s → ∀ x∈s,q x=x) → q=1

/-- Global separation for large moved support. In the graph on moved vertices
join two vertices in a rotation cycle or on a common proper exposed face. Show
that some moved vertex cannot be connected to its opposite by these steps. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : Set (Space d)),
    (∃ S : Finset (Space d), S.Nonempty ∧ P=convexHull ℝ (S : Set (Space d))) →
    (∀ x∈P,-x∈P) → ∀ a c : Equiv.Perm (P.extremePoints ℝ),
    (∀ v,(a v).val = -v.val) →
    (∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (c '' s)) →
    (orderOf c).Prime → 2<orderOf c → a*c*a=c⁻¹ →
    (∀ s, IsFaceVertexSet P s → s.Nonempty → s≠univ → ∀ k : ℕ, Disjoint s ((c^k*a) '' s)) →
    4*orderOf c ≤ Nat.card {x : P.extremePoints ℝ // c x≠x} →
    let step (x y : P.extremePoints ℝ) := c x≠x ∧ c y≠y ∧
      (c.SameCycle x y ∨ ∃ s, IsFaceVertexSet P s ∧ s≠univ ∧ x∈s ∧ y∈s)
    ∃ v, c v≠v ∧ ¬Relation.ReflTransGen step v (a v)

theorem main : H1 → H2 → OMA.R_mo_223642_R1.H2 := by
  classical
  intro stars cut d P poly sym a c ha hc prime hp _ rev free
  have fin : (P.extremePoints ℝ).Finite := by
    obtain ⟨S,_,rfl⟩ := poly
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  letI : Finite (P.extremePoints ℝ) := fin.to_subtype
  have aa : a*a=1 := by
    ext x : 1
    apply Subtype.ext
    change (a (a x)).val=x.val
    rw [ha,ha,neg_neg]
  have four := four_cycles (IsFaceVertexSet P) a c aa rev prime hc (stars d P poly) free
  let step (x y : P.extremePoints ℝ) := c x≠x ∧ c y≠y ∧
    (c.SameCycle x y ∨ ∃ s, IsFaceVertexSet P s ∧ s≠univ ∧ x∈s ∧ y∈s)
  obtain ⟨v,mv,separate⟩ := cut d P poly sym a c ha hc prime hp rev free four
  change ¬Relation.ReflTransGen step v (a v) at separate
  let U := {x | Relation.ReflTransGen step v x}
  have stable (x) : c x∈U ↔ x∈U := by
    by_cases fix : c x=x
    · rw [fix]
    have moved : c (c x)≠c x := fun eq => fix (c.injective eq)
    have cyc : c.SameCycle x (c x) := Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    exact ⟨fun h => h.tail ⟨moved,fix,Or.inl cyc.symm⟩,fun h => h.tail ⟨fix,moved,Or.inl cyc⟩⟩
  have moved : c (a v)≠a v := by
    intro fix
    have e : a (c (a v))=c.symm v := Equiv.congr_fun rev v
    rw [fix,show a (a v)=v from Equiv.congr_fun aa v] at e
    exact mv (c.apply_eq_iff_eq_symm_apply.mpr e)
  obtain ⟨s,fs,proper,x,xs,xu,xm,y,ys,yu,ym⟩ := cannot_split (IsFaceVertexSet P) c hc
    (stars d P poly) U stable ⟨v,Relation.ReflTransGen.refl,mv⟩ ⟨a v,separate,moved⟩
  exact yu (xu.tail ⟨xm,ym,Or.inr ⟨s,fs,proper,xs,ys⟩⟩)
end OMA.R_mo_223642_R1_H2_R1
