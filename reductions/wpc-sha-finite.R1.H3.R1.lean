import OMAReductions.R_wpc_sha_finite_R1

namespace OMA.R_wpc_sha_finite_R1_H3_R1
open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1

/-- Finiteness of the subgroup killed by one prime, as supplied by finite Selmer descent. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {x : TateShafarevichClasses E // ∃ c : LocalCocycles E,
      Quot.mk _ c = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p • c.val g = galoisAction E g P - P}

/-- A nontrivial class killed by p has a finite upper bound on its p-division depth. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∀ p : ℕ, p.Prime → ∀ c : LocalCocycles E,
      (∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g, p • c.val g = galoisAction E g P - P) →
      (¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g, c.val g = galoisAction E g P - P) →
      ∃ j : ℕ, ∀ d : LocalCocycles E, ¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p^j • d.val g = c.val g + (galoisAction E g P - P)


section Algebra
variable {A : Type*} [AddCommGroup A] {p : ℕ}

theorem level_finite (finite : {x : A | p • x = 0}.Finite) (k : ℕ) :
    {x : A | p^k • x = 0}.Finite := by
  classical
  have fiber (y : A) : {x : A | p • x = y}.Finite := by
    by_cases h : ∃ x : A,p • x = y
    · obtain ⟨b,hb⟩ := h
      have same : {x : A | p • x = y} ⊆ (fun z : A => z+b) '' {z | p • z = 0} := by
        intro x hx
        exact ⟨x-b,by change p • (x-b)=0; rw [nsmul_sub,hb]; exact sub_eq_zero.mpr hx,sub_add_cancel x b⟩
      exact (finite.image _).subset same
    · have eq : {x : A | p • x = y} = ∅ := by ext x; simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]; exact fun h' => h ⟨x,h'⟩
      rw [eq]; exact Set.finite_empty
  induction k with
  | zero => simpa using (Set.finite_singleton (0:A))
  | succ k ih =>
    have h := ih.preimage' (f:=fun x : A => p • x) (fun y _ => fiber y)
    simpa [Set.preimage_ofPred_eq,pow_succ,mul_smul] using h

theorem finite_primary_of_bounded_lifts (finite : {x : A | p • x = 0}.Finite)
    (depth : ∀ y : A, p • y = 0 → y ≠ 0 → ∃ k : ℕ, ∀ z : A,p^k • z ≠ y) :
    Finite (AddCommGroup.primaryComponent A p) := by
  classical
  let R := {y : A | p • y = 0 ∧ y ≠ 0}
  have small : R.Finite := finite.subset (fun _ h => h.1)
  let bound (y : A) := if h : y∈R then (depth y h.1 h.2).choose else 0
  let H := small.toFinset.sup bound
  have step (x : A) (hx : p • (p^H • x) = 0) : p^H • x = 0 := by
    by_contra ny
    let y := p^H • x
    have hy : y∈R := ⟨hx,ny⟩
    have le : bound y ≤ H := Finset.le_sup (f:=bound) (small.mem_toFinset.mpr hy)
    have no : ∀ z : A, p^(bound y) • z ≠ y := by
      simpa [bound,hy] using (depth y hy.1 hy.2).choose_spec
    apply no (p^(H-bound y) • x)
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le le]
  have kills (k : ℕ) (x : A) (hx : p^k • x = 0) : p^H • x = 0 := by
    induction k generalizing x with
    | zero => simp only [pow_zero,one_smul] at hx; simp [hx]
    | succ k ih =>
      apply step
      rw [←mul_smul,Nat.mul_comm p, mul_smul]
      apply ih (p • x)
      simpa [pow_succ,mul_smul] using hx
  letI : Finite {x : A | p^H • x = 0} := (level_finite finite H).to_subtype
  apply Finite.of_injective (fun x : AddCommGroup.primaryComponent A p =>
    (⟨x.val,by obtain ⟨k,h⟩ := x.property; exact kills k x.val h⟩ : {x : A | p^H • x = 0}))
  intro x y h
  exact Subtype.ext (congrArg (fun t : {x : A | p^H • x = 0} => t.val) h)


end Algebra

/-- Strengthening of the parent reduction's quotient presentation to nonzero fibers. -/
lemma presentation_with_lifts (E : WeierstrassCurve ℚ) :
    ∃ (A : Type) (_ : AddCommGroup A) (e : TateShafarevichClasses E ≃ A),
      (∀ (n : ℕ) (c : LocalCocycles E), n • e (Quot.mk _ c) = 0 ↔
        ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, n • c.val g = galoisAction E g P - P) ∧
      (∀ (n : ℕ) (c d : LocalCocycles E), n • e (Quot.mk _ c) = e (Quot.mk _ d) ↔
        ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, n • c.val g = d.val g + (galoisAction E g P - P)) := by
  classical
  obtain ⟨L, hL⟩ := cocycle_subgroup E
  let δ : CurvePoints E (AlgebraicClosure ℚ) →+ Cochain E :=
    { toFun := fun P g => galoisAction E g P - P
      map_zero' := by ext g; simp [galoisAction]
      map_add' := by intro x y; funext g; simp only [act_add, Pi.add_apply]; abel }
  let D := δ.range.comap L.subtype
  let A := L ⧸ D
  let rep (c : LocalCocycles E) : L := ⟨c.val, by change c.val ∈ (L : Set (Cochain E)); rw [hL]; exact ⟨c, rfl⟩⟩
  let mk := QuotientAddGroup.mk' D
  have rel (c d : LocalCocycles E) :
      mk (rep c) = mk (rep d) ↔ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, d.val g = c.val g + (galoisAction E g P - P) := by
    rw [eq_comm]
    change (QuotientAddGroup.mk (rep d) : A) = QuotientAddGroup.mk (rep c) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change (∃ P, δ P = d.val - c.val) ↔ _
    constructor
    · rintro ⟨P, hP⟩
      exact ⟨P, fun g => by have h := congrFun hP g; change galoisAction E g P - P = d.val g - c.val g at h; rw [h]; abel⟩
    · rintro ⟨P, hP⟩
      refine ⟨P, funext fun g => ?_⟩
      change galoisAction E g P - P = d.val g - c.val g
      rw [hP]; abel
  let q : TateShafarevichClasses E → A :=
    Quot.lift (fun c => mk (rep c)) fun c d h => (rel c d).2 h
  have inj : Function.Injective q := by
    intro x y
    induction x using Quot.ind with | _ c => induction y using Quot.ind with
      | _ d => exact fun h => Quot.sound ((rel c d).1 h)
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective D x
    obtain ⟨c, hc⟩ : r.val ∈ Set.range (fun c : LocalCocycles E => c.val) := hL ▸ r.property
    exact ⟨Quot.mk _ c, congrArg mk (Subtype.ext hc)⟩
  refine ⟨A, inferInstance, Equiv.ofBijective q ⟨inj,sur⟩, ?_, ?_⟩
  · intro n c
    change n • mk (rep c) = 0 ↔ _
    rw [← map_nsmul]
    change (QuotientAddGroup.mk (n • rep c) : A) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    change (∃ P, δ P = n • c.val) ↔ _
    exact ⟨fun ⟨P, hP⟩ => ⟨P, fun g => (congrFun hP g).symm⟩,
      fun ⟨P, hP⟩ => ⟨P, funext fun g => (hP g).symm⟩⟩
  · intro n c d
    change n • mk (rep c) = mk (rep d) ↔ _
    rw [←map_nsmul]
    change (QuotientAddGroup.mk (n • rep c) : A) = QuotientAddGroup.mk (rep d) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change (∃ P, δ P = n • c.val - d.val) ↔ _
    constructor
    · rintro ⟨P,hP⟩
      refine ⟨P,fun g => ?_⟩
      have point := congrFun hP g
      change galoisAction E g P - P = n • c.val g - d.val g at point
      rw [point]
      abel
    · rintro ⟨P,hP⟩
      refine ⟨P,funext fun g => ?_⟩
      change galoisAction E g P - P = n • c.val g - d.val g
      rw [hP]; abel

theorem main : H1 → H2 → OMA.R_wpc_sha_finite_R1.H3 := by
  intro fixed depth E ell N hN f hf zero deriv p hp
  obtain ⟨A,instA,e,hkill,hlift⟩ := presentation_with_lifts E
  let T := {x : TateShafarevichClasses E // ∃ c : LocalCocycles E,
    Quot.mk _ c = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
      ∀ g, p • c.val g = galoisAction E g P - P}
  letI : Finite T := fixed E p hp
  have roots : {x : A | p • x = 0}.Finite := by
    let lift (x : T) : {x : A | p • x = 0} :=
      ⟨e x.val,by obtain ⟨c,hc,h⟩ := x.property; rw [←hc]; exact (hkill p c).mpr h⟩
    apply Set.finite_coe_iff.mp
    apply Finite.of_surjective lift
    intro v
    obtain ⟨c,hc⟩ := Quot.exists_rep (e.symm v.val)
    have eq : e (Quot.mk _ c) = v.val := hc ▸ e.apply_symm_apply v.val
    refine ⟨⟨Quot.mk _ c,c,rfl,(hkill p c).mp (eq ▸ v.property)⟩,Subtype.ext eq⟩
  have sep (y : A) (hy : p • y = 0) (hn : y ≠ 0) :
      ∃ j : ℕ, ∀ z : A,p^j • z ≠ y := by
    obtain ⟨c,hc⟩ := Quot.exists_rep (e.symm y)
    have eq : e (Quot.mk _ c) = y := hc ▸ e.apply_symm_apply y
    have nt : ¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g,
        c.val g = galoisAction E g P - P := by
      intro h
      have z := (hkill 1 c).mpr (by simpa using h)
      exact hn (by simpa [eq] using z)
    obtain ⟨j,no⟩ := depth E N f hf zero deriv p hp c ((hkill p c).mp (eq ▸ hy)) nt
    refine ⟨j,fun z hz => ?_⟩
    obtain ⟨d,hd⟩ := Quot.exists_rep (e.symm z)
    have dz : e (Quot.mk _ d) = z := hd ▸ e.apply_symm_apply z
    exact no d ((hlift (p^j) d c).mp (by simpa [dz,eq] using hz))
  letI := finite_primary_of_bounded_lifts roots sep
  apply Finite.of_injective (fun x => (⟨e x.val,by
    obtain ⟨j,c,hc,h⟩ := x.property
    exact ⟨j,hc ▸ (hkill (p^j) c).mpr h⟩⟩ : AddCommGroup.primaryComponent A p))
  intro x y h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))
end OMA.R_wpc_sha_finite_R1_H3_R1
