import OMAStatements.S_mo_161149

-- Credit: @bigdegenenergy
namespace OMA.R_mo_161149_R1

open OMA.S_mo_161149

/-- A single finite quotient refines each open neighborhood in the inverse limit. -/
def H1 : Prop :=
  ∀ (k : Khat) (U : Set Khat), IsOpen U → k ∈ U →
    ∃ N : FiniteIndexNormalAddSubgroup V,
      ∀ t : Khat, proj N t = proj N k → t ∈ U

/-- The alternating part of the displayed pairing survives every finite quotient kernel. -/
def H2 : Prop :=
  ∀ N : FiniteIndexNormalAddSubgroup V,
    ∃ x ∈ N.toAddSubgroup, ∃ y ∈ N.toAddSubgroup, c0 x y ≠ c0 y x

/-- Degree-two cohomology of the elementary abelian group has biadditive representatives. -/
def H3 : Prop :=
  ∀ c : V → V → ZMod 2, Cocycle2 (fun _ a => a) c →
    ∃ (β : V →+ (V →+ ZMod 2)) (b : V → ZMod 2),
      ∀ x y, c x y = β x y + (b y - b (x + y) + b x)

/-- The explicit evaluation characters account for all discrete additive characters. -/
def H4 : Prop :=
  ∀ f : V →+ ZMod 2, ∃ s : ℕ → ZMod 2, ∀ x, evalS s (iota x) = f x

lemma proj_iota (N : FiniteIndexNormalAddSubgroup V) (x : V) :
    proj N (iota x) = QuotientAddGroup.mk' N.toAddSubgroup x := rfl

private lemma proj_continuous (N : FiniteIndexNormalAddSubgroup V) : Continuous (proj N) :=
  (continuous_apply N).comp continuous_subtype_val

private lemma eval_continuous (s : ℕ → ZMod 2) : Continuous (evalS s) := by
  exact (continuous_of_discreteTopology (f := QuotientAddGroup.lift (NS s).toAddSubgroup
    (phiOf s) (fun _ hx => hx))).comp (proj_continuous (NS s))

private lemma c0_add_left (x y z : V) : c0 (x + y) z = c0 x z + c0 y z := by
  exact map_add (phiOf fun i => if Even i then z (i + 1) else 0) x y

private lemma c0_add_right (x y z : V) : c0 x (y + z) = c0 x y + c0 x z := by
  unfold c0 Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Even i <;> simp [h, Finsupp.add_apply, mul_add]

private lemma cocycle_c0 : Cocycle2 (fun _ a => a) c0 := by
  intro x y z
  dsimp only
  rw [c0_add_left, c0_add_right]
  abel

private lemma density (h : H1) : DenseRange iota := by
  intro k
  rw [mem_closure_iff]
  intro U hU hk
  obtain ⟨N, hN⟩ := h k U hU hk
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective N.toAddSubgroup (proj N k)
  exact ⟨iota x, hN _ ((proj_iota N x).trans hx), ⟨x, rfl⟩⟩

private lemma affine_continuous (f : Khat → ZMod 2) (hf : f ∈ Aprime) :
    Continuous f ∧ ∀ x y, f (x + y) = f x + f y - f 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with hf | hf
    · rw [Set.mem_singleton_iff] at hf
      subst f
      exact ⟨continuous_const, fun _ _ => by abel⟩
    · obtain ⟨s, rfl⟩ := hf
      exact ⟨eval_continuous s, fun x y => by simp⟩
  | zero => exact ⟨continuous_const, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, fun x y => ?_⟩
    simp only [Pi.add_apply, hf.2, hg.2]
    abel
  | smul a f _ hf =>
    refine ⟨continuous_const.mul hf.1, fun x y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf.2, mul_sub, mul_add]

private lemma open_stabilizer (f : ↥Aprime) : IsOpen {k | rhoAprime k f = f} := by
  obtain ⟨hc, ha⟩ := affine_continuous f.1 f.2
  have hs : {k | rhoAprime k f = f} = f.1 ⁻¹' {f.1 0} := by
    ext k
    change rhoAprime k f = f ↔ f.1 k = f.1 0
    constructor
    · intro h
      have := congrArg (fun g : ↥Aprime => g.1 0) h
      simpa [rhoAprime] using this
    · intro h
      apply Subtype.ext
      funext t
      change f.1 (t + k) = f.1 t
      rw [ha, h, add_sub_cancel_right]
  rw [hs]
  exact (isOpen_discrete _).preimage hc

private lemma obstruction_finite (h₁ : H1) (h₂ : H2)
    (B : Type) [AddCommGroup B] [Finite B] (ρ : Khat → B → B)
    (hρ : IsFinCont B ρ) (i : ZMod 2 →+ B) (hi : Function.Injective i) :
    ¬ Coboundary2 (fun x b => ρ (iota x) b) (fun x y => i (c0 x y)) := by
  let U : Set Khat := ⋂ b : B, {k | ρ k b = b}
  have hU : IsOpen U := isOpen_iInter_of_finite hρ.2.2.2
  have h0 : (0 : Khat) ∈ U := Set.mem_iInter.mpr hρ.1
  obtain ⟨N, hN⟩ := h₁ 0 U hU h0
  obtain ⟨x, hx, y, hy, hn⟩ := h₂ N
  have hfix (t : V) (ht : t ∈ N.toAddSubgroup) (b : B) : ρ (iota t) b = b := by
    exact Set.mem_iInter.mp (hN (iota t) (by
      rw [proj_iota, map_zero]
      exact (QuotientAddGroup.eq_zero_iff t).mpr ht)) b
  rintro ⟨b, hb⟩
  dsimp only at hb
  apply hn (hi ?_)
  rw [hb x y, hb y x, hfix x hx, hfix y hy, add_comm x y]
  abel

private lemma obstruction_continuous (h₁ : H1) (h₂ : H2) (z : Khat → Khat → ZMod 2)
    (hz : Continuous (fun p : Khat × Khat => z p.1 p.2)) :
    ¬ Coboundary2 (fun _ a => a) (fun x y => c0 x y - z (iota x) (iota y)) := by
  let U : Set (Khat × Khat) := (fun p => z p.1 p.2) ⁻¹' {z 0 0}
  have hU : IsOpen U := (isOpen_discrete _).preimage hz
  obtain ⟨P, Q, hP, hQ, h0P, h0Q, hpq⟩ := isOpen_prod_iff.mp hU 0 0 rfl
  obtain ⟨N, hN⟩ := h₁ 0 (P ∩ Q) (hP.inter hQ) ⟨h0P, h0Q⟩
  obtain ⟨x, hx, y, hy, hn⟩ := h₂ N
  have hm (t : V) (ht : t ∈ N.toAddSubgroup) : iota t ∈ P ∩ Q := by
    apply hN
    rw [proj_iota, map_zero]
    exact (QuotientAddGroup.eq_zero_iff t).mpr ht
  have hxy : (iota x, iota y) ∈ U := hpq ⟨(hm x hx).1, (hm y hy).2⟩
  have hyx : (iota y, iota x) ∈ U := hpq ⟨(hm y hy).1, (hm x hx).2⟩
  change z (iota x) (iota y) = z 0 0 at hxy
  change z (iota y) (iota x) = z 0 0 at hyx
  rintro ⟨b, hb⟩
  dsimp only at hb
  have he : c0 x y - z (iota x) (iota y) = c0 y x - z (iota y) (iota x) := by
    rw [hb x y, hb y x, add_comm x y]
    abel
  rw [hxy, hyx] at he
  apply hn
  linear_combination he

private lemma eval_mem (s : ℕ → ZMod 2) : (evalS s : Khat → ZMod 2) ∈ Aprime :=
  Submodule.subset_span (Set.mem_union_right _ ⟨s, rfl⟩)

private lemma kill_one (h₄ : H4) (φ : V → ZMod 2) (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
    ∃ f : ↥Aprime, ∀ x, rhoAprime (iota x) f = f + iA (φ x) := by
  let f : V →+ ZMod 2 :=
    { toFun := φ
      map_zero' := by have he := hφ 0 0; simpa using he.symm
      map_add' := hφ }
  obtain ⟨s, hs⟩ := h₄ f
  refine ⟨⟨evalS s, eval_mem s⟩, fun x => Subtype.ext (funext fun t => ?_)⟩
  change evalS s (t + iota x) = evalS s t + φ x
  rw [map_add, hs]
  rfl

private lemma kill_two (h₁ : H1) (h₃ : H3) (h₄ : H4) (c : V → V → ZMod 2)
    (hc : Cocycle2 (fun _ a => a) c) :
    Coboundary2 (fun x f => rhoAprime (iota x) f) (fun x y => iA (c x y)) := by
  obtain ⟨β, b, hb⟩ := h₃ c hc
  let L (y : V) : V →+ ZMod 2 :=
    { toFun := fun x => β x y
      map_zero' := by simp
      map_add' := fun x x' => by simp }
  choose s hs using fun y => h₄ (L y)
  let F (y : V) : ↥Aprime := ⟨evalS (s y), eval_mem _⟩
  have hF (x y : V) : F (x + y) = F x + F y := by
    apply Subtype.ext
    apply (density h₁).equalizer (eval_continuous (s (x + y)))
      ((eval_continuous (s x)).add (eval_continuous (s y)))
    funext t
    change evalS (s (x + y)) (iota t) = evalS (s x) (iota t) + evalS (s y) (iota t)
    simp only [hs, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add]
  refine ⟨fun y => F y + iA (b y), fun x y => Subtype.ext (funext fun t => ?_)⟩
  change c x y = (evalS (s y) (t + iota x) + b y) -
    ((F (x + y)).1 t + b (x + y)) + (evalS (s x) t + b x)
  rw [hF, map_add, hs, hb]
  change β x y + (b y - b (x + y) + b x) =
    (evalS (s y) t + β x y + b y) - (evalS (s x) t + evalS (s y) t + b (x + y)) +
      (evalS (s x) t + b x)
  abel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_161149.main := by
  intro h₁ h₂ h₃ h₄
  exact ⟨density h₁, open_stabilizer, cocycle_c0,
    fun B _ _ ρ hρ i hi _ => obstruction_finite h₁ h₂ B ρ hρ i hi,
    fun z hz _ => obstruction_continuous h₁ h₂ z hz,
    kill_one h₄, kill_two h₁ h₃ h₄⟩

end OMA.R_mo_161149_R1
