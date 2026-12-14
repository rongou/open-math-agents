import OMAStatements.S_mo_297713

namespace OMA.S_mo_297713

/-! ### Elementary `GTorsor` Helpers -/

private theorem torsor_div_congr {G T : Type} [Group G] (E : GTorsor G T)
    (p q₁ q₂ : E.P) (h₁ : E.proj p = E.proj q₁) (h₂ : E.proj p = E.proj q₂)
    (hq : q₁ = q₂) : E.div p q₁ h₁ = E.div p q₂ h₂ := by
  subst hq
  rfl

private theorem torsor_free {G T : Type} [Group G] (E : GTorsor G T)
    {g h : G} {p : E.P} (heq : E.act g p = E.act h p) : g = h := by
  calc g = E.div p (E.act g p) (E.proj_act g p).symm := (E.div_act g p).symm
    _ = E.div p (E.act h p) (E.proj_act h p).symm :=
          torsor_div_congr E p _ _ _ _ heq
    _ = h := E.div_act h p

private theorem torsor_div_act_right {G T : Type} [Group G] (E : GTorsor G T)
    (g : G) (p q : E.P) (h : E.proj p = E.proj q) :
    E.div p (E.act g q) (by rw [E.proj_act]; exact h) = g * E.div p q h := by
  apply torsor_free E (p := p)
  rw [E.act_div, E.act_mul, E.act_div]

/-! ### Part 1 (Q1): Contractibility of `[G / G]`, Non-Uniqueness, and Atlas Property -/

private def ggTrivIso {G T : Type} [Group G]
    (A : QuotStackObj (leftMulAction G) T) :
    QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))) where
  toFun := fun p => (A.phi p, A.torsor.proj p)
  proj_comp := fun _ => rfl
  act_comp := fun g p => Prod.ext (A.equivariant g p) (A.torsor.proj_act g p)
  phi_comp := fun p => by
    dsimp only [atlasObj, leftMulAction]
    exact mul_one (A.phi p)
  inj := fun p₁ p₂ heq => by
    have hphi : A.phi p₁ = A.phi p₂ := congrArg Prod.fst heq
    have hproj : A.torsor.proj p₁ = A.torsor.proj p₂ := congrArg Prod.snd heq
    let g := A.torsor.div p₁ p₂ hproj
    have hact : A.torsor.act g p₁ = p₂ := A.torsor.act_div p₁ p₂ hproj
    have hg1 : g * A.phi p₁ = A.phi p₁ := by
      calc g * A.phi p₁ = A.phi (A.torsor.act g p₁) := (A.equivariant g p₁).symm
        _ = A.phi p₂ := by rw [hact]
        _ = A.phi p₁ := hphi.symm
    have hg : g = 1 := by
      calc g = g * 1 := (mul_one g).symm
        _ = g * (A.phi p₁ * (A.phi p₁)⁻¹) := by rw [mul_inv_cancel]
        _ = (g * A.phi p₁) * (A.phi p₁)⁻¹ := (mul_assoc _ _ _).symm
        _ = A.phi p₁ * (A.phi p₁)⁻¹ := by rw [hg1]
        _ = 1 := mul_inv_cancel (A.phi p₁)
    calc p₁ = A.torsor.act 1 p₁ := (A.torsor.act_one p₁).symm
      _ = A.torsor.act g p₁ := by rw [hg]
      _ = p₂ := hact
  surj := fun q => by
    rcases q with ⟨g, t⟩
    rcases A.torsor.surj t with ⟨p₀, hp₀⟩
    refine ⟨A.torsor.act (g * (A.phi p₀)⁻¹) p₀, ?_⟩
    apply Prod.ext
    · rw [A.equivariant]
      dsimp only [leftMulAction]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · rw [A.torsor.proj_act, hp₀]

private theorem ggTrivIso_unique {G T : Type} [Group G]
    (A : QuotStackObj (leftMulAction G) T)
    (h₁ h₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
    (p : A.torsor.P) :
    h₁.toFun p = h₂.toFun p := by
  have h1_fst : (h₁.toFun p).1 = A.phi p := by
    have := h₁.phi_comp p
    dsimp only [atlasObj, leftMulAction] at this
    rwa [mul_one] at this
  have h2_fst : (h₂.toFun p).1 = A.phi p := by
    have := h₂.phi_comp p
    dsimp only [atlasObj, leftMulAction] at this
    rwa [mul_one] at this
  have h1_snd : (h₁.toFun p).2 = A.torsor.proj p := h₁.proj_comp p
  have h2_snd : (h₂.toFun p).2 = A.torsor.proj p := h₂.proj_comp p
  exact Prod.ext (h1_fst.trans h2_fst.symm) (h1_snd.trans h2_snd.symm)

private def atlasTrivIso {G X T : Type} [Group G] {α : GAction G X}
    (A : QuotStackObj α T) :
    QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi) where
  toFun := fun pair => (A.torsor.div pair.1.1 pair.1.2 pair.2, pair.1.1)
  proj_comp := fun _ => rfl
  act_comp := fun g pair => by
    dsimp only [pullbackObj, pullbackTorsor, atlasObj, trivialTorsor]
    exact Prod.ext (torsor_div_act_right A.torsor g pair.1.1 pair.1.2 pair.2) rfl
  phi_comp := fun pair => by
    dsimp only [pullbackObj, atlasObj]
    rw [← A.equivariant, A.torsor.act_div]
  inj := fun x y heq => by
    have hd : A.torsor.div x.1.1 x.1.2 x.2 = A.torsor.div y.1.1 y.1.2 y.2 :=
      congrArg Prod.fst heq
    have hp1 : x.1.1 = y.1.1 := congrArg Prod.snd heq
    apply Subtype.ext
    apply Prod.ext hp1
    calc x.1.2 = A.torsor.act (A.torsor.div x.1.1 x.1.2 x.2) x.1.1 :=
          (A.torsor.act_div x.1.1 x.1.2 x.2).symm
      _ = A.torsor.act (A.torsor.div y.1.1 y.1.2 y.2) y.1.1 := by rw [hd, hp1]
      _ = y.1.2 := A.torsor.act_div y.1.1 y.1.2 y.2
  surj := fun q => by
    rcases q with ⟨g, p⟩
    refine ⟨⟨(p, A.torsor.act g p), (A.torsor.proj_act g p).symm⟩, ?_⟩
    exact Prod.ext (A.torsor.div_act g p) rfl

private def atlasTrivIsoInv {G X T : Type} [Group G] {α : GAction G X}
    (A : QuotStackObj α T) :
    QuotStackIso (atlasObj α A.phi) (pullbackObj A.torsor.proj A) where
  toFun := fun q => ⟨(q.2, A.torsor.act q.1 q.2), (A.torsor.proj_act q.1 q.2).symm⟩
  proj_comp := fun _ => rfl
  act_comp := fun g q => by
    dsimp only [pullbackObj, pullbackTorsor, atlasObj, trivialTorsor]
    exact Subtype.ext (Prod.ext rfl (A.torsor.act_mul g q.1 q.2))
  phi_comp := fun q => by
    dsimp only [pullbackObj, atlasObj]
    exact A.equivariant q.1 q.2
  inj := fun q₁ q₂ heq => by
    have hp : q₁.2 = q₂.2 := congrArg (fun x => x.1.1) heq
    have ha : A.torsor.act q₁.1 q₁.2 = A.torsor.act q₂.1 q₂.2 :=
      congrArg (fun x => x.1.2) heq
    rw [hp] at ha
    exact Prod.ext (torsor_free A.torsor ha) hp
  surj := fun pair => by
    refine ⟨(A.torsor.div pair.1.1 pair.1.2 pair.2, pair.1.1), ?_⟩
    exact Subtype.ext (Prod.ext rfl (A.torsor.act_div pair.1.1 pair.1.2 pair.2))

private theorem part1 :
    ((∀ (G : Type) [Group G] (T : Type) (A : QuotStackObj (leftMulAction G) T),
        Nonempty (QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) ∧
        ∀ (h₁ h₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
          (p : A.torsor.P), h₁.toFun p = h₂.toFun p) ∧
      ((∀ T (A : QuotStackObj (leftMulAction TrivG) T),
          Nonempty (QuotStackIso A (atlasObj (leftMulAction TrivG) (fun _ => (1 : TrivG))))) ∧
        (∀ T (A : QuotStackObj (leftMulAction Z2) T),
          Nonempty (QuotStackIso A (atlasObj (leftMulAction Z2) (fun _ => (1 : Z2))))) ∧
        ¬ ∃ (f : TrivG → Z2) (g : Z2 → TrivG), (∀ b, f (g b) = b)) ∧
      (∀ (G X : Type) [Group G] (α : GAction G X) (T : Type) (A : QuotStackObj α T),
        Nonempty (QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi)))) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G _ T A
    exact ⟨⟨ggTrivIso A⟩, ggTrivIso_unique A⟩
  · intro T A
    exact ⟨ggTrivIso A⟩
  · intro T A
    exact ⟨ggTrivIso A⟩
  · rintro ⟨f, g, hfg⟩
    have h0 := hfg Z2.zero
    have h1 := hfg Z2.one
    have hg : g Z2.zero = g Z2.one := by
      cases g Z2.zero
      cases g Z2.one
      rfl
    have heq : Z2.zero = Z2.one := by rw [← h0, hg, h1]
    cases heq
  · intro G X _ α T A
    exact ⟨atlasTrivIso A⟩

/-! ### Part 2 (Q2): `G`-Invariance of `Z = F ×_{[X / G]} X` and `F ≃ [Z / G]` -/

private def atlasShiftIso {G X : Type} [Group G] (α : GAction G X) (g : G) (x : X) :
    QuotStackIso (atlasObj α (fun (_ : Unit) => x))
      (atlasObj α (fun (_ : Unit) => α.act g x)) where
  toFun := fun q => (q.1 * g⁻¹, q.2)
  proj_comp := fun _ => rfl
  act_comp := fun h q => by
    dsimp only [atlasObj, trivialTorsor]
    exact Prod.ext (mul_assoc h q.1 g⁻¹) rfl
  phi_comp := fun q => by
    dsimp only [atlasObj]
    rw [← α.act_mul, mul_assoc, inv_mul_cancel, mul_one]
  inj := fun q₁ q₂ heq => by
    have h1 : q₁.1 * g⁻¹ = q₂.1 * g⁻¹ := congrArg Prod.fst heq
    have h2 : q₁.2 = q₂.2 := by cases q₁.2; cases q₂.2; rfl
    have hg : q₁.1 = q₂.1 := by
      calc q₁.1 = q₁.1 * 1 := (mul_one _).symm
        _ = q₁.1 * (g⁻¹ * g) := by rw [inv_mul_cancel]
        _ = (q₁.1 * g⁻¹) * g := (mul_assoc _ _ _).symm
        _ = (q₂.1 * g⁻¹) * g := by rw [h1]
        _ = q₂.1 * (g⁻¹ * g) := mul_assoc _ _ _
        _ = q₂.1 * 1 := by rw [inv_mul_cancel]
        _ = q₂.1 := mul_one _
    exact Prod.ext hg h2
  surj := fun q => by
    refine ⟨(q.1 * g, q.2), ?_⟩
    exact Prod.ext (by rw [mul_assoc, mul_inv_cancel, mul_one]) rfl

private def fiberTrivIso {G X T : Type} [Group G] {α : GAction G X}
    (A : QuotStackObj α T) (p : A.torsor.P) :
    QuotStackIso (pullbackObj (fun (_ : Unit) => A.torsor.proj p) A)
      (atlasObj α (fun (_ : Unit) => A.phi p)) where
  toFun := fun pair => (A.torsor.div p pair.1.2 pair.2, ())
  proj_comp := fun pair => by
    cases pair.1.1
    rfl
  act_comp := fun g pair => by
    dsimp only [pullbackObj, pullbackTorsor, atlasObj, trivialTorsor]
    exact Prod.ext (torsor_div_act_right A.torsor g p pair.1.2 pair.2) rfl
  phi_comp := fun pair => by
    dsimp only [pullbackObj, atlasObj]
    rw [← A.equivariant, A.torsor.act_div]
  inj := fun x y heq => by
    have hd : A.torsor.div p x.1.2 x.2 = A.torsor.div p y.1.2 y.2 :=
      congrArg Prod.fst heq
    apply Subtype.ext
    apply Prod.ext
    · cases x.1.1; cases y.1.1; rfl
    · calc x.1.2 = A.torsor.act (A.torsor.div p x.1.2 x.2) p :=
            (A.torsor.act_div p x.1.2 x.2).symm
        _ = A.torsor.act (A.torsor.div p y.1.2 y.2) p := by rw [hd]
        _ = y.1.2 := A.torsor.act_div p y.1.2 y.2
  surj := fun q => by
    rcases q with ⟨g, u⟩
    cases u
    refine ⟨⟨((), A.torsor.act g p), (A.torsor.proj_act g p).symm⟩, ?_⟩
    exact Prod.ext (A.torsor.div_act g p) rfl

private theorem substack_mem_iff_phi_in_Z {G X : Type} [Group G] {α : GAction G X}
    (F : Substack α) {T : Type} (A : QuotStackObj α T) :
    F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p) := by
  constructor
  · intro hA p
    have hpb : F.mem (pullbackObj (fun (_ : Unit) => A.torsor.proj p) A) :=
      F.pullback_stable (fun (_ : Unit) => A.torsor.proj p) A hA
    exact F.iso_closed ⟨fiberTrivIso A p⟩ hpb
  · intro hZ
    have hatlas : F.mem (atlasObj α A.phi) := F.pointwise_triv A.phi hZ
    have hpb : F.mem (pullbackObj A.torsor.proj A) :=
      F.iso_closed ⟨atlasTrivIsoInv A⟩ hatlas
    exact F.torsor_descent A hpb

private theorem part2 :
    ∀ (G X : Type) [Group G] (α : GAction G X) (F : Substack α),
      (∀ g x, pullbackSubscheme F x ↔ pullbackSubscheme F (α.act g x)) ∧
      (∀ (T : Type) (A : QuotStackObj α T),
        F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p)) ∧
      (∀ (hZ : ∀ g x, pullbackSubscheme F x → pullbackSubscheme F (α.act g x)) (T : Type),
        ∃ (toF : QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T →
            {A : QuotStackObj α T // F.mem A})
          (ofF : {A : QuotStackObj α T // F.mem A} →
            QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T),
          (∀ B, ofF (toF B) = B) ∧ (∀ A, toF (ofF A) = A)) := by
  intro G X _ α F
  refine ⟨?_, fun _ A => substack_mem_iff_phi_in_Z F A, ?_⟩
  · intro g x
    constructor
    · intro hx
      exact F.iso_closed ⟨atlasShiftIso α g x⟩ hx
    · intro hgx
      have hback := F.iso_closed ⟨atlasShiftIso α g⁻¹ (α.act g x)⟩ hgx
      dsimp only [pullbackSubscheme] at hback ⊢
      have heq : α.act g⁻¹ (α.act g x) = x := by
        rw [← α.act_mul, inv_mul_cancel, α.act_one]
      rwa [heq] at hback
  · intro hZ T
    let toF : QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T →
        {A : QuotStackObj α T // F.mem A} := fun B =>
      ⟨{ torsor := B.torsor
         phi := fun p => (B.phi p).1
         equivariant := fun g p => congrArg Subtype.val (B.equivariant g p) },
       (substack_mem_iff_phi_in_Z F _).mpr (fun p => (B.phi p).2)⟩
    let ofF : {A : QuotStackObj α T // F.mem A} →
        QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T := fun A =>
      { torsor := A.1.torsor
        phi := fun p => ⟨A.1.phi p, (substack_mem_iff_phi_in_Z F A.1).mp A.2 p⟩
        equivariant := fun g p => Subtype.ext (A.1.equivariant g p) }
    refine ⟨toF, ofF, ?_, ?_⟩
    · intro B
      cases B
      rfl
    · intro A
      cases A with | mk A₀ hA₀ =>
      cases A₀
      rfl

/-! ### Part 3 (Q3): Universal Property of the Locus `V = U ×_{[X / G]} F ↪ U` -/

private def pullbackCompIso {G X T U W : Type} [Group G] {α : GAction G X}
    (g : W → T) (f : T → U) (A : QuotStackObj α U) :
    QuotStackIso (pullbackObj g (pullbackObj f A)) (pullbackObj (fun w => f (g w)) A) where
  toFun := fun x => ⟨(x.1.1, x.1.2.1.2), by
    have h1 : g x.1.1 = x.1.2.1.1 := x.2
    have h2 : f x.1.2.1.1 = A.torsor.proj x.1.2.1.2 := x.1.2.2
    dsimp only
    rw [h1, h2]⟩
  proj_comp := fun _ => rfl
  act_comp := fun _ _ => rfl
  phi_comp := fun _ => rfl
  inj := fun x y heq => by
    have hw : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) heq
    have hp : x.1.2.1.2 = y.1.2.1.2 := congrArg (fun z => z.1.2) heq
    have hx2 : g x.1.1 = x.1.2.1.1 := x.2
    have hy2 : g y.1.1 = y.1.2.1.1 := y.2
    have ht : x.1.2.1.1 = y.1.2.1.1 := by rw [← hx2, ← hy2, hw]
    exact Subtype.ext (Prod.ext hw (Subtype.ext (Prod.ext ht hp)))
  surj := fun y =>
    ⟨⟨(y.1.1, ⟨(g y.1.1, y.1.2), y.2⟩), rfl⟩, rfl⟩

private theorem part3 :
    ∀ (G X : Type) [Group G] (α : GAction G X) (F : Substack α)
       (U : Type) (A : QuotStackObj α U) (T : Type) (f : T → U),
      (F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t)) ∧
      (F.mem (pullbackObj f A) →
        ∃ (f' : T → {u : U // fiberLocus F A u}),
          (∀ t, (f' t).1 = f t) ∧
          (∀ (f'' : T → {u : U // fiberLocus F A u}),
            (∀ t, (f'' t).1 = f t) → ∀ t, f'' t = f' t)) := by
  intro G X _ α F U A T f
  have hiff : F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t) := by
    constructor
    · intro hfA t
      have h1 := F.pullback_stable (fun (_ : Unit) => t) (pullbackObj f A) hfA
      exact F.iso_closed ⟨pullbackCompIso (fun (_ : Unit) => t) f A⟩ h1
    · intro hloc
      rw [substack_mem_iff_phi_in_Z F]
      intro pair
      have ht : F.mem (pullbackObj (fun (_ : Unit) => f pair.1.1) A) := hloc pair.1.1
      have hZ := (substack_mem_iff_phi_in_Z F _).mp ht
      exact hZ ⟨((), pair.1.2), pair.2⟩
  refine ⟨hiff, ?_⟩
  intro hfA
  have hloc := hiff.mp hfA
  refine ⟨fun t => ⟨f t, hloc t⟩, fun _ => rfl, ?_⟩
  intro f'' hf'' t
  exact Subtype.ext (hf'' t)

end OMA.S_mo_297713

theorem OMA.solution : type_of% @OMA.S_mo_297713.main :=
  ⟨OMA.S_mo_297713.part1, OMA.S_mo_297713.part2, OMA.S_mo_297713.part3⟩
