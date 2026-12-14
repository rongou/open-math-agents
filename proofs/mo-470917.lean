import OMAStatements.S_mo_470917
import Mathlib
-- Credit: @pankajarm

universe uV uG uB uG2 uP uF uG1 uI

noncomputable def OMA.x470917_wp {V : Type uV} {G : Type uG} [Group G] {T : SimpleGraph V}
    (g : V → V → G) : ∀ {u w : V}, T.Walk u w → G
  | _, _, .nil => 1
  | _, _, .cons (u := a) (v := b) _ p => g a b * OMA.x470917_wp g p

theorem OMA.x470917_wp_concat {V : Type uV} {G : Type uG} [Group G] {T : SimpleGraph V}
    (g : V → V → G) {u v w : V} (p : T.Walk u v) (h : T.Adj v w) :
    OMA.x470917_wp g (p.concat h) = OMA.x470917_wp g p * g v w := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil, OMA.x470917_wp]
  | cons h' p ih =>
    rw [SimpleGraph.Walk.concat_cons, OMA.x470917_wp, OMA.x470917_wp, ih, mul_assoc]

theorem OMA.x470917_part1 (V : Type uV) (T : SimpleGraph V) (hT : T.IsTree)
    (G : Type uG) [Group G] (g : V → V → G)
    (hg : ∀ u v, T.Adj u v → g v u = (g u v)⁻¹) :
    ∃ h : V → G, ∀ u v, T.Adj u v → g u v = h u * (h v)⁻¹ := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have hP : ∀ v, ∃ p : T.Walk r v, p.IsPath := fun v => (hT.existsUnique_path r v).exists
  choose P hPp using hP
  refine ⟨fun v => (OMA.x470917_wp g (P v))⁻¹, ?_⟩
  intro u v huv
  have hac := hT.isAcyclic
  by_cases hu : u ∈ (P v).support
  · have e := hac.path_concat (hPp u) (hPp v) huv hu
    simp only
    rw [e, OMA.x470917_wp_concat]
    group
  · have hv : v ∈ (P u).support :=
      hac.mem_support_of_ne_mem_support_of_adj_of_isPath (hPp u) (hPp v) huv hu
    have e := hac.path_concat (hPp v) (hPp u) huv.symm hv
    simp only
    rw [e, OMA.x470917_wp_concat, hg u v huv]
    group

theorem OMA.x470917_part2 (G : Type uG1) [Group G] [TopologicalSpace G] [PathConnectedSpace G]
    (I : Type uI) (g : I → G) : Nonempty (∀ i : I, Path (1 : G) (g i)) :=
  ⟨fun i => PathConnectedSpace.somePath 1 (g i)⟩

theorem OMA.x470917_part3 (B : Type uB) (G : Type uG2) (P : Type uP) (F : Type uF)
    [Group G] [MulAction G P] [MulAction G F]
    (π : P → B) (hπ_inv : ∀ (g : G) (p : P), π (g • p) = π p)
    (φ : P ≃ B × G)
    (hφ_base : ∀ p : P, (φ p).1 = π p)
    (hφ_equiv : ∀ (g : G) (p : P), φ (g • p) = ((φ p).1, g * (φ p).2))
    (s : Setoid (P × F))
    (hs : ∀ a b, s a b ↔ ∃ g : G, g • a.1 = b.1 ∧ g • a.2 = b.2) :
    ∃ ψ : Quotient s ≃ B × F,
      ∀ p : P, ∀ f : F, (ψ (Quotient.mk s (p, f))).1 = π p := by
  let fwd : Quotient s → B × F := Quotient.lift (fun a : P × F => (π a.1, ((φ a.1).2)⁻¹ • a.2))
    (by
      intro a b hab
      obtain ⟨k, h1, h2⟩ := (hs a b).mp hab
      rw [← h1, ← h2, hπ_inv, hφ_equiv]
      simp [mul_smul])
  let bwd : B × F → Quotient s := fun x => Quotient.mk s (φ.symm (x.1, 1), x.2)
  have hq : ∀ b : B, φ (φ.symm (b, 1)) = (b, 1) := fun b => φ.apply_symm_apply _
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨p, f⟩ := a
      apply Quotient.sound
      apply (hs _ _).mpr
      refine ⟨(φ p).2, ?_, ?_⟩ <;> simp only [fwd, Quotient.lift_mk]
      · apply φ.injective
        rw [hφ_equiv, hq]
        simp only [mul_one]
        rw [← hφ_base p]
      · simp
  · intro x
    obtain ⟨b, f⟩ := x
    simp only [fwd, bwd, Quotient.lift_mk]
    rw [← hφ_base, hq]
    simp
  · intro p f
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_470917.main := by
  refine ⟨OMA.x470917_part1, OMA.x470917_part2, ?_⟩
  intro B G P F _ _ _ π hπ φ hb he s
  exact OMA.x470917_part3 B G P F π hπ φ hb he s (fun a b => Iff.rfl)
