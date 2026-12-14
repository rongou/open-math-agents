import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R2
open Finset

-- Step Erdos101.erdos_101.R9.H2.R4.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R4.H3.R2

/-! Averaging over all colourings `χ : V → Fin 4`. Fix `w ∈ W` and number its four vectors
`q 0, q 1, q 2, q 3`. Sending a colouring `χ` and a permutation `σ` of the colours to (the colouring that
agrees with `χ` off the four vectors and gives `q k` the colour `σ k`, the four old colours) is injective, and
its first component is rainbow on `w`. So at least a `24 / 256 = 3 / 32` share of the colourings is rainbow on
`w`. Double counting gives one colouring that is rainbow on at least `3 |W| / 32` members; its colour classes
are the four parts. -/

namespace OMA.W9E101RainbowC

theorem rainbow_core {T L : Type} (V : Finset T) (W : Finset L) (R : L → T → Prop)
    (h4 : ∀ w ∈ W, ∀ F : Finset T, (∀ p, p ∈ F ↔ p ∈ V ∧ R w p) → F.card = 4) :
    ∃ g : T → Fin 4, ∃ W' ⊆ W, 3 * W.card ≤ 32 * W'.card ∧
      ∀ w ∈ W', ∀ k : Fin 4, ∀ F : Finset T,
        (∀ p, p ∈ F ↔ (p ∈ V ∧ g p = k) ∧ R w p) → F.card = 1 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ((↥V) → Fin 4) → T → Fin 4,
      ∀ χ p, g χ p = if h : p ∈ V then χ ⟨p, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨good, hgood⟩ : ∃ good : L → ((↥V) → Fin 4) → Prop,
      ∀ w χ, good w χ ↔ ∀ k : Fin 4,
        ((V.filter (fun p => g χ p = k)).filter (fun p => R w p)).card = 1 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have h256 : Fintype.card (Fin 4 → Fin 4) = 256 := by
    first
      | (rw [Fintype.card_fun, Fintype.card_fin]; norm_num)
      | simp
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    first
      | (rw [Fintype.card_perm, Fintype.card_fin]; rfl)
      | (rw [Fintype.card_perm, Fintype.card_fin]; decide)
      | (simp [Fintype.card_perm, Nat.factorial])
      | decide
  have key : ∀ w ∈ W, Fintype.card ((↥V) → Fin 4) * 24
      ≤ (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)).card * 256 := by
    intro w hw
    have hQ : (V.filter (fun p => R w p)).card = 4 :=
      h4 w hw _ (fun p => mem_filter)
    have hQ' : Fintype.card (↥(V.filter (fun p => R w p))) = 4 := by
      rw [Fintype.card_coe]
      exact hQ
    obtain ⟨e⟩ : Nonempty (↥(V.filter (fun p => R w p)) ≃ Fin 4) :=
      ⟨Fintype.equivFinOfCardEq hQ'⟩
    have hmemV : ∀ k : Fin 4, ((e.symm k : ↥(V.filter (fun p => R w p))) : T) ∈ V :=
      fun k => (mem_filter.mp (e.symm k).2).1
    have hmemR : ∀ k : Fin 4, R w ((e.symm k : ↥(V.filter (fun p => R w p))) : T) :=
      fun k => (mem_filter.mp (e.symm k).2).2
    obtain ⟨Φ1, hΦ1⟩ : ∃ Φ1 : ((↥V) → Fin 4) → Equiv.Perm (Fin 4) → ((↥V) → Fin 4),
        ∀ χ σ q, Φ1 χ σ q
          = if h : (q : T) ∈ V.filter (fun p => R w p) then σ (e ⟨q, h⟩) else χ q :=
      ⟨_, fun _ _ _ => rfl⟩
    obtain ⟨Φ2, hΦ2⟩ : ∃ Φ2 : ((↥V) → Fin 4) → (Fin 4 → Fin 4), ∀ χ k,
        Φ2 χ k = χ ⟨((e.symm k : ↥(V.filter (fun p => R w p))) : T), hmemV k⟩ :=
      ⟨_, fun _ _ => rfl⟩
    have hinjχ : ∀ (χ1 χ2 : (↥V) → Fin 4) (σ1 σ2 : Equiv.Perm (Fin 4)),
        Φ1 χ1 σ1 = Φ1 χ2 σ2 → Φ2 χ1 = Φ2 χ2 → χ1 = χ2 := by
      intro χ1 χ2 σ1 σ2 h1 h2
      funext q
      by_cases hq : (q : T) ∈ V.filter (fun p => R w p)
      · have h3 := congrFun h2 (e ⟨q, hq⟩)
        rw [hΦ2, hΦ2] at h3
        have hqq : (⟨((e.symm (e ⟨q, hq⟩) : ↥(V.filter (fun p => R w p))) : T),
            hmemV (e ⟨q, hq⟩)⟩ : ↥V) = q := by
          apply Subtype.ext
          show ((e.symm (e ⟨q, hq⟩) : ↥(V.filter (fun p => R w p))) : T) = (q : T)
          rw [Equiv.symm_apply_apply]
        rw [hqq] at h3
        exact h3
      · have h3 := congrFun h1 q
        rw [hΦ1, hΦ1, dif_neg hq, dif_neg hq] at h3
        exact h3
    have hinjσ : ∀ (χ1 χ2 : (↥V) → Fin 4) (σ1 σ2 : Equiv.Perm (Fin 4)),
        Φ1 χ1 σ1 = Φ1 χ2 σ2 → σ1 = σ2 := by
      intro χ1 χ2 σ1 σ2 h1
      apply Equiv.ext
      intro k
      have h3 := congrFun h1 ⟨((e.symm k : ↥(V.filter (fun p => R w p))) : T), hmemV k⟩
      rw [hΦ1, hΦ1, dif_pos (e.symm k).2, dif_pos (e.symm k).2] at h3
      have e1 : e ⟨((⟨((e.symm k : ↥(V.filter (fun p => R w p))) : T), hmemV k⟩ : ↥V) : T),
          (e.symm k).2⟩ = k := e.apply_symm_apply k
      first
        | (rw [e1] at h3; exact h3)
        | simpa using h3
    have hgoodΦ : ∀ χ σ, good w (Φ1 χ σ) := by
      intro χ σ
      rw [hgood]
      intro k
      rw [card_eq_one]
      refine ⟨((e.symm (σ.symm k) : ↥(V.filter (fun p => R w p))) : T), ?_⟩
      ext p
      rw [mem_filter, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hpV, hpk⟩, hpR⟩
        have hpQ : p ∈ V.filter (fun p => R w p) := mem_filter.mpr ⟨hpV, hpR⟩
        rw [hg, dif_pos hpV, hΦ1, dif_pos hpQ] at hpk
        have hk : σ (e ⟨p, hpQ⟩) = k := hpk
        have hk2 : e ⟨p, hpQ⟩ = σ.symm k := by
          rw [← hk, Equiv.symm_apply_apply]
        calc p = ((⟨p, hpQ⟩ : ↥(V.filter (fun p => R w p))) : T) := rfl
          _ = ((e.symm (e ⟨p, hpQ⟩) : ↥(V.filter (fun p => R w p))) : T) := by
              rw [Equiv.symm_apply_apply]
          _ = ((e.symm (σ.symm k) : ↥(V.filter (fun p => R w p))) : T) := by rw [hk2]
      · intro hp
        subst hp
        refine ⟨⟨hmemV (σ.symm k), ?_⟩, hmemR (σ.symm k)⟩
        rw [hg, dif_pos (hmemV (σ.symm k)), hΦ1, dif_pos (e.symm (σ.symm k)).2]
        have e1 : e ⟨((⟨((e.symm (σ.symm k) : ↥(V.filter (fun p => R w p))) : T),
            hmemV (σ.symm k)⟩ : ↥V) : T), (e.symm (σ.symm k)).2⟩ = σ.symm k :=
          e.apply_symm_apply _
        first
          | (rw [e1, Equiv.apply_symm_apply])
          | simp
    have hle := card_le_card_of_injOn
      (s := (univ : Finset (((↥V) → Fin 4) × Equiv.Perm (Fin 4))))
      (t := (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)) ×ˢ
        (univ : Finset (Fin 4 → Fin 4)))
      (fun x => (Φ1 x.1 x.2, Φ2 x.1))
      (fun x _ => mem_coe.mpr (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hgoodΦ x.1 x.2⟩, mem_univ _⟩))
      (fun x _ y _ h => Prod.ext
        (hinjχ x.1 y.1 x.2 y.2 (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2)
        (hinjσ x.1 y.1 x.2 y.2 (Prod.ext_iff.mp h).1))
    calc Fintype.card ((↥V) → Fin 4) * 24
        = (univ : Finset (((↥V) → Fin 4) × Equiv.Perm (Fin 4))).card := by
          rw [card_univ, Fintype.card_prod, h24]
      _ ≤ ((univ.filter (fun χ : (↥V) → Fin 4 => good w χ)) ×ˢ
          (univ : Finset (Fin 4 → Fin 4))).card := hle
      _ = (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)).card * 256 := by
          rw [card_product, card_univ, h256]
  have hswap : ∑ w ∈ W, (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)).card
      = ∑ χ : (↥V) → Fin 4, (W.filter (fun w => good w χ)).card := by
    simp only [card_filter]
    exact sum_comm
  obtain ⟨χ, -, hχ⟩ := exists_max_image (univ : Finset ((↥V) → Fin 4))
    (fun χ => (W.filter (fun w => good w χ)).card) univ_nonempty
  have hN : 0 < Fintype.card ((↥V) → Fin 4) := Fintype.card_pos
  have hmain : 3 * W.card ≤ 32 * (W.filter (fun w => good w χ)).card := by
    have h1 : (W.card * 24) * Fintype.card ((↥V) → Fin 4)
        ≤ (256 * (W.filter (fun w => good w χ)).card) * Fintype.card ((↥V) → Fin 4) := by
      calc (W.card * 24) * Fintype.card ((↥V) → Fin 4)
          = ∑ _w ∈ W, Fintype.card ((↥V) → Fin 4) * 24 := by
            rw [sum_const, smul_eq_mul]
            ring
        _ ≤ ∑ w ∈ W, (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)).card * 256 :=
            sum_le_sum key
        _ = (∑ w ∈ W, (univ.filter (fun χ : (↥V) → Fin 4 => good w χ)).card) * 256 :=
            (sum_mul _ _ _).symm
        _ = (∑ χ' : (↥V) → Fin 4, (W.filter (fun w => good w χ')).card) * 256 := by
            rw [hswap]
        _ ≤ (∑ _χ' : (↥V) → Fin 4, (W.filter (fun w => good w χ)).card) * 256 :=
            Nat.mul_le_mul_right _
              (sum_le_sum (fun χ' _ => hχ χ' (mem_univ χ')))
        _ = (256 * (W.filter (fun w => good w χ)).card) * Fintype.card ((↥V) → Fin 4) := by
            rw [sum_const, smul_eq_mul, card_univ]
            ring
    have h2 := Nat.le_of_mul_le_mul_right h1 hN
    omega
  refine ⟨g χ, W.filter (fun w => good w χ), filter_subset _ _, hmain, ?_⟩
  intro w hw k F hF
  have hgw := (hgood w χ).mp (mem_filter.mp hw).2 k
  have hFe : F = (V.filter (fun p => g χ p = k)).filter (fun p => R w p) := by
    ext p
    rw [hF p, mem_filter, mem_filter]
  rw [hFe]
  exact hgw

end OMA.W9E101RainbowC

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2.H1 := by
  delta OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R2.H1
  intro inc V W h4
  classical
  obtain ⟨g, W', hW'W, hcount, hgood⟩ := OMA.W9E101RainbowC.rainbow_core V W
    (fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (by
      intro w hw F hF
      have h := h4 w hw
      refine Eq.trans (congrArg card ?_) h
      ext p
      constructor
      · intro hp
        exact mem_filter.mpr ((hF p).mp hp)
      · intro hp
        exact (hF p).mpr (mem_filter.mp hp))
  refine ⟨fun i => V.filter (fun p => g p = i), W', fun i => filter_subset _ _,
    hW'W, ?_, ?_, hcount, ?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨i, _, hpi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hpi).1
    · intro hp
      exact mem_biUnion.mpr ⟨g p, mem_univ _, mem_filter.mpr ⟨hp, rfl⟩⟩
  · intro i j hij
    exact disjoint_filter.mpr (fun p _ h1 h2 => hij (h1.symm.trans h2))
  · intro w hw i
    refine hgood w hw i _ ?_
    intro p
    constructor
    · intro hp
      exact ⟨mem_filter.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    · intro hp
      exact mem_filter.mpr ⟨mem_filter.mpr hp.1, hp.2⟩
