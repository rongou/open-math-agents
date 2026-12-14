import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos101.erdos_101.R6.H2.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R2.H1.R1.H1.R1.H1.R1
-- Credit: @MatEE404
-- H1 := for a family of edges e with marked four-sets S e there is a four-colouring such that
-- at least a 1/128 fraction of the edges get colours 0 and 1 on their marked ends and all four
-- colours on S e.
-- Proof: average over all colourings of the finite union V of the sets S e. For one edge, the
-- colourings that are good for it contain an injective image of (colourings of V minus S e) x Bool,
-- so they make at least 2/256 of all colourings. Double counting (sum swap) gives one colouring
-- that is good for at least |E|/128 edges.

open EuclideanGeometry

namespace OMA.E2R6

def ext {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α) : Fin 4 :=
  if h : x ∈ V then ω ⟨x, h⟩ else 0

lemma ext_of_mem {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α)
    (h : x ∈ V) : ext V ω x = ω ⟨x, h⟩ := by
  simp [ext, h]

lemma count_good {α : Type} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V) (a b : α)
    (hcard : T.card = 4) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    Fintype.card (↥V → Fin 4) ≤ 128 * (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
      ext V ω a = 0 ∧ ext V ω b = 1 ∧ T.image (ext V ω) = Finset.univ)).card := by
  have h2 : ((T.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hcard]
  obtain ⟨c, d, hcd, hTcd⟩ := Finset.card_eq_two.mp h2
  have hc : c ∈ (T.erase a).erase b := by rw [hTcd]; simp
  have hd : d ∈ (T.erase a).erase b := by rw [hTcd]; simp
  simp only [Finset.mem_erase] at hc hd
  obtain ⟨hcb, hca, hcT⟩ := hc
  obtain ⟨hdb, hda, hdT⟩ := hd
  let W := V \ T
  let g : (↥W → Fin 4) × Bool → (↥V → Fin 4) := fun p x =>
    if x.1 = a then 0 else if x.1 = b then 1 else
    if x.1 = c then (if p.2 then 2 else 3) else
    if x.1 = d then (if p.2 then 3 else 2) else
    if h : x.1 ∈ W then p.1 ⟨x.1, h⟩ else 0
  have hgood : ∀ p, ext V (g p) a = 0 ∧ ext V (g p) b = 1 ∧
      T.image (ext V (g p)) = Finset.univ := by
    intro p
    have ea : ext V (g p) a = 0 := by
      rw [ext_of_mem V _ a (hT ha)]; simp [g]
    have eb : ext V (g p) b = 1 := by
      rw [ext_of_mem V _ b (hT hb)]; simp [g, hab.symm]
    have ec : ext V (g p) c = (if p.2 then 2 else 3) := by
      rw [ext_of_mem V _ c (hT hcT)]; simp [g, hca, hcb]
    have ed : ext V (g p) d = (if p.2 then 3 else 2) := by
      rw [ext_of_mem V _ d (hT hdT)]; simp [g, hda, hdb, hcd.symm]
    refine ⟨ea, eb, ?_⟩
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [Finset.mem_image]
    fin_cases i
    · exact ⟨a, ha, ea⟩
    · exact ⟨b, hb, eb⟩
    · rcases p with ⟨τ, β⟩
      cases β
      · exact ⟨d, hdT, by rw [ed]; rfl⟩
      · exact ⟨c, hcT, by rw [ec]; rfl⟩
    · rcases p with ⟨τ, β⟩
      cases β
      · exact ⟨c, hcT, by rw [ec]; rfl⟩
      · exact ⟨d, hdT, by rw [ed]; rfl⟩
  have hinj : Function.Injective g := by
    rintro ⟨τ, β⟩ ⟨τ', β'⟩ h
    have hβ : β = β' := by
      have := congrFun h ⟨c, hT hcT⟩
      simp only [g, hca, hcb, if_false, if_true] at this
      cases β <;> cases β' <;> simp_all
    subst hβ
    refine Prod.ext ?_ rfl
    funext x
    have hxW := x.2
    have hxV : x.1 ∈ V := (Finset.mem_sdiff.mp hxW).1
    have hxT : x.1 ∉ T := (Finset.mem_sdiff.mp hxW).2
    have h1 : x.1 ≠ a := fun e => hxT (e ▸ ha)
    have h2 : x.1 ≠ b := fun e => hxT (e ▸ hb)
    have h3 : x.1 ≠ c := fun e => hxT (e ▸ hcT)
    have h4 : x.1 ≠ d := fun e => hxT (e ▸ hdT)
    have := congrFun h ⟨x.1, hxV⟩
    simpa [g, h1, h2, h3, h4, hxW] using this
  have hle : Fintype.card ((↥W → Fin 4) × Bool) ≤ (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
      ext V ω a = 0 ∧ ext V ω b = 1 ∧ T.image (ext V ω) = Finset.univ)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun p _ => by simpa using hgood p)
      (fun p _ q _ h => hinj h)
  have hW : W.card + 4 = V.card := by
    rw [← hcard]; exact Finset.card_sdiff_add_card_eq_card hT
  have hV : Fintype.card (↥V → Fin 4) = 128 * Fintype.card ((↥W → Fin 4) × Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool, ← hW, pow_add]
    ring
  rw [hV]
  exact Nat.mul_le_mul_left 128 hle

end OMA.E2R6

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro α _ E S hS
  classical
  let V : Finset α := Finset.univ.biUnion S
  have hSV : ∀ e, S e ⊆ V := fun e => Finset.subset_biUnion_of_mem S (Finset.mem_univ e)
  let good : (↥V → Fin 4) → ↥E → Prop := fun ω e =>
    OMA.E2R6.ext V ω e.1.1 = 0 ∧ OMA.E2R6.ext V ω e.1.2 = 1 ∧ (S e).image (OMA.E2R6.ext V ω) = Finset.univ
  have hcount : ∀ e : ↥E, Fintype.card (↥V → Fin 4) ≤
      128 * (Finset.univ.filter (fun ω => good ω e)).card := fun e =>
    OMA.E2R6.count_good V (S e) (hSV e) e.1.1 e.1.2 (hS e).1 (hS e).2.1 (hS e).2.2.1 (hS e).2.2.2
  have hsum : ∑ _ω : ↥V → Fin 4, E.card ≤
      ∑ ω : ↥V → Fin 4, 128 * (Finset.univ.filter (fun e => good ω e)).card := by
    have h1 : ∑ _ω : ↥V → Fin 4, E.card = ∑ _e : ↥E, Fintype.card (↥V → Fin 4) := by
      simp [Finset.sum_const, Finset.card_univ, mul_comm]
    have h2 : ∑ ω : ↥V → Fin 4, 128 * (Finset.univ.filter (fun e => good ω e)).card =
        ∑ e : ↥E, 128 * (Finset.univ.filter (fun ω => good ω e)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum (fun e _ => hcount e)
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨OMA.E2R6.ext V ω, (Finset.univ.filter (fun e => good ω e)).map (Function.Embedding.subtype _),
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · rw [Finset.card_map]; exact hω
  · intro e he
    obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp he
    have : y = e := Subtype.ext hye
    subst this
    exact (Finset.mem_filter.mp hy).2
