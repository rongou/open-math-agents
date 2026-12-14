import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1

-- Step Erdos101.erdos_101.R11.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11.H2.R1.H3.R1.H2.R1
-- H1 := a dense 4-uniform family has a 4-colouring and a sub-family D of rainbow edges on a nonempty
-- vertex set W where every vertex of W lies in at least delta n / 16 edges of D.
-- Proof: average over all colourings of V. For one edge F, the colourings rainbow on F contain an
-- injective image of (colourings of V minus F) x (permutations of Fin 4), a fraction 24/256 = 3/32
-- of all colourings. Double counting gives a colouring with at least 3|E|/32 >= 3 delta n^2 / 32
-- rainbow edges. Pruning vertices of degree below delta n / 16 by strong induction loses at most
-- delta n^2 / 16 < 3 delta n^2 / 32 edges, so a nonempty family survives.

open scoped Classical

namespace OMA.E101EF2

def ext {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α) : Fin 4 :=
  if h : x ∈ V then ω ⟨x, h⟩ else 0

lemma ext_of_mem {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α)
    (h : x ∈ V) : ext V ω x = ω ⟨x, h⟩ := by
  simp [ext, h]

lemma count_rainbow {α : Type} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V)
    (hcard : T.card = 4) :
    3 * Fintype.card (↥V → Fin 4) ≤ 32 * (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
      Set.InjOn (ext V ω) (T : Set α))).card := by
  let W := V \ T
  let e : ↥T ≃ Fin 4 := Finset.equivFinOfCardEq hcard
  let g : (↥W → Fin 4) × Equiv.Perm (Fin 4) → (↥V → Fin 4) := fun p x =>
    if h : x.1 ∈ T then p.2 (e ⟨x.1, h⟩) else if h' : x.1 ∈ W then p.1 ⟨x.1, h'⟩ else 0
  have hgT : ∀ p (x : α) (hx : x ∈ T), ext V (g p) x = p.2 (e ⟨x, hx⟩) := by
    intro p x hx
    rw [ext_of_mem V _ x (hT hx)]
    simp [g, hx]
  have hgood : ∀ p, Set.InjOn (ext V (g p)) (T : Set α) := by
    intro p x hx y hy hxy
    rw [hgT p x hx, hgT p y hy] at hxy
    have := e.injective (p.2.injective hxy)
    exact congrArg Subtype.val this
  have hinj : Function.Injective g := by
    rintro ⟨τ, σ⟩ ⟨τ', σ'⟩ h
    have hσ : σ = σ' := by
      ext i
      have hx := (e.symm i).2
      have h1 := congrFun h ⟨(e.symm i).1, hT hx⟩
      simp only [g, hx, dif_pos] at h1
      have h2 : e ⟨(e.symm i).1, hx⟩ = i := by simp
      rw [h2] at h1
      exact congrArg Fin.val h1
    subst hσ
    refine Prod.ext ?_ rfl
    funext x
    have hxW := x.2
    have hxV : x.1 ∈ V := (Finset.mem_sdiff.mp hxW).1
    have hxT : x.1 ∉ T := (Finset.mem_sdiff.mp hxW).2
    have := congrFun h ⟨x.1, hxV⟩
    simpa [g, hxT, hxW] using this
  have hle : Fintype.card ((↥W → Fin 4) × Equiv.Perm (Fin 4)) ≤
      (Finset.univ.filter (fun ω : ↥V → Fin 4 => Set.InjOn (ext V ω) (T : Set α))).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun p _ => by simpa using hgood p)
      (fun p _ q _ h => hinj h)
  have hW : W.card + 4 = V.card := by
    rw [← hcard]; exact Finset.card_sdiff_add_card_eq_card hT
  have hV : 3 * Fintype.card (↥V → Fin 4) =
      32 * Fintype.card ((↥W → Fin 4) × Equiv.Perm (Fin 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_perm, ← hW, pow_add]
    norm_num [Nat.factorial]
    ring
  rw [hV]
  exact Nat.mul_le_mul_left 32 hle

lemma prune {α β : Type} (inc : α → β → Prop) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ (k : ℕ) (V : Finset α) (E : Finset β), V.card = k → θ * V.card < E.card →
    ∃ V' ⊆ V, ∃ E' ⊆ E, E'.Nonempty ∧ (∀ L ∈ E', ∀ p ∈ V, inc p L → p ∈ V') ∧
      ∀ p ∈ V', θ ≤ ((E'.filter (fun L => inc p L)).card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V E hk hle
    have hE : E.Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      push_neg at h0
      have h1 : (E.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.1 h0
      have h2 : 0 ≤ θ * V.card := mul_nonneg hθ (Nat.cast_nonneg _)
      linarith
    by_cases hall : ∀ p ∈ V, θ ≤ ((E.filter (fun L => inc p L)).card : ℝ)
    · exact ⟨V, subset_rfl, E, subset_rfl, hE, fun L _ p hp _ => hp, hall⟩
    · push_neg at hall
      obtain ⟨p, hp, hlow⟩ := hall
      have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun L => inc p L)
      have hV1 : (V.erase p).card + 1 = V.card := Finset.card_erase_add_one hp
      have hsplitR : ((E.filter (fun L => inc p L)).card : ℝ) +
          (E.filter (fun L => ¬ inc p L)).card = E.card := by exact_mod_cast hsplit
      have hV1R : ((V.erase p).card : ℝ) + 1 = V.card := by exact_mod_cast hV1
      have hx : θ * ((V.erase p).card : ℝ) = θ * V.card - θ := by rw [← hV1R]; ring
      have hle1 : θ * (V.erase p).card < (E.filter (fun L => ¬ inc p L)).card := by
        linarith
      obtain ⟨V', hV', E', hE', hne, hcl, hdeg⟩ :=
        ih (V.erase p).card (by omega) (V.erase p) _ rfl hle1
      refine ⟨V', hV'.trans (Finset.erase_subset _ _), E', hE'.trans (Finset.filter_subset _ _),
        hne, ?_, hdeg⟩
      intro L hL q hq hqL
      have hLp : ¬ inc p L := (Finset.mem_filter.1 (hE' hL)).2
      have hqp : q ≠ p := by rintro rfl; exact hLp hqL
      exact hcl L hL q (Finset.mem_erase.2 ⟨hqp, hq⟩) hqL

end OMA.E101EF2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1.H1 := by
  intro α _ V E n δ hn hδ hV hE hEc
  let good : (↥V → Fin 4) → Finset α → Prop := fun ω F =>
    Set.InjOn (OMA.E101EF2.ext V ω) (F : Set α)
  have hcount : ∀ F ∈ E, 3 * Fintype.card (↥V → Fin 4) ≤
      32 * (Finset.univ.filter (fun ω => good ω F)).card := fun F hF =>
    OMA.E101EF2.count_rainbow V F (hE F hF).1 (hE F hF).2
  have hsum : ∑ _ω : ↥V → Fin 4, 3 * E.card ≤
      ∑ ω : ↥V → Fin 4, 32 * (E.filter (fun F => good ω F)).card := by
    have h1 : ∑ _ω : ↥V → Fin 4, 3 * E.card = ∑ _F ∈ E, 3 * Fintype.card (↥V → Fin 4) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    have h2 : ∑ ω : ↥V → Fin 4, 32 * (E.filter (fun F => good ω F)).card =
        ∑ F ∈ E, 32 * (Finset.univ.filter (fun ω => good ω F)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum hcount
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  set D0 := E.filter (fun F => good ω F) with hD0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hVR : (V.card : ℝ) ≤ n := by exact_mod_cast hV
  have hωR : (3 : ℝ) * E.card ≤ 32 * D0.card := by exact_mod_cast hω
  have hθ : (0 : ℝ) ≤ δ * n / 16 := by positivity
  have hstart : δ * n / 16 * V.card < D0.card := by
    have h1 : δ * n / 16 * V.card ≤ δ * n / 16 * n := mul_le_mul_of_nonneg_left hVR hθ
    have h2 : 0 < δ * (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨W, hWV, D, hDD0, hDne, hcl, hdeg⟩ :=
    OMA.E101EF2.prune (fun x F => x ∈ F) (δ * n / 16) hθ V.card V D0 rfl hstart
  have hDE : D ⊆ E := hDD0.trans (Finset.filter_subset _ _)
  have hFW : ∀ F ∈ D, F ⊆ W := by
    intro F hF x hx
    exact hcl F hF x ((hE F (hDE hF)).1 hx) hx
  refine ⟨OMA.E101EF2.ext V ω, W, D, ?_, hWV, hDE, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hDne
    have hF4 := (hE F (hDE hF)).2
    obtain ⟨x, hx⟩ : F.Nonempty := by rw [← Finset.card_pos, hF4]; norm_num
    exact ⟨x, hFW F hF hx⟩
  · intro F hF
    exact ⟨hFW F hF, (Finset.mem_filter.1 (hDD0 hF)).2⟩
  · intro x hx
    have := hdeg x hx
    convert this using 3
    ext F
    simp
