import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1
import Mathlib
namespace OMAProof81693H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)

lemma ncard_eq_filter (L : AffineSubspace ℝ ℝ²) (X : Finset ℝ²) :
    ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = (X.filter (fun p => p ∈ L)).card := by
  have e : ((L : Set ℝ²) ∩ (X : Set ℝ²)) = ((X.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [e, Set.ncard_coe_finset]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4_fin (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  rw [Finset.coe_image]
  exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩), he⟩

lemma lvl {P0 Q0 P1 Q1 K D : ℝ} (h0 : Q0 ≠ 0) (h1 : Q1 ≠ 0) (hK : K ≠ 0)
    (hid : Q0 * P1 - P0 * Q1 = K * D) : P0 / Q0 = P1 / Q1 ↔ D = 0 := by
  rw [div_eq_div_iff h0 h1]
  constructor
  · intro h
    have : K * D = 0 := by rw [← hid]; linarith
    exact (mul_eq_zero.mp this).resolve_left hK
  · intro h
    have : Q0 * P1 - P0 * Q1 = 0 := by rw [hid, h, mul_zero]
    linarith

lemma projid (a0 a1 b0 b1 c δ u0 u1 v0 v1 w0 w1 : ℝ) (hδ : δ = (b0-a0)^2+(b1-a1)^2)
    (hu : ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)) ≠ 0) (hv : ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0)) ≠ 0) (hw : ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0)) ≠ 0) :
    ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)) * ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0)) * ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0)) * (((((c - δ) * ((v0 - a0) * (b0 - a0) + (v1 - a1) * (b1 - a1))) / ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0))) - (((c - δ) * ((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1))) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) * (((c * (((w0 - a0) * (b0 - a0) + (w1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0))) - ((c * (((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) - (((c * (((v0 - a0) * (b0 - a0) + (v1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0))) - ((c * (((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) * ((((c - δ) * ((w0 - a0) * (b0 - a0) + (w1 - a1) * (b1 - a1))) / ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0))) - (((c - δ) * ((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1))) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0))))) = c * (c - δ) * δ ^ 2 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) := by
  field_simp
  subst hδ
  ring

lemma slope_iff {x1 y1 x2 y2 X Y : ℝ} (h : x2 - x1 ≠ 0) :
    Y = (y2 - y1) / (x2 - x1) * X + (y1 - (y2 - y1) / (x2 - x1) * x1) ↔
      (x2 - x1) * (Y - y1) - (y2 - y1) * (X - x1) = 0 := by
  have key : (x2 - x1) * (Y - ((y2 - y1) / (x2 - x1) * X + (y1 - (y2 - y1) / (x2 - x1) * x1))) =
      (x2 - x1) * (Y - y1) - (y2 - y1) * (X - x1) := by
    field_simp; ring
  constructor
  · intro h0; rw [← key, ← h0, sub_self, mul_zero]
  · intro h0
    rw [h0] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h)

set_option maxHeartbeats 1600000 in
theorem main : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1.H1 := by
  intro S T u v h5 hu hv huv hTS hT
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ² → ℝ, ∀ x, L0 x =
      (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * δ := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ² → ℝ, ∀ x, L1 x =
      (c - δ) * ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ² → ℝ, ∀ x, L2 x =
      c * ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1) - δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ² → ℝ × ℝ, ∀ x, φ x = (L1 x / L0 x, L2 x / L0 x) :=
    ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ x, (φ x).1 = L1 x / L0 x := fun x => by rw [hφ]
  have hφ1 : ∀ x, (φ x).2 = L2 x / L0 x := fun x => by rw [hφ]
  have hL0line : ∀ x, L0 x = 0 ↔ x ∈ line[ℝ, u, v] := by
    intro x
    rw [mem_line_iff huv, hL0]
  have hL0u : L0 u = 0 := by rw [hL0]; ring
  have hL0v : L0 v = 0 := by rw [hL0]; ring
  have hsq : ∀ a b : ℝ², (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 0 → a = b := by
    intro a b h
    have h0 : a 0 - b 0 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    have h1 : a 1 - b 1 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    exact r2_ext (by linarith) (by linarith)
  have hδ : δ ≠ 0 := by
    intro h
    apply huv
    exact (hsq v u (by rw [← hδdef]; exact h)).symm
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero two_ne_zero hδ
  have hcδ : c - δ ≠ 0 := by rw [hc]; ring_nf; exact hδ
  have hoff : ∀ x, L0 x ≠ 0 → ∀ q, L0 q = 0 → q ≠ x := by
    intro x hx q hq h; rw [h] at hq; exact hx hq
  have hf0 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x).1 = (φ y).1 ↔ y ∈ line[ℝ, u, x]) := by
    intro x y hx hy
    rw [hφ0, hφ0, mem_line_iff (hoff x hx u hL0u)]
    refine lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hcδ hδ)) ?_
    simp only [hL0, hL1]; rw [hδdef]; ring
  have hf1 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x).2 = (φ y).2 ↔ y ∈ line[ℝ, v, x]) := by
    intro x y hx hy
    rw [hφ1, hφ1, mem_line_iff (hoff x hx v hL0v)]
    refine lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hc0 hδ)) ?_
    simp only [hL0, hL2]; rw [hδdef]; ring
  have hid : ∀ a b w, L0 a ≠ 0 → L0 b ≠ 0 → L0 w ≠ 0 →
      L0 a * L0 b * L0 w * (((φ b).1 - (φ a).1) * ((φ w).2 - (φ a).2) -
        ((φ b).2 - (φ a).2) * ((φ w).1 - (φ a).1)) =
        c * (c - δ) * δ ^ 2 * ((b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0)) := by
    intro a b w ha hb hw
    have ha' := ha; have hb' := hb; have hw' := hw
    rw [hL0] at ha' hb' hw'
    have := projid (u 0) (u 1) (v 0) (v 1) c δ (a 0) (a 1) (b 0) (b 1) (w 0) (w 1) hδdef ha' hb' hw'
    simp only [hφ0, hφ1, hL0, hL1, hL2]
    exact this
  have hK : c * (c - δ) * δ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hcδ) (pow_ne_zero 2 hδ)
  have hDφ : ∀ a b w, L0 a ≠ 0 → L0 b ≠ 0 → L0 w ≠ 0 →
      (((φ b).1 - (φ a).1) * ((φ w).2 - (φ a).2) - ((φ b).2 - (φ a).2) * ((φ w).1 - (φ a).1) = 0 ↔
        (b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0) = 0) := by
    intro a b w ha hb hw
    have h := hid a b w ha hb hw
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hK
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hw)
  have hinj : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → φ x = φ y → x = y := by
    intro x y hx hy he
    by_contra hne
    have i1 : y ∈ line[ℝ, u, x] := (hf0 x y hx hy).mp (by rw [he])
    have i2 : y ∈ line[ℝ, v, x] := (hf1 x y hx hy).mp (by rw [he])
    have e1 : line[ℝ, x, y] = line[ℝ, u, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u x) i1 hne
    have e2 : line[ℝ, x, y] = line[ℝ, v, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ v x) i2 hne
    have i3 : v ∈ line[ℝ, u, x] := by rw [← e1, e2]; exact left_mem_affineSpan_pair ℝ v x
    have e3 : line[ℝ, u, v] = line[ℝ, u, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ u x) i3 huv
    apply hx
    rw [hL0line, e3]
    exact right_mem_affineSpan_pair ℝ u x
  -- sets
  set S' := S.filter (fun x => L0 x ≠ 0) with hS'
  have hS'm : ∀ x, x ∈ S' ↔ x ∈ S ∧ L0 x ≠ 0 := fun x => Finset.mem_filter
  set P := S'.image φ with hP
  have hPm : ∀ p ∈ P, ∃ x, x ∈ S ∧ L0 x ≠ 0 ∧ φ x = p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨x, ((hS'm x).mp hx).1, ((hS'm x).mp hx).2, rfl⟩
  have hPin : ∀ x, x ∈ S → L0 x ≠ 0 → φ x ∈ P :=
    fun x hx hx0 => Finset.mem_image_of_mem φ ((hS'm x).mpr ⟨hx, hx0⟩)
  have hS'inj : Set.InjOn φ (S' : Set ℝ²) := by
    intro x hx y hy h
    exact hinj x y ((hS'm x).mp hx).2 ((hS'm y).mp hy).2 h
  have hPcard : P.card = S'.card := Finset.card_image_of_injOn hS'inj
  have hSL : (S.filter (fun x => ¬ L0 x ≠ 0)).card ≤ 4 := by
    refine le_trans (Finset.card_le_card ?_) (line_cap4 h5 huv)
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx'.1, (hL0line x).mp (not_not.mp hx'.2)⟩
  have hSsplit : S'.card + (S.filter (fun x => ¬ L0 x ≠ 0)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hToff : ∀ x ∈ T, L0 x ≠ 0 := by
    intro x hx h
    obtain ⟨hxu, hxv, -, -, hne⟩ := hT x hx
    have hxl : x ∈ line[ℝ, u, v] := (hL0line x).mp h
    apply hne
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ u v) hxl (Ne.symm hxu),
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u v) hxl (Ne.symm hxv)]
  set T' := T.image φ with hT'
  -- the line part
  set A := (l4_fin S).toFinset with hA
  have hAm : ∀ M, M ∈ A ↔ M ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun M => Set.Finite.mem_toFinset _
  have hAcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ (l4_fin S)
  set SL := S.filter (fun x => x ∈ line[ℝ, u, v]) with hSLdef
  have hSL4 : SL.card ≤ 4 := line_cap4 h5 huv
  have hthrough : ∀ q ∈ S, (A.filter (fun M => q ∈ M)).card ≤ S.card := by
    intro q hq
    have hex : ∀ M ∈ A.filter (fun M => q ∈ M), ∃ r, r ∈ S ∧ r ≠ q ∧ r ∈ M := by
      intro M hM
      have hM' := Finset.mem_filter.mp hM
      have h4 := l4_four ((hAm M).mp hM'.1)
      have hqf : q ∈ S.filter (fun x => x ∈ M) := Finset.mem_filter.mpr ⟨hq, hM'.2⟩
      have : 0 < ((S.filter (fun x => x ∈ M)).erase q).card := by
        rw [Finset.card_erase_of_mem hqf, h4]; norm_num
      obtain ⟨r, hr⟩ := Finset.card_pos.mp this
      have hr' := Finset.mem_erase.mp hr
      exact ⟨r, (Finset.mem_filter.mp hr'.2).1, hr'.1, (Finset.mem_filter.mp hr'.2).2⟩
    choose! r hr using hex
    apply Finset.card_le_card_of_injOn r
    · intro M hM; exact (hr M hM).1
    · intro M hM M' hM' he
      have hM1 := Finset.mem_filter.mp hM
      have hM2 := Finset.mem_filter.mp hM'
      have e1 := line_eq_of_two ((hAm M).mp hM1.1) hM1.2 (hr M hM).2.2 (hr M hM).2.1.symm
      have e2 := line_eq_of_two ((hAm M').mp hM2.1) hM2.2 (hr M' hM').2.2 (hr M' hM').2.1.symm
      rw [← e1, ← e2, he]
  set A1 := A.filter (fun M => ∃ q ∈ SL, q ∈ M) with hA1
  set A2 := A.filter (fun M => ¬ ∃ q ∈ SL, q ∈ M) with hA2
  have hsplit : A1.card + A2.card = A.card := Finset.card_filter_add_card_filter_not _
  have hA1le : A1.card ≤ 4 * S.card := by
    have hsub : A1 ⊆ SL.biUnion (fun q => A.filter (fun M => q ∈ M)) := by
      intro M hM
      obtain ⟨hMA, q, hq, hqM⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hMA, hqM⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ q ∈ SL, (A.filter (fun M => q ∈ M)).card ≤ ∑ _q ∈ SL, S.card :=
      Finset.sum_le_sum (fun q hq => hthrough q (Finset.mem_filter.mp hq).1)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : SL.card * S.card ≤ 4 * S.card := Nat.mul_le_mul_right _ hSL4
    omega
  have hex2 : ∀ M ∈ A2, ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ line[ℝ, x, y] = M := by
    intro M hM
    obtain ⟨x, hx, y, hy, hxy, he⟩ := l4_det ((hAm M).mp (Finset.mem_filter.mp hM).1)
    exact ⟨x, y, hx, hy, hxy, he⟩
  choose! xM yM hxy using hex2
  have hA2off : ∀ M ∈ A2, ∀ x, x ∈ S → x ∈ M → L0 x ≠ 0 := by
    intro M hM x hx hxM h
    exact (Finset.mem_filter.mp hM).2 ⟨x, Finset.mem_filter.mpr ⟨hx, (hL0line x).mp h⟩, hxM⟩
  have hxM0 : ∀ M ∈ A2, L0 (xM M) ≠ 0 := fun M hM =>
    hA2off M hM _ (hxy M hM).1
      (by have := left_mem_affineSpan_pair ℝ (xM M) (yM M); rwa [(hxy M hM).2.2.2] at this)
  have hyM0 : ∀ M ∈ A2, L0 (yM M) ≠ 0 := fun M hM =>
    hA2off M hM _ (hxy M hM).2.1
      (by have := right_mem_affineSpan_pair ℝ (xM M) (yM M); rwa [(hxy M hM).2.2.2] at this)
  have hx1ne : ∀ M ∈ A2, (φ (yM M)).1 - (φ (xM M)).1 ≠ 0 := by
    intro M hM h
    have i1 : yM M ∈ line[ℝ, u, xM M] :=
      (hf0 _ _ (hxM0 M hM) (hyM0 M hM)).mp (sub_eq_zero.mp h).symm
    have e1 : line[ℝ, xM M, yM M] = line[ℝ, u, xM M] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u _) i1 (hxy M hM).2.2.1
    have huM : u ∈ M := by
      rw [← (hxy M hM).2.2.2, e1]; exact left_mem_affineSpan_pair ℝ u _
    exact (Finset.mem_filter.mp hM).2
      ⟨u, Finset.mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ℝ u v⟩, huM⟩
  set ψ : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun M =>
    (((φ (yM M)).2 - (φ (xM M)).2) / ((φ (yM M)).1 - (φ (xM M)).1),
      (φ (xM M)).2 - ((φ (yM M)).2 - (φ (xM M)).2) / ((φ (yM M)).1 - (φ (xM M)).1) *
        (φ (xM M)).1) with hψ
  have hψmem : ∀ M ∈ A2, ∀ z, L0 z ≠ 0 →
      ((φ z).2 = (ψ M).1 * (φ z).1 + (ψ M).2 ↔ z ∈ M) := by
    intro M hM z hz
    rw [hψ]
    dsimp only
    rw [slope_iff (hx1ne M hM), hDφ _ _ _ (hxM0 M hM) (hyM0 M hM) hz,
      ← mem_line_iff (hxy M hM).2.2.1, (hxy M hM).2.2.2]
  have hψfilter : ∀ M ∈ A2,
      P.filter (fun p => p.2 = (ψ M).1 * p.1 + (ψ M).2) = (S.filter (fun x => x ∈ M)).image φ := by
    intro M hM
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hpl⟩
      obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hp
      exact ⟨x, ⟨hxS, (hψmem M hM x hx0).mp hpl⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hxM⟩, rfl⟩
      have hx0 := hA2off M hM x hxS hxM
      exact ⟨hPin x hxS hx0, (hψmem M hM x hx0).mpr hxM⟩
  have hψ4 : ∀ M ∈ A2, (P.filter (fun p => p.2 = (ψ M).1 * p.1 + (ψ M).2)).card = 4 := by
    intro M hM
    rw [hψfilter M hM, Finset.card_image_of_injOn, l4_four ((hAm M).mp (Finset.mem_filter.mp hM).1)]
    intro x hx y hy h
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    exact hinj x y (hA2off M hM x hx'.1 hx'.2) (hA2off M hM y hy'.1 hy'.2) h
  have hψinj : Set.InjOn ψ (A2 : Set (AffineSubspace ℝ ℝ²)) := by
    intro M hM M' hM' he
    have hM0 := Finset.mem_coe.mp hM
    have hM0' := Finset.mem_coe.mp hM'
    have i1 : xM M' ∈ M := by
      rw [← hψmem M hM0 _ (hxM0 M' hM0'), he, hψmem M' hM0' _ (hxM0 M' hM0')]
      have := left_mem_affineSpan_pair ℝ (xM M') (yM M')
      rwa [(hxy M' hM0').2.2.2] at this
    have i2 : yM M' ∈ M := by
      rw [← hψmem M hM0 _ (hyM0 M' hM0'), he, hψmem M' hM0' _ (hyM0 M' hM0')]
      have := right_mem_affineSpan_pair ℝ (xM M') (yM M')
      rwa [(hxy M' hM0').2.2.2] at this
    rw [← (hxy M' hM0').2.2.2]
    exact (line_eq_of_two ((hAm M).mp (Finset.mem_filter.mp hM0).1) i1 i2
      (hxy M' hM0').2.2.1).symm
  set Lset := A2.image ψ with hLset
  have hLcard : Lset.card = A2.card := Finset.card_image_of_injOn hψinj
  -- columns and rows
  have hcol : ∀ x, x ∈ S → L0 x ≠ 0 →
      P.filter (fun p => p.1 = (φ x).1) ⊆ (S'.filter (fun z => z ∈ line[ℝ, u, x])).image φ := by
    intro x _ hx0 p hp
    obtain ⟨hpP, hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP
    exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨(hS'm z).mpr ⟨hzS, hz0⟩,
      (hf0 x z hx0 hz0).mp hpe.symm⟩)
  have hrow : ∀ x, x ∈ S → L0 x ≠ 0 →
      P.filter (fun p => p.2 = (φ x).2) ⊆ (S'.filter (fun z => z ∈ line[ℝ, v, x])).image φ := by
    intro x _ hx0 p hp
    obtain ⟨hpP, hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP
    exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨(hS'm z).mpr ⟨hzS, hz0⟩,
      (hf1 x z hx0 hz0).mp hpe.symm⟩)
  have hS'sub : ∀ (w x : ℝ²), w ∈ S → L0 w = 0 → L0 x ≠ 0 →
      S'.filter (fun z => z ∈ line[ℝ, w, x]) ⊆ (S.filter (fun z => z ∈ line[ℝ, w, x])).erase w := by
    intro w x _ hw0 _ z hz
    obtain ⟨hzS', hzl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzS, hz0⟩ := (hS'm z).mp hzS'
    exact Finset.mem_erase.mpr ⟨fun h => hz0 (h ▸ hw0), Finset.mem_filter.mpr ⟨hzS, hzl⟩⟩
  have hcap3 : ∀ (w x : ℝ²), w ∈ S → L0 w = 0 → L0 x ≠ 0 →
      (S'.filter (fun z => z ∈ line[ℝ, w, x])).card ≤ 3 := by
    intro w x hw hw0 hx0
    have h1 := Finset.card_le_card (hS'sub w x hw hw0 hx0)
    have hwf : w ∈ S.filter (fun z => z ∈ line[ℝ, w, x]) :=
      Finset.mem_filter.mpr ⟨hw, left_mem_affineSpan_pair ℝ w x⟩
    rw [Finset.card_erase_of_mem hwf] at h1
    have h2 := line_cap4 h5 (hoff x hx0 w hw0)
    omega
  refine ⟨P, T', Lset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPcard]; exact Finset.card_filter_le _ _
  · rw [hPcard]; omega
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hPin x (hTS hx) (hToff x hx)
  · rw [Finset.card_image_of_injOn]
    · omega
    · intro x hx y hy h
      exact hinj x y (hToff x (Finset.mem_coe.mp hx)) (hToff y (Finset.mem_coe.mp hy)) h
  · rw [hAcard, hLcard]; omega
  · intro a
    by_cases hne : (P.filter (fun p => p.1 = a)).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hpP, hpa⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hpP
      rw [← hpa]
      exact (Finset.card_le_card (hcol x hxS hx0)).trans
        (Finset.card_image_le.trans (hcap3 u x hu hL0u hx0))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · intro b
    by_cases hne : (P.filter (fun p => p.2 = b)).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hpP, hpb⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hpP
      rw [← hpb]
      exact (Finset.card_le_card (hrow x hxS hx0)).trans
        (Finset.card_image_le.trans (hcap3 v x hv hL0v hx0))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · intro l
    have hsub : P.filter (fun p => p.2 = l.1 * p.1 + l.2) ⊆
        (S'.filter (fun z => (φ z).2 = l.1 * (φ z).1 + l.2)).image φ := by
      intro p hp
      obtain ⟨hpP, hpl⟩ := Finset.mem_filter.mp hp
      obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP
      exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨(hS'm z).mpr ⟨hzS, hz0⟩, hpl⟩)
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    apply cap5 (h5.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    intro a b w ha hb hw hal hbl hwl hab
    have ha0 := ((hS'm a).mp ha).2
    have hb0 := ((hS'm b).mp hb).2
    have hw0 := ((hS'm w).mp hw).2
    apply (hDφ a b w ha0 hb0 hw0).mp
    rw [hal, hbl, hwl]
    ring
  · intro l hl
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hl
    exact hψ4 M hM
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxu, hxv, hlu, hlv, -⟩ := hT x hx
    have hx0 := hToff x hx
    have hxS := hTS hx
    have hexact : ∀ (w : ℝ²), w ∈ S → L0 w = 0 → w ≠ x →
        line[ℝ, w, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        (P.filter (fun q => q = q) ∩ ((S'.filter (fun z => z ∈ line[ℝ, w, x])).image φ)).card = 3 := by
      intro w hw hw0 hwx hl4
      rw [show P.filter (fun q => q = q) = P by simp]
      rw [Finset.inter_eq_right.mpr (Finset.image_subset_image (Finset.filter_subset _ _))]
      rw [Finset.card_image_of_injOn (fun a ha b hb h => hS'inj
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) h)]
      have heq : S'.filter (fun z => z ∈ line[ℝ, w, x]) =
          (S.filter (fun z => z ∈ line[ℝ, w, x])).erase w := by
        apply Finset.Subset.antisymm (hS'sub w x hw hw0 hx0)
        intro z hz
        obtain ⟨hzw, hz⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzS, hzl⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨(hS'm z).mpr ⟨hzS, ?_⟩, hzl⟩
        intro hz0
        have hzuv : z ∈ line[ℝ, u, v] := (hL0line z).mp hz0
        have hwuv : w ∈ line[ℝ, u, v] := (hL0line w).mp hw0
        have e1 : line[ℝ, w, z] = line[ℝ, w, x] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ w x) hzl (Ne.symm hzw)
        have e2 : line[ℝ, w, z] = line[ℝ, u, v] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hwuv hzuv (Ne.symm hzw)
        apply hx0
        rw [hL0line, ← e2, e1]
        exact right_mem_affineSpan_pair ℝ w x
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw, left_mem_affineSpan_pair ℝ w x⟩),
        l4_four hl4]
    have hcolE : P.filter (fun q => q.1 = (φ x).1) =
        (S'.filter (fun z => z ∈ line[ℝ, u, x])).image φ := by
      apply Finset.Subset.antisymm (hcol x hxS hx0)
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hzS', hzl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hz0⟩ := (hS'm z).mp hzS'
      exact Finset.mem_filter.mpr ⟨hPin z hzS hz0, ((hf0 x z hx0 hz0).mpr hzl).symm⟩
    have hrowE : P.filter (fun q => q.2 = (φ x).2) =
        (S'.filter (fun z => z ∈ line[ℝ, v, x])).image φ := by
      apply Finset.Subset.antisymm (hrow x hxS hx0)
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hzS', hzl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hz0⟩ := (hS'm z).mp hzS'
      exact Finset.mem_filter.mpr ⟨hPin z hzS hz0, ((hf1 x z hx0 hz0).mpr hzl).symm⟩
    have hu3 := hexact u hu hL0u (Ne.symm hxu) hlu
    have hv3 := hexact v hv hL0v (Ne.symm hxv) hlv
    rw [show P.filter (fun q => q = q) = P by simp,
      Finset.inter_eq_right.mpr (Finset.image_subset_image (Finset.filter_subset _ _))] at hu3 hv3
    constructor
    · rw [hcolE]; exact hu3
    · rw [hrowE]; exact hv3

end OMAProof81693H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1.H1 := OMAProof81693H1.main
