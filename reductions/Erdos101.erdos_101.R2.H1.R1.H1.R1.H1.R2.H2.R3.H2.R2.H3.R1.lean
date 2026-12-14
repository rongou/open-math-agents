import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

/-!
This reduces the four-cycle defect collision step of @mattdorman's reduction to
two pinned incidence statements, for external and internal marked centres.
For a collinear triple (x,y,z), the signed multiplier taking x-y to z-y can
be read off in one scalar projection which separates the whole finite point set.
For each ordered pair of start points the proposed incidence equations use only
two marked lines at a time and allow their own scalar k. If at least c n² start
pairs each have at least c n + 1 common ends realizing one k, pairing distinct
ends yields at least c³ n⁴ zero-defect rectangles. Taking their ordered square
gives collision density at least c⁶. The pinned incidence bounds are open.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2_H3_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private theorem exists_projection (S : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t) (S : Set ℝ²) := by
  let projection := (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1)
  classical
  let bad := (S ×ˢ S).image (fun q => (q.2 0 - q.1 0) / (q.1 1 - q.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro x hx y hy h
  change x 0 + t * x 1 = y 0 + t * y 1 at h
  have h₁ : x 1 = y 1 := by
    by_contra hne
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hne)).2
    change y 0 - x 0 = t * (x 1 - y 1)
    linarith only [h, mul_sub t (x 1) (y 1)]
  rw [h₁] at h
  ext i
  fin_cases i
  · exact add_right_cancel h
  · exact h₁

private theorem projection_triple {x y z : ℝ²} {t : ℝ}
    (hx : x ≠ y) (hz : z ≠ y) (hp : (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t x ≠ (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y)
    (hl : z ∈ line[ℝ, x, y]) :
    Real.log (dist z y) - Real.log (dist x y) =
        Real.log ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t z - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y) -
          Real.log ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t x - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y) ∧
    (0 < inner ℝ (z-y) (x-y) ↔
       0 < ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t z - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y) * ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t x - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y)) ∧
    (inner ℝ (z-y) (x-y) < 0 ↔
       ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t z - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y) * ((fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t x - (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1) t y) < 0) := by
  let projection := (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1)
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_rev_eq.mp hl
  have hv : z-y = a • (x-y) := by
    rw [← ha, AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]
    abel
  have hscale (i : Fin 2) : z i - y i = a * (x i - y i) := by
    exact congrArg (fun u : ℝ² => u i) hv
  have hr : projection t z - projection t y = a * (projection t x - projection t y) := by
    dsimp [projection]
    linear_combination hscale 0 + t * hscale 1
  have hdist : dist z y = |a| * dist x y := by
    simp only [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hz (sub_eq_zero.mp (by simpa using hv))
  have hi : inner ℝ (z-y) (x-y) = a * ‖x-y‖^2 := by
    rw [hv, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hnorm : 0 < ‖x-y‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have hproj : 0 < (projection t x - projection t y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  have heq : (projection t z - projection t y) * (projection t x - projection t y) =
      a * (projection t x - projection t y)^2 := by rw [hr]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdist, hr, Real.log_mul (abs_ne_zero.mpr ha0) (dist_ne_zero.mpr hx),
      Real.log_mul ha0 (sub_ne_zero.mpr hp), Real.log_abs]
    ring
  · rw [hi, heq, mul_pos_iff_of_pos_right hnorm, mul_pos_iff_of_pos_right hproj]
  · rw [hi, heq]
    simp [mul_neg_iff, hnorm, hproj, not_lt_of_ge hnorm.le, not_lt_of_ge hproj.le]

private theorem count_pinned {S : Finset ℝ²}
    (E : Finset (S × S)) (w : S × S → ℝ) (c : ℝ) (hc : 0 < c)
    (P : Finset (S × S)) (W : S × S → Finset S) (l : S × S → ℝ)
    (hP : c * (Fintype.card S : ℝ)^2 ≤ P.card)
    (hrows : ∀ p ∈ P, p.1 ≠ p.2)
    (hW : ∀ p ∈ P, c * (Fintype.card S : ℝ) + 1 ≤ (W p).card)
    (hlabel : ∀ p ∈ P, ∀ z ∈ W p, (p.1,z) ∈ E ∧ (p.2,z) ∈ E ∧
      w (p.1,z) - w (p.2,z) = l p) :
    let Q := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
    let δ := fun q : (S × S) × (S × S) => w q.1 - w (q.1.1,q.2.2) + w q.2 - w (q.2.1,q.1.2)
    c^6 * (Q.card : ℝ)^2 ≤ (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) := by
  classical
  let rectangles (E : Finset (S × S)) := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
  let defect (w : S × S → ℝ) (q : (S × S) × (S × S)) := w q.1 - w (q.1.1,q.2.2) + w q.2 - w (q.2.1,q.1.2)
  let n : ℝ := Fintype.card S
  let Q := rectangles E
  let Z := Q.filter (fun q => defect w q = 0)
  let F := P.sigma (fun p => (W p).offDiag)
  let f : (Σ _p : S × S, S × S) → (S × S) × (S × S) :=
    fun s => ((s.1.1,s.2.1),(s.1.2,s.2.2))
  have hF : F.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      rcases s with ⟨p,z,z'⟩
      obtain ⟨hp, hz⟩ := Finset.mem_sigma.mp hs
      obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp hz
      obtain ⟨ha,hb,hd⟩ := hlabel p hp z h₁
      obtain ⟨ha',hb',hd'⟩ := hlabel p hp z' h₂
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb'⟩,
        hrows p hp,hne,ha',hb⟩, ?_⟩
      change w (p.1,z) - w (p.1,z') + w (p.2,z') - w (p.2,z) = 0
      linarith
    · intro a _ b _ h
      have g := congrArg (fun q : (S × S) × (S × S) =>
        (⟨(q.1.1,q.2.1),(q.1.2,q.2.2)⟩ : Σ _ : S × S, S × S)) h
      exact g
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcn : 0 ≤ c*n := mul_nonneg hc.le hn
  have hper (p) (hp : p ∈ P) : (c*n)^2 ≤ ((W p).offDiag.card : ℝ) := by
    have hw : c*n + 1 ≤ ((W p).card : ℝ) := hW p hp
    have hpos : 0 < (W p).card := by
      by_contra! h
      have hz : (W p).card = 0 := Nat.eq_zero_of_le_zero h
      rw [hz, Nat.cast_zero] at hw
      linarith
    have hsub : (W p).card ≤ (W p).card * (W p).card :=
      Nat.le_mul_of_pos_right _ hpos
    rw [Finset.offDiag_card, Nat.cast_sub hsub, Nat.cast_mul]
    nlinarith [mul_le_mul (show c*n ≤ ((W p).card : ℝ) by linarith)
      (show c*n ≤ ((W p).card : ℝ)-1 by linarith) hcn (Nat.cast_nonneg (W p).card)]
  have hsum : (P.card : ℝ) * (c*n)^2 ≤ (F.card : ℝ) := by
    dsimp only [F]
    rw [Finset.card_sigma, Nat.cast_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hper
  have hZ : c^3 * n^4 ≤ (Z.card : ℝ) := by
    calc
      c^3 * n^4 = (c*n^2) * (c*n)^2 := by ring
      _ ≤ (P.card : ℝ) * (c*n)^2 := mul_le_mul_of_nonneg_right hP (sq_nonneg _)
      _ ≤ (F.card : ℝ) := hsum
      _ ≤ (Z.card : ℝ) := by exact_mod_cast hF
  have hQnat : Q.card ≤ Fintype.card ((S × S) × (S × S)) := Finset.card_le_univ _
  have hQ : (Q.card : ℝ) ≤ n^4 := by
    simpa [Fintype.card_prod, n, pow_succ, mul_assoc] using
      (show (Q.card : ℝ) ≤ Fintype.card ((S × S) × (S × S)) by exact_mod_cast hQnat)
  have hmono : c^3 * (Q.card : ℝ) ≤ (Z.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hQ (by positivity)).trans hZ
  have hpair : Z ×ˢ Z ⊆ (Q ×ˢ Q).filter (fun r => defect w r.1 = defect w r.2) := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hr
    obtain ⟨h₁,e₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂,e₂⟩ := Finset.mem_filter.mp h₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,e₁.trans e₂.symm⟩
  calc
    c^6 * (Q.card : ℝ)^2 = (c^3 * (Q.card : ℝ)) * (c^3 * (Q.card : ℝ)) := by ring
    _ ≤ (Z.card : ℝ) * (Z.card : ℝ) := mul_le_mul hmono hmono (by positivity) (by positivity)
    _ = ((Z ×ˢ Z).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hpair

private theorem from_pinned {S : Finset ℝ²} (T : Finset (S × S × S)) (t : ℝ)
    (y : S × S → ℝ) (w : S × S → ℝ) {c : ℝ} (hc : 0 < c) :
  let f := fun x : S => (x : ℝ²) 0 + t * (x : ℝ²) 1
  let E := T.image (fun e => (e.1,e.2.2))
  let u := fun e : S × S => f e.2 - y e
  let v := fun e : S × S => f e.1 - y e
  (∃ P :Finset (S × S), c * (S.card : ℝ)^2 ≤ P.card ∧
    ∀ p ∈ P, p.1 ≠ p.2 ∧ ∃ k : ℝ,
      c * (S.card : ℝ) + 1 ≤ ((Finset.univ.filter (fun z : S =>
        (p.1,z) ∈ E ∧ (p.2,z) ∈ E ∧ u (p.1,z) * v (p.2,z) =
          k * (v (p.1,z) * u (p.2,z)))).card : ℝ)) →
  (∀ e ∈ E, u e ≠ 0 ∧ v e ≠ 0 ∧ w e = Real.log (u e) - Real.log (v e)) →
  let Q := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
  let δ := fun q : (S × S) × (S × S) => w q.1 - w (q.1.1,q.2.2) + w q.2 - w (q.2.1,q.1.2)
  c^6 * (Q.card : ℝ)^2 ≤ (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) := by
  classical
  intro f E u v hp hweights
  obtain ⟨P,hP,h⟩ := hp
  let k := fun p : S × S => if hm : p ∈ P then ((h p hm).2).choose else 0
  let W := fun p : S × S => Finset.univ.filter (fun z : S =>
    (p.1,z) ∈ E ∧ (p.2,z) ∈ E ∧ u (p.1,z) * v (p.2,z) = k p * (v (p.1,z) * u (p.2,z)))
  dsimp only
  refine count_pinned E w c hc P W (fun p => Real.log (k p)) ?_ ?_ ?_ ?_
  · simpa only [Fintype.card_coe] using hP
  · intro p hp
    exact (h p hp).1
  · intro p hp
    simpa only [W,k,dif_pos hp,Fintype.card_coe,u,v,E] using ((h p hp).2).choose_spec
  · intro p hp z hz
    obtain ⟨h₁,h₂,he⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hu₁,hv₁,hw₁⟩ := hweights _ h₁
    obtain ⟨hu₂,hv₂,hw₂⟩ := hweights _ h₂
    have hk : k p ≠ 0 := by
      intro hk
      rw [hk, zero_mul] at he
      exact (mul_ne_zero hu₁ hv₂) he
    have hl := congrArg Real.log he
    rw [Real.log_mul hu₁ hv₂, Real.log_mul hk (mul_ne_zero hv₁ hu₂),
      Real.log_mul hv₁ hu₂] at hl
    refine ⟨h₁,h₂,?_⟩
    rw [hw₁,hw₂]
    linarith

/-- Pinned two-line ratio concentration for external marked centres. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
  N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T : Finset (S × S × S),
  (ExplicitDisjoint T ∧
  (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
  (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)) →
  μ * (S.card : ℝ)^2 ≤ T.card → (∀ e ∈ T, (μ / 2) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
    (μ / 2) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
  ∀ (t : ℝ) (y : S × S → ℝ),
  let f := fun x : S => (x : ℝ²) 0 + t * (x : ℝ²) 1
  Function.Injective f → (∀ e ∈ T, y (e.1,e.2.2) = f e.2.1) →
  (∀ e ∈ T, 0 < (f e.2.2 - f e.2.1) * (f e.1 - f e.2.1)) →
  let E := T.image (fun e => (e.1,e.2.2))
  let u := fun e : S × S => f e.2 - y e
  let v := fun e : S × S => f e.1 - y e
  ∃ P :Finset (S × S), c * (S.card : ℝ)^2 ≤ P.card ∧
    ∀ p ∈ P, p.1 ≠ p.2 ∧ ∃ k : ℝ,
      c * (S.card : ℝ) + 1 ≤ ((Finset.univ.filter (fun z : S =>
        (p.1,z) ∈ E ∧ (p.2,z) ∈ E ∧ u (p.1,z) * v (p.2,z) =
          k * (v (p.1,z) * u (p.2,z)))).card : ℝ)

/-- Pinned two-line ratio concentration for internal marked centres. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
  N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T : Finset (S × S × S),
  (ExplicitDisjoint T ∧
  (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
  (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)) →
  μ * (S.card : ℝ)^2 ≤ T.card → (∀ e ∈ T, (μ / 2) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
    (μ / 2) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
  ∀ (t : ℝ) (y : S × S → ℝ),
  let f := fun x : S => (x : ℝ²) 0 + t * (x : ℝ²) 1
  Function.Injective f → (∀ e ∈ T, y (e.1,e.2.2) = f e.2.1) →
  (∀ e ∈ T, (f e.2.2 - f e.2.1) * (f e.1 - f e.2.1) < 0) →
  let E := T.image (fun e => (e.1,e.2.2))
  let u := fun e : S × S => f e.2 - y e
  let v := fun e : S × S => f e.1 - y e
  ∃ P :Finset (S × S), c * (S.card : ℝ)^2 ≤ P.card ∧
    ∀ p ∈ P, p.1 ≠ p.2 ∧ ∃ k : ℝ,
      c * (S.card : ℝ) + 1 ≤ ((Finset.univ.filter (fun z : S =>
        (p.1,z) ∈ E ∧ (p.2,z) ∈ E ∧ u (p.1,z) * v (p.2,z) =
          k * (v (p.1,z) * u (p.2,z)))).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H3 := by
  classical
  intro hext hint μ hμ
  obtain ⟨c₁,hc₁,N₁,h₁⟩ := hext μ hμ
  obtain ⟨c₂,hc₂,N₂,h₂⟩ := hint μ hμ
  refine ⟨min (c₁^6) (c₂^6), lt_min (by positivity) (by positivity), max N₁ N₂, ?_⟩
  intro S hN hcap T w ht hsize hs hdeg
  let projection := (fun (t : ℝ) (p : ℝ²) => p 0 + t * p 1)
  let rectangles (E : Finset (S × S)) := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
  let defect (w : S × S → ℝ) (q : (S × S) × (S × S)) := w q.1 - w (q.1.1,q.2.2) + w q.2 - w (q.2.1,q.1.2)
  obtain ⟨hd,hi,hgeom,hcolor,hw⟩ := ht
  have hm := And.intro hd (And.intro hi (And.intro hgeom hcolor))
  obtain ⟨t,ht⟩ := exists_projection S
  have hinj : Function.Injective (fun x : S => projection t x) := by
    intro x y h
    exact Subtype.ext (ht x.property y.property h)
  let y := fun e : S × S =>
    if h : ∃ z : S, (e.1,z,e.2) ∈ T then projection t h.choose else 0
  have hy (e) (he : e ∈ T) : y (e.1,e.2.2) = projection t e.2.1 := by
    obtain ⟨x,b,z⟩ := e
    have hex : ∃ b' : S, (x,b',z) ∈ T := ⟨b,he⟩
    have hb : hex.choose = b := hd.inj₁ hex.choose_spec he
    simp only [y,dif_pos hex,hb]
  have hdata (e) (he : e ∈ T) :=
    projection_triple (t := t) (Subtype.coe_ne_coe.mpr (hgeom e he).1)
      (Subtype.coe_ne_coe.mpr (hgeom e he).2.2.1.symm)
      (fun h => (hgeom e he).1 (hinj h)) (hgeom e he).2.2.2.1
  let E : Finset (S × S) := T.image (fun e => (e.1,e.2.2))
  have hweights : ∀ (e : S × S), e ∈ E → projection t e.2 - y e ≠ 0 ∧ projection t e.1 - y e ≠ 0 ∧
      w e = Real.log (projection t e.2 - y e) - Real.log (projection t e.1 - y e) := by
    intro e he
    change e ∈ T.image (fun g : S × S × S => (g.1,g.2.2)) at he
    obtain ⟨g,hg,hge⟩ := Finset.mem_image.mp he
    subst e
    rw [hy g hg]
    exact ⟨sub_ne_zero.mpr (fun h => (hgeom g hg).2.2.1.symm (hinj h)),
      sub_ne_zero.mpr (fun h => (hgeom g hg).1 (hinj h)), (hw g hg).trans (hdata g hg).1⟩
  dsimp only
  rcases hs with he | he
  · have hpin := h₁ S ((le_max_left ..).trans hN) hcap T hm hsize hdeg t y hinj hy
      (fun e he' => (hdata e he').2.1.mp (he e he'))
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans
      (from_pinned T t y w hc₁ hpin hweights)
  · have hpin := h₂ S ((le_max_right ..).trans hN) hcap T hm hsize hdeg t y hinj hy
      (fun e he' => (hdata e he').2.2.mp (he e he'))
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans
      (from_pinned T t y w hc₂ hpin hweights)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2_H3_R1
