import OMAStatements.S_oeis_a290653

/-!
# Signed side lengths for perfect dissections

A tile of integer side length is a translate of a signed scalar multiple of
the outer triangle. The first step establishes this for arbitrary real
vertices, without an edge-to-edge assumption. The second step can search
placements specified by one signed integer and one translation per tile.
The signs distinguish the two orientations. This implements the alignment
observation of Drápal and Hämäläinen, §2 (arXiv:0910.5199).

Credit: @csjune
-/

open Set OMA.S_oeis_a290653

namespace OMA.R_oeis_a290653_R2

/-- The geometric normalization is independent of perfectness. -/
def H1 : Prop := ∀ (n : ℕ) (L : ℝ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
  IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) →
  (⋃ i, T i) = S → (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
  ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = s i ∧ T i = (fun x => ((d : ℝ) / L) • x + v) '' S

/-- Search a single frame using distinct signed integer sizes and translation vectors.
The cover and its nonoverlap are exact, including at T-junctions. -/
def H2 : Prop := IsLeast {n : ℕ | 2 ≤ n ∧
  ∃ (L : ℝ) (S : Set Plane) (d : Fin n → ℤ) (v : Fin n → Plane),
    IsEquilateralTriangle L S ∧ (∀ i, d i ≠ 0) ∧ Function.Injective d ∧
    (let T := fun i => (fun x => ((d i : ℝ) / L) • x + v i) '' S
     (⋃ i, T i) = S ∧ (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
     ∀ i j, i ≠ j → ∀ w : Plane, T j ≠ (fun x => x + w) '' T i)} 15

theorem scaled_distance (k : ℝ) (v x y : Plane) :
    dist (k • x + v) (k • y + v) = |k| * dist x y := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

theorem scaled_triangle {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S)
    {k : ℝ} (hk : k ≠ 0) (v : Plane) :
    IsEquilateralTriangle (|k| * L) ((fun x => k • x + v) '' S) := by
  obtain ⟨hs,p,q,r,pq,qr,rp,rfl⟩ := outer
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  refine ⟨mul_pos (abs_pos.mpr hk) hs, k • p+v,k • q+v,k • r+v,
    by rw [scaled_distance,pq],by rw [scaled_distance,qr],by rw [scaled_distance,rp],?_⟩
  have image := F.image_convexHull {p,q,r}
  simp only [Set.image_insert_eq,Set.image_singleton] at image
  exact image

theorem triangle_diameter {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S) :
    Metric.diam S = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,rfl⟩ := outer
  rw [convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le pos.le ?_) ?_
  · intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl|rfl|rfl) <;> rcases hy with (rfl|rfl|rfl) <;> grind [dist_comm,dist_self]
  · rw [← pq]
    exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (by simp) (by simp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro geom classified
  obtain ⟨⟨two,L,S,d,v,outer,nz,_inj,cover,dis,perfect⟩,lower⟩ := classified
  refine ⟨⟨two,L,S,fun i => (d i).natAbs,
    fun i => (fun x => ((d i : ℝ)/L) • x+v i) '' S,outer,?_,cover,dis,perfect⟩,?_⟩
  · intro i
    have ne : (d i : ℝ)/L ≠ 0 := div_ne_zero (by exact_mod_cast nz i) outer.1.ne'
    have side : |(d i : ℝ)/L| * L = ((d i).natAbs : ℝ) := by
      rw [abs_div,abs_of_pos outer.1,div_mul_cancel₀ _ outer.1.ne']
      simp
    exact side ▸ scaled_triangle outer ne (v i)
  · intro n hn
    obtain ⟨two,L,S,s,T,outer,tiles,cover,dis,perfect⟩ := hn
    choose d v size place using geom n L S s T outer tiles cover dis
    have nz (i : Fin n) : d i ≠ 0 := by
      intro zero
      have h := size i
      rw [zero,Int.natAbs_zero] at h
      have pos := (tiles i).1
      simp [← h] at pos
    have inj : Function.Injective d := by
      intro i j eq
      by_contra ne
      apply perfect i j ne (v j-v i)
      rw [place j,place i,Set.image_image,eq]
      congr 1
      funext x
      abel
    apply lower
    exact ⟨two,L,S,d,v,outer,nz,inj,by simpa only [← place] using And.intro cover (And.intro dis perfect)⟩

end OMA.R_oeis_a290653_R2
