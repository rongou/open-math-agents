import OMAStatements.S_mo_180600
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

-- Discharging crux
-- ∀ M : PlanarCubicMap, noSmallFaces M →
--   (∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → 7 ≤ M.sides v) →
--   finSum M.F (fun f => (6 : Int) - (M.sides f : Int)) ≤ 0.

open OMA.S_mo_180600
open scoped BigOperators

private def bit (b : Bool) : Int := if b then 1 else 0

private theorem finSum_eq_sum (n : Nat) (w : Fin n → Int) :
    finSum n w = ∑ i, w i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

private theorem count_eq_sum (n : Nat) (p : Fin n → Bool) :
    (finCount n p : Int) = ∑ i, bit (p i) := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    change (∑ i : Fin n, bit (p i.castSucc)) +
      ((if p (Fin.last n) then 1 else 0 : Nat) : Int) =
      (∑ i : Fin n, bit (p i.castSucc)) + bit (p (Fin.last n))
    cases p (Fin.last n) <;> simp [bit]

private theorem pentNeighbors_bound (M : PlanarCubicMap)
    (hsep : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5)
    (f : Fin M.F) (hf : 2 ≤ M.sides f) : 2 * pentNeighbors M f ≤ M.sides f := by
  let p : Fin (M.sides f) → Bool := fun k => isPentagon M (M.nbr f k)
  let : NeZero (M.sides f) := ⟨by omega⟩
  have hrotate (k : Fin (M.sides f)) :
      finRotate (M.sides f) k =
        ⟨(k.val + 1) % M.sides f, Nat.mod_lt _ (M.sides_pos f)⟩ := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < M.sides f by omega)]
  have hpoint (k : Fin (M.sides f)) :
      bit (p k) + bit (p (finRotate (M.sides f) k)) ≤ 1 := by
    cases h₁ : p k <;> cases h₂ : p (finRotate (M.sides f) k) <;> simp [bit]
    have hadj := M.trivalent_cycle f k
    rw [← hrotate k] at hadj
    have h₁' : M.sides (M.nbr f k) = 5 := by simpa [p, isPentagon] using h₁
    have h₂' : M.sides (M.nbr f (finRotate (M.sides f) k)) = 5 := by
      simpa [p, isPentagon] using h₂
    exact (hsep _ _ hadj h₁' h₂').elim
  -- Each pentagon is counted twice when summing over consecutive pairs.
  have hsum : (∑ k, (bit (p k) + bit (p (finRotate (M.sides f) k)))) ≤
      ∑ _ : Fin (M.sides f), (1 : Int) :=
    Finset.sum_le_sum (fun k _ => hpoint k)
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate (M.sides f)) (fun k => bit (p k))] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [← count_eq_sum] at hsum
  change 2 * finCount (M.sides f) p ≤ M.sides f
  omega

private theorem sum_neighbors (M : PlanarCubicMap) (u : Fin M.F) (w : Fin M.F → Int) :
    (∑ k : Fin (M.sides u), w (M.nbr u k)) =
      ∑ v : Fin M.F, if M.adj u v = true then w v else 0 := by
  symm
  calc
    _ = ∑ v ∈ Finset.univ.image (M.nbr u), (if M.adj u v = true then w v else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have h : M.adj u v ≠ true := by
        intro ha
        obtain ⟨k, hk⟩ := (M.adj_iff u v).mp ha
        exact hv (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [h]
    _ = ∑ v ∈ Finset.univ.image (M.nbr u), w v := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hv
      rw [if_pos ((M.adj_iff u v).mpr ⟨k, hk⟩)]
    _ = _ := Finset.sum_image (fun a _ b _ h => M.nbr_inj u a b h)

private theorem sum_pentNeighbors (M : PlanarCubicMap) :
    (∑ f : Fin M.F, (pentNeighbors M f : Int)) =
      5 * (finCount M.F (isPentagon M) : Int) := by
  -- Count incidences with pentagons by either endpoint.
  calc
    _ = ∑ f : Fin M.F, ∑ g : Fin M.F, (if M.adj f g = true then bit (isPentagon M g) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [pentNeighbors, count_eq_sum]
      exact sum_neighbors M f (fun g => bit (isPentagon M g))
    _ = ∑ g : Fin M.F, ∑ f : Fin M.F, (if M.adj g f = true then bit (isPentagon M g) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro f _
      rw [M.adj_symm f g]
    _ = ∑ g : Fin M.F, (M.sides g : Int) * bit (isPentagon M g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← sum_neighbors M g (fun _ => bit (isPentagon M g))]
      simp
    _ = _ := by
      rw [count_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : M.sides g = 5 <;> simp [isPentagon, bit, hg]

private theorem nonpositive_curvature (M : PlanarCubicMap) (hsmall : noSmallFaces M)
    (hlarge : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → 7 ≤ M.sides v) :
    finSum M.F (fun f => (6 : Int) - (M.sides f : Int)) ≤ 0 := by
  have hsep (u v : Fin M.F) (huv : M.adj u v = true) (hu : M.sides u = 5) :
      M.sides v ≠ 5 := by
    have := hlarge u v huv hu
    omega
  -- Multiply each face's curvature by five and send one unit to each neighbor
  -- of each pentagon.
  have hcharge (f : Fin M.F) :
      5 * ((6 : Int) - (M.sides f : Int)) + (pentNeighbors M f : Int) -
        5 * bit (isPentagon M f) ≤ 0 := by
    have hmin := hsmall f
    by_cases hf : 7 ≤ M.sides f
    · have hb := pentNeighbors_bound M hsep f (by omega)
      have hnot : M.sides f ≠ 5 := by omega
      simp [isPentagon, bit, hnot]
      omega
    · have hz : (pentNeighbors M f : Int) = 0 := by
        rw [pentNeighbors, count_eq_sum]
        apply Finset.sum_eq_zero
        intro k _
        have hn : M.sides (M.nbr f k) ≠ 5 := by
          intro h5
          have hadj := (M.adj_iff f (M.nbr f k)).mpr ⟨k, rfl⟩
          rw [M.adj_symm f (M.nbr f k)] at hadj
          exact hf (hlarge _ _ hadj h5)
        simp [isPentagon, bit, hn]
      by_cases h5 : M.sides f = 5
      · simp [hz, isPentagon, bit, h5]
      · simp [hz, isPentagon, bit, h5]
        omega
  have htotal := Finset.sum_nonpos (s := Finset.univ) (fun f _ => hcharge f)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_pentNeighbors, ← count_eq_sum, ← finSum_eq_sum] at htotal
  omega

private def ringAdj {n d : Nat} (rings : Fin n → Fin d → Fin n)
    (u v : Fin n) : Bool :=
  decide (∃ k : Fin d, rings u k = v)

private def mapFromRings {n d : Nat} (rings : Fin n → Fin d → Fin n)
    (pos : 1 ≤ d)
    (symm : ∀ u v, ringAdj rings u v = ringAdj rings v u)
    (irrefl : ∀ u, ringAdj rings u u = false)
    (inj : ∀ u a b, rings u a = rings u b → a = b)
    (cycle : ∀ u (k : Fin d),
      ringAdj rings (rings u k) (rings u ⟨(k.val + 1) % d, Nat.mod_lt _ pos⟩) = true)
    (curv : finSum n (fun _ => (6 : Int) - (d : Int)) = 12) : PlanarCubicMap where
  F := n
  sides := fun _ => d
  adj := ringAdj rings
  nbr := rings
  sides_pos := fun _ => pos
  adj_symm := symm
  adj_irrefl := irrefl
  nbr_inj := inj
  adj_iff := fun u v => by simp [ringAdj]
  trivalent_cycle := cycle
  euler := curv

-- Rows give the cyclic neighbor orders in each example's dual graph.
private def cubeRings : Fin 6 → Fin 4 → Fin 6 :=
  ![![1, 2, 3, 4],
    ![0, 4, 5, 2],
    ![0, 1, 5, 3],
    ![0, 2, 5, 4],
    ![0, 3, 5, 1],
    ![1, 2, 3, 4]]

private def cubeMap : PlanarCubicMap :=
  mapFromRings cubeRings (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def dodecahedronRings : Fin 12 → Fin 5 → Fin 12 :=
  ![![1, 2, 3, 4, 5],
    ![0, 5, 10, 6, 2],
    ![0, 1, 6, 7, 3],
    ![0, 2, 7, 8, 4],
    ![0, 3, 8, 9, 5],
    ![0, 4, 9, 10, 1],
    ![11, 10, 1, 2, 7],
    ![11, 6, 2, 3, 8],
    ![11, 7, 3, 4, 9],
    ![11, 8, 4, 5, 10],
    ![11, 9, 5, 1, 6],
    ![6, 7, 8, 9, 10]]

private def dodecahedronMap : PlanarCubicMap :=
  mapFromRings dodecahedronRings (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cube_example :
    ∃ M : PlanarCubicMap, M.F = 6 ∧ ∀ f : Fin M.F, M.sides f = 4 :=
  ⟨cubeMap, rfl, fun _ => rfl⟩

private theorem dodecahedron_example :
    ∃ M : PlanarCubicMap,
      M.F = 12 ∧ noSmallFaces M ∧ finCount M.F (isPentagon M) = 12 ∧
      ∀ u v : Fin M.F, M.adj u v = true → ¬ (M.sides u = 5 ∧ M.sides v = 6) := by
  refine ⟨dodecahedronMap, rfl, fun _ => le_rfl, by decide, ?_⟩
  intro u v _ h
  exact (by decide : (5 : Nat) ≠ 6) h.2

private theorem small_face (M : PlanarCubicMap) : ∃ f : Fin M.F, M.sides f ≤ 5 := by
  by_contra h
  have htotal : (∑ f : Fin M.F, ((6 : Int) - (M.sides f : Int))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro f _
    have hs : ¬ M.sides f ≤ 5 := fun hf => h ⟨f, hf⟩
    omega
  rw [← finSum_eq_sum, M.euler] at htotal
  omega

private theorem many_pentagons (M : PlanarCubicMap) (hsmall : noSmallFaces M) :
    12 ≤ finCount M.F (isPentagon M) := by
  have hpoint (f : Fin M.F) : (6 : Int) - (M.sides f : Int) ≤ bit (isPentagon M f) := by
    have hmin := hsmall f
    by_cases h5 : M.sides f = 5
    · simp [isPentagon, bit, h5]
    · simp [isPentagon, bit, h5]
      omega
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hpoint f)
  rw [← finSum_eq_sum, M.euler, ← count_eq_sum] at htotal
  omega

private theorem pentagon_near_small (M : PlanarCubicMap) (hsmall : noSmallFaces M) :
    ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  by_contra h
  have hlarge (u v : Fin M.F) (huv : M.adj u v = true) (hu : M.sides u = 5) :
      7 ≤ M.sides v := by
    have hv : ¬ M.sides v ≤ 6 := fun hv => h ⟨u, v, huv, hu, hv⟩
    omega
  have htotal := nonpositive_curvature M hsmall hlarge
  rw [M.euler] at htotal
  omega

theorem OMA.solution : type_of% @OMA.S_mo_180600.main := by
  exact ⟨small_face, many_pentagons, pentNeighbors_bound, pentagon_near_small,
    cube_example, dodecahedron_example⟩
