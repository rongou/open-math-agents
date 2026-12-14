import FormalConjectures.ErdosProblems.«91»
/-! # A polynomial bound for planar two-distance sets -/
-- The polynomial lower bound is from the merged proof by @steveDOTdigital.
-- The wheel certificate counts squared distances directly in the given coordinates.
open Finset EuclideanGeometry
namespace OMA.Wheel
private theorem qb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i j, i ≠ j → let d := (x i - x j)^2 + (y i - y j)^2; d = a ∨ d = b) :
    Fintype.card ι ≤ 6 := by
  classical
  let v (i : ι) : Fin 6 → ℝ := ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]
  by_contra! hcard
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent ℝ v => by
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, c i • LinearMap.proj i
  let T := L.comp (L.compLeft ι)
  let P (f g : ι → ℝ) (i j : ι) := f i * g j
  have hL (k : Fin 6) : L (fun i => v i k) = 0 := by
    simpa [L, Finset.sum_apply] using congrFun hc k
  have hP (f g : ι → ℝ) : T (P f g) = L f * L g := by
    change L (fun i => L (f i • g)) = _
    simp_rw [map_smul, smul_eq_mul]
    simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using L.map_smul (L g) f
  let K (i j : ι) := (((x i-x j)^2+(y i-y j)^2)-a)*(((x i-x j)^2+(y i-y j)^2)-b)
  let q : ι → ℝ := (fun i => x i ^ 2) + (fun i => y i ^ 2)
  let one : ι → ℝ := fun _ => 1
  simp [v, Fin.forall_fin_succ] at hL
  have he : K = P (fun i => q i^2 - (a+b)*q i + a*b) one +
      P one (fun i => q i^2 - (a+b)*q i) +
      P (fun i => 2*q i) q +
      P (fun i => (a+b-4*q i)*x i) x +
      P x (fun i => (a+b-4*q i)*x i) +
      P (fun i => (a+b-4*q i)*y i) y +
      P y (fun i => (a+b-4*q i)*y i) +
      P (fun i => 4*x i^2) (fun i => x i^2) +
      P (fun i => 8*x i*y i) (fun i => x i*y i) +
      P (fun i => 4*y i^2) (fun i => y i^2) := by
    funext i j
    simp only [K, P, q, one, Pi.add_apply]
    ring
  have hzero : T K = 0 := by
    rw [he]
    simp only [map_add, hP, q, one, hL,
      zero_mul, mul_zero, add_zero]
  have hd (i j : ι) : K i j = if i = j then a*b else 0 := by
    split_ifs with hij
    · subst j; simp [K]
    · rcases h i j hij with hh | hh <;> simp [K, hh]
  have hpos : 0 < T K := by
    have eqn : T K = ∑ i, c i ^ 2 * (a*b) := by
      simp [T, L, hd, mul_ite, sq, mul_assoc]
    rw [eqn]
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, mem_univ _, by positivity⟩
  linarith
private theorem cover {s : Finset ℝ} (hc : s.card ≤ 2) (hp : ∀ t ∈ s, 0 < t) :
    ∃ r > 0, ∃ u > 0, ∀ t ∈ s, t = r ∨ t = u := by
  rcases Nat.eq_zero_or_pos s.card with hz | hz
  · exact ⟨1, one_pos, 1, one_pos, by simp [Finset.card_eq_zero.mp hz]⟩
  by_cases ho : s.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp ho
    exact ⟨r, hp r (by simp), r, hp r (by simp), by simp⟩
  obtain ⟨r,u,_,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  exact ⟨r,hp r (by simp),u,hp u (by simp),by simp⟩

private theorem sl (A : Finset ℝ²) (hc : A.card = 7) : 3 ≤ distinctDistances A := by
  classical
  by_contra! hsmall
  have hp (t : ℝ) (ht : t ∈ distanceSet A) : 0 < t := by
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp ht
    exact dist_pos.mpr (Finset.mem_offDiag.mp h).2.2
  obtain ⟨r,hr,u,hu,h⟩ := cover (s := distanceSet A) (by change distinctDistances A ≤ 2; omega) hp
  simpa [hc] using qb (ι := A) (fun p => p.val 0) (fun p => p.val 1)
    (r^2) (u^2) (sq_pos_of_pos hr) (sq_pos_of_pos hu) (by
      intro i j hij
      have hd : dist i.val j.val ∈ distanceSet A := Finset.mem_image.mpr
        ⟨(i.val,j.val), Finset.mem_offDiag.mpr ⟨i.property,j.property,fun e => hij (Subtype.ext e)⟩,rfl⟩
      have hsq : dist i.val j.val ^ 2 = (i.val 0-j.val 0)^2+(i.val 1-j.val 1)^2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [Real.dist_eq, sq_abs]
      rcases h _ hd with e | e <;> rw [e] at hsq
      · exact Or.inl hsq.symm
      · exact Or.inr hsq.symm)

private theorem upper : distinctDistances Erdos91.wheelSeven ≤ 3 := by
  classical
  let S := distanceSet Erdos91.wheelSeven
  have nn {t : ℝ} (ht : t ∈ S) : 0 ≤ t := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact dist_nonneg
  refine (Finset.card_le_card_of_injOn (s := S) (t := {1, 3, 4}) (fun d : ℝ => d^2)
    ?_ (fun x hx y hy => (sq_eq_sq₀ (nn hx) (nn hy)).mp)).trans Finset.card_le_three
  rintro _ hd
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hp,hq,hne⟩ := Finset.mem_offDiag.mp hpq
  change dist p q ^ 2 ∈ ({1,3,4} : Finset ℝ)
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Erdos91.wheelSeven, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | (norm_num [Real.dist_eq, sq_abs] <;> ring_nf <;> norm_num)

theorem optimal : Erdos91.IsOptimal Erdos91.wheelSeven 7 := by
  classical
  have hc : Erdos91.wheelSeven.card = 7 := by
    norm_num [Erdos91.wheelSeven, Finset.card_insert_of_notMem]
  refine ⟨hc, le_antisymm ?_ (Nat.sInf_le ⟨_,hc,rfl⟩)⟩
  refine upper.trans (le_csInf ⟨_, Erdos91.wheelSeven, hc, rfl⟩ ?_)
  rintro _ ⟨A, hA, rfl⟩
  exact sl A hA

end OMA.Wheel

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.wheelSeven_optimal := OMA.Wheel.optimal
