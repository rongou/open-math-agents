import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

/-! # Reducing larger critical tensor formats to matrix-normal interpolation

Write r for the predicted rank and N for the highest third side at that rank.
One local interpolation statement on the first two axes gives a single group of
independent normals. Ragged partitions then settle all widths with sufficient
integer group capacity. In the remaining formats only r-N independent weighted
relations between matrix normals are needed. A basis of their kernel reconstructs
the third factors and gives the complex tangent witness. -/

namespace FriedlandWeightedEndpoint

namespace LastSliceDual

theorem sampled_outer_iff {K : Type*} [Field K] {a b c r : ℕ}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (hz : Submodule.span K (Set.range z) = ⊤) (T : ((Fin a × Fin b) × Fin c) → K) :
    (∀ k s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*T (ij,k) = 0) ↔
      ∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*(∑ k, z t k*T (ij,k)) = 0 := by
  classical
  let pairing (s : Fin r) (k : Fin c) := ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*T (ij,k)
  have interchange (s t : Fin r) :
      ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*(∑ k, z t k*T (ij,k)) = ∑ k, z t k*pairing s k := by
    simp only [pairing,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro ij _
    ring
  constructor
  · intro h t s
    rw [interchange]
    simp [pairing,h]
  · intro h k s
    let U : Submodule K (Fin c → K) := {
      carrier := {v | ∑ l, v l*pairing s l = 0}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change (∑ l, v l*pairing s l) = 0 at hv
        change (∑ l, w l*pairing s l) = 0 at hw
        change (∑ l, (v l+w l)*pairing s l) = 0
        simp [add_mul,Finset.sum_add_distrib,hv,hw]
      smul_mem' := by
        intro d v hv
        change (∑ l, v l*pairing s l) = 0 at hv
        change (∑ l, (d*v l)*pairing s l) = 0
        simp only [mul_assoc,← Finset.mul_sum,hv,mul_zero] }
    have contain : Submodule.span K (Set.range z) ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact (interchange s t).symm.trans (h t s)
    rw [hz] at contain
    have hk := contain (show Pi.single k (1:K) ∈ (⊤ : Submodule K (Fin c → K)) from trivial)
    change (∑ l, (Pi.single k (1:K) : Fin c → K) l*pairing s l) = 0 at hk
    simpa [Pi.single_apply,ite_mul,pairing] using hk

end LastSliceDual

namespace LastSliceRelation

private lemma row_map {K : Type*} [Field K] {r c : ℕ} (z : Fin r → Fin c → K) :
    (Fintype.linearCombination K z : (Fin r → K) → Fin c → K) =
      fun v k => ∑ t, v t * z t k := by
  funext v k
  simp [Fintype.linearCombination_apply,Finset.sum_apply]

/-- Coordinate form of the hypothesis that the rows span the last factor. -/
theorem span_iff_surjective {K : Type*} [Field K] {r c : ℕ} (z : Fin r → Fin c → K) :
    Submodule.span K (Set.range z) = ⊤ ↔
      Function.Surjective (fun (v : Fin r → K) (k : Fin c) => ∑ t, v t * z t k) := by
  rw [← row_map z]
  exact span_range_eq_top_iff_surjective_fintypeLinearCombination K z

private lemma sum_of_realization {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r c : ℕ} {z : Fin r → Fin c → K} {F : Fin r → E} {T : Fin c → E}
    (hT : ∀ t, F t = ∑ k, z t k • T k) (v : Fin r → K) :
    ∑ t, v t • F t = ∑ k, (∑ t, v t*z t k) • T k := by
  simp_rw [hT,Finset.smul_sum,smul_smul,Finset.sum_smul]
  exact Finset.sum_comm

private lemma decompose (K : Type*) [Field K] {c : ℕ} (s : Fin c → K) :
    s = ∑ k, s k • Pi.single k (1:K) := by
  calc
    _ = ∑ k, Pi.single k (s k) := (Finset.univ_sum_single s).symm
    _ = _ := Finset.sum_congr rfl fun k _ => by
      simpa only [smul_eq_mul,mul_one] using Pi.single_smul' k (s k) (1:K)

/-- Values on a spanning family interpolate linearly if and only if they
satisfy every linear relation among the rows. -/
theorem interpolate_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r c : ℕ} (z : Fin r → Fin c → K) (F : Fin r → E)
    (hz : Function.Surjective (fun (v : Fin r → K) (k : Fin c) => ∑ t, v t*z t k)) :
    (∃ T : Fin c → E, ∀ t, F t = ∑ k, z t k • T k) ↔
      ∀ v : Fin r → K, (∀ k, ∑ t, v t*z t k = 0) → ∑ t, v t • F t = 0 := by
  classical
  constructor
  · rintro ⟨T,hT⟩ v h
    rw [sum_of_realization hT]
    simp [h]
  · intro h
    let Z := Fintype.linearCombination K z
    let Y := Fintype.linearCombination K F
    have hZ : Function.Surjective Z := by simpa only [Z,row_map] using hz
    have hker : LinearMap.ker Z ≤ LinearMap.ker Y := by
      intro v hv
      apply h v
      intro k
      have hv' := congrFun (LinearMap.mem_ker.mp hv) k
      simpa only [Z,row_map,Pi.zero_apply] using hv'
    let L : (Fin c → K) →ₗ[K] E := ((LinearMap.ker Z).liftQ Y hker).comp
      (Z.quotKerEquivOfSurjective hZ).symm.toLinearMap
    have factor (v : Fin r → K) : L (Z v) = Y v := by
      change (LinearMap.ker Z).liftQ Y hker ((Z.quotKerEquivOfSurjective hZ).symm (Z v)) = Y v
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]
    refine ⟨fun k => L (Pi.single k (1:K)),fun t => ?_⟩
    have at_row : L (z t) = F t := by
      simpa only [Z,Y,Fintype.linearCombination_apply_single,one_smul] using factor (Pi.single t 1)
    calc
      F t = L (z t) := at_row.symm
      _ = L (∑ k, z t k • Pi.single k (1:K)) := congrArg L (decompose K (z t))
      _ = _ := by rw [map_sum]; simp only [map_smul]

/-- Any coefficients representing a coordinate unit recover the corresponding
interpolant value as a linear combination of the prescribed values. -/
private lemma recover {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r c : ℕ} {z : Fin r → Fin c → K} {F : Fin r → E} {T : Fin c → E}
    (hT : ∀ t, F t = ∑ k, z t k • T k) {v : Fin r → K} {k : Fin c}
    (hv : (fun j => ∑ t, v t*z t j) = Pi.single k (1:K)) : ∑ t, v t • F t = T k := by
  calc
    ∑ t, v t • F t = ∑ j, (∑ t, v t * z t j) • T j := sum_of_realization hT v
    _ = Fintype.linearCombination K T (Pi.single k 1) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun a : K => a • T j) (congrFun hv j)
    _ = T k := by simp

/-- A spanning family determines the interpolant at every coordinate. -/
theorem interpolant_unique {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r c : ℕ} (z : Fin r → Fin c → K) (F : Fin r → E)
    (hz : Function.Surjective (fun (v : Fin r → K) (k : Fin c) => ∑ t, v t*z t k))
    {T S : Fin c → E} (hT : ∀ t, F t = ∑ k, z t k • T k)
    (hS : ∀ t, F t = ∑ k, z t k • S k) : T = S := by
  funext k
  obtain ⟨v,hv⟩ := hz (Pi.single k 1)
  exact (recover hT hv).symm.trans (recover hS hv)

/-- Zero prescribed values force every coordinate of the interpolant to vanish. -/
theorem interpolant_zero {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r c : ℕ} (z : Fin r → Fin c → K) (F : Fin r → E)
    (hz : Function.Surjective (fun (v : Fin r → K) (k : Fin c) => ∑ t, v t*z t k))
    (hF : ∀ t, F t = 0) {T : Fin c → E} (hT : ∀ t, F t = ∑ k, z t k • T k) : T = 0 := by
  apply interpolant_unique z F hz hT
  simp [hF]

end LastSliceRelation

namespace LastSliceRelation

private lemma onto_iff_transpose_kernel {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.mulVec ↔ ∀ u, M.transpose.mulVec u = 0 → u = 0 := by
  classical
  change Function.Surjective M.mulVecLin ↔ ∀ u, M.transpose.mulVecLin u = 0 → u = 0
  rw [← LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq,← LinearMap.ker_eq_bot',
    ← Submodule.finrank_eq_zero]
  have h := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank K (LinearMap.range M.transpose.mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := M.rank_transpose
  omega

/-- Surjectivity of the full tangent is equivalent to vanishing of every
family of normal matrices satisfying the relations of the third-axis rows. -/
theorem tangent_iff_normal_relations {K : Type*} [Field K] {a b c r : ℕ}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (hz : Submodule.span K (Set.range z) = ⊤)
    (G : Matrix ((Fin a × Fin b) × Fin c) (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) K)
    (entry : ∀ i j k t v, G ((i,j),k) (t,v) =
      v.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    Function.Surjective G.mulVec ↔ ∀ F : Fin r → Fin a × Fin b → K,
      (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij = 0) →
      (∀ t i, ∑ j, y t j*F t (i,j) = 0) →
      (∀ t j, ∑ i, x t i*F t (i,j) = 0) →
      (∀ v : Fin r → K, (∀ k, ∑ t, v t*z t k = 0) → ∑ t, v t • F t = 0) →
      F = 0 := by
  classical
  rw [onto_iff_transpose_kernel]
  have hspan := (span_iff_surjective z).mp hz
  let sample (T : ((Fin a × Fin b) × Fin c) → K) (t : Fin r) (ij : Fin a × Fin b) :=
    ∑ k, z t k*T (ij,k)
  have realization (T : ((Fin a × Fin b) × Fin c) → K) (t : Fin r) :
      sample T t = ∑ k, z t k • (fun ij : Fin a × Fin b => T (ij,k)) := by
    funext ij
    simp only [sample,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have dual (T : ((Fin a × Fin b) × Fin c) → K) :
      G.transpose.mulVec T = 0 ↔
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*sample T t ij = 0) ∧
        (∀ t i, ∑ j, y t j*sample T t (i,j) = 0) ∧
        (∀ t j, ∑ i, x t i*sample T t (i,j) = 0) := by
    rw [_root_.LastSliceDual.transpose_kernel_iff x y z G entry T]
    dsimp only
    rw [LastSliceDual.sampled_outer_iff x y z hz T]
  constructor
  · intro trivialKer F outer row col rel
    obtain ⟨P,hP⟩ := (interpolate_iff z F hspan).mpr rel
    let T (q : (Fin a × Fin b) × Fin c) := P q.2 q.1
    have hF : F = sample T := by
      funext t
      exact (hP t).trans (realization T t).symm
    rw [hF] at outer row col
    have hT := trivialKer T ((dual T).mpr ⟨outer,row,col⟩)
    rw [hF,hT]
    funext t ij
    simp [sample]
  · intro trivialFamily T hT
    obtain ⟨outer,row,col⟩ := (dual T).mp hT
    have rel := (interpolate_iff z (sample T) hspan).mp
      ⟨fun k ij => T (ij,k),realization T⟩
    have hF := trivialFamily (sample T) outer row col rel
    have hP := interpolant_zero z (sample T) hspan (fun t => congrFun hF t) (realization T)
    funext ⟨ij,k⟩
    exact congrFun (congrFun hP k) ij

end LastSliceRelation

namespace CriticalLastSlice.TwoPlanes

/-- Choose a basis for the kernel of a full-row-rank relation matrix.
Its coordinate rows span the desired third factor. Every prescribed row
of the relation matrix annihilates these third-factor vectors. -/
theorem realize_relations {K P G : Type*} [Field K] [Fintype P] [Fintype G]
    (A : Matrix G P K) (onto : Function.Surjective A.mulVec) :
    ∃ z : P → Fin (Fintype.card P - Fintype.card G) → K,
      Submodule.span K (Set.range z)=⊤ ∧ ∀ g k, ∑ p, A g p*z p k=0 := by
  classical
  let N := A.mulVecLin.ker
  have hdim : Module.finrank K N = Fintype.card P - Fintype.card G := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
    simp only [Module.finrank_fintype_fun_eq_card] at h
    change _ + Module.finrank K N = _ at h
    omega
  let b := Module.finBasisOfFinrankEq K N hdim
  let z : Matrix P (Fin (Fintype.card P-Fintype.card G)) K := fun p i => (b i).val p
  have indep : LinearIndependent K z.transpose.row := b.linearIndependent.map' N.subtype N.ker_subtype
  have hZ : Submodule.span K (Set.range z.row)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← z.rank_eq_finrank_span_row, ← z.rank_transpose, indep.rank_matrix,
      Module.finrank_fintype_fun_eq_card]
  refine ⟨z,hZ,fun g k => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp (b k).property) g

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- Injectivity of weighted normal equations supplies an actual spanning tensor
configuration with card(P)-card(G) slices. The third factors are constructed
from the kernel of the prescribed relation matrix. -/
theorem spans_of_weighted_normals {K P G : Type*} [Field K] [Fintype P] [Fintype G]
    {a b : ℕ} (x : P → Fin a → K) (y : P → Fin b → K)
    (A : Matrix G P K) (onto : Function.Surjective A.mulVec)
    (indep : ∀ F : P → Fin a × Fin b → K,
      (∀ p s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F p ij=0) →
      (∀ p i, ∑ j, y p j*F p (i,j)=0) → (∀ p j, ∑ i, x p i*F p (i,j)=0) →
      (∀ g, ∑ t, A g t • F t = 0) → F=0) :
    let r := Fintype.card P
    let c := r-Fintype.card G
    ∃ X : Fin r → Fin a → K, ∃ Y : Fin r → Fin b → K, ∃ Z : Fin r → Fin c → K,
      ∀ T : Fin a → Fin b → Fin c → K, ∃ u : Fin r → Fin a → K,
        ∃ v : Fin r → Fin b → K, ∃ w : Fin r → Fin c → K, ∀ i j k,
          T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) := by
  classical
  intro r c
  obtain ⟨z,hz,relations⟩ := realize_relations A onto
  let e : P ≃ Fin r := Fintype.equivFin P
  let X (i : Fin r) := x (e.symm i)
  let Y (i : Fin r) := y (e.symm i)
  let Z (i : Fin r) := z (e.symm i)
  have spanZ : Submodule.span K (Set.range Z)=⊤ := by
    have he : Set.range Z = Set.range z := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t,rfl⟩; exact Set.mem_range_self _
      · rintro _ ⟨p,rfl⟩; exact ⟨e p,by simp [Z]⟩
    rwa [he]
  let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix ((Fin a × Fin b) × Fin c) V K := fun row col =>
    col.2.elim (fun i => if i=row.1.1 then Y col.1 row.1.2*Z col.1 row.2 else 0)
      (Sum.elim (fun j => if j=row.1.2 then X col.1 row.1.1*Z col.1 row.2 else 0)
        (fun k => if k=row.2 then X col.1 row.1.1*Y col.1 row.1.2 else 0))
  have full : Function.Surjective M.mulVec := by
    apply (LastSliceRelation.tangent_iff_normal_relations X Y Z spanZ M (fun _ _ _ _ _ => rfl)).mpr
    intro F outer row col rel
    have trace (g : G) : ∑ q, A g q • F (e q)=0 := by
      let v (t : Fin r) := A g (e.symm t)
      have hv (k : Fin c) : ∑ t, v t*Z t k=0 :=
        (e.symm.sum_comp (fun p => A g p*z p k)).trans (relations g k)
      have near := rel v hv
      have ecomp := e.sum_comp (fun t => v t • F t)
      simpa only [v,Equiv.symm_apply_apply,near] using ecomp.trans near
    have zero := indep (fun q => F (e q))
      (fun p s => by simpa only [X,Y,Equiv.symm_apply_apply] using outer (e p) (e s))
      (fun p i => by simpa only [Y,Equiv.symm_apply_apply] using row (e p) i)
      (fun p j => by simpa only [X,Equiv.symm_apply_apply] using col (e p) j) trace
    funext i
    simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using congrFun zero (e.symm i)
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,hu⟩ := full (fun row => T row.1.1 row.1.2 row.2)
  refine ⟨fun t i => u (t,.inl i),fun t j => u (t,.inr (.inl j)),fun t k => u (t,.inr (.inr k)),?_⟩
  intro i j k
  refine (congrFun hu ((i,j),k)).symm.trans ?_
  change (∑ q : V, M ((i,j),k) q*u q) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [M,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalLastSlice.TwoPlanes

theorem from_capacity {a b w c m : ℕ} {Q : Type*} [Fintype Q]
    (hq : Fintype.card Q=m) (first : Q ↪ Fin w) (hc : c≤w) (fit : w≤(w-c)*m)
    (one : ∃ x : Fin w → Fin a → ℂ, ∃ y : Fin w → Fin b → ℂ, ∀ H : Q → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, y (first t) j*H t (i,j)=0) →
      (∀ t j, ∑ i, x (first t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0) :
    ∃ x : Fin w → Fin a → ℂ, ∃ y : Fin w → Fin b → ℂ, ∃ z : Fin w → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin w → Fin a → ℂ,
        ∃ v : Fin w → Fin b → ℂ, ∃ v' : Fin w → Fin c → ℂ, ∀ i j k,
          T i j k=∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*v' t k)) := by
  classical
  obtain ⟨label,onto,bound⟩ := LastSliceBatch.balanced_partition (Nat.sub_le w c) fit
  have cap (g : Fin (w-c)) : Fintype.card {t : Fin w // label t=g} ≤ Fintype.card Q := hq ▸ bound g
  obtain ⟨x,y,direct⟩ := LastSliceBatch.common_small_fibers first label cap one
  have result := LastSliceBatch.spans_of_ragged_independence label onto x y direct
  rw [Fintype.card_fin w,Fintype.card_fin (w-c),show w-(w-c)=c by omega] at result
  exact result

end FriedlandWeightedEndpoint

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2

/-- Ordinary marked matrix interpolation. Its mark count depends only on the
first two axes and the normal height. -/
def H1 : Prop :=
  ∀ a b r h : ℕ, 4 ≤ a → a ≤ b → 3 ≤ h → h+2 ≤ a+b-2 →
    r+h=(a-1)*(b-1)+1 →
    let m:=1+(a+b-2)/h
    ∃ mark : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin m → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i, x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0

/-- For residual endpoints, exhibit a full-row-rank matrix of r-N relations
whose weighted normal equations have joint trivial kernel. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let N:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h:=(a-1)*(b-1)+1-r
    b ≤ N → a*b*N ⌈/⌉ (a+b+N-2)=r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-N)*(1+S/h)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ A : Matrix (Fin (r-N)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
        ∀ F : Fin r → Fin a × Fin b → ℂ,
          (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
          (∀ t i, ∑ j, y t j*F t (i,j)=0) →
          (∀ t j, ∑ i, x t i*F t (i,j)=0) →
          (∀ g, ∑ t, A g t • F t=0) → F=0

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H3 := by
  intro localMatrices weighted a b r first ordered positive strict N above count pencil excluded
  let S:=a+b-2
  let h:=(a-1)*(b-1)+1-r
  let m:=1+S/h
  have level : r+h=(a-1)*(b-1)+1 := by dsimp only [h];omega
  have corner : (a-1)*(b-1)+a+b=a*b+1 := by
    obtain ⟨u,hu⟩ : ∃ u, a=u+1 := ⟨a-1,by omega⟩
    obtain ⟨v,hv⟩ : ∃ v, b=v+1 := ⟨b-1,by omega⟩
    rw [hu,hv];simp only [Nat.add_sub_cancel];ring
  have bound : N ≤ (a-1)*(b-1) := Nat.min_le_left _ _
  have cap : a+b+N-2 ≤ a*b := by omega
  have mass := (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+N-2)).mp count.le
  have abpos : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have nr : N ≤ r := Nat.le_of_mul_le_mul_left
    (mass.trans (Nat.mul_le_mul_right r cap)) abpos
  apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) ordered above count.symm
  by_cases room : 3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-N)*m
  · obtain ⟨mark,x,y,good⟩ := localMatrices a b r h first ordered room.1 room.2.1 level
    exact FriedlandWeightedEndpoint.from_capacity (Fintype.card_fin m) mark nr room.2.2 ⟨x,y,good⟩
  · obtain ⟨x,y,A,surj,good⟩ := weighted a b r first ordered positive strict above count excluded room
    have full := FriedlandWeightedEndpoint.CriticalLastSlice.TwoPlanes.spans_of_weighted_normals
      (G:=Fin (r-N)) x y A surj good
    dsimp only at full
    rw [Fintype.card_fin r,Fintype.card_fin (r-N),show r-(r-N)=N by omega] at full
    exact full

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2
