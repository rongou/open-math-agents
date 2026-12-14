import OMAStatements.S_mo_235670
import Mathlib

namespace OMA.W2662
open OMA.S_mo_235670

theorem lie_part (K : Type) [Field K] (n : ℕ) : IsTwoStepNilpotentLie K (bracket2 K n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp only [bracket2, Pi.add_apply]; ring
  · intro x y z; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp only [bracket2, Pi.add_apply]; ring
  · intro c x y; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp only [bracket2, Pi.smul_apply, smul_eq_mul]; ring
  · intro c x y; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp only [bracket2, Pi.smul_apply, smul_eq_mul]; ring
  · intro x; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp only [bracket2, Pi.zero_apply]; ring
  · intro x y z; funext idx
    rcases idx with a | ⟨⟨i, j⟩, h⟩
    · simp [bracket2]
    · simp [bracket2]

theorem card_pairs (n : ℕ) : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  rw [Fintype.card_subtype]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
      ext i; simp
    rw [this, Fin.card_Iio]
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

theorem card_idx (n : ℕ) : Fintype.card (FreeNilp2Idx n) = n + n.choose 2 := by
  rw [Fintype.card_sum, card_pairs, Fintype.card_fin]

theorem dim_part (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (FreeNilp2 K n) = n + n.choose 2 := by
  rw [Module.finrank_fintype_fun_eq_card, card_idx]

theorem gen_single (K : Type) [Field K] (n : ℕ) (i : Fin n) :
    freeNilp2Gen K n i = Pi.single (Sum.inl i) 1 := by
  funext idx
  simp [freeNilp2Gen, Pi.single_apply]

theorem br_gen (K : Type) [Field K] (n : ℕ) (z : { p : Fin n × Fin n // p.1 < p.2 }) :
    bracket2 K n (freeNilp2Gen K n z.1.1) (freeNilp2Gen K n z.1.2) = Pi.single (Sum.inr z) 1 := by
  obtain ⟨⟨i, j⟩, h⟩ := z
  funext idx
  rcases idx with a | ⟨⟨k, l⟩, h'⟩
  · simp [bracket2]
  · simp only [bracket2, freeNilp2Gen, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq,
      Subtype.mk.injEq, Prod.mk.injEq]
    by_cases h1 : k = i
    · by_cases h2 : l = j
      · subst h1 h2
        simp [h.ne']
      · subst h1
        simp [h2, h'.ne']
    · have : ¬ (l = i ∧ k = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_trans h h') (lt_irrefl _)
      by_cases h3 : l = i
      · have h4 : ¬ k = j := fun h4 => this ⟨h3, h4⟩
        simp [h1, h4]
      · simp [h1, h3]

theorem univ_part (K : Type) [Field K] (n : ℕ) (L : Type) [AddCommGroup L] [Module K L]
    (br : L → L → L) (hbr : IsTwoStepNilpotentLie K br) (f : Fin n → L) :
    ∃! (Φ : FreeNilp2 K n →ₗ[K] L),
      (∀ x y, Φ (bracket2 K n x y) = br (Φ x) (Φ y)) ∧
      (∀ i : Fin n, Φ (freeNilp2Gen K n i) = f i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbr
  have hz1 : ∀ y, br 0 y = 0 := by
    intro y
    have := h1 0 0 y
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hz2 : ∀ x, br x 0 = 0 := by
    intro x
    have := h2 x 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hanti : ∀ x y, br x y = - br y x := by
    intro x y
    have := h5 (x + y)
    rw [h1, h2, h2, h5, h5, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have h6' : ∀ x y z, br (br x y) z = 0 := by
    intro x y z
    rw [hanti, h6, neg_zero]
  have hs1 : ∀ {ι : Type} (s : Finset ι) (a : ι → L) (y : L),
      br (∑ i ∈ s, a i) y = ∑ i ∈ s, br (a i) y := by
    intro ι s a y
    exact map_sum (AddMonoidHom.mk' (fun x => br x y) (fun a b => h1 a b y)) a s
  have hs2 : ∀ {ι : Type} (s : Finset ι) (a : ι → L) (x : L),
      br x (∑ i ∈ s, a i) = ∑ i ∈ s, br x (a i) := by
    intro ι s a x
    exact map_sum (AddMonoidHom.mk' (fun y => br x y) (fun a b => h2 x a b)) a s
  let g : FreeNilp2Idx n → L := fun idx =>
    match idx with
    | Sum.inl i => f i
    | Sum.inr z => br (f z.1.1) (f z.1.2)
  let Φ : FreeNilp2 K n →ₗ[K] L := ∑ idx, (LinearMap.proj idx).smulRight (g idx)
  have hΦ : ∀ x, Φ x = ∑ i, x (Sum.inl i) • f i +
      ∑ z : { p : Fin n × Fin n // p.1 < p.2 }, x (Sum.inr z) • br (f z.1.1) (f z.1.2) := by
    intro x
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [Fintype.sum_sum_type]
  have hgen : ∀ i, Φ (freeNilp2Gen K n i) = f i := by
    intro i
    rw [hΦ]
    simp [freeNilp2Gen]
  have hbrk : ∀ x y, Φ (bracket2 K n x y) = br (Φ x) (Φ y) := by
    intro x y
    rw [hΦ x, hΦ y, hΦ (bracket2 K n x y)]
    rw [h1, h2, h2]
    have e1 : ∀ u : L, br u (∑ z : { p : Fin n × Fin n // p.1 < p.2 },
        y (Sum.inr z) • br (f z.1.1) (f z.1.2)) = 0 := by
      intro u
      rw [hs2]
      exact Finset.sum_eq_zero (fun z _ => by rw [h4, h6, smul_zero])
    have e2 : ∀ u : L, br (∑ z : { p : Fin n × Fin n // p.1 < p.2 },
        x (Sum.inr z) • br (f z.1.1) (f z.1.2)) u = 0 := by
      intro u
      rw [hs1]
      exact Finset.sum_eq_zero (fun z _ => by rw [h3, h6', smul_zero])
    rw [e1, e1, e2, add_zero, add_zero, add_zero]
    have e3 : (∑ i : Fin n, bracket2 K n x y (Sum.inl i) • f i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [bracket2])
    rw [e3, zero_add, hs1]
    simp_rw [hs2, h3, h4, smul_smul]
    -- double sum
    have key : ∀ i j : Fin n, (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j) =
        (if i < j then (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j) else 0) +
        (if j < i then (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.asymm]
      · subst h; simp [h5]
      · simp [h, h.asymm]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then
      (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j) else 0)]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hsub := Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) (F := inferInstance)
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (by simp)
      (fun p => (x (Sum.inl p.1) * y (Sum.inl p.2) - x (Sum.inl p.2) * y (Sum.inl p.1)) •
        br (f p.1) (f p.2))
    have hl : (∑ z : { p : Fin n × Fin n // p.1 < p.2 },
        bracket2 K n x y (Sum.inr z) • br (f z.1.1) (f z.1.2)) =
        ∑ z : { p : Fin n × Fin n // p.1 < p.2 },
        (x (Sum.inl z.1.1) * y (Sum.inl z.1.2) - x (Sum.inl z.1.2) * y (Sum.inl z.1.1)) •
        br (f z.1.1) (f z.1.2) := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      obtain ⟨⟨i, j⟩, h⟩ := z
      rfl
    rw [hl, ← hsub, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h : i < j
    · simp only [h, if_true]
      rw [hanti (f j) (f i), sub_smul, smul_neg, sub_eq_add_neg]
    · simp [h]
  refine ⟨Φ, ⟨hbrk, hgen⟩, ?_⟩
  rintro Ψ ⟨hΨ1, hΨ2⟩
  apply LinearMap.pi_ext
  intro idx c
  have hc : (Pi.single idx c : FreeNilp2 K n) = c • Pi.single idx 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hc, map_smul, map_smul]
  congr 1
  rcases idx with i | z
  · rw [← gen_single, hΨ2, hgen]
  · rw [← br_gen, hΨ1, hbrk, hΨ2, hΨ2, hgen, hgen]

end OMA.W2662
namespace OMA.W2662
open OMA.S_mo_235670 Matrix

theorem hom_dim {K : Type} [Field K] {V W U : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] U) (h : LinearMap.range f ≤ LinearMap.ker g) :
    Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) +
      Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.ker g) := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem hom_dim_mat {K : Type} [Field K] {ι κ θ : Type} [Fintype ι] [Fintype κ] [Fintype θ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq θ]
    (A : Matrix ι κ K) (B : Matrix θ ι K) (hBA : B * A = 0) :
    LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin ∧
    Module.finrank K (LinearMap.ker B.mulVecLin ⧸
      (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype) +
      A.rank + B.rank = Fintype.card ι := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hBA, Matrix.zero_mulVec]
  refine ⟨hle, ?_⟩
  have h1 := hom_dim A.mulVecLin B.mulVecLin hle
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h2
  unfold Matrix.rank
  omega

section hodge
variable {K : Type} [Field K] (σ : K →+* K)
  (hpd : ∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0)
include hpd

theorem pd_fin {ι : Type} [Fintype ι] (v : ι → K) (h : ∑ i, σ (v i) * v i = 0) : v = 0 := by
  have := hpd _ (v ∘ (Fintype.equivFin ι).symm) (by
    rw [← h]
    exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => σ (v i) * v i))
  funext i
  have h2 := congrFun this (Fintype.equivFin ι i)
  simpa using h2

omit hpd in
theorem form_eq {m ι : Type} [Fintype m] [Fintype ι] (G : Matrix m ι K)
    (hG : ∀ i j, σ (G i j) = G i j) (x : ι → K) (y : m → K) :
    (σ ∘ x) ⬝ᵥ (G.transpose *ᵥ y) = ∑ i, σ ((G *ᵥ x) i) * y i := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, hG]

theorem gram_ker {m ι : Type} [Fintype m] [Fintype ι] (G : Matrix m ι K)
    (hG : ∀ i j, σ (G i j) = G i j) (x : ι → K) (h : G.transpose *ᵥ (G *ᵥ x) = 0) :
    G *ᵥ x = 0 := by
  apply pd_fin σ hpd
  rw [← form_eq σ G hG, h, dotProduct_zero]

theorem hodge {ι κ θ : Type} [Fintype ι] [Fintype κ] [Fintype θ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq θ]
    (A : Matrix ι κ K) (B : Matrix θ ι K) (hA : ∀ i j, σ (A i j) = A i j)
    (hB : ∀ i j, σ (B i j) = B i j) (hBA : B * A = 0) :
    LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin =
      LinearMap.ker B.mulVecLin ⊓ LinearMap.ker A.transpose.mulVecLin ∧
    LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin ⊔ LinearMap.range A.mulVecLin ⊔
      LinearMap.range B.transpose.mulVecLin = ⊤ ∧
    Module.finrank K (LinearMap.ker B.mulVecLin ⧸
      (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype) =
      Module.finrank K (LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin) := by
  have hAt : ∀ i j, σ (A.transpose i j) = A.transpose i j := fun i j => hA j i
  have hBt : ∀ i j, σ (B.transpose i j) = B.transpose i j := fun i j => hB j i
  have hAB : A.transpose * B.transpose = 0 := by
    rw [← Matrix.transpose_mul, hBA, Matrix.transpose_zero]
  have hΔ : ∀ x, (A * A.transpose + B.transpose * B) *ᵥ x =
      A *ᵥ (A.transpose *ᵥ x) + B.transpose *ᵥ (B *ᵥ x) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have k1 : ∀ x, (A * A.transpose + B.transpose * B) *ᵥ x = 0 →
      B *ᵥ x = 0 ∧ A.transpose *ᵥ x = 0 := by
    intro x hx
    rw [hΔ] at hx
    have h0 : (σ ∘ x) ⬝ᵥ (A *ᵥ (A.transpose *ᵥ x) + B.transpose *ᵥ (B *ᵥ x)) = 0 := by
      rw [hx, dotProduct_zero]
    rw [dotProduct_add, form_eq σ B hB] at h0
    have h1 := form_eq σ A.transpose hAt x (A.transpose *ᵥ x)
    rw [Matrix.transpose_transpose] at h1
    rw [h1] at h0
    have h2 := pd_fin σ hpd (Sum.elim (A.transpose *ᵥ x) (B *ᵥ x)) (by
      rw [Fintype.sum_sum_type]
      simpa using h0)
    constructor
    · funext i
      simpa using congrFun h2 (Sum.inr i)
    · funext i
      simpa using congrFun h2 (Sum.inl i)
  have e1 : LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin =
      LinearMap.ker B.mulVecLin ⊓ LinearMap.ker A.transpose.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf]
    constructor
    · exact k1 x
    · rintro ⟨h1, h2⟩
      rw [hΔ, h1, h2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hBBt : ∀ b, B *ᵥ (B.transpose *ᵥ b) = 0 → B.transpose *ᵥ b = 0 := by
    intro b hb
    have := gram_ker σ hpd B.transpose hBt b
    rw [Matrix.transpose_transpose] at this
    exact this hb
  have hdisj : Disjoint (LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin)
      (LinearMap.range (A * A.transpose + B.transpose * B).mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hx
    obtain ⟨h1, h2⟩ := k1 _ hx
    rw [Matrix.mulVecLin_apply, hΔ]
    rw [hΔ, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec, zero_add] at h1
    rw [hΔ, Matrix.mulVec_add, Matrix.mulVec_mulVec _ A.transpose B.transpose, hAB,
      Matrix.zero_mulVec, add_zero] at h2
    rw [hBBt _ h1, gram_ker σ hpd A hA _ h2, add_zero]
  have e2' : LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin ⊔
      LinearMap.range (A * A.transpose + B.transpose * B).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ _ hdisj
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
  have e2 : LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin ⊔
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.transpose.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← e2', sup_assoc]
    apply sup_le_sup_left
    rintro _ ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, hΔ]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  refine ⟨e1, e2, ?_⟩
  obtain ⟨hle, -⟩ := hom_dim_mat A B hBA
  have h1 := hom_dim A.mulVecLin B.mulVecLin hle
  have hinf : LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin ⊓
      LinearMap.range A.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, ⟨y, rfl⟩⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    obtain ⟨-, h2⟩ := k1 _ hx
    rw [Matrix.mulVecLin_apply] at h2
    rw [Submodule.mem_bot, Matrix.mulVecLin_apply]
    exact gram_ker σ hpd A hA _ h2
  have hsup : LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin ⊔
      LinearMap.range A.mulVecLin = LinearMap.ker B.mulVecLin := by
    apply le_antisymm
    · apply sup_le _ hle
      rw [e1]
      exact inf_le_left
    · intro x hx
      have hxt : x ∈ (⊤ : Submodule K (ι → K)) := Submodule.mem_top
      rw [← e2, Submodule.mem_sup] at hxt
      obtain ⟨u, hu, w, ⟨b, rfl⟩, rfl⟩ := hxt
      have hu' := hle.trans' (le_refl _)
      have huB : u ∈ LinearMap.ker B.mulVecLin := by
        refine sup_le ?_ hle hu
        rw [e1]
        exact inf_le_left
      rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp huB, zero_add,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hx
      rw [Matrix.mulVecLin_apply, hBBt _ hx, add_zero]
      exact hu
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (A * A.transpose + B.transpose * B).mulVecLin) (LinearMap.range A.mulVecLin)
  rw [hinf, hsup, finrank_bot] at h3
  omega

end hodge

theorem rank_pivot {K : Type} [Field K] {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] (M : Matrix R C K) (pr : R → Prop) (pc : C → Prop) [DecidablePred pr]
    [DecidablePred pc]
    (hx : ∀ r c, M r c ≠ 0 → (pr r ∧ ¬ pc c) ∨ (¬ pr r ∧ pc c))
    (cr : {r // pr r} → C) (rc : {c // pc c} → R)
    (h1 : ∀ r, M r.1 (cr r) ≠ 0) (h1' : ∀ r r' : {r // pr r}, r ≠ r' → M r.1 (cr r') = 0)
    (h2 : ∀ c, M (rc c) c.1 ≠ 0) (h2' : ∀ c c' : {c // pc c}, c ≠ c' → M (rc c) c'.1 = 0) :
    M.rank = Fintype.card {r // pr r} + Fintype.card {c // pc c} := by
  classical
  have hcr : ∀ r, ¬ pc (cr r) := by
    intro r
    rcases hx _ _ (h1 r) with h | h
    · exact h.2
    · exact absurd r.2 h.1
  have hrc : ∀ c, ¬ pr (rc c) := by
    intro c
    rcases hx _ _ (h2 c) with h | h
    · exact absurd c.2 h.2
    · exact h.1
  apply le_antisymm
  · let A : Matrix R ({r // pr r} ⊕ {c // pc c}) K := fun r k =>
      Sum.elim (fun r' : {r // pr r} => if r = r'.1 then (1 : K) else 0)
        (fun c : {c // pc c} => M r c.1) k
    let B : Matrix ({r // pr r} ⊕ {c // pc c}) C K := fun k c =>
      Sum.elim (fun r' : {r // pr r} => M r'.1 c)
        (fun c' : {c // pc c} => if c'.1 = c then (1 : K) else 0) k
    have hM : M = A * B := by
      ext r c
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [A, B, Sum.elim_inl, Sum.elim_inr]
      have s1 : (∑ r' : {r // pr r}, (if r = r'.1 then (1 : K) else 0) * M r'.1 c) =
          if pr r then M r c else 0 := by
        by_cases h : pr r
        · rw [if_pos h, Finset.sum_eq_single ⟨r, h⟩]
          · simp
          · intro b _ hb
            have : ¬ r = b.1 := fun e => hb (Subtype.ext e.symm)
            simp [this]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro b _
          have : ¬ r = b.1 := fun e => h (e ▸ b.2)
          simp [this]
      have s2 : (∑ c' : {c // pc c}, M r c'.1 * (if c'.1 = c then (1 : K) else 0)) =
          if pc c then M r c else 0 := by
        by_cases h : pc c
        · rw [if_pos h, Finset.sum_eq_single ⟨c, h⟩]
          · simp
          · intro b _ hb
            have : ¬ b.1 = c := fun e => hb (Subtype.ext e)
            simp [this]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro b _
          have : ¬ b.1 = c := fun e => h (e ▸ b.2)
          simp [this]
      rw [s1, s2]
      by_cases h0 : M r c = 0
      · simp [h0]
      · rcases hx r c h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [ha, hb]
        · simp [ha, hb]
    rw [hM]
    refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
    rw [Fintype.card_sum]
  · let ρ : {r // pr r} ⊕ {c // pc c} → R := Sum.elim Subtype.val rc
    let γ : {r // pr r} ⊕ {c // pc c} → C := Sum.elim cr Subtype.val
    have hd : M.submatrix ρ γ = Matrix.diagonal (fun k => M (ρ k) (γ k)) := by
      ext k l
      rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · rw [if_pos hkl, hkl]
      · rw [if_neg hkl]
        rcases k with r | c <;> rcases l with r' | c'
        · exact h1' r r' (fun e => hkl (by rw [e]))
        · by_contra h0
          rcases hx _ _ h0 with h | h
          · exact h.2 c'.2
          · exact h.1 r.2
        · by_contra h0
          rcases hx _ _ h0 with h | h
          · exact hrc c h.1
          · exact hcr r' h.2
        · exact h2' c c' (fun e => hkl (by rw [e]))
    have hne : ∀ k, M (ρ k) (γ k) ≠ 0 := by
      intro k
      rcases k with r | c
      · exact h1 r
      · exact h2 c
    have := Matrix.rank_submatrix_le M ρ γ
    rw [hd, Matrix.rank_diagonal,
      Fintype.card_congr (Equiv.subtypeUnivEquiv hne), Fintype.card_sum] at this
    exact this

end OMA.W2662
namespace OMA.W2662
open OMA.S_mo_235670

abbrev Zt (n : ℕ) := { q : Fin n × Fin n // q.1 < q.2 }

theorem rank_ll (n : ℕ) (a b : Fin n) :
    idxRank n (Sum.inl a) < idxRank n (Sum.inl b) ↔ a < b := by
  simp [idxRank]

theorem rank_lr (n : ℕ) (a : Fin n) (z : Zt n) :
    idxRank n (Sum.inl a) < idxRank n (Sum.inr z) := by
  obtain ⟨⟨i, j⟩, h⟩ := z
  simp only [idxRank]
  have := a.2
  omega

theorem rank_rl (n : ℕ) (a : Fin n) (z : Zt n) :
    ¬ idxRank n (Sum.inr z) < idxRank n (Sum.inl a) := not_lt.mpr (rank_lr n a z).le

theorem rank_rr_ne (n : ℕ) (z z' : Zt n) (h : z ≠ z') :
    idxRank n (Sum.inr z) ≠ idxRank n (Sum.inr z') := by
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨⟨k, l⟩, hkl⟩ := z'
  simp only [idxRank]
  intro e
  apply h
  have hj := j.2
  have hl := l.2
  have hik : i = k := by
    rcases lt_trichotomy i k with h1 | h1 | h1
    · have h2 : (i.1 + 1) * n ≤ k.1 * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    · exact h1
    · have h2 : (k.1 + 1) * n ≤ i.1 * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, one_mul] at h2
      omega
  subst hik
  have hjl : j = l := by
    apply Fin.ext
    omega
  subst hjl
  rfl

def sg (n : ℕ) (s : Finset (FreeNilp2Idx n)) (x : FreeNilp2Idx n) : ℤ := (-1) ^ elemPos n s x

theorem sg_sq (n : ℕ) (s : Finset (FreeNilp2Idx n)) (x : FreeNilp2Idx n) :
    sg n s x * sg n s x = 1 := by
  unfold sg
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem sg_erase (n : ℕ) (s : Finset (FreeNilp2Idx n)) (y x : FreeNilp2Idx n) :
    sg n (s.erase y) x =
      sg n s x * (if y ∈ s ∧ idxRank n y < idxRank n x then -1 else 1) := by
  unfold sg elemPos
  rw [Finset.filter_erase]
  split_ifs with h
  · have hm : y ∈ s.filter (fun w => idxRank n w < idxRank n x) := Finset.mem_filter.mpr h
    rw [Finset.card_erase_of_mem hm]
    have hpos : 0 < (s.filter (fun w => idxRank n w < idxRank n x)).card :=
      Finset.card_pos.mpr ⟨y, hm⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hc]
    simp [pow_succ]
  · rw [Finset.erase_eq_of_notMem (by simpa [Finset.mem_filter] using h)]
    simp

theorem sg_insert (n : ℕ) (s : Finset (FreeNilp2Idx n)) (y x : FreeNilp2Idx n) :
    sg n (insert y s) x =
      sg n s x * (if y ∉ s ∧ idxRank n y < idxRank n x then -1 else 1) := by
  unfold sg elemPos
  by_cases hy : y ∈ s
  · rw [Finset.insert_eq_of_mem hy]
    simp [hy]
  · by_cases hr : idxRank n y < idxRank n x
    · rw [Finset.filter_insert, if_pos hr, Finset.card_insert_of_notMem (by simp [hy])]
      simp [hy, hr, pow_succ]
    · rw [Finset.filter_insert, if_neg hr]
      simp [hr]

theorem sg_compl (n : ℕ) (s : Finset (FreeNilp2Idx n)) (x : FreeNilp2Idx n) :
    sg n sᶜ x = sg n Finset.univ x * sg n s x := by
  unfold sg elemPos
  have h : (Finset.univ.filter (fun y => idxRank n y < idxRank n x)).card =
      (s.filter (fun y => idxRank n y < idxRank n x)).card +
      (sᶜ.filter (fun y => idxRank n y < idxRank n x)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
      ← Finset.filter_union, Finset.union_compl]
  rw [h, pow_add]
  have h2 : ((-1 : ℤ) ^ (s.filter (fun y => idxRank n y < idxRank n x)).card) *
      ((-1 : ℤ) ^ (s.filter (fun y => idxRank n y < idxRank n x)).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  linear_combination (-(-1 : ℤ) ^ (sᶜ.filter (fun y => idxRank n y < idxRank n x)).card) * h2

abbrev c3 (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) : Prop :=
  Sum.inl z.1.1 ∈ T ∧ Sum.inl z.1.2 ∈ T ∧ Sum.inr z ∉ T

def N (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) : Finset (FreeNilp2Idx n) :=
  insert (Sum.inr z) ((T.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2))

def sv (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) : ℤ :=
  (-1 : ℤ) ^ (elemPos n T (Sum.inl z.1.1) + elemPos n T (Sum.inl z.1.2) +
         elemPos n ((T.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z))

def E (n : ℕ) (S T : Finset (FreeNilp2Idx n)) : ℤ :=
  ∑ z : Zt n, if c3 n z T ∧ S = N n z T then sv n z T else 0

theorem entry_eq (n p : ℕ) (S : CEBasis n p) (T : CEBasis n (p + 1)) :
    ceMatrixEntry n p S T = E n S.1 T.1 := by
  unfold ceMatrixEntry E
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact if_congr (by simp only [c3, N, and_assoc]) rfl rfl

theorem sv_eq (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) :
    sv n z T = sg n T (Sum.inl z.1.1) * sg n T (Sum.inl z.1.2) *
      sg n ((T.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z) := by
  unfold sv sg
  rw [pow_add, pow_add]

theorem sv_unit (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) :
    sv n z T = 1 ∨ sv n z T = -1 := neg_one_pow_eq_or ℤ _

theorem E_of_cnd (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    E n (N n z T) T = sv n z T := by
  unfold E
  rw [Finset.sum_eq_single z]
  · rw [if_pos ⟨h, rfl⟩]
  · intro z1 _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    have h3 : Sum.inr z1 ∈ N n z T := by
      rw [h2]
      exact Finset.mem_insert_self _ _
    unfold N at h3
    rw [Finset.mem_insert] at h3
    rcases h3 with h3 | h3
    · exact Sum.inr_injective h3
    · exact absurd (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3)) h1.2.2
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem E_ne (n : ℕ) (S T : Finset (FreeNilp2Idx n)) (h : E n S T ≠ 0) :
    ∃ z, c3 n z T ∧ S = N n z T := by
  by_contra hc
  push Not at hc
  apply h
  unfold E
  apply Finset.sum_eq_zero
  intro z _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hc z h1 h2

theorem N_comm (n : ℕ) (z z' : Zt n) (U : Finset (FreeNilp2Idx n)) :
    N n z' (N n z U) = N n z (N n z' U) := by
  ext x
  rcases x with a | w <;> simp [N] <;> tauto

theorem c3_N (n : ℕ) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (U : Finset (FreeNilp2Idx n)) :
    c3 n ⟨(k, l), hkl⟩ (N n ⟨(i, j), hij⟩ U) ↔
      (Sum.inl k ∈ U ∧ Sum.inl l ∈ U ∧ Sum.inr ⟨(k, l), hkl⟩ ∉ U ∧
        k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) := by
  simp only [c3, N, Finset.mem_insert, Finset.mem_erase]
  simp only [reduceCtorEq, false_or, ne_eq, Sum.inl.injEq, not_false_eq_true, true_and,
    Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, not_or, not_and]
  tauto

theorem sign_swap (n : ℕ) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (U : Finset (FreeNilp2Idx n)) (hi : Sum.inl i ∈ U) (hj : Sum.inl j ∈ U)
    (hk : Sum.inl k ∈ U) (hl : Sum.inl l ∈ U) (hz : Sum.inr ⟨(i, j), hij⟩ ∉ U)
    (hz' : Sum.inr ⟨(k, l), hkl⟩ ∉ U) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    sv n ⟨(k, l), hkl⟩ (N n ⟨(i, j), hij⟩ U) * sv n ⟨(i, j), hij⟩ U +
    sv n ⟨(i, j), hij⟩ (N n ⟨(k, l), hkl⟩ U) * sv n ⟨(k, l), hkl⟩ U = 0 := by
  have hzz : (⟨(k, l), hkl⟩ : Zt n) ≠ ⟨(i, j), hij⟩ := by
    intro e
    apply hki
    exact congrArg (fun q : Zt n => q.1.1) e
  have hr := rank_rr_ne n _ _ hzz
  rw [sv_eq, sv_eq, sv_eq, sv_eq]
  simp only [N, sg_insert, sg_erase, Finset.mem_erase, Finset.mem_insert, rank_ll, rank_lr,
    rank_rl, hi, hj, hk, hl, hz, hz', ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    hki, hkj, hli, hlj, hki.symm, hkj.symm, hli.symm, hlj.symm, hij.ne, hij.ne', hkl.ne, hkl.ne',
    not_false_eq_true, and_true, true_and, and_self, or_false, false_or, false_and, and_false,
    if_true, if_false, not_true_eq_false, hzz, hzz.symm, Ne.symm hki]
  rcases lt_or_gt_of_ne hki with a1 | a1 <;> rcases lt_or_gt_of_ne hkj with a2 | a2 <;>
  rcases lt_or_gt_of_ne hli with a3 | a3 <;> rcases lt_or_gt_of_ne hlj with a4 | a4 <;>
  rcases lt_or_gt_of_ne hr with a5 | a5 <;>
  simp only [a1, a2, a3, a4, a5, a1.asymm, a2.asymm, a3.asymm, a4.asymm, a5.asymm,
    not_lt_of_gt a1, not_lt_of_gt a2, not_lt_of_gt a3, not_lt_of_gt a4, not_lt_of_gt a5,
    if_true, if_false] <;> ring

theorem c3_sym (n : ℕ) (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (U : Finset (FreeNilp2Idx n)) (h1 : c3 n ⟨(i, j), hij⟩ U)
    (h2 : c3 n ⟨(k, l), hkl⟩ (N n ⟨(i, j), hij⟩ U)) :
    c3 n ⟨(k, l), hkl⟩ U ∧ c3 n ⟨(i, j), hij⟩ (N n ⟨(k, l), hkl⟩ U) ∧
    (Sum.inl i ∈ U ∧ Sum.inl j ∈ U ∧ Sum.inl k ∈ U ∧ Sum.inl l ∈ U ∧
      Sum.inr ⟨(i, j), hij⟩ ∉ U ∧ Sum.inr ⟨(k, l), hkl⟩ ∉ U ∧
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) := by
  rw [c3_N] at h2
  obtain ⟨a, b, c⟩ := h1
  obtain ⟨d, e, f, g1, g2, g3, g4⟩ := h2
  refine ⟨⟨d, e, f⟩, ?_, ⟨a, b, d, e, c, f, g1, g2, g3, g4⟩⟩
  rw [c3_N]
  exact ⟨a, b, c, g1.symm, g3.symm, g2.symm, g4.symm⟩

theorem dd (n : ℕ) (S U : Finset (FreeNilp2Idx n)) :
    ∑ T : Finset (FreeNilp2Idx n), E n S T * E n T U = 0 := by
  let F : Zt n → Zt n → ℤ := fun z z' =>
    if c3 n z U ∧ c3 n z' (N n z U) ∧ S = N n z' (N n z U) then
      sv n z' (N n z U) * sv n z U else 0
  have step1 : ∑ T : Finset (FreeNilp2Idx n), E n S T * E n T U = ∑ z, ∑ z', F z z' := by
    have e1 : ∀ T : Finset (FreeNilp2Idx n), E n S T * E n T U =
        ∑ z : Zt n, ∑ z' : Zt n, (if c3 n z' T ∧ S = N n z' T then sv n z' T else 0) *
          (if c3 n z U ∧ T = N n z U then sv n z U else 0) := by
      intro T
      unfold E
      rw [Finset.sum_mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun T _ => e1 T), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z' _ => ?_)
    by_cases h : c3 n z U
    · rw [Finset.sum_eq_single (N n z U)]
      · change (if c3 n z' (N n z U) ∧ S = N n z' (N n z U) then sv n z' (N n z U) else 0) *
          (if c3 n z U ∧ N n z U = N n z U then sv n z U else 0) =
          if c3 n z U ∧ c3 n z' (N n z U) ∧ S = N n z' (N n z U) then
            sv n z' (N n z U) * sv n z U else 0
        rw [if_pos (show c3 n z U ∧ N n z U = N n z U from ⟨h, rfl⟩)]
        by_cases h2 : c3 n z' (N n z U) ∧ S = N n z' (N n z U)
        · rw [if_pos h2, if_pos (show c3 n z U ∧ c3 n z' (N n z U) ∧ S = N n z' (N n z U) from
            ⟨h, h2⟩)]
        · rw [if_neg h2, if_neg (fun hh : c3 n z U ∧ c3 n z' (N n z U) ∧ S = N n z' (N n z U) =>
            h2 hh.2), zero_mul]
      · intro T _ hT
        rw [if_neg (fun hh : c3 n z U ∧ T = N n z U => hT hh.2), mul_zero]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · simp only [F]
      rw [if_neg (fun hh => h hh.1)]
      apply Finset.sum_eq_zero
      intro T _
      rw [if_neg (fun hh : c3 n z U ∧ T = N n z U => h hh.1), mul_zero]
  have step2 : ∀ z z', F z z' + F z' z = 0 := by
    intro z z'
    obtain ⟨⟨i, j⟩, hij⟩ := z
    obtain ⟨⟨k, l⟩, hkl⟩ := z'
    simp only [F]
    by_cases hc : c3 n ⟨(i, j), hij⟩ U ∧ c3 n ⟨(k, l), hkl⟩ (N n ⟨(i, j), hij⟩ U) ∧
        S = N n ⟨(k, l), hkl⟩ (N n ⟨(i, j), hij⟩ U)
    · obtain ⟨a, b, c⟩ := hc
      obtain ⟨a', b', hi, hj, hk, hl, hz, hz', g1, g2, g3, g4⟩ := c3_sym n i j k l hij hkl U a b
      rw [if_pos ⟨a, b, c⟩, if_pos ⟨a', b', by rw [← N_comm]; exact c⟩]
      exact sign_swap n i j k l hij hkl U hi hj hk hl hz hz' g1 g2 g3 g4
    · rw [if_neg hc, if_neg, add_zero]
      rintro ⟨a, b, c⟩
      obtain ⟨a', b', -⟩ := c3_sym n k l i j hkl hij U a b
      exact hc ⟨a', b', by rw [N_comm]; exact c⟩
  rw [step1]
  have e : ∑ z, ∑ z', F z z' = ∑ z, ∑ z', F z' z := Finset.sum_comm
  have h0 : ∑ z, ∑ z', (F z z' + F z' z) = 0 :=
    Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun z' _ => step2 z z'))
  simp_rw [Finset.sum_add_distrib] at h0
  rw [← e] at h0
  omega

theorem N_card (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    (N n z T).card + 1 = T.card := by
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  have hj : Sum.inl j ∈ T.erase (Sum.inl i) := by
    rw [Finset.mem_erase]
    exact ⟨by simp [hij.ne'], h2⟩
  unfold N
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem h1]
  · have := Finset.card_pos.mpr ⟨_, hj⟩
    rw [Finset.card_erase_of_mem h1] at this
    omega
  · intro hh
    exact h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))

theorem E_card (n : ℕ) (S T : Finset (FreeNilp2Idx n)) (h : E n S T ≠ 0) :
    S.card + 1 = T.card := by
  obtain ⟨z, hz, rfl⟩ := E_ne n S T h
  exact N_card n z T hz

theorem dd_sub (n p : ℕ) (S : CEBasis n p) (U : Finset (FreeNilp2Idx n)) :
    ∑ T : CEBasis n (p + 1), E n S.1 T.1 * E n T.1 U = 0 := by
  rw [Finset.sum_coe_sort ((Finset.univ : Finset (FreeNilp2Idx n)).powersetCard (p + 1))
    (fun T => E n S.1 T * E n T U)]
  rw [Finset.sum_subset (Finset.subset_univ _), dd]
  intro T _ hT
  by_contra h0
  have h1 : E n S.1 T ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have h2 := E_card n S.1 T h1
  apply hT
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  have := (Finset.mem_powersetCard.mp S.2).2
  omega

end OMA.W2662
namespace OMA.W2662
open OMA.S_mo_235670 Matrix

def Mat (K : Type) [Field K] (n a b : ℕ) : Matrix (CEBasis n a) (CEBasis n b) K :=
  fun S T => ((E n S.1 T.1 : ℤ) : K)

theorem bd_eq (K : Type) [Field K] (n p : ℕ) :
    ceBoundary K n p = (Mat K n p (p + 1)).mulVecLin := by
  apply LinearMap.ext
  intro x
  funext S
  show ∑ T : CEBasis n (p + 1), (ceMatrixEntry n p S T : K) * x T = _
  simp only [entry_eq]
  rfl

theorem cobd_eq (K : Type) [Field K] (n p : ℕ) :
    ceCoboundary K n p = (Mat K n p (p + 1)).transpose.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext T
  show ∑ S : CEBasis n p, (ceMatrixEntry n p S T : K) * x S = _
  simp only [entry_eq]
  rfl

def Bm (K : Type) [Field K] (n : ℕ) : (p : ℕ) → Matrix (CEBasis n (p - 1)) (CEBasis n p) K
  | 0 => 0
  | p + 1 => Mat K n p (p + 1)

theorem bdFrom_eq (K : Type) [Field K] (n p : ℕ) :
    ceBoundaryFrom K n p = (Bm K n p).mulVecLin := by
  cases p with
  | zero => simp [ceBoundaryFrom, Bm]
  | succ p => exact bd_eq K n p

theorem cobdTo_eq (K : Type) [Field K] (n p : ℕ) :
    ceCoboundaryTo K n p = (Bm K n p).transpose.mulVecLin := by
  cases p with
  | zero => simp [ceCoboundaryTo, Bm]
  | succ p => exact cobd_eq K n p

theorem lap_eq (K : Type) [Field K] (n p : ℕ) :
    ceLaplacian K n p = (Mat K n p (p + 1) * (Mat K n p (p + 1)).transpose +
      (Bm K n p).transpose * Bm K n p).mulVecLin := by
  cases p with
  | zero =>
    simp only [ceLaplacian, Bm, Matrix.transpose_zero, Matrix.zero_mul, add_zero]
    rw [Matrix.mulVecLin_mul, bd_eq, cobd_eq]
  | succ p =>
    simp only [ceLaplacian, Bm]
    rw [Matrix.mulVecLin_add, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, bd_eq, cobd_eq,
      bd_eq, cobd_eq]

theorem Mat_mul (K : Type) [Field K] (n p : ℕ) (c : ℕ) :
    Mat K n p (p + 1) * Mat K n (p + 1) c = 0 := by
  ext S U
  rw [Matrix.mul_apply]
  simp only [Mat, ← Int.cast_mul, ← Int.cast_sum]
  rw [dd_sub]
  simp

theorem BmA (K : Type) [Field K] (n p : ℕ) : Bm K n p * Mat K n p (p + 1) = 0 := by
  cases p with
  | zero => simp [Bm]
  | succ p => exact Mat_mul K n p (p + 1 + 1)

theorem card_CE (n p : ℕ) : Fintype.card (CEBasis n p) = (n + n.choose 2).choose p := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_idx]

theorem hom_dim_mat' {K : Type} [Field K] {ι κ θ : Type} [Fintype ι] [Fintype κ] [Fintype θ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq θ]
    (A : Matrix ι κ K) (B : Matrix θ ι K) (hBA : B * A = 0)
    (f : (κ → K) →ₗ[K] (ι → K)) (g : (ι → K) →ₗ[K] (θ → K))
    (hf : f = A.mulVecLin) (hg : g = B.mulVecLin) :
    LinearMap.range f ≤ LinearMap.ker g ∧
    Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) +
      A.rank + B.rank = Fintype.card ι := by
  subst hf hg
  exact hom_dim_mat A B hBA

theorem hodge' {K : Type} [Field K] (σ : K →+* K)
    (hpd : ∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0)
    {ι κ θ : Type} [Fintype ι] [Fintype κ] [Fintype θ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq θ]
    (A : Matrix ι κ K) (B : Matrix θ ι K) (hA : ∀ i j, σ (A i j) = A i j)
    (hB : ∀ i j, σ (B i j) = B i j) (hBA : B * A = 0)
    (f : (κ → K) →ₗ[K] (ι → K)) (g : (ι → K) →ₗ[K] (θ → K))
    (f' : (ι → K) →ₗ[K] (κ → K)) (g' : (θ → K) →ₗ[K] (ι → K)) (L : (ι → K) →ₗ[K] (ι → K))
    (hf : f = A.mulVecLin) (hg : g = B.mulVecLin) (hf' : f' = A.transpose.mulVecLin)
    (hg' : g' = B.transpose.mulVecLin)
    (hL : L = (A * A.transpose + B.transpose * B).mulVecLin) :
    LinearMap.ker L = LinearMap.ker g ⊓ LinearMap.ker f' ∧
    LinearMap.ker L ⊔ LinearMap.range f ⊔ LinearMap.range g' = ⊤ ∧
    Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank K (LinearMap.ker L) := by
  subst hf hg hf' hg' hL
  exact hodge σ hpd A B hA hB hBA

noncomputable def hh (K : Type) [Field K] (n p : ℕ) : ℕ := Module.finrank K (ceHomology K n p)
noncomputable def rr (K : Type) [Field K] (n p : ℕ) : ℕ := (Mat K n p (p + 1)).rank
noncomputable def qq (K : Type) [Field K] (n p : ℕ) : ℕ := (Bm K n p).rank

theorem qq_zero (K : Type) [Field K] (n : ℕ) : qq K n 0 = 0 := by
  simp [qq, Bm]

theorem qq_succ (K : Type) [Field K] (n p : ℕ) : qq K n (p + 1) = rr K n p := rfl

theorem bd_le (K : Type) [Field K] (n p : ℕ) : ceBoundaries K n p ≤ ceCycles K n p :=
  (hom_dim_mat' (Mat K n p (p + 1)) (Bm K n p) (BmA K n p) _ _ (bd_eq K n p)
    (bdFrom_eq K n p)).1

theorem hom_formula (K : Type) [Field K] (n p : ℕ) :
    hh K n p + rr K n p + qq K n p = (n + n.choose 2).choose p := by
  have := (hom_dim_mat' (Mat K n p (p + 1)) (Bm K n p) (BmA K n p) _ _ (bd_eq K n p)
    (bdFrom_eq K n p)).2
  rw [card_CE] at this
  exact this

theorem AtBt (K : Type) [Field K] (n p : ℕ) :
    (Mat K n p (p + 1)).transpose * (Bm K n p).transpose = 0 := by
  rw [← Matrix.transpose_mul, BmA, Matrix.transpose_zero]

theorem cobd_le (K : Type) [Field K] (n p : ℕ) : ceCoboundaries K n p ≤ ceCocycles K n p :=
  (hom_dim_mat' (Bm K n p).transpose (Mat K n p (p + 1)).transpose (AtBt K n p) _ _
    (cobdTo_eq K n p) (cobd_eq K n p)).1

theorem cohom_formula (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceCohomology K n p) + rr K n p + qq K n p = (n + n.choose 2).choose p := by
  have := (hom_dim_mat' (Bm K n p).transpose (Mat K n p (p + 1)).transpose (AtBt K n p) _ _
    (cobdTo_eq K n p) (cobd_eq K n p)).2
  rw [card_CE, Matrix.rank_transpose, Matrix.rank_transpose] at this
  have h2 : Module.finrank K (ceCohomology K n p) + (Bm K n p).rank +
      (Mat K n p (p + 1)).rank = (n + n.choose 2).choose p := this
  unfold rr qq
  omega

theorem hodge_part (K : Type) [Field K] (n : ℕ) (σ : K →+* K)
    (hpd : ∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0) (p : ℕ) :
    LinearMap.ker (ceLaplacian K n p) = ceCycles K n p ⊓ ceCocycles K n p ∧
    LinearMap.ker (ceLaplacian K n p) ⊔ ceBoundaries K n p ⊔ ceCoboundaries K n p = ⊤ ∧
    Module.finrank K (ceHomology K n p) =
      Module.finrank K (LinearMap.ker (ceLaplacian K n p)) := by
  have hA : ∀ i j, σ (Mat K n p (p + 1) i j) = Mat K n p (p + 1) i j := by
    intro i j; simp [Mat]
  have hB : ∀ i j, σ (Bm K n p i j) = Bm K n p i j := by
    intro i j
    cases p with
    | zero => simp [Bm]
    | succ p => simp [Bm, Mat]
  exact hodge' σ hpd (Mat K n p (p + 1)) (Bm K n p) hA hB (BmA K n p) _ _ _ _ _
    (bd_eq K n p) (bdFrom_eq K n p) (cobd_eq K n p) (cobdTo_eq K n p) (lap_eq K n p)

end OMA.W2662
namespace OMA.W2662
open OMA.S_mo_235670 Matrix

def eps (n : ℕ) (S : Finset (FreeNilp2Idx n)) : ℤ := ∏ x ∈ S, sg n Finset.univ x

theorem eps_sq (n : ℕ) (S : Finset (FreeNilp2Idx n)) : eps n S * eps n S = 1 := by
  unfold eps
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun x _ => sg_sq n _ x)

theorem up_N (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    insert (Sum.inl z.1.1) (insert (Sum.inl z.1.2) ((N n z T).erase (Sum.inr z))) = T := by
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  have hz : Sum.inr ⟨(i, j), hij⟩ ∉ (T.erase (Sum.inl i)).erase (Sum.inl j) :=
    fun hh => h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
  unfold N
  rw [Finset.erase_insert hz,
    Finset.insert_erase (Finset.mem_erase.mpr ⟨by simp [hij.ne'], h2⟩), Finset.insert_erase h1]

theorem eps_N (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    eps n (N n z T) * eps n T = sg n Finset.univ (Sum.inl z.1.1) *
      sg n Finset.univ (Sum.inl z.1.2) * sg n Finset.univ (Sum.inr z) := by
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  have hj : Sum.inl j ∈ T.erase (Sum.inl i) := Finset.mem_erase.mpr ⟨by simp [hij.ne'], h2⟩
  have hz : Sum.inr ⟨(i, j), hij⟩ ∉ (T.erase (Sum.inl i)).erase (Sum.inl j) :=
    fun hh => h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
  have e1 : eps n T = sg n Finset.univ (Sum.inl i) * (sg n Finset.univ (Sum.inl j) *
      eps n ((T.erase (Sum.inl i)).erase (Sum.inl j))) := by
    unfold eps
    rw [Finset.mul_prod_erase _ _ hj, Finset.mul_prod_erase _ _ h1]
  have e2 : eps n (N n ⟨(i, j), hij⟩ T) = sg n Finset.univ (Sum.inr ⟨(i, j), hij⟩) *
      eps n ((T.erase (Sum.inl i)).erase (Sum.inl j)) := by
    unfold eps N
    rw [Finset.prod_insert hz]
  rw [e1, e2]
  linear_combination (sg n Finset.univ (Sum.inl i) * sg n Finset.univ (Sum.inl j) *
    sg n Finset.univ (Sum.inr ⟨(i, j), hij⟩)) * eps_sq n ((T.erase (Sum.inl i)).erase (Sum.inl j))

theorem compl_cnd (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    c3 n z (N n z T)ᶜ ∧ Tᶜ = N n z (N n z T)ᶜ := by
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · simp [c3, N, hij.ne, hij.ne']
  · ext x
    simp only [N, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
    by_cases hx1 : x = Sum.inl i
    · subst hx1; simp [h1]
    · by_cases hx2 : x = Sum.inl j
      · subst hx2; simp [h2]
      · by_cases hx3 : x = Sum.inr ⟨(i, j), hij⟩
        · subst hx3; simp [h3]
        · simp [hx1, hx2, hx3]

theorem sv_compl (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    sv n z T = -(eps n (N n z T) * eps n T) * sv n z (N n z T)ᶜ := by
  rw [eps_N n z T h]
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  rw [sv_eq, sv_eq]
  simp only [sg_erase, sg_compl, N, sg_insert, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_compl, rank_ll, rank_lr, rank_rl, h1, h2, h3, ne_eq, Sum.inl.injEq, reduceCtorEq,
    hij.ne, hij.ne', hij, hij.asymm, not_false_eq_true, and_true, true_and, and_self, or_false,
    false_or, false_and, and_false, if_true, if_false, not_true_eq_false, lt_irrefl, or_true,
    true_or, not_or, not_and, not_not]
  have s1 := sg_sq n Finset.univ (Sum.inl i)
  have s2 := sg_sq n Finset.univ (Sum.inl j)
  have s3 := sg_sq n Finset.univ (Sum.inr ⟨(i, j), hij⟩)
  linear_combination
    (-(sg n T (Sum.inl i) * sg n T (Sum.inl j) * sg n T (Sum.inr ⟨(i, j), hij⟩))) * s1 +
    (-(sg n T (Sum.inl i) * sg n T (Sum.inl j) * sg n T (Sum.inr ⟨(i, j), hij⟩)) *
      sg n Finset.univ (Sum.inl i) * sg n Finset.univ (Sum.inl i)) * s2 +
    (-(sg n T (Sum.inl i) * sg n T (Sum.inl j) * sg n T (Sum.inr ⟨(i, j), hij⟩)) *
      sg n Finset.univ (Sum.inl i) * sg n Finset.univ (Sum.inl i) *
      sg n Finset.univ (Sum.inl j) * sg n Finset.univ (Sum.inl j)) * s3

theorem E_compl (n : ℕ) (S T : Finset (FreeNilp2Idx n)) :
    E n S T = -(eps n S * eps n T) * E n Tᶜ Sᶜ := by
  by_cases h : ∃ z, c3 n z T ∧ S = N n z T
  · obtain ⟨z, hz, rfl⟩ := h
    obtain ⟨h1, h2⟩ := compl_cnd n z T hz
    rw [E_of_cnd n z T hz, h2, E_of_cnd n z _ h1]
    exact sv_compl n z T hz
  · have e1 : E n S T = 0 := by
      by_contra h0
      exact h (E_ne n S T h0)
    have e2 : E n Tᶜ Sᶜ = 0 := by
      by_contra h0
      obtain ⟨z, hz, hS⟩ := E_ne _ _ _ h0
      obtain ⟨h1, h2⟩ := compl_cnd n z Sᶜ hz
      rw [← hS, compl_compl] at h1 h2
      rw [compl_compl] at h2
      exact h ⟨z, h1, h2⟩
    rw [e1, e2, mul_zero]

def cm (n a b : ℕ) (h : a + b = n + n.choose 2) (S : CEBasis n a) : CEBasis n b :=
  ⟨S.1ᶜ, by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have := (Finset.mem_powersetCard.mp S.2).2
    rw [Finset.card_compl, card_idx]
    omega⟩

theorem rk_le (K : Type) [Field K] (n a b a' b' : ℕ) (h1 : a + b' = n + n.choose 2)
    (h2 : b + a' = n + n.choose 2) : (Mat K n a b).rank ≤ (Mat K n a' b').rank := by
  let P : Matrix (CEBasis n a) (CEBasis n b') K := fun S S' =>
    if S' = cm n a b' h1 S then -((eps n S.1 : ℤ) : K) else 0
  let Q : Matrix (CEBasis n a') (CEBasis n b) K := fun T' T =>
    if T' = cm n b a' h2 T then ((eps n T.1 : ℤ) : K) else 0
  have hM : Mat K n a b = P * (Mat K n a' b').transpose * Q := by
    ext S T
    rw [Matrix.mul_apply, Finset.sum_eq_single (cm n b a' h2 T)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (cm n a b' h1 S)]
      · simp only [P, Q, if_true, Matrix.transpose_apply, Mat, cm]
        rw [E_compl n S.1 T.1]
        push_cast
        ring
      · intro S' _ hS'
        simp [P, hS']
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro T' _ hT'
      simp [Q, hT']
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [hM]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (Matrix.rank_transpose _).le)

theorem rr_dual (K : Type) [Field K] (n p : ℕ) (hp : p < n + n.choose 2) :
    rr K n p = rr K n (n + n.choose 2 - p - 1) :=
  le_antisymm (rk_le K n p (p + 1) (n + n.choose 2 - p - 1) (n + n.choose 2 - p - 1 + 1)
      (by omega) (by omega))
    (rk_le K n (n + n.choose 2 - p - 1) (n + n.choose 2 - p - 1 + 1) p (p + 1)
      (by omega) (by omega))

theorem rr_top (K : Type) [Field K] (n p : ℕ) (hp : n + n.choose 2 ≤ p) : rr K n p = 0 := by
  have := Matrix.rank_le_card_width (Mat K n p (p + 1))
  rw [card_CE, Nat.choose_eq_zero_of_lt (by omega)] at this
  unfold rr
  omega

theorem rq (K : Type) [Field K] (n p : ℕ) (hp : p ≤ n + n.choose 2) :
    rr K n p = qq K n (n + n.choose 2 - p) := by
  rcases hp.eq_or_lt with h | h
  · rw [rr_top K n p (by omega)]
    have : n + n.choose 2 - p = 0 := by omega
    rw [this, qq_zero]
  · obtain ⟨m, hm⟩ : ∃ m, n + n.choose 2 - p = m + 1 := ⟨n + n.choose 2 - p - 1, by omega⟩
    rw [hm, qq_succ, rr_dual K n p h]
    congr 1
    omega

theorem poincare (K : Type) [Field K] (n p : ℕ) (hp : p ≤ n + n.choose 2) :
    hh K n p = hh K n (n + n.choose 2 - p) := by
  have f1 := hom_formula K n p
  have f2 := hom_formula K n (n + n.choose 2 - p)
  rw [Nat.choose_symm hp] at f2
  have e1 := rq K n p hp
  have e2 := rq K n (n + n.choose 2 - p) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hp] at e2
  omega

theorem alt_sum (K : Type) [Field K] (n m : ℕ) :
    ∑ p ∈ Finset.range (m + 1), (-1 : ℤ) ^ p * ((rr K n p : ℤ) + qq K n p) =
      (-1) ^ m * rr K n m := by
  induction m with
  | zero => simp [qq_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, qq_succ]
    ring

theorem euler (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (n + n.choose 2 + 1), (-1 : ℤ) ^ p * (hh K n p : ℤ) = 0 := by
  have h1 : ∀ p, (hh K n p : ℤ) = ((n + n.choose 2).choose p : ℤ) -
      ((rr K n p : ℤ) + qq K n p) := by
    intro p
    have := hom_formula K n p
    omega
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
  rw [Int.alternating_sum_range_choose_of_ne (by omega), alt_sum, rr_top K n _ le_rfl]
  simp

end OMA.W2662
namespace OMA.W2662
open OMA.S_mo_235670 Matrix

def gLs (n : ℕ) : Finset (FreeNilp2Idx n) := Finset.univ.map Function.Embedding.inl
def gRs (n : ℕ) : Finset (FreeNilp2Idx n) := Finset.univ.map Function.Embedding.inr

theorem mem_GL (n : ℕ) (x : FreeNilp2Idx n) : x ∈ gLs n ↔ ∃ a, x = Sum.inl a := by
  simp [gLs, eq_comm]

theorem mem_GR (n : ℕ) (x : FreeNilp2Idx n) : x ∈ gRs n ↔ ∃ z, x = Sum.inr z := by
  simp [gRs, eq_comm]

theorem inr_not_GL (n : ℕ) (z : Zt n) : Sum.inr z ∉ gLs n := by
  rw [mem_GL]; rintro ⟨a, h⟩; cases h

theorem inl_not_GR (n : ℕ) (a : Fin n) : Sum.inl a ∉ gRs n := by
  rw [mem_GR]; rintro ⟨z, h⟩; cases h

theorem card_GL (n : ℕ) : (gLs n).card = n := by simp [gLs]

theorem card_GR (n : ℕ) : (gRs n).card = n.choose 2 := by
  rw [gRs, Finset.card_map, Finset.card_univ, card_pairs]

theorem cnt (n b : ℕ) (G : Finset (FreeNilp2Idx n)) :
    Fintype.card {T : CEBasis n b // T.1 ⊆ G} = G.card.choose b := by
  rw [← Finset.card_powersetCard]
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun s => s ∈ (Finset.univ : Finset (FreeNilp2Idx n)).powersetCard b) (fun s => s ⊆ G))]
  apply Fintype.card_of_subtype
  intro x
  simp only [Finset.mem_powersetCard]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨Finset.subset_univ _, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩

theorem Mat_ne (K : Type) [Field K] (n a b : ℕ) (S : CEBasis n a) (T : CEBasis n b) :
    Mat K n a b S T ≠ 0 ↔ ∃ z, c3 n z T.1 ∧ S.1 = N n z T.1 := by
  constructor
  · intro h
    apply E_ne
    intro h0
    apply h
    simp [Mat, h0]
  · rintro ⟨z, hz, hS⟩
    unfold Mat
    rw [hS, E_of_cnd n z _ hz]
    rcases sv_unit n z T.1 with h | h <;> rw [h] <;> simp

theorem rr_zero (K : Type) [Field K] (n : ℕ) : rr K n 0 = 0 := by
  have h : Mat K n 0 1 = 0 := by
    ext S T
    by_contra h
    obtain ⟨z, hz, hS⟩ := (Mat_ne K n 0 1 S T).mp h
    have hc := (Finset.mem_powersetCard.mp S.2).2
    rw [hS] at hc
    unfold N at hc
    simp at hc
  unfold rr
  rw [h, Matrix.rank_zero]

theorem rel_struct (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (h : c3 n z T) :
    ∃ X : Finset (FreeNilp2Idx n), Sum.inl z.1.1 ∉ X ∧ Sum.inl z.1.2 ∉ X ∧ Sum.inr z ∉ X ∧
      X ⊆ T ∧ T = insert (Sum.inl z.1.1) (insert (Sum.inl z.1.2) X) ∧
      N n z T = insert (Sum.inr z) X ∧ X.card + 2 = T.card := by
  have hc := N_card n z T h
  have hup := up_N n z T h
  obtain ⟨⟨i, j⟩, hij⟩ := z
  obtain ⟨h1, h2, h3⟩ := h
  have hz : Sum.inr ⟨(i, j), hij⟩ ∉ (T.erase (Sum.inl i)).erase (Sum.inl j) :=
    fun hh => h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
  refine ⟨(T.erase (Sum.inl i)).erase (Sum.inl j), ?_, ?_, hz, ?_, ?_, rfl, ?_⟩
  · simp
  · simp
  · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  · unfold N at hup
    rw [Finset.erase_insert hz] at hup
    exact hup.symm
  · unfold N at hc
    rw [Finset.card_insert_of_notMem hz] at hc
    omega

theorem c3_exL (n : ℕ) (T : Finset (FreeNilp2Idx n)) (hT : T ⊆ gLs n) (hc : 2 ≤ T.card) :
    ∃ z, c3 n z T := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
  obtain ⟨i, rfl⟩ := (mem_GL n x).mp (hT hx)
  obtain ⟨j, rfl⟩ := (mem_GL n y).mp (hT hy)
  have hij : i ≠ j := fun e => hxy (by rw [e])
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨(i, j), h⟩, hx, hy, fun hh => inr_not_GL n _ (hT hh)⟩
  · exact ⟨⟨(j, i), h⟩, hy, hx, fun hh => inr_not_GL n _ (hT hh)⟩

theorem exL (n a : ℕ) (T : CEBasis n (a + 1)) (hT : T.1 ⊆ gLs n) (ha : 1 ≤ a) :
    ∃ S : CEBasis n a, ∃ z, c3 n z T.1 ∧ S.1 = N n z T.1 := by
  have hc := (Finset.mem_powersetCard.mp T.2).2
  obtain ⟨z, hz⟩ := c3_exL n T.1 hT (by omega)
  have hN := N_card n z T.1 hz
  exact ⟨⟨N n z T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩, z, hz, rfl⟩

theorem exR (n a : ℕ) (S : CEBasis n a) (hS : S.1 ⊆ gRs n) (ha : 1 ≤ a) :
    ∃ T : CEBasis n (a + 1), ∃ z, c3 n z T.1 ∧ S.1 = N n z T.1 ∧ Sum.inr z ∈ S.1 ∧
      T.1 = insert (Sum.inl z.1.1) (insert (Sum.inl z.1.2) (S.1.erase (Sum.inr z))) := by
  have hc := (Finset.mem_powersetCard.mp S.2).2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
  obtain ⟨z, rfl⟩ := (mem_GR n x).mp (hS hx)
  obtain ⟨⟨i, j⟩, hij⟩ := z
  have hi : Sum.inl i ∉ S.1 := fun hh => inl_not_GR n _ (hS hh)
  have hj : Sum.inl j ∉ S.1 := fun hh => inl_not_GR n _ (hS hh)
  have hc3 : c3 n ⟨(i, j), hij⟩
      (insert (Sum.inl i) (insert (Sum.inl j) (S.1.erase (Sum.inr ⟨(i, j), hij⟩)))) := by
    simp [c3]
  have hN : N n ⟨(i, j), hij⟩
      (insert (Sum.inl i) (insert (Sum.inl j) (S.1.erase (Sum.inr ⟨(i, j), hij⟩)))) = S.1 := by
    unfold N
    rw [Finset.erase_insert, Finset.erase_insert, Finset.insert_erase hx]
    · exact fun hh => hj (Finset.mem_of_mem_erase hh)
    · rw [Finset.mem_insert]
      rintro (hh | hh)
      · exact hij.ne (Sum.inl_injective hh)
      · exact hi (Finset.mem_of_mem_erase hh)
  have hcard := N_card n _ _ hc3
  rw [hN] at hcard
  exact ⟨⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩, ⟨(i, j), hij⟩,
    hc3, hN.symm, hx, rfl⟩

theorem uL (n : ℕ) (z : Zt n) (T : Finset (FreeNilp2Idx n)) (hT : T ⊆ gLs n) (hz : c3 n z T)
    (T' : Finset (FreeNilp2Idx n)) (h : ∃ z0, c3 n z0 T' ∧ N n z T = N n z0 T') : T' = T := by
  obtain ⟨z0, hz0, hN⟩ := h
  have hm : Sum.inr z0 ∈ N n z T := by
    rw [hN]
    exact Finset.mem_insert_self _ _
  unfold N at hm
  rw [Finset.mem_insert] at hm
  rcases hm with hm | hm
  · have e : z0 = z := Sum.inr_injective hm
    subst e
    rw [← up_N n z0 T' hz0, ← hN, up_N n z0 T hz]
  · exact absurd (hT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))) (inr_not_GL n _)

theorem uR (n : ℕ) (z' : Zt n) (S' T : Finset (FreeNilp2Idx n)) (hS' : S' ⊆ gRs n)
    (hT : T = insert (Sum.inl z'.1.1) (insert (Sum.inl z'.1.2) (S'.erase (Sum.inr z'))))
    (hN : S' = N n z' T) (S : Finset (FreeNilp2Idx n))
    (h : ∃ z0, c3 n z0 T ∧ S = N n z0 T) : S = S' := by
  obtain ⟨z0, hz0, hS⟩ := h
  obtain ⟨⟨i, j⟩, hij⟩ := z'
  obtain ⟨⟨k, l⟩, hkl⟩ := z0
  obtain ⟨h1, h2, h3⟩ := hz0
  have key : ∀ a : Fin n, Sum.inl a ∈ T → a = i ∨ a = j := by
    intro a ha
    rw [hT, Finset.mem_insert, Finset.mem_insert] at ha
    rcases ha with ha | ha | ha
    · exact Or.inl (Sum.inl_injective ha)
    · exact Or.inr (Sum.inl_injective ha)
    · exact absurd (hS' (Finset.mem_of_mem_erase ha)) (inl_not_GR n _)
  simp only at hij hkl h1 h2
  have e : k = i ∧ l = j := by
    rcases key k h1 with a1 | a1 <;> rcases key l h2 with a2 | a2
    · subst a1 a2; exact absurd hkl (lt_irrefl _)
    · exact ⟨a1, a2⟩
    · subst a1 a2; exact absurd (lt_trans hij hkl) (lt_irrefl _)
    · subst a1 a2; exact absurd hkl (lt_irrefl _)
  obtain ⟨rfl, rfl⟩ := e
  rw [hS, hN]

theorem hx1 (n : ℕ) (S T : Finset (FreeNilp2Idx n)) (h : ∃ z, c3 n z T ∧ S = N n z T)
    (hc : S.card = 1) : T ⊆ gLs n := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨X, a1, a2, a3, a4, a5, a6, a7⟩ := rel_struct n z T hz
  rw [a6, Finset.card_insert_of_notMem a3] at hc
  have hX : X = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [a5, hX]
  intro x hx
  rw [mem_GL]
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
  rcases hx with hx | hx
  · exact ⟨_, hx⟩
  · exact ⟨_, hx⟩

theorem hx2 (n : ℕ) (S T : Finset (FreeNilp2Idx n)) (h : ∃ z, c3 n z T ∧ S = N n z T)
    (hc : S.card = 2) : (S ⊆ gRs n ∧ ¬ T ⊆ gLs n) ∨ (¬ S ⊆ gRs n ∧ T ⊆ gLs n) := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨X, a1, a2, a3, a4, a5, a6, a7⟩ := rel_struct n z T hz
  rw [a6, Finset.card_insert_of_notMem a3] at hc
  obtain ⟨x, hX⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
  subst hX
  rw [a6, a5]
  rcases x with c | w
  · right
    constructor
    · intro hh
      exact inl_not_GR n c (hh (by simp))
    · intro x hx
      rw [mem_GL]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
  · left
    constructor
    · intro x hx
      rw [mem_GR]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
    · intro hh
      exact inr_not_GL n w (hh (by simp))

theorem rr_one (K : Type) [Field K] (n : ℕ) : rr K n 1 = n.choose 2 := by
  unfold rr
  rw [rank_pivot (Mat K n 1 2) (fun _ => False) (fun T => T.1 ⊆ gLs n)
    (fun S T h => Or.inr ⟨fun hf => hf, hx1 n S.1 T.1 ((Mat_ne K n 1 2 S T).mp h)
      (Finset.mem_powersetCard.mp S.2).2⟩)
    (fun r => r.2.elim) (fun c => Classical.choose (exL n 1 c.1 c.2 le_rfl))
    (fun r => r.2.elim) (fun r => r.2.elim)
    (fun c => (Mat_ne K n 1 2 _ _).mpr (Classical.choose_spec (exL n 1 c.1 c.2 le_rfl)))]
  · rw [cnt, card_GL]
    simp
  · intro c c' hcc
    by_contra h0
    obtain ⟨z0, hz0, hS⟩ := (Mat_ne K n 1 2 _ _).mp h0
    obtain ⟨z, hz, hS'⟩ := Classical.choose_spec (exL n 1 c.1 c.2 le_rfl)
    have := uL n z c.1.1 c.2 hz c'.1.1 ⟨z0, hz0, by rw [← hS', hS]⟩
    exact hcc (Subtype.ext (Subtype.ext this.symm))

theorem rr_two (K : Type) [Field K] (n : ℕ) :
    rr K n 2 = (n.choose 2).choose 2 + n.choose 3 := by
  unfold rr
  rw [rank_pivot (Mat K n 2 3) (fun S => S.1 ⊆ gRs n) (fun T => T.1 ⊆ gLs n)
    (fun S T h => hx2 n S.1 T.1 ((Mat_ne K n 2 3 S T).mp h) (Finset.mem_powersetCard.mp S.2).2)
    (fun r => Classical.choose (exR n 2 r.1 r.2 (by norm_num)))
    (fun c => Classical.choose (exL n 2 c.1 c.2 (by norm_num)))
    (fun r => (Mat_ne K n 2 3 _ _).mpr (by
      obtain ⟨z, h1, h2, -⟩ := Classical.choose_spec (exR n 2 r.1 r.2 (by norm_num))
      exact ⟨z, h1, h2⟩))
    ?_
    (fun c => (Mat_ne K n 2 3 _ _).mpr (Classical.choose_spec (exL n 2 c.1 c.2 (by norm_num))))
    ?_]
  · rw [cnt, cnt, card_GL, card_GR]
  · intro r r' hrr
    by_contra h0
    have h1 := (Mat_ne K n 2 3 _ _).mp h0
    obtain ⟨z', a1, a2, a3, a4⟩ := Classical.choose_spec (exR n 2 r'.1 r'.2 (by norm_num))
    have := uR n z' r'.1.1 _ r'.2 a4 a2 r.1.1 h1
    exact hrr (Subtype.ext (Subtype.ext this))
  · intro c c' hcc
    by_contra h0
    obtain ⟨z0, hz0, hS⟩ := (Mat_ne K n 2 3 _ _).mp h0
    obtain ⟨z, hz, hS'⟩ := Classical.choose_spec (exL n 2 c.1 c.2 (by norm_num))
    have := uL n z c.1.1 c.2 hz c'.1.1 ⟨z0, hz0, by rw [← hS', hS]⟩
    exact hcc (Subtype.ext (Subtype.ext this.symm))

theorem betti0 (K : Type) [Field K] (n : ℕ) : hh K n 0 = 1 := by
  have := hom_formula K n 0
  rw [rr_zero, qq_zero, Nat.choose_zero_right] at this
  omega

theorem betti1 (K : Type) [Field K] (n : ℕ) : hh K n 1 = n := by
  have := hom_formula K n 1
  rw [qq_succ, rr_zero, rr_one, Nat.choose_one_right] at this
  omega

theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e1 : (a + b + 1).choose 2 = (a + b).choose 1 + (a + b).choose 2 :=
      Nat.choose_succ_succ' (a + b) 1
    have e2 : (b + 1).choose 2 = b.choose 1 + b.choose 2 := Nat.choose_succ_succ' b 1
    rw [← add_assoc, e1, e2, ih, Nat.choose_one_right, Nat.choose_one_right, mul_add, mul_one]
    omega

theorem two_choose (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (k + 1 + 1).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 :=
      Nat.choose_succ_succ' (k + 1) 1
    rw [e1, Nat.choose_one_right, mul_add, ih]
    ring

theorem six_choose (k : ℕ) : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k := by
  induction k with
  | zero => simp [Nat.choose]
  | succ k ih =>
    have e1 : (k + 1 + 2).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
      Nat.choose_succ_succ' (k + 2) 2
    have e2 := two_choose (k + 1)
    rw [e1, mul_add, ih]
    have : 6 * (k + 2).choose 2 = 3 * ((k + 1 + 1) * (k + 1)) := by rw [← e2]; ring
    rw [this]
    ring

theorem betti2 (K : Type) [Field K] (n : ℕ) : 3 * hh K n 2 = n * (n * n - 1) := by
  have f := hom_formula K n 2
  rw [qq_succ, rr_one, rr_two, choose_two_add] at f
  have f' : hh K n 2 + n.choose 3 = n * n.choose 2 := by omega
  rcases n with _ | _ | k
  · simp at f' ⊢
    omega
  · simp [Nat.choose] at f' ⊢
    omega
  · have e2 := two_choose (k + 1)
    have e3 := six_choose k
    have e4 : (k + 1 + 1) * (k + 1 + 1) - 1 = (k + 1) * (k + 3) := by
      have : (k + 1 + 1) * (k + 1 + 1) = (k + 1) * (k + 3) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [e4]
    have key : 2 * (3 * hh K (k + 1 + 1) 2) = 2 * ((k + 1 + 1) * ((k + 1) * (k + 3))) := by
      zify at f' e2 e3 ⊢
      linear_combination 6 * f' + 3 * ((k : ℤ) + 2) * e2 - e3
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) key

end OMA.W2662

theorem OMA.solution : type_of% @OMA.S_mo_235670.main := by
  intro K _ n
  refine ⟨OMA.W2662.lie_part K n, OMA.W2662.dim_part K n,
    fun L _ _ br hbr f => OMA.W2662.univ_part K n L br hbr f,
    OMA.W2662.bd_le K n, OMA.W2662.cobd_le K n, ?_, ?_, ?_, ?_, OMA.W2662.betti0 K n,
    OMA.W2662.betti1 K n, OMA.W2662.betti2 K n, ?_, ?_, ?_⟩
  · intro p
    have h1 := OMA.W2662.hom_formula K n p
    have h2 := OMA.W2662.cohom_formula K n p
    have h3 : OMA.W2662.hh K n p = Module.finrank K (OMA.S_mo_235670.ceHomology K n p) := rfl
    omega
  · intro p hp
    exact OMA.W2662.poincare K n p hp
  · intro hn
    exact OMA.W2662.euler K n hn
  · intro σ _ hpd p
    exact OMA.W2662.hodge_part K n σ hpd p
  · intro hn
    subst hn
    exact ⟨OMA.W2662.betti0 K 1, OMA.W2662.betti1 K 1⟩
  · intro hn
    subst hn
    have b2 := OMA.W2662.betti2 K 2
    have p0 := OMA.W2662.poincare K 2 0 (by norm_num)
    have e : 2 + Nat.choose 2 2 - 0 = 3 := by norm_num [Nat.choose]
    rw [e] at p0
    refine ⟨OMA.W2662.betti0 K 2, OMA.W2662.betti1 K 2, ?_, ?_⟩
    · have : OMA.W2662.hh K 2 2 = 2 := by omega
      exact this
    · have : OMA.W2662.hh K 2 3 = 1 := by rw [← p0]; exact OMA.W2662.betti0 K 2
      exact this
  · intro hn
    subst hn
    have b0 := OMA.W2662.betti0 K 3
    have b1 := OMA.W2662.betti1 K 3
    have b2 := OMA.W2662.betti2 K 3
    have p0 := OMA.W2662.poincare K 3 0 (by norm_num)
    have p1 := OMA.W2662.poincare K 3 1 (by norm_num [Nat.choose])
    have p2 := OMA.W2662.poincare K 3 2 (by norm_num [Nat.choose])
    have e0 : 3 + Nat.choose 3 2 - 0 = 6 := by norm_num [Nat.choose]
    have e1 : 3 + Nat.choose 3 2 - 1 = 5 := by norm_num [Nat.choose]
    have e2 : 3 + Nat.choose 3 2 - 2 = 4 := by norm_num [Nat.choose]
    rw [e0] at p0
    rw [e1] at p1
    rw [e2] at p2
    have eu := OMA.W2662.euler K 3 (by norm_num)
    have e3 : 3 + Nat.choose 3 2 + 1 = 7 := by norm_num [Nat.choose]
    rw [e3] at eu
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at eu
    norm_num at eu
    have c2 : OMA.W2662.hh K 3 2 = 8 := by omega
    have c3 : OMA.W2662.hh K 3 3 = 12 := by omega
    have c4 : OMA.W2662.hh K 3 4 = 8 := by omega
    have c5 : OMA.W2662.hh K 3 5 = 3 := by omega
    have c6 : OMA.W2662.hh K 3 6 = 1 := by omega
    exact ⟨b0, b1, c2, c3, c4, c5, c6⟩
