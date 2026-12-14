import OMAReductions.R_Erdos274_herzog_schonheim_R1
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Distinct indices in a solvable coset partition

A proof following the argument of Murali Menon (arXiv:2611.11002).
-/
-- SPDX-License-Identifier: Apache-2.0
-- Credit: @mrcoven94

noncomputable section
open Finset Subgroup
open scoped Pointwise
namespace Menon274

/- Reciprocal weights

We sum over positive integers whose prime factors are less than the cutoff.
Multiplication by a smooth integer rescales the weight by its reciprocal.
-/

section

def invNat : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_comm]

def euler (n : ℕ) : ℝ := ∏ q ∈ n.primesBelow, (1 - (q : ℝ)⁻¹)⁻¹

def wt (n : ℕ) := n.smoothNumbers.indicator invNat
def W (n : ℕ) (s : Set ℕ) : ℝ := ∑' x : s, wt n x
def shift (a : ℕ) (s : Set ℕ) : Set ℕ := (a * ·) '' s
def up (s : Set ℕ) : Set ℕ := {x | ∃ a ∈ s, a ∣ x}

variable {n a : ℕ} {s t : Set ℕ}

lemma wtSum (n : ℕ) : HasSum (wt n) (euler n) := by
  apply (hasSum_subtype_iff_indicator (s := n.smoothNumbers) (f := ⇑invNat)).mp
  refine (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric ?_ n).2
  intro p hp
  change ‖(p : ℝ)⁻¹‖ < 1
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma wpos (n : ℕ) (s : Set ℕ) : 0 ≤ W n s := by
  apply tsum_nonneg
  intro x
  exact Set.indicator_nonneg (f := ⇑invNat) (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i)) _

lemma wadd (n : ℕ) (h : Disjoint s t) : W n (s ∪ t) = W n s + W n t :=
  Summable.tsum_union_disjoint h ((wtSum n).summable.subtype _) ((wtSum n).summable.subtype _)

lemma wsplit (n : ℕ) (s t : Set ℕ) : W n s = W n (s \ t) + W n (s ∩ t) := by
  rw [← wadd n (by exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2 :
      Disjoint (s \ t) (s ∩ t)), Set.sdiff_union_inter]

lemma wmono (n : ℕ) (h : s ⊆ t) : W n s ≤ W n t := by
  have := wsplit n t s
  rw [Set.inter_eq_self_of_subset_right h] at this
  linarith [wpos n (t \ s)]

lemma wunion (n : ℕ) (s t : Set ℕ) :
    W n (s ∪ t) + W n (s ∩ t) = W n s + W n t := by
  rw [← Set.union_sdiff_self, wadd n Set.disjoint_sdiff_right, Set.inter_comm]
  linarith [wsplit n t s]

lemma wsub (n : ℕ) (s t : Set ℕ) : W n (s ∪ t) ≤ W n s + W n t := by
  linarith [wunion n s t, wpos n (s ∩ t)]

lemma wbi {ι : Type} (n : ℕ) (I : Finset ι) (f : ι → Set ℕ) :
    W n (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, W n (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [W]
  | @insert a I h ih =>
    rw [sum_insert h, Finset.set_biUnion_insert]
    exact (wsub _ _ _).trans (add_le_add_right ih _)

lemma wshift (s : Set ℕ) (ha : a ∈ n.smoothNumbers) :
    W n (shift a s) = (a : ℝ)⁻¹ * W n s := by
  have hi : Function.Injective (a * ·) := mul_right_injective₀ ha.1
  unfold W shift
  rw [tsum_image _ hi.injOn, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have he : a * i.val ∈ n.smoothNumbers ↔ i.val ∈ n.smoothNumbers :=
    ⟨fun h => Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _), Nat.mul_mem_smoothNumbers ha⟩
  simp [wt, Set.indicator, he, invNat, mul_comm]

lemma wall (n : ℕ) : W n Set.univ = euler n := by
  rw [W, _root_.tsum_subtype, Set.indicator_univ]
  exact (wtSum n).tsum_eq

lemma wfin (I : Finset ℕ) (h : ↑I ⊆ n.smoothNumbers) :
    W n I = ∑ i ∈ I, (i : ℝ)⁻¹ := by
  refine (I.tsum_subtype (wt n)).trans ?_
  exact sum_congr rfl fun i hi => Set.indicator_of_mem (h hi) _

lemma wup (I : Finset ℕ) (h : ↑I ⊆ n.smoothNumbers) :
    W n (up I) ≤ euler n * W n I := by
  have he : up I = ⋃ i ∈ I, shift i Set.univ := by
    ext x
    simp [up, shift, dvd_def, eq_comm]
  rw [he, wfin I h, mul_sum]
  apply (wbi n I (fun i => shift i Set.univ)).trans
  exact sum_le_sum fun i hi => by rw [wshift _ (h hi), wall, mul_comm]

lemma shift_up (s : Set ℕ) (a : ℕ) : shift a (up s) ⊆ up s := by
  rintro _ ⟨x, ⟨b, hb, h⟩, rfl⟩
  exact ⟨b, hb, h.trans (dvd_mul_left _ _)⟩

end

/- A weighted coset union bound

The spectrum of a set consists of multiples of indices of cosets contained in it.
Slice along a normal subgroup of prime index. An index from a coset that crosses
all slices occurs in every slice. The other indices contribute after division
by the prime. Induction gives the bound directly in reciprocal weights.
-/

section

variable {G : Type} [Group G] [Finite G]

lemma factor (H N : Subgroup G) [N.Normal] :
    H.relIndex N * (H ⊔ N).index = H.index := by
  have h₁ := relIndex_mul_index (le_sup_right : N ≤ H ⊔ N)
  rw [relIndex_sup_right] at h₁
  have h₂ := relIndex_mul_index (inf_le_left : H ⊓ N ≤ H)
  have h₃ := relIndex_mul_index (inf_le_right : H ⊓ N ≤ N)
  rw [inf_relIndex_left] at h₂
  rw [inf_relIndex_right] at h₃
  apply mul_left_cancel₀ (show N.relIndex H ≠ 0 from index_ne_zero_of_finite (H := N.subgroupOf H))
  rw [← mul_assoc, mul_comm (N.relIndex H), mul_assoc, h₁, h₃, h₂]

lemma primeStep (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  obtain ⟨N, hN, h⟩ := (eq_top_or_exists_le_coatom (_root_.commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hn : N.Normal := by
    constructor
    intro x hx g
    have hc := Subgroup.commutator_le.mp h g (mem_top _) x (mem_top _)
    simpa [commutatorElement_def, mul_assoc] using N.mul_mem hc hx
  have hs : IsSimpleGroup (G ⧸ N) := by
    rw [isSimpleGroup_iff]
    constructor
    · let := Fintype.ofFinite (G ⧸ N)
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, ← index_eq_card]
      have : N.index ≠ 1 := mt index_eq_one.mp hN.1
      have : N.index ≠ 0 := index_ne_zero_of_finite
      omega
    intro L _
    have hh := ker_le_comap (QuotientGroup.mk' N) L
    rw [QuotientGroup.ker_mk'] at hh
    rcases hh.eq_or_lt with he|hl
    · left
      apply comap_injective (QuotientGroup.mk'_surjective N)
      exact he.symm.trans (QuotientGroup.ker_mk' N).symm
    · right
      apply comap_injective (QuotientGroup.mk'_surjective N)
      rw [hN.2 _ hl, comap_top]
  have : IsMulCommutative (G ⧸ N) :=
    .of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance)
  exact ⟨N, hn, Group.is_simple_iff_prime_card.mp hs⟩

def spec {X : Type} [Group X] (S : Set X) : Set ℕ :=
  {d | ∃ (H : Subgroup X) (g : X), g • (H : Set X) ⊆ S ∧ H.index ∣ d}

def slice (S : Set G) (N : Subgroup G) (x : G) : Set N := {y | x * y.val ∈ S}

omit [Finite G] in
lemma slice_spec {S : Set G} {H : Subgroup G} {g x : G} (h : g • (H : Set G) ⊆ S)
    (N : Subgroup G) {y : N} (hy : x * y.val ∈ g • (H : Set G)) {d : ℕ}
    (hd : H.relIndex N ∣ d) : d ∈ spec (slice S N x) := by
  refine ⟨H.subgroupOf N, y, ?_, hd⟩
  rintro _ ⟨z, hz, rfl⟩
  apply h
  rw [mem_leftCoset_iff] at hy ⊢
  change g⁻¹ * (x * (y.val * z.val)) ∈ H
  simpa only [mul_assoc] using H.mul_mem hy (show z.val ∈ H from hz)

lemma wspec {n : ℕ} (S : Set G) (N : Subgroup G) [N.Normal] (hp : N.index.Prime)
    (hn : Nat.card G ∈ n.smoothNumbers) [Fintype (G ⧸ N)]
    (r : G ⧸ N → G) (hr : ∀ c, QuotientGroup.mk (r c) = c) :
    (N.index : ℝ) * W n (spec S) ≤ ∑ c, W n (spec (slice S N (r c))) := by
  let T := fun c => spec (slice S N (r c))
  let B := ⋂ c, T c
  let A := ⋃ c ∈ (univ : Finset (G ⧸ N)), T c \ B
  have sub : spec S \ B ⊆ shift N.index A := by
    rintro d ⟨⟨H,g,h,hd⟩, hb⟩
    by_cases hle : H ≤ N
    · have hfac := factor H N
      rw [sup_of_le_right hle] at hfac
      obtain ⟨k, hk⟩ := hd
      have he : d = N.index * (H.relIndex N * k) := by rw [hk, ← hfac]; ring
      refine ⟨H.relIndex N * k, ?_, he.symm⟩
      let c : G ⧸ N := QuotientGroup.mk g
      have hy : (r c)⁻¹ * g ∈ N := QuotientGroup.eq.mp (hr c)
      refine Set.mem_iUnion₂.mpr ⟨c, mem_univ _, ?_, ?_⟩
      · exact slice_spec h N (y := ⟨_,hy⟩) (by simp [mem_leftCoset_iff]) (dvd_mul_right _ _)
      · intro hm
        apply hb
        refine Set.mem_iInter.mpr fun b => ?_
        obtain ⟨L,x,hx,hl⟩ := Set.mem_iInter.mp hm b
        exact ⟨L,x,hx,hl.trans (he.symm ▸ dvd_mul_left _ _)⟩
    · exfalso
      apply hb
      have hdv := index_dvd_of_le (le_sup_right : N ≤ H ⊔ N)
      have he : (H ⊔ N).index = 1 := by
        refine (Nat.dvd_prime hp).mp hdv |>.resolve_right fun he => ?_
        have he' := relIndex_mul_index (le_sup_right : N ≤ H ⊔ N)
        rw [he, mul_eq_right₀ hp.ne_zero, relIndex_eq_one] at he'
        exact hle (le_sup_left.trans he')
      have hh := factor H N
      rw [he, mul_one] at hh
      refine Set.mem_iInter.mpr fun b => ?_
      have ht : g⁻¹ * r b ∈ H ⊔ N := by rw [index_eq_one.mp he]; trivial
      obtain ⟨z,hz,w,hw,hw'⟩ := mem_sup_of_normal_right.mp ht
      apply slice_spec h N (y := ⟨w⁻¹,N.inv_mem hw⟩) _ (hh.symm ▸ hd)
      rw [mem_leftCoset_iff, ← mul_assoc, ← hw']
      simpa using hz
  have hsm := Nat.mem_smoothNumbers_of_dvd hn N.index_dvd_card
  have h1 := wmono n sub
  rw [wshift _ hsm] at h1
  have h2 := wbi n univ (fun c => T c \ B)
  have h3 : (N.index : ℝ) * W n (spec S \ B) ≤ ∑ c, W n (T c \ B) := by
    rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast hp.pos), div_eq_inv_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : ∀ c, W n (T c) = W n (T c \ B) + W n B := by
    intro c
    have hs : B ⊆ T c := Set.iInter_subset T c
    simpa only [Set.inter_eq_self_of_subset_right hs] using wsplit n (T c) B
  change _ ≤ ∑ c, W n (T c)
  rw [sum_congr rfl (fun c _ => h4 c), sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← index_eq_card, wsplit n (spec S) B, mul_add]
  exact add_le_add h3 (mul_le_mul_of_nonneg_left (wmono n Set.inter_subset_right) (by positivity))

lemma sun (m n : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hm : Nat.card G = m) (hn : Nat.card G ∈ n.smoothNumbers) (S : Set G) :
    (Nat.card G : ℝ) * W n (spec S) ≤ euler n * S.ncard := by
  classical
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    rcases subsingleton_or_nontrivial G with hG|hG
    · rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
      · have h : spec S = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro d ⟨H,g,hg,_⟩
          have h1 : g ∈ S := hg ⟨1,H.one_mem,mul_one g⟩
          rw [he] at h1
          exact h1
        simp [he] at h
        simp [he,h,W]
      · have he : S = Set.univ := Set.eq_univ_iff_forall.mpr fun y => Subsingleton.elim x y ▸ hx
        rw [he, Set.ncard_univ, Nat.card_unique, Nat.cast_one, one_mul, mul_one, ← wall]
        exact wmono _ (Set.subset_univ _)
    obtain ⟨N,hN,hp⟩ := primeStep G
    let := Fintype.ofFinite (G ⧸ N)
    choose r hr using (QuotientGroup.mk_surjective (s := N))
    have hlt : Nat.card N < m := by
      rw [← hm, ← N.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    have hf := Nat.mem_smoothNumbers_of_dvd hn (card_subgroup_dvd_card N)
    let U := fun c => (fun x : N => r c * x.val) '' slice S N (r c)
    have hu : S = ⋃ c, U c := by
      ext x
      constructor
      · intro hx
        let c : G ⧸ N := QuotientGroup.mk x
        have hy : (r c)⁻¹ * x ∈ N := QuotientGroup.eq.mp (hr c)
        refine Set.mem_iUnion.mpr ⟨c, ⟨_,hy⟩, ?_, ?_⟩
        · change r c * ((r c)⁻¹ * x) ∈ S
          simpa using hx
        · exact mul_inv_cancel_left _ _
      · intro hx
        obtain ⟨c,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
        exact hy
    have hc : ∀ c, ∀ x ∈ U c, QuotientGroup.mk x = c := by
      rintro c _ ⟨y,_,rfl⟩
      exact Eq.trans (QuotientGroup.eq.mpr (by simp)) (hr c)
    have hd : Pairwise (Function.onFun Disjoint U) := by
      intro c b h
      exact Set.disjoint_left.mpr fun x hx hy => h ((hc c x hx).symm.trans (hc b x hy))
    have hsum : S.ncard = ∑ c, (slice S N (r c)).ncard := by
      conv_lhs => rw [hu]
      rw [ Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd, finsum_eq_sum_of_fintype]
      exact sum_congr rfl fun c _ => Set.ncard_image_of_injective (f := fun x : N => r c * x.val) _ (fun _ _ h =>
        Subtype.ext (mul_left_cancel h))
    have h := wspec S N hp hn r hr
    rw [← N.card_mul_index, Nat.cast_mul, mul_assoc, hsum, Nat.cast_sum, mul_sum]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun c _ => ih _ hlt N rfl hf _

end

/- The local prime-power obstruction

In a solvable group generated by p-elements, a proper subgroup of index
prime to p has index divisible by a prime power congruent to 1 modulo p.
For a maximal subgroup M, take a normal abelian q-group K. Pass to a smaller
quotient if M intersects K nontrivially. Otherwise K complements M, and a
Sylow p-subgroup of M acts on K with a proper fixed subgroup.
-/

section

variable {G : Type} [Group G] [Finite G] {p : ℕ}

def Generated (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], ¬ p ∣ N.index → N = ⊤

lemma abelianLayer (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (K : Subgroup G) (q : ℕ), K.Normal ∧ K ≠ ⊥ ∧ (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
      q.Prime ∧ IsPGroup q K := by
  classical
  have hs := Group.IsSolvable.solvable (G := G)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hs ≠ 0 by
    intro h
    have := Nat.find_spec hs
    rw [h, derivedSeries_zero] at this
    exact top_ne_bot this)
  let A := derivedSeries G i
  have ha : A ≠ ⊥ := Nat.find_min hs (by omega)
  have hc : ⁅A,A⁆ = ⊥ := by
    have := Nat.find_spec hs
    rwa [hi, derivedSeries_succ] at this
  have comm : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x := fun x hx y hy =>
    mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hc hy) x hx
  have : IsMulCommutative A := .of_comm fun x y => Subtype.ext (comm x x.2 y y.2)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd ((one_lt_card_iff_ne_bot A).mpr ha).ne'
  have : Fact q.Prime := ⟨hq⟩
  let P := (default : Sylow q A)
  let L : Subgroup A := P
  have : L.Characteristic := P.characteristic_of_normal (normal_of_isMulCommutative _)
  refine ⟨L.map A.subtype, q, inferInstance, ?_, ?_, hq, P.isPGroup'.map _⟩
  · intro h
    apply P.ne_bot_of_dvd_card hd
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : x.val ∈ L.map A.subtype := ⟨x,hx,rfl⟩
    rw [h, mem_bot] at hx'
    exact Subtype.ext hx'
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact comm x x.2 y y.2

omit [Finite G] in
lemma infNormal {K M : Subgroup G} [hn : K.Normal]
    (hc : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) (hs : M ⊔ K = ⊤) :
    (M ⊓ K : Subgroup G).Normal := by
  constructor
  intro x hx g
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp (show g ∈ M ⊔ K by rw [hs]; trivial)
  refine ⟨?_, hn.conj_mem x hx.2 _⟩
  rw [mul_inv_rev, mul_assoc y z, hc z hz x hx.2]
  simpa [mul_assoc] using M.mul_mem (M.mul_mem hy hx.1) (M.inv_mem hy)

lemma powerWitness {q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {M K : Subgroup G} [K.Normal] (hG : Generated p G) (hM : M ≠ ⊤)
    (hs : M ⊔ K = ⊤) (hd : Disjoint M K) (hk : IsPGroup q K) (hm : ¬ p ∣ M.index) :
    ∃ f : ℕ, 0 < f ∧ q^f ≡ 1 [MOD p] ∧ q^f ∣ M.index := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have he : Nat.card K = M.index := by
    have := factor M K
    rwa [hs, index_top, mul_one, relIndex, subgroupOf_eq_bot.mpr hd, index_bot] at this
  let P := (default : Sylow p M)
  let L : Subgroup M := P
  let φ := M.subtype.comp L.subtype
  let action : MulDistribMulAction L K :=
    MulDistribMulAction.compHom K (ConjAct.toConjAct.toMonoidHom.comp φ)
  let B := FixedPoints.subgroup L K
  have hb : B ≠ ⊤ := by
    intro ht
    let C := (MulAut.conjNormal (H := K)).ker
    have hle : L.map M.subtype ≤ C := by
      rintro _ ⟨x,hx,rfl⟩
      apply MulEquiv.ext
      intro k
      have hfix : k ∈ B := by rw [ht]; trivial
      exact (MulAction.mem_fixedPoints.mp (show k ∈ MulAction.fixedPoints L K from hfix)) ⟨x,hx⟩
    have htop : C = ⊤ := by
      apply hG
      intro h
      have ha := h.trans (index_dvd_of_le hle)
      rw [index_map_of_injective _ M.subtype_injective, M.range_subtype] at ha
      exact (hp.dvd_mul.mp ha).elim P.not_dvd_index hm
    have hcomm : ∀ x : G, ∀ y ∈ K, x * y = y * x := by
      intro x y hy
      have hx : x ∈ C := by rw [htop]; trivial
      have h : MulAut.conjNormal (H := K) x = 1 := hx
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (DFunLike.congr_fun h (⟨y,hy⟩ : K)))
    have : M.Normal := by
      constructor
      intro x hx g
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp (show g ∈ M ⊔ K by rw [hs]; trivial)
      rw [mul_inv_rev, mul_assoc y z, ← hcomm x z hz]
      simpa [mul_assoc] using M.mul_mem (M.mul_mem hy hx) (M.inv_mem hy)
    exact hM (hG M hm)
  obtain ⟨f,hf⟩ := hk.index B
  have hpos : 0 < f := Nat.pos_of_ne_zero fun h => hb (index_eq_one.mp (by rw [hf,h,pow_zero]))
  have ht : q ^ f * Nat.card B = M.index := by rw [← hf, B.index_mul_card, he]
  refine ⟨f,hpos,?_,dvd_of_mul_right_eq _ ht⟩
  have hfix : Nat.card K ≡ Nat.card B [MOD p] := P.isPGroup'.card_modEq_card_fixedPoints K
  have hcop : p.Coprime (Nat.card B) :=
    hp.coprime_iff_not_dvd.mpr fun h => hm (h.trans (dvd_of_mul_left_eq _ ht))
  apply Nat.ModEq.cancel_right_of_coprime hcop
  rwa [ht, ← he, one_mul]

def Witness (p d : ℕ) : Prop :=
  ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ q^f ≡ 1 [MOD p] ∧ q^f ∣ d

lemma cycl (m : ℕ) (hp : p.Prime) (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hm : Nat.card G = m) (hG : Generated p G) (Y : Subgroup G) (hy : Y ≠ ⊤)
    (hd : ¬ p ∣ Y.index) : Witness p Y.index := by
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    obtain ⟨M,hM,hYM⟩ := (eq_top_or_exists_le_coatom Y).resolve_left hy
    have hdv := index_dvd_of_le hYM
    have hmp : ¬ p ∣ M.index := fun h => hd (h.trans hdv)
    suffices Witness p M.index by
      obtain ⟨q,f,hq,hf,h,h'⟩ := this
      exact ⟨q,f,hq,hf,h,h'.trans hdv⟩
    have : Nontrivial G := by
      by_contra! h
      exact hy (Subsingleton.elim _ _)
    obtain ⟨K,q,hn,hk,hc,hq,hkq⟩ := abelianLayer G
    have descend : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → N ≤ M → Witness p M.index := by
      intro N _ hN hle
      have hlt : Nat.card (G ⧸ N) < m := by
        rw [← hm, card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot N).mpr hN)
      let π := QuotientGroup.mk' N
      have sur := QuotientGroup.mk'_surjective N
      have hgen : Generated p (G ⧸ N) := by
        intro L _ h
        apply comap_injective sur
        rw [comap_top]
        exact hG _ (by rw [index_comap_of_surjective _ sur]; exact h)
      have he : (M.map π).index = M.index := by
        rw [index_map, MonoidHom.range_eq_top.mpr sur, index_top, mul_one,
          QuotientGroup.ker_mk', sup_of_le_left hle]
      rw [← he]
      apply ih _ hlt _ rfl hgen
      · intro ht
        rw [ht,index_top] at he
        exact hM.1 (index_eq_one.mp he.symm)
      · rwa [he]
    by_cases h : K ≤ M
    · exact descend K hk h
    have hs : M ⊔ K = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left fun he => h (le_sup_right.trans he))
    have := infNormal hc hs
    by_cases hdis : Disjoint M K
    · obtain ⟨f,hf,he,hdiv⟩ := powerWitness hp hq hG hM.1 hs hdis hkq hmp
      exact ⟨q,f,hq,hf,he,hdiv⟩
    exact descend (M ⊓ K) (mt disjoint_iff.mpr hdis) inf_le_left


lemma layer (G : Type) [Group G] [Fintype G] (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ F : Subgroup G, F.Normal ∧ F ≠ ⊥ ∧ Generated p F := by
  let s : Set G := {x | ∃ m : ℕ, x ^ (p ^ m) = 1}
  let F := Subgroup.closure s
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · constructor
    intro x hx g
    have hle : F ≤ F.comap (MulAut.conj g).toMonoidHom := by
      apply (closure_le _).mpr
      rintro y ⟨m,hm⟩
      apply Subgroup.subset_closure
      exact ⟨m, by rw [← map_pow, hm, map_one]⟩
    exact hle hx
  · obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) p (by rwa [Nat.card_eq_fintype_card] at hd)
    have h : x ∈ F := Subgroup.subset_closure (k := s) ⟨1, by rw [pow_one, ← hx]; exact pow_orderOf_eq_one _⟩
    intro he
    rw [he, mem_bot] at h
    rw [h, orderOf_one] at hx
    exact hp.ne_one hx.symm
  · intro N _ hn
    have hle : F ≤ N.map F.subtype := by
      apply (closure_le _).mpr
      intro x hx
      let y : F := ⟨x,Subgroup.subset_closure hx⟩
      refine ⟨y,?_,rfl⟩
      obtain ⟨m,hm⟩ := hx
      apply (QuotientGroup.eq_one_iff y).mp
      let z := (QuotientGroup.mk' N) y
      apply orderOf_eq_one_iff.mp
      have hpow : z ^ (p ^ m) = 1 := by
        have h : y ^ (p ^ m) = 1 := Subtype.ext (by simpa [y] using hm)
        rw [show z = (QuotientGroup.mk' N) y from rfl, ← map_pow,h,map_one]
      have hcard : orderOf z ∣ N.index := by
        let := Fintype.ofFinite (F ⧸ N)
        rw [index_eq_card, Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      exact Nat.eq_one_of_dvd_coprimes (hp.coprime_pow_of_not_dvd hn)
        hcard (orderOf_dvd_of_pow_eq_one hpow)
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨z,hz,he⟩ := hle y.2
    exact (show z = y from Subtype.ext he) ▸ hz

end

/- Restriction to a normal subgroup

A tube is the union of all F-cosets that meet a given part. Inside a common
F-coset, coprime local indices force intersection. In particular the tubes
with local indices 7 and 8 are disjoint.
-/

section

variable {G : Type} [Group G] [Finite G] {ι : Type} [Fintype ι]

lemma meet {H L : Subgroup G} (h : H.index.Coprime L.index) (x y : G) :
    ∃ z, z ∈ x • (H : Set G) ∧ z ∈ y • (L : Set G) := by
  choose r hr using (QuotientGroup.mk_surjective (s := H ⊓ L))
  let f : G ⧸ (H ⊓ L) → (G ⧸ H) × (G ⧸ L) :=
    fun c => (QuotientGroup.mk (r c), QuotientGroup.mk (r c))
  have hi : Function.Injective f := by
    intro a b he
    have hh : (r a)⁻¹ * r b ∈ H ⊓ L :=
      ⟨QuotientGroup.eq.mp (congrArg Prod.fst he), QuotientGroup.eq.mp (congrArg Prod.snd he)⟩
    exact (hr a).symm.trans ((QuotientGroup.eq.mpr hh).trans (hr b))
  have hc : (H ⊓ L).index = H.index * L.index := by
    refine le_antisymm index_inf_le (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) ?_)
    exact h.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)
  obtain ⟨c,he⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, by rw [Nat.card_prod]; exact hc⟩).2 (QuotientGroup.mk x, QuotientGroup.mk y)
  refine ⟨r c, ?_, ?_⟩
  · rw [mem_leftCoset_iff]
    exact QuotientGroup.eq.mp (congrArg Prod.fst he.symm)
  · rw [mem_leftCoset_iff]
    exact QuotientGroup.eq.mp (congrArg Prod.snd he.symm)

variable (P : Erdos274.Group.ExactCovering G ι) (F : Subgroup G) [F.Normal]

def cyl (i : ι) := P.reps i • ((P.parts i ⊔ F : Subgroup G) : Set G)
def pieces (I : Finset ι) := ⋃ i : I, P.reps i.val • (P.parts i.val : Set G)
def tubes (I : Finset ι) := ⋃ i : I, cyl P F i.val

omit [Finite G] in
lemma inTube {i : ι} {x : G} (hx : x ∈ cyl P F i) :
    ∃ y : F, x * y.val ∈ P.reps i • (P.parts i : Set G) := by
  rw [cyl, mem_leftCoset_iff] at hx
  obtain ⟨z,hz,w,hw,he⟩ := mem_sup_of_normal_right.mp hx
  refine ⟨⟨w⁻¹,F.inv_mem hw⟩, ?_⟩
  rw [mem_leftCoset_iff, ← mul_assoc, ← he]
  simpa using hz

lemma separate {i j : ι} (hne : i ≠ j)
    (hc : Nat.Coprime ((P.parts i).relIndex F) ((P.parts j).relIndex F)) :
    Disjoint (cyl P F i) (cyl P F j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨y,hy⟩ := inTube P F hi
  obtain ⟨z,hz⟩ := inTube P F hj
  obtain ⟨w,hw,hw'⟩ := meet (H := (P.parts i).subgroupOf F) (L := (P.parts j).subgroupOf F) hc y z
  have aux : ∀ (a : ι) (b : F), x * b.val ∈ P.reps a • (P.parts a : Set G) →
      w ∈ b • ((P.parts a).subgroupOf F : Set F) →
      x * w.val ∈ P.reps a • (P.parts a : Set G) := by
    intro a b hb h
    rw [mem_leftCoset_iff] at hb h ⊢
    have hh : b.val⁻¹ * w.val ∈ P.parts a := h
    simpa [mul_assoc] using (P.parts a).mul_mem hb hh
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ _) (Set.mem_univ _) hne)
    (aux i y hy hw) (aux j z hz hw')

lemma pieceCard {n : ℕ} (hn : Nat.card G ∈ n.smoothNumbers)
    (hi : Function.Injective fun i => (P.parts i).index) (I : Finset ι) :
    ((pieces P I).ncard : ℝ) =
      Nat.card G * W n (I.image fun i => (P.parts i).index) := by
  classical
  have hdis : Pairwise (fun a b : I => Disjoint (P.reps a.val • (P.parts a.val : Set G))
      (P.reps b.val • (P.parts b.val : Set G))) := by
    intro i j h
    exact P.disjoint (Set.mem_univ _) (Set.mem_univ _) (mt Subtype.ext h)
  have hsm : ↑(I.image fun i => (P.parts i).index) ⊆ n.smoothNumbers := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Nat.mem_smoothNumbers_of_dvd hn (P.parts i).index_dvd_card
  rw [pieces, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hdis,
    finsum_eq_sum_of_fintype, wfin _ hsm, sum_image hi.injOn, ← sum_coe_sort I, Nat.cast_sum,
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (P.reps i.val • (P.parts i.val : Set G)).ncard = Nat.card (P.parts i.val) by
        rw [Set.ncard_smul_set, ← Nat.card_coe_set_eq]; rfl,
      ← (P.parts i.val).card_mul_index, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr index_ne_zero_of_finite), mul_one]

omit [Finite G] [F.Normal] in
lemma tubeSpec (I : Finset ι) :
    up (I.image fun i => (P.parts i ⊔ F).index) ⊆ spec (tubes P F I) := by
  rintro d ⟨x,hx,hd⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,P.reps i,Set.subset_iUnion (fun a : I => cyl P F a.val) ⟨i,hi⟩,hd⟩

omit [Finite G] in
lemma tubeSub (I J : Finset ι) (hIJ : I ⊆ J) (hJ : ∀ i, i ∈ J ↔ ¬ F ≤ P.parts i) :
    tubes P F I ⊆ pieces P J := by
  intro x hx
  obtain ⟨⟨i,hi⟩,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y,hy⟩ := inTube P F hx
  have h : x ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  refine Set.mem_iUnion.mpr ⟨⟨j,(hJ j).mpr ?_⟩,hj⟩
  intro hj'
  have hxy : x * y.val ∈ P.reps j • (P.parts j : Set G) := by
    rw [mem_leftCoset_iff] at hj ⊢
    rw [← mul_assoc]
    exact (P.parts j).mul_mem hj (hj' y.2)
  have hne : i ≠ j := fun he => (hJ i).mp (hIJ hi) (he.symm ▸ hj')
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hne) hy hxy

lemma eulerPos (n : ℕ) : 0 < euler n := by
  apply prod_pos
  intro q hq
  have h := (Nat.mem_primesBelow.mp hq).2.one_lt
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast h)))

omit [F.Normal] in
lemma shadow [Group.IsSolvable G] {n : ℕ} (hn : Nat.card G ∈ n.smoothNumbers)
    (I : Finset ι) :
    (Nat.card G : ℝ) * W n (up (I.image fun i => (P.parts i ⊔ F).index)) ≤
    euler n * (tubes P F I).ncard := by
  exact (mul_le_mul_of_nonneg_left (wmono n (tubeSpec P F I)) (by positivity)).trans
    (sun _ n G rfl hn _)


def heads (I : Finset ι) (h l : ι → ℕ) (a : ℕ) :=
  (I.filter fun i => l i = a).image h

lemma shadows [Group.IsSolvable G] {n : ℕ} (hn : Nat.card G ∈ n.smoothNumbers)
    (hi : Function.Injective fun i => (P.parts i).index)
    (J : Finset ι) (hJ : ∀ i, i ∈ J ↔ ¬ F ≤ P.parts i) :
    let h := fun i => (P.parts i ⊔ F).index
    let l := fun i => (P.parts i).relIndex F
    let v := W n (J.image fun i => (P.parts i).index)
    W n (up (J.image h)) ≤ euler n * v ∧
    W n (up (heads J h l 7)) + W n (up (heads J h l 8)) ≤ euler n * v := by
  classical
  intro h l v
  have hpos : (0 : ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos (α := G))
  have hval : (Nat.card G : ℝ) * (euler n * v) = euler n * (pieces P J).ncard := by
    rw [pieceCard P hn hi, mul_left_comm]
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    rw [hval]
    exact (shadow P F hn J).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Set.ncard_le_ncard (tubeSub P F J J (Subset.refl _) hJ))) (eulerPos n).le)
  let A := J.filter fun i => l i = 7
  let B := J.filter fun i => l i = 8
  have hd : Disjoint (tubes P F A) (tubes P F B) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj'⟩ := Set.mem_iUnion.mp hy
    have ha : l i.val = 7 := (mem_filter.mp i.2).2
    have hb : l j.val = 8 := (mem_filter.mp j.2).2
    have hc : (l i.val).Coprime (l j.val) := by rw [ha,hb]; decide
    have hne : i.val ≠ j.val := by intro he; rw [he,hb] at ha; contradiction
    exact Set.disjoint_left.mp (separate P F hne hc) hi' hj'
  have hsub := Set.union_subset (tubeSub P F A J (filter_subset _ _) hJ)
    (tubeSub P F B J (filter_subset _ _) hJ)
  apply le_of_mul_le_mul_left _ hpos
  rw [hval, mul_add]
  refine (add_le_add (shadow P F hn A) (shadow P F hn B)).trans ?_
  rw [← mul_add, ← Nat.cast_add, ← Set.ncard_union_eq hd]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_ncard hsub)) (eulerPos n).le

end

/- Groups with no prime divisor above 3

The indices have a common divisor 2 or 3. Distinctness and the lower bound
on the indices leave strictly less than unit weight in either case.
-/

section

lemma weightSingle {n m : ℕ} (h : m ∈ n.smoothNumbers) :
    W n {m} = (m : ℝ)⁻¹ := by
  have hs : ↑({m} : Finset ℕ) ⊆ n.smoothNumbers := by simpa using h
  simpa using wfin _ hs

lemma smallBound {D : Set ℕ} {N : ℕ} (hn : N ∈ Nat.smoothNumbers 4)
    (hd : ∀ x ∈ D, 3 ≤ x ∧ x ≤ N)
    (h : (∀ x ∈ D, 2 ∣ x) ∨ (∀ x ∈ D, 3 ∣ x)) : W 4 D < 1 := by
  have h2 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 2) (by decide : 2 < 4)
  have h3 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 3) (by decide : 3 < 4)
  have h6 : 6*N ∈ Nat.smoothNumbers 4 := Nat.mul_mem_smoothNumbers
    (Nat.mul_mem_smoothNumbers h2 h3) hn
  have hn' := Nat.pos_of_ne_zero hn.1
  have he : euler 4 = 3 := by
    norm_num [euler,show Nat.primesBelow 4 = {2,3} by decide]
  let E := D ∪ {6*N}
  have hlt : W 4 D < W 4 E := by
    have hdis : Disjoint D {6*N} := by
      apply Set.disjoint_left.mpr
      rintro x hx rfl
      have := (hd _ hx).2
      omega
    rw [show E = D ∪ {6*N} from rfl, wadd 4 hdis, weightSingle h6]
    exact lt_add_of_pos_right _ (by positivity)
  apply hlt.trans_le
  rcases h with h|h
  · have hs : E ∪ {2} ⊆ shift 2 Set.univ := by
      rintro x ((hx|hx)|hx)
      · obtain ⟨k,hk⟩ := h x hx
        exact ⟨k,trivial,hk.symm⟩
      · exact ⟨3*N,trivial,by rw [Set.mem_singleton_iff.mp hx]; dsimp only; ring⟩
      · exact ⟨1,trivial,by rw [Set.mem_singleton_iff.mp hx]⟩
    have hdis : Disjoint E {2} := by
      apply Set.disjoint_left.mpr
      rintro x hx hx2
      rw [Set.mem_singleton_iff] at hx2
      rcases hx with hx|hx
      · have := (hd _ hx).1; omega
      · rw [Set.mem_singleton_iff] at hx; omega
    have hw := wmono 4 hs
    rw [wadd 4 hdis,weightSingle h2,wshift _ h2,wall,he] at hw
    norm_num at hw
    linarith
  · have hs : E ⊆ shift 3 Set.univ := by
      rintro x (hx|hx)
      · obtain ⟨k,hk⟩ := h x hx
        exact ⟨k,trivial,hk.symm⟩
      · exact ⟨2*N,trivial,by rw [Set.mem_singleton_iff.mp hx]; dsimp only; ring⟩
    have hw := wmono 4 hs
    rw [wshift _ h3,wall,he] at hw
    norm_num at hw
    exact hw

variable {G : Type} [Group G] [Fintype G] {ι : Type} [Fintype ι]

lemma smallImpossible (P : Erdos274.Group.ExactCovering G ι)
    (hn : Nat.card G ∈ Nat.smoothNumbers 4)
    (hi : Function.Injective fun i => (P.parts i).index)
    (h3 : ∀ i, 3 ≤ (P.parts i).index) : False := by
  let d := fun i => (P.parts i).index
  let D : Set ℕ := univ.image d
  have hpos := Nat.card_pos (α := G)
  have hd : ∀ x ∈ D, 3 ≤ x ∧ x ≤ Nat.card G := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨h3 i,Nat.le_of_dvd hpos (P.parts i).index_dvd_card⟩
  have hcommon : (∀ x ∈ D, 2 ∣ x) ∨ (∀ x ∈ D, 3 ∣ x) := by
    by_cases hall : ∀ i, 2 ∣ d i
    · left
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hall i
    push Not at hall
    obtain ⟨i,hi2⟩ := hall
    right
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have hc : ¬ Nat.Coprime (d i) (d j) := by
      intro hc
      by_cases he : i = j
      · rw [he] at hc
        have h : d j = 1 := by simpa [Nat.Coprime] using hc
        exact (show 3 ≤ d j from h3 j).not_gt (by omega)
      obtain ⟨z,hz,hz'⟩ := meet (H := P.parts i) (L := P.parts j) hc (P.reps i) (P.reps j)
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ _) (Set.mem_univ _) he) hz hz'
    obtain ⟨q,hq,hqi,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hlt := Nat.mem_smoothNumbers'.mp hn q hq (hqi.trans (P.parts i).index_dvd_card)
    have hne : q ≠ 2 := fun he => hi2 (he ▸ hqi)
    have := hq.two_le
    rwa [show q = 3 by omega] at hqj
  have hlt := smallBound hn hd hcommon
  have hcov : pieces P univ = Set.univ := by
    ext x
    have hx : x ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hx
    exact iff_of_true (Set.mem_iUnion.mpr ⟨⟨i,mem_univ _⟩, hi'⟩) trivial
  have h := pieceCard P hn hi univ
  rw [hcov,Set.ncard_univ] at h
  exact (mul_lt_of_lt_one_right (by exact_mod_cast hpos : (0 : ℝ) < Nat.card G) hlt).ne h.symm

end

/- Estimates for the prime sum

The exponent of a smaller prime is at least three. For large p, bound the
Euler product by a product over odd numbers and split the sum at the integer
cube root of p. The remaining estimates use exact rational arithmetic.
-/

section

variable {p q f : ℕ}

lemma eulerStep {k : ℕ} (hk : k.Prime) :
    euler (k+1) = (1 - (k : ℝ)⁻¹)⁻¹ * euler k := by
  rw [euler,euler,Nat.primesBelow_succ,if_pos hk,prod_insert (Nat.notMem_primesBelow k)]

lemma eulerMono {a b : ℕ} (hab : a ≤ b) : euler a ≤ euler b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    by_cases hb : b.Prime
    · rw [eulerStep hb]
      have h : (1 : ℝ) < b := by exact_mod_cast hb.one_lt
      apply ih.trans
      apply le_mul_of_one_le_left (eulerPos b).le
      exact (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))).mpr
        (sub_le_self _ (by positivity))
    · simpa only [euler,Nat.primesBelow_succ,if_neg hb] using ih

lemma euler65 : euler 65 < 8 := by
  have he : Nat.primesBelow 65 =
      {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide
  norm_num [euler,he]

lemma eulerOdd (k : ℕ) (hk : 32 ≤ k) : euler (2*k+1)^2 ≤ 2*(k : ℝ)-1 := by
  induction k,hk using Nat.le_induction with
  | base =>
    norm_num
    have he : Nat.primesBelow 65 =
        {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide
    norm_num [he,euler]
  | succ k hk ih =>
    have he : ¬ (2*k+2).Prime := by
      intro h
      rcases h.eq_two_or_odd with h|h <;> omega
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega, euler, Nat.primesBelow_succ, if_neg he]
    change euler (2*k+1+1)^2 ≤ _
    push_cast
    by_cases h : (2*k+1).Prime
    · rw [eulerStep h,mul_pow]
      apply (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans
      push_cast
      have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
      have ha : (1 - (2*(k : ℝ)+1)⁻¹)⁻¹ = (2*k+1)/(2*k : ℝ) := by
        have : (0 : ℝ) < k := by linarith
        field_simp
        ring
      rw [ha]
      have : (0 : ℝ) < k := by linarith
      field_simp
      nlinarith
    · rw [euler,Nat.primesBelow_succ,if_neg h]
      unfold euler at ih
      linarith

def cost (p q : ℕ) : ℝ :=
  ((max (p+1) (q ^ (if q^3 % p = 1 then 3 else 4 : ℕ)) : ℕ) : ℝ)⁻¹

def total (p : ℕ) : ℝ := ∑ q ∈ p.primesBelow, cost p q

lemma expBound (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q ∈ p.primesBelow)
    (hf : 0 < f) (he : q^f ≡ 1 [MOD p]) :
    ((q^f : ℕ) : ℝ)⁻¹ ≤ cost p q := by
  obtain ⟨hlt,hq⟩ := Nat.mem_primesBelow.mp hq
  have hq2 := hq.two_le
  have hbig : p+1 ≤ q^f := by
    have h := one_lt_pow₀ hq.one_lt hf.ne'
    have hd := (Nat.modEq_iff_dvd' h.le).mp he.symm
    have := Nat.le_of_dvd (by omega : 0 < q^f-1) hd
    omega
  have hf3 : 3 ≤ f := by
    by_contra! h
    interval_cases f
    · rw [pow_one] at hbig; omega
    · have hd := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ q^2)).mp he.symm
      have heq : q^2-1 = (q-1)*(q+1) := by
        have h : q^2 = (q-1)*(q+1) + 1 := by
          obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
          rw [hr, Nat.add_sub_cancel_left]; ring
        omega
      rw [heq] at hd
      rcases hp.dvd_mul.mp hd with h|h
      · have := Nat.le_of_dvd (by omega : 0 < q-1) h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < q+1) h
        have := hp.eq_two_or_odd
        have := hq.eq_two_or_odd
        omega
  unfold cost
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (max_le hbig (Nat.pow_le_pow_right (by omega : 0 < q) (show
      (if q^3 % p = 1 then 3 else 4 : ℕ) ≤ f by
    split
    · exact hf3
    · by_contra! h
      have h3 : f = 3 := by omega
      subst f
      have hh : q^3 % p = 1 := Eq.trans he (Nat.mod_eq_of_lt hp.one_lt)
      contradiction)))

lemma countPrimes (t : ℕ) :
    2 * (Nat.primesBelow (t+1)).card ≤ t+1 := by
  let f := fun q : ℕ => if q = 2 then 0 else q/2
  have hi : Set.InjOn f ↑(Nat.primesBelow (t+1)) := by
    intro a ha b hb he
    have ha' := (Nat.mem_primesBelow.mp ha).2
    have hb' := (Nat.mem_primesBelow.mp hb).2
    have := ha'.two_le
    have := hb'.two_le
    have := ha'.eq_two_or_odd
    have := hb'.eq_two_or_odd
    simp only [f] at he
    split_ifs at he <;> omega
  have hsub : (Nat.primesBelow (t+1)).image f ⊆ range ((t+1)/2) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨h,hb⟩ := Nat.mem_primesBelow.mp hb
    have := hb.eq_two_or_odd
    rw [mem_range]
    unfold f
    split <;> omega
  have := card_le_card hsub
  rw [card_image_of_injOn hi,card_range] at this
  omega


lemma costSmall (p q : ℕ) : cost p q ≤ ((p : ℝ)+1)⁻¹ := by
  unfold cost
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast le_max_left _ _

lemma costLarge (p k : ℕ) (hk : 1 ≤ k) : cost p (k+1) ≤
    1/(2*(k : ℝ)^2) - 1/(2*((k : ℝ)+1)^2) := by
  have ha : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by linarith
  refine le_trans (b := (((k : ℝ)+1)^3)⁻¹) ?_ ?_
  · unfold cost
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact_mod_cast le_max_of_le_right (Nat.pow_le_pow_right
      (show 0 < k+1 by omega) (show 3 ≤ (if (k+1)^3 % p = 1 then 3 else 4 : ℕ) by split <;> decide))
  · field_simp
    nlinarith

lemma splitTotal (p t : ℕ) (ht : 1 ≤ t) (htp : t < p) :
    total p ≤ (((Nat.primesBelow (t+1)).card : ℝ) / ((p : ℝ)+1)) + 1/(2*(t : ℝ)^2) := by
  have aux : ∀ k, t ≤ k →
      (∑ q ∈ Nat.primesBelow (k+1), cost p q) + 1/(2*(k : ℝ)^2) ≤
      ((Nat.primesBelow (t+1)).card : ℝ) / ((p : ℝ)+1) + 1/(2*(t : ℝ)^2) := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base =>
      apply add_le_add_left
      apply (sum_le_sum fun q _ => costSmall p q).trans
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    | succ k hk ih =>
      have h := costLarge p k (ht.trans hk)
      rw [Nat.primesBelow_succ (k+1)]
      push_cast
      split
      · rw [sum_insert (Nat.notMem_primesBelow _)]
        linarith
      · have : 0 ≤ cost p (k+1) := by unfold cost; positivity
        linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (aux k (by omega))

lemma largeTotal (p t : ℕ) (ht : 4 ≤ t) (hp : t^3 ≤ p) :
    total p + 1/((p : ℝ)-1) ≤ (7/5)/(t : ℝ)^2 := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have h0 : (0 : ℝ) < t := by linarith
  have hp' : (t : ℝ)^3 ≤ p := by exact_mod_cast hp
  have ht2 : 16 ≤ (t : ℝ)^2 := by nlinarith
  have ht3 : 4*(t : ℝ)^2 ≤ p := by nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg (t : ℝ))]
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have htp : t < p := by
    have : (t : ℝ) < p := by nlinarith
    exact_mod_cast this
  have hcard : 2*((Nat.primesBelow (t+1)).card : ℝ) ≤ (t : ℝ)+1 := by exact_mod_cast countPrimes t
  have h1 : ((Nat.primesBelow (t+1)).card : ℝ) / ((p : ℝ)+1) ≤ (5/8)/(t : ℝ)^2 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show
      8*((Nat.primesBelow (t+1)).card : ℝ) ≤ 5*(t : ℝ) by linarith) (sq_nonneg (t : ℝ))]
  have h2 : 1/((p : ℝ)-1) ≤ (11/40)/(t : ℝ)^2 := by field_simp; linarith
  have h3 := splitTotal p t (by omega) htp
  rw [show 1/(2*(t : ℝ)^2) = (1/2)/(t : ℝ)^2 by ring] at h3
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith

lemma largeCriterion (hp : p.Prime) (h : 65 ≤ p) :
    euler p * (total p + 1/((p : ℝ)-1)) < 1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have he : euler p ^ 2 ≤ (p : ℝ) := by
    rw [hk]
    push_cast
    linarith [eulerOdd k (by omega)]
  have hx : ∃ a : ℕ, p < a^3 := ⟨p+1, Nat.lt_of_lt_of_le (by omega : p < p+1)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hx ≠ 0 by
    intro heq
    have := Nat.find_spec hx
    simp [heq] at this)
  have h1 : t^3 ≤ p := le_of_not_gt (Nat.find_min hx (by omega))
  have h2 : p < (t+1)^3 := by simpa only [ht] using Nat.find_spec hx
  have h4 : 4 ≤ t := by
    by_contra! ht'
    have := Nat.pow_le_pow_left (by omega : t+1 ≤ 4) 3
    omega
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast h4
  have h0 : (0 : ℝ) < t := by linarith
  have hp' : (p : ℝ) < ((t : ℝ)+1)^3 := by exact_mod_cast h2
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (largeTotal p t h4 h1) (eulerPos p).le)
  have h3 : ((t : ℝ)+1)^3 ≤ ((5/4)*(t : ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (t : ℝ)^3 by positivity)
  have h6 : (7*euler p)^2 < (5*(t : ℝ)^2)^2 := by nlinarith
  field_simp
  nlinarith

set_option maxHeartbeats 2000000 in
lemma numeric (hp : p.Prime) (hp5 : 5 ≤ p) (h7 : p ≠ 7) :
    euler p * (total p + 1/((p : ℝ)-1)) < 1 := by
  by_cases h : 65 ≤ p
  · exact largeCriterion hp h
  by_cases h' : 37 ≤ p
  · have h1 := splitTotal p 4 (by decide) (by omega)
    have hq : Nat.primesBelow 5 = {2,3} := by decide
    norm_num [hq] at h1
    have h2 : (37 : ℝ) ≤ p := by exact_mod_cast h'
    have h3 : 2/((p : ℝ)+1) ≤ 2/38 := by gcongr; linarith
    have h4 : 1/((p : ℝ)-1) ≤ 1/36 := by gcongr; linarith
    have he := (eulerMono (show p ≤ 65 by omega)).trans euler65.le
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show total p + 1/((p : ℝ)-1) ≤
      2/38 + 1/32 + 1/36 by linarith) (eulerPos p).le)
    linarith
  have hs : p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    have hq : Nat.primesBelow 37 = {2,3,5,7,11,13,17,19,23,29,31} := by decide
    have hx : p ∈ Nat.primesBelow 37 := Nat.mem_primesBelow.mpr ⟨by omega,hp⟩
    rw [hq] at hx
    simp only [mem_insert,mem_singleton] at hx
    omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hq : Nat.primesBelow 5 = {2,3} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 11 = {2,3,5,7} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 13 = {2,3,5,7,11} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 17 = {2,3,5,7,11,13} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 19 = {2,3,5,7,11,13,17} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 23 = {2,3,5,7,11,13,17,19} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 29 = {2,3,5,7,11,13,17,19,23} := by decide
    norm_num [euler,total,cost,hq,max_def]
  · have hq : Nat.primesBelow 31 = {2,3,5,7,11,13,17,19,23,29} := by decide
    norm_num [euler,total,cost,hq,max_def]

end

/- Missing minimal indices for the prime 7

For a missing multiple of 7 in the overlap, also count its double and
quadruple. Minimality makes these three sets disjoint and keeps the two
extra sets disjoint from the missing multiples of 8.
-/

section

open scoped Classical

variable {s a b : Set ℕ} {m : ℕ}

def missing (s a : Set ℕ) : Set ℕ :=
  {x | x ∈ s ∧ x ∉ a ∧ ∀ y ∈ up s, y ∣ x → y = x}

lemma selfUp (s : Set ℕ) : s ⊆ up s := fun x hx => ⟨x,hx,dvd_refl _⟩

lemma missBound (s : Finset ℕ) (hs : ↑s ⊆ Nat.smoothNumbers 8) (a : Set ℕ) :
    W 8 (up s) ≤ W 8 (up a) + euler 8 * W 8 (missing s a) := by
  have sub : up s ⊆ up a ∪ up (missing s a) := by
    intro x hx
    obtain ⟨m,hm,hd⟩ := hx
    have hne : (s.filter fun y => y ∣ x).Nonempty := ⟨m,mem_filter.mpr ⟨hm,hd⟩⟩
    let z := (s.filter fun y => y ∣ x).min' hne
    have hz : z ∈ s ∧ z ∣ x := mem_filter.mp (min'_mem _ hne)
    by_cases h : z ∈ a
    · exact Or.inl ⟨z,h,hz.2⟩
    refine Or.inr ⟨z,⟨hz.1,h,?_⟩,hz.2⟩
    rintro y ⟨k,hk,hky⟩ hy
    have hle : z ≤ k := min'_le (s.filter fun y => y ∣ x) k (mem_filter.mpr ⟨hk,hky.trans (hy.trans hz.2)⟩)
    have he : k = z := le_antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hs hz.1).1) (hky.trans hy)) hle
    exact Nat.dvd_antisymm hy (he ▸ hky)
  have hfin : (missing s a).Finite := s.finite_toSet.subset fun _ h => h.1
  apply (wmono 8 sub).trans
  apply (wsub _ _ _).trans
  apply add_le_add le_rfl
  have hsm : ↑hfin.toFinset ⊆ Nat.smoothNumbers 8 := by
    rw [Set.Finite.coe_toFinset]
    exact fun _ h => hs h.1
  simpa only [Set.Finite.coe_toFinset] using wup _ hsm

lemma smooth8 (m : ℕ) (h : m ∈ ({2,4,7,8,56,729,15625} : Finset ℕ)) :
    m ∈ Nat.smoothNumbers 8 := by
  have h2 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 2) (by decide : 2 < 8)
  have h3 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 3) (by decide : 3 < 8)
  have h5 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 5) (by decide : 5 < 8)
  have h7 := Nat.mem_smoothNumbers_of_lt (by decide : 0 < 7) (by decide : 7 < 8)
  have pow : ∀ {q : ℕ}, q ∈ Nat.smoothNumbers 8 → q^6 ∈ Nat.smoothNumbers 8 := by
    intro q hq
    exact Nat.mem_smoothNumbers'.mpr fun r hr hd =>
      Nat.mem_smoothNumbers'.mp hq r hr (hr.dvd_of_dvd_pow hd)
  have h4 := Nat.mul_mem_smoothNumbers h2 h2
  have h8 := Nat.mul_mem_smoothNumbers h2 h4
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h2
  · exact h4
  · exact h7
  · exact h8
  · exact Nat.mul_mem_smoothNumbers h7 h8
  · exact pow h3
  · exact pow h5

lemma shiftMono (m : ℕ) (h : s ⊆ a) : shift m s ⊆ shift m a := Set.image_mono h

lemma joint (s : Set ℕ) : shift 56 (up s) ⊆ shift 7 (up s) ∩ shift 8 (up s) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨8*x,shift_up s 8 ⟨x,hx,rfl⟩,by dsimp only; omega⟩,⟨7*x,shift_up s 7 ⟨x,hx,rfl⟩,by dsimp only; omega⟩⟩

lemma missingNe (hx : m ∈ missing s a) (hs : ∀ z ∈ s, 0 < z)
    {y k : ℕ} (hy : y ∈ up s) (hk : 1 < k) (he : m = k*y) : False := by
  have h := hx.2.2 _ hy (dvd_of_mul_left_eq _ he.symm)
  rw [h] at he
  exact (lt_mul_of_one_lt_left (hs _ hx.1) hk).ne he

def overlap (s : Set ℕ) := (shift 7 (up s) ∩ shift 8 (up s)) \ shift 56 (up s)

lemma charge (s a b : Set ℕ) (hs : ∀ z ∈ s, 0 < z) :
    let X := shift 7 (missing s a) ∩ shift 8 (up s)
    let Y := shift 8 (missing s b) ∩ shift 7 (up s)
    7/4 * W 8 X + W 8 (Y \ X) ≤ W 8 (overlap s) := by
  intro X Y
  have inside : X ∪ shift 2 X ∪ shift 4 X ∪ (Y \ X) ⊆ overlap s := by
    have aux : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 4) → shift k X ⊆ overlap s := by
      rintro k hk _ ⟨x,⟨⟨z,hz,hzx⟩,⟨y,hy,hyx⟩⟩,rfl⟩
      refine ⟨⟨⟨k*z,shift_up s k ⟨z,selfUp s hz.1,rfl⟩,?_⟩,
        ⟨k*y,shift_up s k ⟨y,hy,rfl⟩,?_⟩⟩,?_⟩
      · rw [← hzx]; ring
      · rw [← hyx]; ring
      · rintro ⟨u,hu,he⟩
        change 7 * z = x at hzx
        change 56 * u = k * x at he
        rcases hk with rfl|rfl|rfl
        · exact missingNe hz hs hu (by decide : 1 < 8) (by omega)
        · exact missingNe hz hs hu (by decide : 1 < 4) (by omega)
        · exact missingNe hz hs hu (by decide : 1 < 2) (by omega)
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ (aux 2 (by simp)))
      (aux 4 (by simp))) ?_
    · exact fun x hx => aux 1 (by simp) ⟨x,hx,one_mul x⟩
    · rintro x ⟨⟨⟨z,hz,hzx⟩,hx⟩,_⟩
      refine ⟨⟨hx,⟨z,selfUp s hz.1,hzx⟩⟩,?_⟩
      rintro ⟨u,hu,he⟩
      change 56 * u = x at he
      change 8 * z = x at hzx
      exact missingNe hz hs hu (by decide : 1 < 7) (by omega)
  have dis : ∀ k, 1 < k → Disjoint X (shift k X) := by
    intro k hk
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨z,hz,hzx⟩,_⟩ ⟨y,⟨⟨w,hw,hwy⟩,_⟩,hy⟩
    apply missingNe hz hs (selfUp s hw.1) hk
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7)
    dsimp only at hzx hy hwy
    rw [hzx,← hy,← hwy]; ring
  have disY : ∀ k, 1 < k → Disjoint (shift k X) (Y \ X) := by
    intro k hk
    apply Set.disjoint_left.mpr
    rintro x ⟨y,⟨_,⟨w,hw,hwy⟩⟩,hy⟩ ⟨⟨⟨z,hz,hzx⟩,_⟩,_⟩
    apply missingNe hz hs hw hk
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    dsimp only at hzx hy hwy
    rw [hzx,← hy,← hwy]; ring
  have d24 : Disjoint (shift 2 X) (shift 4 X) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,he⟩ ⟨z,hz,he'⟩
    exact Set.disjoint_left.mp (dis 2 (by decide)) hy ⟨z,hz,by dsimp only at he he' ⊢; omega⟩
  have d1 : Disjoint (X ∪ shift 2 X) (shift 4 X) :=
    Set.disjoint_union_left.mpr ⟨dis 4 (by decide),d24⟩
  have d2 : Disjoint (X ∪ shift 2 X ∪ shift 4 X) (Y \ X) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.disjoint_sdiff_right,disY 2 (by decide)⟩,disY 4 (by decide)⟩
  have h := wmono 8 inside
  rw [wadd _ d2,wadd _ d1,wadd _ (dis 2 (by decide)),
    wshift _ (smooth8 2 (by decide)),wshift _ (smooth8 4 (by decide))] at h
  norm_num at h
  linarith

end

/- The exceptional prime

The two disjoint families of tubes give a lower bound for the weight of
missing indices. The overlap estimate gives an incompatible upper bound.
-/

section

def rest (s a b : Set ℕ) :=
  (shift 7 (up s) ∪ shift 8 (up s)) \
    ((shift 7 (missing s a) \ shift 8 (up s)) ∪ (shift 8 (missing s b) \ shift 7 (up s)))

lemma sevenBudget (s a b : Set ℕ) (hs : ∀ z ∈ s, 0 < z) :
    W 8 (rest s a b) + 14/15 * (7/8 * W 8 (shift 7 (missing s a)) +
      W 8 (shift 8 (missing s b))) ≤ 1/4 * W 8 (up s) := by
  let U := up s
  let A := shift 7 U
  let B := shift 8 U
  let X := shift 7 (missing s a)
  let Y := shift 8 (missing s b)
  have hx : X ⊆ A := shiftMono _ fun _ h => selfUp s h.1
  have hy : Y ⊆ B := shiftMono _ fun _ h => selfUp s h.1
  have hout : (X \ B) ∪ (Y \ A) ⊆ A ∪ B :=
    Set.union_subset_union (Set.sdiff_subset.trans hx) (Set.sdiff_subset.trans hy)
  have hd : Disjoint (X \ B) (Y \ A) :=
    Set.disjoint_left.mpr fun _ h k => h.2 (hy k.1)
  have hrest : W 8 (A ∪ B) = W 8 (rest s a b) + (W 8 (X \ B) + W 8 (Y \ A)) := by
    have h := wsplit 8 (A ∪ B) ((X \ B) ∪ (Y \ A))
    rw [Set.inter_eq_self_of_subset_right hout, wadd _ hd] at h
    exact h
  have htot : W 8 (A ∪ B) + W 8 (overlap s) = 1/4 * W 8 U := by
    have h := wsplit 8 (A ∩ B) (shift 56 U)
    rw [Set.inter_eq_self_of_subset_right (show shift 56 U ⊆ A ∩ B from joint s),
      wshift _ (smooth8 56 (by decide))] at h
    have he := wunion 8 A B
    have h7 : W 8 A = (7 : ℝ)⁻¹ * W 8 U := by
      simpa using wshift U (smooth8 7 (by decide))
    have h8 : W 8 B = (8 : ℝ)⁻¹ * W 8 U := by
      simpa using wshift U (smooth8 8 (by decide))
    change W 8 (A ∪ B) + W 8 ((A ∩ B) \ shift 56 U) = _
    norm_num at h
    linarith
  have hc : 7/4 * W 8 (X ∩ B) + W 8 ((Y ∩ A) \ (X ∩ B)) ≤ W 8 (overlap s) :=
    charge s a b hs
  have hxy : W 8 (Y ∩ A) ≤ W 8 ((Y ∩ A) \ (X ∩ B)) + W 8 (X ∩ B) := by
    exact (wsplit 8 (Y ∩ A) (X ∩ B)).trans_le
      (add_le_add le_rfl (wmono _ Set.inter_subset_right))
  change W 8 (rest s a b) + 14/15 * (7/8 * W 8 X + W 8 Y) ≤ 1/4 * W 8 U
  linarith only [hrest,htot,hc,hxy,wsplit 8 X B,wsplit 8 Y A,wpos 8 (X \ B),
    wpos 8 (Y \ A),wpos 8 ((Y ∩ A) \ (X ∩ B))]

lemma euler8 : euler 8 = 35/8 := by
  have he : Nat.primesBelow 8 = {2,3,5,7} := by decide
  norm_num [euler,he]

lemma sevenImpossible (s : Finset ℕ) (hs : ↑s ⊆ Nat.smoothNumbers 8)
    (a b v : Set ℕ) (hv : 0 < W 8 v)
    (h1 : W 8 (up s) ≤ euler 8 * W 8 v)
    (h2 : W 8 (up a) + W 8 (up b) ≤ euler 8 * W 8 v)
    (hsub : v ⊆ rest s a b ∪ (shift 729 (up s) ∪ shift 15625 (up s))) : False := by
  have hb := sevenBudget s a b (fun _ h => Nat.pos_of_ne_zero (hs h).1)
  rw [wshift _ (smooth8 7 (by decide)), wshift _ (smooth8 8 (by decide))] at hb
  have h3 := (wmono 8 hsub).trans ((wsub _ _ _).trans (add_le_add le_rfl (wsub _ _ _)))
  rw [wshift _ (smooth8 729 (by decide)), wshift _ (smooth8 15625 (by decide))] at h3
  have ha := missBound s hs a
  have hc := missBound s hs b
  rw [euler8] at h1 h2 ha hc
  norm_num at h3 hb
  linarith only [h1,h2,h3,hv,ha,hc,hb]

variable {ι : Type} (I : Finset ι) (h l d : ι → ℕ)

lemma memShift {i : ι} (hi : i ∈ I) (he : d i = l i * h i) {m : ℕ} (hm : m ∣ l i) :
    d i ∈ shift m (up (I.image h)) := by
  obtain ⟨k,hk⟩ := hm
  refine ⟨k * h i, ⟨h i,mem_image_of_mem _ hi,dvd_mul_left _ _⟩,?_⟩
  dsimp only
  rw [he,hk,mul_assoc]

lemma avoidMissing {i : ι} (hi : i ∈ I) (he : d i = l i * h i)
    (hh : 0 < h i) {m : ℕ} (hp : 0 < m) (hm : m ∣ l i) :
    d i ∉ shift m (missing (I.image h) (heads I h l m)) := by
  rintro ⟨x,hx,hxd⟩
  obtain ⟨k,hk⟩ := hm
  change m*x = d i at hxd
  rw [he,hk,mul_assoc] at hxd
  have hxk := Nat.eq_of_mul_eq_mul_left hp hxd
  have hix := hx.2.2 (h i) (selfUp _ (mem_image_of_mem _ hi)) (dvd_of_mul_left_eq k hxk.symm)
  have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_right hh (by rw [one_mul,← hxk,hix])
  apply hx.2.1
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [hk,hk1,mul_one]⟩,hix⟩

lemma sevenDiv {n : ℕ} (hn : n ∈ Nat.smoothNumbers 8) (hw : 7 ∣ n ∨ Witness 7 n) :
    (7 ∣ n ∨ 8 ∣ n) ∨ 729 ∣ n ∨ 15625 ∣ n := by
  rcases hw with h|⟨q,f,hq,hf,he,hd⟩
  · exact Or.inl (Or.inl h)
  have hlt := Nat.mem_smoothNumbers'.mp hn q hq ((dvd_pow_self _ hf.ne').trans hd)
  have hq' := Nat.mem_primesBelow.mpr ⟨hlt,hq⟩
  rw [show Nat.primesBelow 8 = {2,3,5,7} by decide] at hq'
  simp only [mem_insert,mem_singleton] at hq'
  rcases hq' with rfl|rfl|rfl|rfl
  · have h3 : 3 ≤ f := by by_contra! h; interval_cases f <;> revert he <;> decide
    exact Or.inl (Or.inr ((pow_dvd_pow 2 h3).trans hd))
  · have h6 : 6 ≤ f := by by_contra! h; interval_cases f <;> revert he <;> decide
    exact Or.inr (Or.inl ((pow_dvd_pow 3 h6).trans hd))
  · have h6 : 6 ≤ f := by by_contra! h; interval_cases f <;> revert he <;> decide
    exact Or.inr (Or.inr ((pow_dvd_pow 5 h6).trans hd))
  · exact Or.inl (Or.inl ((dvd_pow_self _ hf.ne').trans hd))

lemma sevenSub (he : ∀ i ∈ I, d i = l i * h i) (hh : ∀ i ∈ I, 0 < h i)
    (hl : ∀ i ∈ I, l i ∈ Nat.smoothNumbers 8)
    (hw : ∀ i ∈ I, 7 ∣ l i ∨ Witness 7 (l i)) :
    ↑(I.image d) ⊆ rest (I.image h) (heads I h l 7) (heads I h l 8) ∪
      (shift 729 (up (I.image h)) ∪ shift 15625 (up (I.image h))) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hm := @memShift ι I h l d i hi (he i hi)
  have ha := @avoidMissing ι I h l d i hi (he i hi) (hh i hi)
  rcases sevenDiv (hl i hi) (hw i hi) with (h7|h8)|h3|h5
  · exact Or.inl ⟨Or.inl (hm h7),fun k => k.elim (fun j => ha (by decide) h7 j.1)
      (fun j => j.2 (hm h7))⟩
  · exact Or.inl ⟨Or.inr (hm h8),fun k => k.elim (fun j => j.2 (hm h8))
      (fun j => ha (by decide) h8 j.1)⟩
  · exact Or.inr (Or.inl (hm h3))
  · exact Or.inr (Or.inr (hm h5))

end

/- The other primes

For each smaller prime, use its least positive exponent giving residue 1.
Subtract the part already covered by multiplication by p before summing.
-/

section

variable {p : ℕ}

lemma exponents (hp : p.Prime) :
    ∃ f : ℕ → ℕ, ∀ q ∈ p.primesBelow,
      0 < f q ∧ q^(f q) ≡ 1 [MOD p] ∧ ∀ k : ℕ, 0 < k → q^k ≡ 1 [MOD p] → f q ≤ k := by
  classical
  have aux : ∀ q ∈ p.primesBelow, ∃ f : ℕ, 0 < f ∧ q^f ≡ 1 [MOD p] ∧
      ∀ k : ℕ, 0 < k → q^k ≡ 1 [MOD p] → f ≤ k := by
    intro q hq
    obtain ⟨hlt,hq⟩ := Nat.mem_primesBelow.mp hq
    have he : ∃ k : ℕ, 0 < k ∧ q^k ≡ 1 [MOD p] :=
      ⟨p-1,Nat.sub_pos_of_lt hp.one_lt,Nat.ModEq.pow_card_sub_one_eq_one hp
        ((Nat.coprime_primes hq hp).mpr hlt.ne)⟩
    exact ⟨Nat.find he,(Nat.find_spec he).1,(Nat.find_spec he).2,
      fun k hk h => Nat.find_min' he ⟨hk,h⟩⟩
  choose! f hf using aux
  exact ⟨f,hf⟩

lemma shiftedCost (hp : p.Prime) (hp5 : 5 ≤ p) {q f : ℕ} (hq : q ∈ p.primesBelow)
    (hf : 0 < f) (he : q^f ≡ 1 [MOD p]) (s : Set ℕ) :
    W (p+1) (shift (q^f) (up s) \ shift p (up s)) ≤
      cost p q * ((1 - (p : ℝ)⁻¹) * W (p+1) (up s)) := by
  have hsm := Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_self p)
  have hq' := Nat.mem_primesBelow.mp hq
  have hqm : q^f ∈ (p+1).smoothNumbers := by
    have h := Nat.mem_smoothNumbers_of_lt hq'.2.pos (Nat.lt_succ_of_lt hq'.1)
    exact Nat.mem_smoothNumbers'.mpr fun r hr hd =>
      Nat.mem_smoothNumbers'.mp h r hr (hr.dvd_of_dvd_pow hd)
  have hsub : shift p (shift (q^f) (up s)) ⊆ shift (q^f) (up s) ∩ shift p (up s) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨p*x,shift_up s p ⟨x,hx,rfl⟩,by dsimp only; ring⟩,
      ⟨_,shift_up s (q^f) ⟨x,hx,rfl⟩,rfl⟩⟩
  have ha := wmono (p+1) hsub
  have hb := wsplit (p+1) (shift (q^f) (up s)) (shift p (up s))
  rw [wshift _ hsm,wshift _ hqm] at ha
  rw [wshift _ hqm] at hb
  have hpos := sub_pos.mpr (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.one_lt))
  apply le_trans _ (mul_le_mul_of_nonneg_right (expBound hp hp5 hq hf he)
    (mul_nonneg hpos.le (wpos _ _)))
  linarith only [ha,hb]

lemma generalImpossible {ι : Type} (I : Finset ι) (h l d : ι → ℕ)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hne : p ≠ 7)
    (he : ∀ i ∈ I, d i = l i * h i)
    (hl : ∀ i ∈ I, l i ∈ (p+1).smoothNumbers)
    (hw : ∀ i ∈ I, p ∣ l i ∨ Witness p (l i))
    (hv : 0 < W (p+1) (I.image d))
    (h1 : W (p+1) (up (I.image h)) ≤ euler (p+1) * W (p+1) (I.image d)) : False := by
  obtain ⟨f,hf⟩ := exponents hp
  let U := up (I.image h)
  let V : Set ℕ := I.image d
  let A := shift p U
  let B := fun q : ℕ => shift (q^(f q)) U \ A
  have sub : V ⊆ A ∪ ⋃ q ∈ p.primesBelow, B q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases ha : d i ∈ A
    · exact Or.inl ha
    rcases hw i hi with hd|⟨q,k,hq,hk,heq,hd⟩
    · exact Or.inl (memShift I h l d hi (he i hi) hd)
    have hlt := Nat.mem_smoothNumbers'.mp (hl i hi) q hq ((dvd_pow_self _ hk.ne').trans hd)
    have hne' : q ≠ p := by
      rintro rfl
      exact ha (memShift I h l d hi (he i hi) ((dvd_pow_self _ hk.ne').trans hd))
    have hmem := Nat.mem_primesBelow.mpr (show q < p ∧ q.Prime from ⟨by omega,hq⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨q,hmem,memShift I h l d hi (he i hi)
      ((pow_dvd_pow q ((hf q hmem).2.2 k hk heq)).trans hd),ha⟩)
  have hsum : (∑ q ∈ p.primesBelow, W (p+1) (B q)) ≤
      total p * ((1 - (p : ℝ)⁻¹) * W (p+1) U) := by
    rw [total,sum_mul]
    exact sum_le_sum fun q hq => shiftedCost hp hp5 hq (hf q hq).1 (hf q hq).2.1 _
  have hmain := (wmono (p+1) sub).trans ((wsub _ _ _).trans
    (add_le_add le_rfl ((wbi _ _ B).trans hsum)))
  have ha : W (p+1) A = (p : ℝ)⁻¹ * W (p+1) U :=
    wshift _ (Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_self p))
  rw [ha] at hmain
  let c := (p : ℝ)⁻¹ + total p * (1 - (p : ℝ)⁻¹)
  have hc : W (p+1) V ≤ c * W (p+1) U := by unfold c; linarith only [hmain]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have htotal : 0 ≤ total p := sum_nonneg fun q _ => by unfold cost; positivity
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hlt : c * euler (p+1) < 1 := by
    have hpn : (0 : ℝ) < p := by linarith
    have hpd : (0 : ℝ) < p-1 := by linarith
    rw [eulerStep hp]
    apply lt_of_eq_of_lt _ (numeric hp hp5 hne)
    unfold c
    field_simp
    ring
  have hle : W (p+1) V ≤ c * (euler (p+1) * W (p+1) V) :=
    hc.trans (mul_le_mul_of_nonneg_left h1 hc0)
  rw [← mul_assoc] at hle
  exact (mul_lt_of_lt_one_left hv hlt).not_ge hle

end

/- Application to the exact covering

The common normal core is trivial, so some part cuts a coset of the subgroup
generated by the p-elements. Its index gives strictly positive weight.
-/

variable {G : Type} [Group G] [Fintype G] [Group.IsSolvable G] {ι : Type} [Fintype ι]

lemma largeImpossible (P : Erdos274.Group.ExactCovering G ι)
    (hcore : (⨅ i, (P.parts i).normalCore) = ⊥)
    (hi : Function.Injective fun i => (P.parts i).index)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpG : p ∣ Nat.card G)
    (hn : Nat.card G ∈ (p+1).smoothNumbers) : False := by
  classical
  obtain ⟨F,hF,hne,hgen⟩ := layer G hp hpG
  let J := univ.filter fun i => ¬ F ≤ P.parts i
  have hJ : ∀ i, i ∈ J ↔ ¬ F ≤ P.parts i := by simp [J]
  have hj : J.Nonempty := by
    by_contra hem
    apply hne
    rw [eq_bot_iff,← hcore]
    refine le_iInf fun i => normal_le_normalCore.mpr ?_
    by_contra h
    exact hem ⟨i,(hJ i).mpr h⟩
  let d := fun i => (P.parts i).index
  let h := fun i => (P.parts i ⊔ F).index
  let l := fun i => (P.parts i).relIndex F
  have he : ∀ i ∈ J, d i = l i * h i := fun i _ => (factor (P.parts i) F).symm
  have hd : ∀ i, d i ∈ (p+1).smoothNumbers :=
    fun i => Nat.mem_smoothNumbers_of_dvd hn (P.parts i).index_dvd_card
  have hh : ↑(J.image h) ⊆ (p+1).smoothNumbers := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Nat.mem_smoothNumbers_of_dvd hn (P.parts i ⊔ F).index_dvd_card
  have hl : ∀ i ∈ J, l i ∈ (p+1).smoothNumbers := by
    intro i hij
    exact Nat.mem_smoothNumbers_of_dvd (hd i) (dvd_of_mul_right_eq _ (he i hij).symm)
  have hw : ∀ i ∈ J, p ∣ l i ∨ Witness p (l i) := by
    intro i hij
    by_cases hdiv : p ∣ l i
    · exact Or.inl hdiv
    right
    apply cycl _ hp F rfl hgen ((P.parts i).subgroupOf F) _ hdiv
    intro ht
    apply (hJ i).mp hij
    apply relIndex_eq_one.mp
    exact index_eq_one.mpr ht
  have hv : 0 < W (p+1) (J.image d) := by
    obtain ⟨i,hi'⟩ := hj
    have hs : ({d i} : Set ℕ) ⊆ ↑(J.image d) := Set.singleton_subset_iff.mpr
      (mem_image_of_mem _ hi')
    apply lt_of_lt_of_le _ (wmono _ hs)
    rw [weightSingle (hd i)]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hd i).1))
  obtain ⟨h1,h2⟩ := shadows P F hn hi J hJ
  by_cases h7 : p = 7
  · subst p
    have hpos : ∀ i ∈ J, 0 < h i :=
      fun i h' => Nat.pos_of_ne_zero (hh (mem_image_of_mem h h')).1
    exact sevenImpossible (J.image h) hh (heads J h l 7) (heads J h l 8) (J.image d)
      hv h1 h2 (sevenSub J h l d he hpos hl hw)
  exact generalImpossible J h l d hp hp5 h7 he hl hw hv h1

end Menon274

open Menon274 in
theorem OMA.solution : OMA.R_Erdos274_herzog_schonheim_R1.H1 := by
  intro G _ _ _ _ _ _ P hcore h3 _
  by_contra hbad
  have hi : Function.Injective fun i => (P.parts i).index := by
    intro i j he
    by_contra hne
    exact hbad ⟨i,j,hne,he⟩
  by_cases hn : Nat.card G ∈ Nat.smoothNumbers 4
  · exact smallImpossible P hn hi h3
  rw [Nat.mem_smoothNumbers'] at hn
  push Not at hn
  obtain ⟨q,hq,hd,h4⟩ := hn
  have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
  have hn0 := (Nat.card_pos (α := G)).ne'
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq,hd,hn0⟩
  let S := (Nat.card G).primeFactors
  have hS : S.Nonempty := ⟨q,hqmem⟩
  let p := S.max' hS
  have hm : p ∈ S := max'_mem _ _
  obtain ⟨hp,hpG,_⟩ := Nat.mem_primeFactors.mp hm
  have hp5 : 5 ≤ p := hq5.trans (le_max' S q hqmem)
  refine largeImpossible P hcore hi hp hp5 hpG ?_
  exact Nat.mem_smoothNumbers'.mpr fun r hr hd' =>
    Nat.lt_succ_of_le (le_max' S r (Nat.mem_primeFactors.mpr ⟨hr,hd',hn0⟩))
