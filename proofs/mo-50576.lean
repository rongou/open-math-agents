import OMAStatements.S_mo_50576

namespace MixedTF
open Finset Module Submodule Matrix Polynomial Unitary

def high (S : Finset ℕ) (p : ℕ) := (S.filter (p ≤ ·)).card
def gaps (S : Finset ℕ) (p : ℕ) := (range p \ S).card
lemma gap_count (S : Finset ℕ) (p : ℕ) : gaps S p + S.card = high S p + p := by
  have h₁ := card_sdiff_add_card_inter (range p) S
  have h₂ := card_sdiff_add_card_inter S (range p)
  have he : S \ range p = S.filter (p ≤ ·) := by ext; simp
  rw [he, inter_comm] at h₂
  simp only [card_range] at h₁
  unfold gaps high
  omega
lemma gaps_mono (S : Finset ℕ) : Monotone (gaps S) := fun _ _ h =>
  card_le_card (fun _ hx => mem_sdiff.mpr ⟨range_mono h (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
structure Flag (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] where
  f : ℕ → Submodule ℂ V
  anti : Antitone f
  dim : ∀ t, t ≤ finrank ℂ V → finrank ℂ (f t) + t = finrank ℂ V
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
def Flag.Good (F : Flag V) (W : Submodule ℂ V) (S : Finset ℕ) :=
  ∀ t, high S t ≤ finrank ℂ (W ⊓ F.f t : Submodule ℂ V)
lemma grow_dim {W U : Submodule ℂ V} {x : V} (hx : x ∉ W) (hu : x ∈ W ⊔ U) :
    finrank ℂ (W ⊓ U : Submodule ℂ V) + 1 ≤
    finrank ℂ ((W ⊔ span ℂ {x}) ⊓ U : Submodule ℂ V) := by
  let W' := W ⊔ span ℂ {x}
  have e : W' ⊔ U = W ⊔ U := by
    refine le_antisymm (sup_le (sup_le le_sup_left ?_) le_sup_right) (sup_le ?_ le_sup_right)
    · exact span_le.mpr (by simpa using hu)
    · exact le_sup_left.trans le_sup_left
  have h₁ := W.finrank_sup_add_finrank_inf_eq U
  have h₂ := W'.finrank_sup_add_finrank_inf_eq U
  rw [e] at h₂
  have h₃ : finrank ℂ W' = finrank ℂ W + 1 := finrank_sup_span_singleton hx
  change _ ≤ finrank ℂ (W' ⊓ U : Submodule ℂ V)
  omega
lemma Flag.next {F : Flag V} {W : Submodule ℂ V} {S : Finset ℕ} (h : F.Good W S)
    (hd : finrank ℂ W = S.card) {p : ℕ} (hp : p < finrank ℂ V) (hnot : p ∉ S) :
    ∃ U : Submodule ℂ V, finrank ℂ V ≤ finrank ℂ U + gaps S p ∧
      ∀ x ∈ U, x ∉ W → F.Good (W ⊔ span ℂ {x}) (insert p S) := by
  classical
  let T := (range (p+1)).filter (fun t => high S t = finrank ℂ (W ⊓ F.f t : Submodule ℂ V))
  have htop : F.f 0 = ⊤ := eq_top_of_finrank_eq (by simpa using F.dim 0 (Nat.zero_le _))
  have hzero : high S 0 = finrank ℂ (W ⊓ F.f 0 : Submodule ℂ V) := by rw [htop, inf_top_eq, hd]; simp [high]
  have hn : T.Nonempty := ⟨0, mem_filter.mpr ⟨by simp,hzero⟩⟩
  let a := T.max' hn
  have ham : a ∈ T := max'_mem _ _
  obtain ⟨hap, hae⟩ := mem_filter.mp ham
  have hap : a ≤ p := by simpa using hap
  refine ⟨W ⊔ F.f a, ?_, ?_⟩
  · have := W.finrank_sup_add_finrank_inf_eq (F.f a)
    have := F.dim a (hap.trans hp.le)
    have := gap_count S a
    have := gaps_mono S hap
    omega
  · intro x hx hxW t
    have hl := h t
    have hu : finrank ℂ (W ⊓ F.f t : Submodule ℂ V) ≤
        finrank ℂ ((W ⊔ span ℂ {x}) ⊓ F.f t : Submodule ℂ V) := finrank_mono (inf_le_inf_right _ le_sup_left)
    by_cases htp : t ≤ p
    · have he : high (insert p S) t = high S t + 1 := by simp [high, filter_insert, htp, hnot]
      rw [he]
      by_cases hsat : high S t = finrank ℂ (W ⊓ F.f t : Submodule ℂ V)
      · have ht : t ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), hsat⟩
        exact hsat ▸ grow_dim hxW ((sup_le_sup_left (F.anti (le_max' _ _ ht)) W) hx)
      · omega
    · simpa [high, filter_insert, htp] using hl.trans hu
lemma flags {m K : ℕ} (hn : finrank ℂ V = K) (A B C : Flag V) (a b c : Fin m → Fin K)
    (ha : Function.Injective a) (hb : StrictMono b) (hc : Function.Injective c)
    (hord : ∀ s t, a s < a t ↔ c t < c s) (hsum : ∀ s, (a s).val + (b s).val + (c s).val + 1 = K + s.val) :
    ∃ W : Submodule ℂ V, finrank ℂ W = m ∧ A.Good W (univ.image fun s => (a s).val) ∧
      B.Good W (univ.image fun s => (b s).val) ∧ C.Good W (univ.image fun s => (c s).val) := by
  classical
  have go (S : Finset (Fin m)) (hS : IsLowerSet (S : Set (Fin m))) :
      ∃ W : Submodule ℂ V, finrank ℂ W = S.card ∧ A.Good W (S.image fun s => (a s).val) ∧
        B.Good W (S.image fun s => (b s).val) ∧ C.Good W (S.image fun s => (c s).val) := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨⊥,by simp,by simp [Flag.Good,high],by simp [Flag.Good,high],by simp [Flag.Good,high]⟩
    | insert s S hlt ih =>
      have e : S = Iio s := by
        ext t; simp only [mem_Iio]; constructor
        · exact hlt t
        · intro lt; exact mem_of_mem_insert_of_ne (hS lt.le (mem_insert_self s S)) lt.ne
      have hs : S.card = s.val := by simp [e]
      obtain ⟨W,hW,hA,hB,hC⟩ := ih (by rw [e,coe_Iio]; exact fun _ _ h u => lt_of_le_of_lt h u)
      let im (f : Fin m → Fin K) := S.image fun s => (f s).val
      have hic (f : Fin m → Fin K) (hf : Function.Injective f) : (im f).card = S.card :=
        card_image_of_injective _ (Fin.val_injective.comp hf)
      have step (F : Flag V) (f : Fin m → Fin K) (hf : Function.Injective f) (hF : F.Good W (im f)) := by
        have hnot : (f s).val ∉ im f := by
          rintro hx; obtain ⟨t,ht,et⟩ := mem_image.mp hx; exact (hlt t ht).ne (hf (Fin.ext et))
        exact Flag.next hF (hW.trans (hic f hf).symm) (hn ▸ (f s).isLt) hnot
      obtain ⟨U,hU,hu⟩ := step A a ha hA
      obtain ⟨T,hT,ht⟩ := step B b hb.injective hB
      obtain ⟨L,hL,hl⟩ := step C c hc hC
      have count (f : Fin m → Fin K) (hf : Function.Injective f) : high (im f) (f s) = (S.filter fun t => f s ≤ f t).card := by
        simp only [im, high, filter_image]; exact card_image_of_injective _ (Fin.val_injective.comp hf)
      have cb : high (im b) (b s) = 0 := by rw [count b hb.injective]; simp [filter_eq_empty_iff.mpr fun t ht => (hb (hlt t ht)).not_ge]
      have cc : high (im a) (a s) + high (im c) (c s) = S.card := by
        rw [count a ha, count c hc]
        convert card_filter_add_card_filter_not (s := S) (p := fun t => a s ≤ a t) using 2
        congr 1
        apply filter_congr
        intro t ht
        simp [hord, le_iff_lt_or_eq, (hc.ne (hlt t ht).ne).symm, (ha.ne (hlt t ht).ne).symm]
      have hbig : ¬ (U ⊓ T ⊓ L ≤ W) := by
        intro h
        have := finrank_mono h
        have := finrank_sup_add_finrank_inf_eq U T
        have := finrank_sup_add_finrank_inf_eq (U ⊓ T) L
        have := (U ⊔ T).finrank_le
        have := ((U ⊓ T) ⊔ L).finrank_le
        have := gap_count (im a) (a s); have := gap_count (im b) (b s); have := gap_count (im c) (c s)
        have := hic a ha; have := hic b hb.injective; have := hic c hc; have := hsum s
        omega
      obtain ⟨x,⟨⟨hxU,hxT⟩,hxL⟩,hx⟩ := SetLike.not_le_iff_exists.mp hbig
      refine ⟨_,(finrank_sup_span_singleton hx).trans ?_,?_⟩
      · rw [hW,card_insert_of_notMem (fun h => lt_irrefl _ (hlt s h))]
      · simpa only [im,image_insert] using And.intro (hu x hxU hx) ⟨ht x hxT hx,hl x hxL hx⟩
  simpa using go univ (fun _ _ _ _ => mem_univ _)
end
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
lemma fit (S : Finset ℕ) (U : ℕ → Submodule ℂ V)
    (hd : ∀ t, high S t ≤ finrank ℂ (U t)) : ∃ b : ℕ → V,
      (∀ i ∈ S, b i ∈ U i ∧ ‖b i‖ = 1) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℂ (b i) (b j) = 0) := by
  classical
  induction S using Finset.induction_on_min with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert p S hp ih =>
    have hn : p ∉ S := fun h => lt_irrefl _ (hp _ h)
    obtain ⟨b, hb, ho⟩ := ih (fun t => le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hd t))
    let L := span ℂ (Set.range fun i : S => b i)
    have hL : finrank ℂ L ≤ S.card := by
      have hh : Orthonormal ℂ (fun i : S => b i) := ⟨fun i => (hb _ i.2).2, fun i j hij => ho _ i.2 _ j.2 (Subtype.coe_injective.ne hij)⟩
      simp [L, finrank_span_eq_card hh.linearIndependent]
    have hp' := hd p
    have he : high (insert p S) p = S.card + 1 := by
      have hh : ∀ x ∈ S, p ≤ x := fun x hx => (hp x hx).le
      simp [high, filter_insert, hn, filter_eq_self.mpr hh]
    have hpos : U p ⊓ Lᗮ ≠ ⊥ := by
      intro h
      have h₁ := (U p).finrank_sup_add_finrank_inf_eq Lᗮ
      rw [h, finrank_bot] at h₁
      have := (U p ⊔ Lᗮ).finrank_le
      have := L.finrank_add_finrank_orthogonal
      omega
    obtain ⟨x,hx,h0⟩ := exists_mem_ne_zero_of_ne_bot hpos
    let y := (‖x‖⁻¹ : ℝ) • x
    have hym : y ∈ U p ⊓ Lᗮ := (U p ⊓ Lᗮ : Submodule ℂ V).smul_of_tower_mem _ hx
    have hy : ‖y‖ = 1 := by simp [y, norm_smul, h0]
    refine ⟨Function.update b p y, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using And.intro hym.1 hy
      · simpa [Function.update_of_ne (ne_of_gt (hp _ hi))] using hb _ hi
    · intro i hi j hj hij
      have hor (s) (hs : s ∈ S) : inner ℂ (b s) y = 0 := hym.2 _ (subset_span ⟨⟨s,hs⟩,rfl⟩)
      by_cases hip : i = p
      · subst i
        have hjS := mem_of_mem_insert_of_ne hj hij.symm
        simpa [Function.update_of_ne hij.symm] using (inner_eq_zero_symm.mp (hor _ hjS))
      · have hiS := mem_of_mem_insert_of_ne hi hip
        by_cases hjp : j = p
        · subst j; simpa [Function.update_of_ne hip] using hor _ hiS
        · simpa [Function.update_of_ne hip, Function.update_of_ne hjp] using ho _ hiS _ (mem_of_mem_insert_of_ne hj hjp) hij
lemma trace_bound (S : Finset ℕ) (W : Submodule ℂ V) (F : Flag V) (T : V →ₗ[ℂ] V) (μ : ℕ → ℝ)
    (hr : finrank ℂ W = S.card) (hg : F.Good W S)
    (hq : ∀ i ∈ S, ∀ x ∈ F.f i, ‖x‖ = 1 → (inner ℂ x (T x)).re ≤ μ i) :
    (LinearMap.trace ℂ W (W.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ W.subtype)).re ≤ ∑ i ∈ S, μ i := by
  classical
  obtain ⟨v, hv, ho⟩ := fit S (fun i => W ⊓ F.f i) hg
  let w (i : S) : W := ⟨v i,(hv _ i.2).1.1⟩
  have hw : Orthonormal ℂ w := ⟨fun i => (hv _ i.2).2, fun i j hij => ho _ i.2 _ j.2 (Subtype.coe_injective.ne hij)⟩
  let b := OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hr.symm)).ge
  rw [LinearMap.trace_eq_matrix_trace _ b.toBasis, Matrix.trace, Complex.re_sum, ← sum_attach S μ]
  apply sum_le_sum
  intro i hi
  simpa [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, b, w] using hq _ i.2 _ (hv _ i.2).1.2 (hv _ i.2).2
lemma spec_flag {K : ℕ} {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (hn : finrank ℂ V = K) :
    ∃ F : Flag V, ∀ p : Fin K, ∀ x ∈ F.f p, ‖x‖ = 1 → (inner ℂ x (T x)).re ≤ hT.eigenvalues hn p := by
  classical
  let b := hT.eigenvectorBasis hn
  let I (t : ℕ) := {i : Fin K // t ≤ i.val}
  let F (t : ℕ) := span ℂ (Set.range fun i : I t => b i.val)
  refine ⟨⟨F, ?_, ?_⟩, ?_⟩
  · intro u v huv; apply span_mono; rintro x ⟨i, rfl⟩; exact ⟨⟨i.val, huv.trans i.2⟩, rfl⟩
  · intro t ht
    have hh : LinearIndependent ℂ (fun i : I t => b i.val) := b.orthonormal.linearIndependent.comp (fun i : I t => i.val) Subtype.val_injective
    have e₁ : finrank ℂ (F t) = Fintype.card (I t) := finrank_span_eq_card hh
    rw [e₁, hn]
    let e : I t ≃ Fin (K-t) := {
      toFun := fun i => ⟨i.val.val - t, by have := i.2; have := i.val.isLt; omega⟩
      invFun := fun i => ⟨⟨i.val + t, by have := i.isLt; omega⟩, by simp⟩
      left_inv := fun i => by ext; dsimp; have := i.2; omega
      right_inv := fun i => by ext; simp }
    rw [Fintype.card_congr e, Fintype.card_fin]; omega
  · intro p x hx hx1
    have hz (j : Fin K) (hj : j < p) : inner ℂ (b j) x = 0 := by
      suffices h : F p ≤ (innerSL ℂ (b j)).toLinearMap.ker by exact h hx
      apply span_le.mpr; rintro _ ⟨i, rfl⟩
      exact b.orthonormal.2 (show j ≠ i.val from ne_of_lt (lt_of_lt_of_le hj i.2))
    rw [← b.sum_inner_mul_inner x (T x), Complex.re_sum]
    calc
      _ = ∑ j, hT.eigenvalues hn j * ‖inner ℂ (b j) x‖^2 := by
        apply sum_congr rfl; intro j _
        have h : inner ℂ (b j) (T x) = (hT.eigenvalues hn j : ℂ) * inner ℂ (b j) x := by
          rw [← hT, show T (b j) = _ from hT.apply_eigenvectorBasis hn j, inner_smul_left]; simp [b]
        rw [h, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        change RCLike.re (inner ℂ x (b j) * inner ℂ (b j) x) = _
        rw [inner_mul_symm_re_eq_norm,norm_mul,norm_inner_symm x (b j),sq]
      _ ≤ ∑ j, hT.eigenvalues hn p * ‖inner ℂ (b j) x‖^2 := by
        apply sum_le_sum; intro j _
        by_cases h : j < p
        · simp [hz j h]
        · gcongr; exact hT.eigenvalues_antitone hn (le_of_not_gt h)
      _ = _ := by rw [← mul_sum, b.sum_sq_norm_inner_right, hx1]; simp
lemma sorted_of_cp {K : ℕ} {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (hn : finrank ℂ V = K)
    (v : Fin K → ℝ) (hv : Antitone v) (h : T.charpoly = ∏ i, (X - C (v i : ℂ))) : hT.eigenvalues hn = v := by
  apply List.ofFn_inj.mp
  rw [← hT.sort_roots_charpoly_eq_eigenvalues, h, Polynomial.roots_prod]
  · simp [Fin.univ_val_map, List.map_ofFn, Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp; exact fun _ _ hij => hv hij.le
  · simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]
lemma spec_use {K m : ℕ} (T : V →ₗ[ℂ] V) (μ : ℕ → ℝ) (F : Flag V) (f : Fin m → Fin K) (W : Submodule ℂ V)
    (hq : ∀ p : Fin K, ∀ x ∈ F.f p, ‖x‖ = 1 → (inner ℂ x (T x)).re ≤ μ p)
    (hr : finrank ℂ W = m) (hf : Function.Injective f) (hg : F.Good W (univ.image fun s => (f s).val)) :
    (LinearMap.trace ℂ W (W.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ W.subtype)).re ≤ ∑ s, μ (f s) := by
  classical
  have hi : Function.Injective (fun s => (f s).val) := Fin.val_injective.comp hf
  have hh := trace_bound _ W F T μ (by simpa [card_image_of_injective _ hi] using hr) hg (by
    intro i hi; obtain ⟨s,_,rfl⟩ := mem_image.mp hi; exact hq (f s))
  rwa [sum_image hi.injOn] at hh
end
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev D {n : ℕ} (A : Mat n) : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℂ :=
  fromBlocks A 0 0 (fromBlocks (0 : Mat n) 0 0 (-A))
abbrev N (n : ℕ) := n + (n+n)
def pad (n : ℕ) (v : ℕ → ℝ) (i : ℕ) := if i < n then v i else if i < n+n then 0 else -v (N n - 1 - i)
lemma pad_anti (n) (v : ℕ → ℝ) (h : Antitone v) (hp : ∀ i, 0 ≤ v i) : Antitone (pad n v) := by
  intro i j hij; unfold pad
  split_ifs <;> first | exact h hij | exact hp _ | exact neg_le_neg (h (by omega)) | grind
lemma cp_pad (n) (v : ℕ → ℝ) :
    (∏ i : Fin (N n), (X - C (pad n v i : ℂ))) = (∏ i : Fin n, (X-C (v i : ℂ))) * X^n * ∏ i : Fin n, (X+C (v i : ℂ)) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, pad]
  simp only [Fin.is_lt, if_true, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_lt_add_iff_left, Complex.ofReal_zero, map_zero, sub_zero, prod_const, card_univ, Fintype.card_fin]
  rw [mul_assoc]; congr 1; congr 1
  rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin n => X+C (v i : ℂ))]
  apply prod_congr rfl; intro i hi
  have he : N n - 1 - (n + (n+i.val)) = i.rev.val := by simp [Fin.val_rev,N]; omega
  simp [he, Fin.revPerm]
variable {n : ℕ}
lemma dil_herm {A : Mat n} (hA : A.IsHermitian) : (D A).IsHermitian := by
  change (D A).conjTranspose = D A
  rw [D, fromBlocks_conjTranspose, fromBlocks_conjTranspose]; simp [hA.eq]
lemma conj_cp (A : Mat n) (U : unitaryGroup (Fin n) ℂ) : (conjStarAlgAut ℂ _ U A).charpoly = A.charpoly := by
  rw [conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]; simp
lemma cp_neg {A : Mat n} (hA : A.IsHermitian) : (-A).charpoly = ∏ i, (X + C (hA.eigenvalues i : ℂ)) := by
  conv_lhs => rw [hA.spectral_theorem, ← map_neg, conj_cp, diagonal_neg, charpoly_diagonal]
  simp
lemma cp_sq {A : Mat n} (hA : A.IsHermitian) : (A*A).charpoly = ∏ i, (X - C ((hA.eigenvalues i : ℂ)^2)) := by
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, conj_cp, diagonal_mul_diagonal, charpoly_diagonal]
  simp [sq]
lemma spec_mat {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℂ) : M.toEuclideanLin.charpoly = M.charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun d ℂ).toBasis,toEuclideanLin_eq_toLin_orthonormal]; simp
lemma cp_svsq {A : Mat n} (hA : A.IsHermitian) :
    (A*A).charpoly = ∏ i : Fin n, (X - C ((A.toEuclideanLin.singularValues i : ℂ)^2)) := by
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have ht := A.toEuclideanLin.isSymmetric_adjoint_comp_self.charpoly_eq hn
  simp_rw [← A.toEuclideanLin.sq_singularValues_fin hn] at ht
  have eq : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) = (A*A).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]; simp
  rw [eq,spec_mat] at ht; simpa using ht
lemma cp_prod (f : Fin n → ℂ) :
    (∏ i, (X - C (f i))) * (∏ i, (X + C (f i))) = (∏ i, (X - C (f i ^ 2))).comp (X^2) := by
  rw [← prod_mul_distrib, Polynomial.prod_comp]; apply prod_congr rfl; intro i hi; simp [sub_comp]; ring
lemma cp_dil {A : Mat n} (hA : A.IsHermitian) :
    (D A).charpoly = (∏ i : Fin n, (X - C (A.toEuclideanLin.singularValues i : ℂ))) * X ^ n *
       ∏ i : Fin n, (X + C (A.toEuclideanLin.singularValues i : ℂ)) := by
  simp only [D, charpoly_fromBlocks_zero₂₁, charpoly_zero, Fintype.card_fin]
  rw [hA.charpoly_eq, cp_neg hA, mul_left_comm, mul_comm _ (X^n), mul_assoc]
  change X^n * ((∏ i, (X - C (hA.eigenvalues i : ℂ))) * ∏ i, (X + C (hA.eigenvalues i : ℂ))) = _
  rw [cp_prod (fun i => (hA.eigenvalues i : ℂ)), cp_prod (fun i : Fin n => (A.toEuclideanLin.singularValues i : ℂ)), ← cp_sq hA, ← cp_svsq hA]
lemma d_add (A B : Mat n) : D (A+B) = D A + D B := by simp [D, fromBlocks_add,add_comm]
lemma d_neg (A : Mat n) : D (-A) = -D A := by simp [D, fromBlocks_neg]
lemma cp_sym (A : Mat n) : (-D A).charpoly = (D A).charpoly := by rw [← d_neg]; simp [D,charpoly_fromBlocks_zero₂₁,mul_left_comm,mul_comm]
lemma dil_flag {A : Mat n} (hA : A.IsHermitian) (M : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℂ)
    (hM : M.IsHermitian) (hcp : M.charpoly = (D A).charpoly) :
    ∃ F : Flag (EuclideanSpace ℂ (Fin n ⊕ (Fin n ⊕ Fin n))), ∀ p : Fin (N n), ∀ x ∈ F.f p, ‖x‖ = 1 →
      (inner ℂ x (M.toEuclideanLin x)).re ≤ pad n A.toEuclideanLin.singularValues p := by
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ (Fin n ⊕ Fin n))) = N n := by simp [N]
  have hs := isSymmetric_toEuclideanLin_iff.mpr hM
  obtain ⟨F,hF⟩ := spec_flag hs hn
  have eq := sorted_of_cp hs hn (fun i => pad n A.toEuclideanLin.singularValues i)
    ((pad_anti _ _ A.toEuclideanLin.singularValues_antitone A.toEuclideanLin.singularValues_nonneg).comp_monotone Fin.val_strictMono.monotone)
    (by rw [spec_mat,hcp,cp_dil hA,cp_pad])
  rw [eq] at hF; exact ⟨F,hF⟩
lemma positive_sum {m} (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b c : Fin m → Fin (N n)) (ha : Function.Injective a) (hb : StrictMono b) (hc : Function.Injective c)
    (ho : ∀ s t, a s < a t ↔ c t < c s) (hs : ∀ s, (a s).val+(b s).val+(c s).val+1 = N n+s.val) :
    0 ≤ (∑ s, pad n A.toEuclideanLin.singularValues (a s)) + (∑ s, pad n B.toEuclideanLin.singularValues (b s)) + ∑ s, pad n (A+B).toEuclideanLin.singularValues (c s) := by
  obtain ⟨F,hF⟩ := dil_flag hA _ (dil_herm hA) rfl
  obtain ⟨G,hG⟩ := dil_flag hB _ (dil_herm hB) rfl
  obtain ⟨H,hH⟩ := dil_flag (hA.add hB) _ (dil_herm (hA.add hB)).neg (cp_sym _)
  obtain ⟨W,hW,h1,h2,h3⟩ := flags (by simp [N]) F G H a b c ha hb hc ho hs
  have t1 := spec_use _ _ F a W hF hW ha h1
  have t2 := spec_use _ _ G b W hG hW hb.injective h2
  have t3 := spec_use _ _ H c W hH hW hc h3
  have hz : (D A).toEuclideanLin + (D B).toEuclideanLin + (-D (A+B)).toEuclideanLin = 0 := by rw [← map_add,← map_add,← d_add,add_neg_cancel,map_zero]
  have he := congrArg (fun L => (LinearMap.trace ℂ W (W.orthogonalProjectionOnto.toLinearMap ∘ₗ L ∘ₗ W.subtype)).re) hz
  simp only [LinearMap.add_comp,LinearMap.comp_add,map_add,Complex.add_re,LinearMap.zero_comp,LinearMap.comp_zero,map_zero,Complex.zero_re] at he
  linarith
lemma idx {m n} (j : Fin m → Fin n) (hj : StrictMono j) (s : Fin m) : s.val ≤ (j s).val := by
  have h : (Iio s).image j ⊆ Iio (j s) := image_subset_iff.mpr (fun t ht => mem_Iio.mpr (hj (mem_Iio.mp ht)))
  simpa [card_image_of_injective _ hj.injective] using card_le_card h
lemma idx_mono {m n} (j : Fin m → Fin n) (hj : StrictMono j) : Monotone (fun s => (j s).val - s.val) := by
  cases m with
  | zero => intro s; exact Fin.elim0 s
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h : (j i.castSucc).val < (j i.succ).val := hj Fin.castSucc_lt_succ
    simp; omega
lemma opposed {m K : ℕ} (a c : Fin m → Fin K)
    (pair : ∀ s t, s < t → (a s < a t ∧ c t < c s) ∨ (a t < a s ∧ c s < c t)) : Function.Injective a ∧ Function.Injective c ∧ ∀ s t, a s < a t ↔ c t < c s := by
  have h (s t) : s = t ∨ (a s < a t ∧ c t < c s) ∨ (a t < a s ∧ c s < c t) := by
    rcases lt_trichotomy s t with l|l|l
    · exact Or.inr (pair _ _ l)
    · exact Or.inl l
    · exact Or.inr (Or.symm (pair _ _ l))
  exact ⟨fun s t he => by rcases h s t with e|e|e <;> grind, fun s t he => by rcases h s t with e|e|e <;> grind, fun s t => by rcases h s t with e|e|e <;> grind⟩
lemma mixed {m n} (i j : Fin m → Fin n) (hi : StrictMono i) (hj : StrictMono j)
    (hend : ∀ s : Fin m, (i s).val + (j s).val + 1 ≤ s.val+n)
    (α β γ : ℕ → ℝ) (hα : Antitone α) (hγ : Antitone γ)
    (H : ∀ (a b c : Fin m → Fin (N n)), Function.Injective a → StrictMono b → Function.Injective c →
      (∀ s t, a s < a t ↔ c t < c s) → (∀ s, (a s).val + (b s).val + (c s).val + 1 = N n + s.val) →
      0 ≤ (∑ s, pad n α (a s)) + (∑ s, pad n β (b s)) + ∑ s, pad n γ (c s)) :
    ∑ s, max (γ ((i s).val+(j s).val-s.val)) (α ((i s).val+(j s).val-s.val)) ≤
      (∑ s, min (γ (i s)) (α (i s))) + ∑ s, β (j s) := by
  let k (s : Fin m) := (i s).val + ((j s).val - s.val)
  have hk : StrictMono k := fun s t h => Nat.add_lt_add_of_lt_of_le (hi h) (idx_mono j hj h.le)
  have kn (s) : k s < n := by
    have := hend s
    have := idx j hj s
    dsimp [k]
    omega
  have ik (s) : (i s).val ≤ k s := Nat.le_add_right _ _
  let p (s : Fin m) := if α (i s) < γ (k s) then (i s).val else if γ (i s) < α (k s) then N n-1-k s else n+(i s).val
  let r (s : Fin m) := if α (i s) < γ (k s) then N n-1-k s else if γ (i s) < α (k s) then (i s).val else N n-1-(n+k s)
  have bounds s : p s < N n ∧ r s < N n := by have := kn s; have := (i s).isLt; dsimp [p,r,N]; split_ifs <;> omega
  let a (s : Fin m) : Fin (N n) := ⟨p s,(bounds s).1⟩
  let b (s : Fin m) : Fin (N n) := ⟨j s,by have := (j s).isLt; dsimp [N]; omega⟩
  let c (s : Fin m) : Fin (N n) := ⟨r s,(bounds s).2⟩
  have pair (s t : Fin m) (h : s < t) : (a s < a t ∧ c t < c s) ∨ (a t < a s ∧ c s < c t) := by
    have his : (i s).val < (i t).val := hi h
    have hz : k s < k t := hk h
    have := kn s; have := kn t; have := (i s).isLt; have := (i t).isLt
    change (p s < p t ∧ r t < r s) ∨ (p t < p s ∧ r s < r t)
    dsimp only [p,r,N]; split_ifs <;> omega
  obtain ⟨ha,hc,hord⟩ := opposed a c pair
  have hsum (s) : (a s).val+(b s).val+(c s).val+1 = N n+s.val := by
    have := idx j hj s; have := kn s; have := (i s).isLt
    change p s + (j s).val + r s + 1 = _
    dsimp only [p,r,N]; split_ifs <;> dsimp [k,N] at * <;> omega
  have h := H a b c ha (fun s t hst => show (j s).val < (j t).val from hj hst) hc hord hsum
  have diff (s : Fin m) : max (γ (k s)) (α (k s)) - min (γ (i s)) (α (i s)) ≤ -(pad n α (a s) + pad n γ (c s)) := by
    have ha' := hα (ik s); have hc' := hγ (ik s); have := (i s).isLt; have := kn s
    have he : N n - 1 - (N n - 1 - k s) = k s := by dsimp [N]; omega
    change _ ≤ -(pad n α (p s) + pad n γ (r s))
    dsimp only [p,r]; split_ifs <;> simp only [pad] <;> split_ifs <;> try (dsimp [N] at *; omega)
    all_goals try rw [he]
    all_goals rw [max_def,min_def]; split_ifs <;> linarith
  have bj (s : Fin m) : pad n β (b s) = β (j s) := if_pos (j s).isLt
  simp_rw [bj] at h
  have he (s : Fin m) : (i s).val + (j s).val - s.val = k s := by dsimp [k]; have := idx j hj s; omega
  simp_rw [he]
  have hd := sum_le_sum fun s (_ : s ∈ univ) => diff s
  rw [sum_sub_distrib,sum_neg_distrib,sum_add_distrib] at hd
  linarith

lemma eig_cast {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) {a b : ℕ} (h : a = b)
    (ha : finrank ℂ V = a) (hb : finrank ℂ V = b) (j : Fin a) :
    hT.eigenvalues ha j = hT.eigenvalues hb (Fin.cast h j) := by
  cases h
  rfl

lemma sv_bridge (M : Mat n) (i : Fin n) :
    OMA.S_mo_50576.sv M (i.val + 1) = M.toEuclideanLin.singularValues i := by
  let T := M.toEuclideanLin
  let P := LinearMap.adjoint T ∘ₗ T
  let Q := (M.conjTranspose * M).toEuclideanLin
  have he : P = Q := by
    dsimp [P,Q,T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp
  let hn : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let hq := isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_conjTranspose_mul_self M)
  have hval : hq.eigenvalues hn = T.isSymmetric_adjoint_comp_self.eigenvalues hn := by
    apply (hq.eigenvalues_eq_eigenvalues_iff hn _ hn).mpr
    exact congrArg LinearMap.charpoly he.symm
  let e : Fin n ≃ Fin n := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans (finCongr (Fintype.card_fin n))
  have heig (j : Fin n) : (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues j = hq.eigenvalues hn (e j) := by
    exact eig_cast hq (Fintype.card_fin n) _ hn _
  unfold OMA.S_mo_50576.sv
  simp_rw [heig, hval, ← T.singularValues_fin hn]
  have hm : (univ : Finset (Fin n)).val.map (fun j => T.singularValues (e j)) = univ.val.map (fun j : Fin n => T.singularValues j) := by
    rw [show (fun j => T.singularValues (e j)) = (fun j : Fin n => T.singularValues j) ∘ e from rfl, ← Multiset.map_map]
    congr 1
    exact congrArg Finset.val (Finset.map_univ_equiv e)
  rw [hm]
  simp only [Nat.add_sub_cancel, Fin.univ_val_map, Multiset.coe_sort]
  rw [List.mergeSort_of_pairwise]
  · simp [T]
  · simp; exact fun _ _ hij => T.singularValues_antitone (show _ ≤ _ from hij.le)
end MixedTF

theorem OMA.solution : type_of% @OMA.S_mo_50576.main := by
  intro n A B hA hB m I J hi hj hI hJ H
  let i (s : Fin m) : Fin n := ⟨I s - 1, by have := hI s; omega⟩
  let j (s : Fin m) : Fin n := ⟨J s - 1, by have := hJ s; omega⟩
  have ei (s) : (i s).val + 1 = I s := by dsimp [i]; have := hI s; omega
  have ej (s) : (j s).val + 1 = J s := by dsimp [j]; have := hJ s; omega
  have hi' : StrictMono i := by
    intro s t h
    have := hi h
    change (i s).val < (i t).val
    rw [← ei s, ← ei t] at this
    omega
  have hj' : StrictMono j := by
    intro s t h
    have := hj h
    change (j s).val < (j t).val
    rw [← ej s, ← ej t] at this
    omega
  have hh (s : Fin m) : (i s).val + (j s).val + 1 ≤ s.val+n := by
    have := H s
    have := ei s
    have := ej s
    omega
  let k (s : Fin m) : Fin n := ⟨(i s).val + (j s).val - s.val, by
    have := hh s
    have := (i s).isLt
    omega⟩
  have ek (s) : (k s).val + 1 = I s + J s - (s.val + 1) := by
    have := MixedTF.idx j hj' s
    have := ei s
    have := ej s
    dsimp only [k]
    omega
  have hsv_i (M : MixedTF.Mat n) (s : Fin m) : OMA.S_mo_50576.sv M (I s) = M.toEuclideanLin.singularValues (i s) := by
    rw [← ei s, MixedTF.sv_bridge]
  have hsv_j (M : MixedTF.Mat n) (s : Fin m) : OMA.S_mo_50576.sv M (J s) = M.toEuclideanLin.singularValues (j s) := by
    rw [← ej s, MixedTF.sv_bridge]
  have hsv_k (M : MixedTF.Mat n) (s : Fin m) : OMA.S_mo_50576.sv M (I s + J s - (s.val + 1)) = M.toEuclideanLin.singularValues (k s) := by
    rw [← ek s, MixedTF.sv_bridge]
  simp only [hsv_i, hsv_j, hsv_k]
  exact MixedTF.mixed i j hi' hj' hh _ _ _ A.toEuclideanLin.singularValues_antitone (A+B).toEuclideanLin.singularValues_antitone (MixedTF.positive_sum A B hA hB)
