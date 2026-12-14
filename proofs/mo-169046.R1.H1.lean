import OMAReductions.R_mo_169046_R1
import Mathlib

-- Step mo-169046.R1.H1: hypothesis H1 of reduction mo-169046.R1
-- Credit: @MatEE404
-- H1 := let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=     (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff       (Finsupp.equivFunOnFinite.symm fun i : Fin d =>         ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹   ∀ d, IsUnit (m d) ∧ ∀ N, d ≤ N → ∀ lam : Nat.Partition d,     msymm (Fin N) ℝ lam = ∑ ρ, (m d lam ρ : ℝ) • psumPart (Fin N) ℝ ρ

open MvPolynomial

namespace PsumM

/-- multiset of nonzero exponents -/
def typ {N : ℕ} (e : Fin N →₀ ℕ) : Multiset ℕ :=
  (Finset.univ.val.map (fun i => e i)).filter (· ≠ 0)

def F : List ℕ → Multiset ℕ → ℕ
  | [], T => if T = 0 then 1 else 0
  | r :: l, T => (T.map (fun v => if r ≤ v then
      F l (if v = r then T.erase v else (v - r) ::ₘ T.erase v) else 0)).sum

theorem typ_eq_zero {N : ℕ} (e : Fin N →₀ ℕ) : typ e = 0 ↔ e = 0 := by
  constructor
  · intro h
    ext i
    by_contra hne
    have : e i ∈ typ e := by
      simp only [typ, Multiset.mem_filter, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and]
      exact ⟨⟨i, rfl⟩, hne⟩
    rw [h] at this
    simp at this
  · rintro rfl
    simp only [typ, Finsupp.coe_zero, Pi.zero_apply, Multiset.filter_eq_nil]
    intro a ha hne
    simp only [Multiset.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha
    exact hne rfl

/-- splitting off one coordinate -/
theorem typ_split {N : ℕ} (e : Fin N →₀ ℕ) (i : Fin N) :
    typ e = (if e i = 0 then 0 else {e i}) +
      (((Finset.univ.erase i).val.map (fun j => e j)).filter (· ≠ 0)) := by
  unfold typ
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.insert_val_of_notMem
    (Finset.notMem_erase i _), Multiset.map_cons, Multiset.filter_cons]
  simp only [Finset.erase_insert_eq_erase, Finset.erase_idem, ne_eq]
  split_ifs <;> simp_all

theorem typ_sub {N : ℕ} (e : Fin N →₀ ℕ) (i : Fin N) (r : ℕ) (hr : 0 < r) (hle : r ≤ e i) :
    typ (e - Finsupp.single i r) =
      (if e i = r then (typ e).erase (e i) else (e i - r) ::ₘ (typ e).erase (e i)) := by
  have hrest : (((Finset.univ.erase i).val.map (fun j => (e - Finsupp.single i r) j)).filter
      (· ≠ 0)) = (((Finset.univ.erase i).val.map (fun j => e j)).filter (· ≠ 0)) := by
    congr 1
    apply Multiset.map_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase (show j ∈ Finset.univ.erase i from hj)
    simp [Finsupp.single_apply, Ne.symm this]
  rw [typ_split (e - Finsupp.single i r) i, hrest, typ_split e i]
  have hi : (e - Finsupp.single i r) i = e i - r := by simp
  rw [hi]
  have h0 : e i ≠ 0 := by omega
  simp only [h0, if_false]
  rw [Multiset.singleton_add, Multiset.erase_cons_head]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · rw [Multiset.singleton_add]

theorem sum_typ {N : ℕ} (e : Fin N →₀ ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((typ e).map g).sum = ∑ i, g (e i) := by
  have hsplit := Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map (fun i => e i))
  have hz : (((Finset.univ.val.map (fun i => e i)).filter (fun x => ¬ x ≠ 0)).map g).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    simp only [Multiset.mem_map, Multiset.mem_filter] at hx
    obtain ⟨y, ⟨_, hy⟩, rfl⟩ := hx
    simp only [ne_eq, not_not] at hy
    rw [hy, hg]
  have := congrArg (fun M => (M.map g).sum) hsplit
  simp only [Multiset.map_add, Multiset.sum_add, hz, add_zero] at this
  rw [typ, this, Finset.sum_eq_multiset_sum, Multiset.map_map]
  rfl

theorem coeff_prod_psum {R : Type*} [CommRing R] {N : ℕ} (l : List ℕ) (hl : ∀ r ∈ l, 0 < r)
    (e : Fin N →₀ ℕ) :
    ((l.map (psum (Fin N) R)).prod).coeff e = (F l (typ e) : R) := by
  induction l generalizing e with
  | nil =>
    simp only [List.map_nil, List.prod_nil, coeff_one, F]
    by_cases h : e = 0
    · subst h; simp [(typ_eq_zero (0 : Fin N →₀ ℕ)).2 rfl]
    · have h' : typ e ≠ 0 := fun h2 => h ((typ_eq_zero e).1 h2)
      simp [h', Ne.symm h]
  | cons r l ih =>
    have hr : 0 < r := hl r (by simp)
    have hl' : ∀ r ∈ l, 0 < r := fun r' h' => hl r' (by simp [h'])
    simp only [List.map_cons, List.prod_cons, psum, Finset.sum_mul, coeff_sum, F]
    let g : ℕ → ℕ := fun v => if r ≤ v then
      F l (if v = r then (typ e).erase v else (v - r) ::ₘ (typ e).erase v) else 0
    have hg : g 0 = 0 := by simp [g]; omega
    change _ = (((typ e).map g).sum : R)
    rw [sum_typ e g hg, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
    simp only [g]
    by_cases hle : r ≤ e i
    · have hs : Finsupp.single i r ≤ e := by
        rw [Finsupp.single_le_iff]; exact hle
      rw [if_pos hs, if_pos hle, ih hl', typ_sub e i r hr hle]
    · have hs : ¬ Finsupp.single i r ≤ e := by
        rw [Finsupp.single_le_iff]; exact hle
      rw [if_neg hs, if_neg hle, Nat.cast_zero]


theorem F_ne_zero (l : List ℕ) : ∀ {T : Multiset ℕ}, F l T ≠ 0 →
    Multiset.card T ≤ l.length ∧ T.sum = l.sum ∧
      (Multiset.card T = l.length → T = (l : Multiset ℕ)) := by
  induction l with
  | nil =>
    intro T h
    simp only [F] at h
    split_ifs at h with hT
    · subst hT; simp
    · exact absurd rfl h
  | cons r l ih =>
    intro T h
    simp only [F] at h
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ T, (if r ≤ v then F l (if v = r then T.erase v
        else (v - r) ::ₘ T.erase v) else 0) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h
      apply Multiset.sum_eq_zero
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
      exact hc v hv
    have hrv : r ≤ v := by
      by_contra h'
      rw [if_neg h'] at hne
      exact hne rfl
    rw [if_pos hrv] at hne
    have hcardT : Multiset.card T = Multiset.card (T.erase v) + 1 :=
      (Multiset.card_erase_add_one hv).symm
    have hsumT : T.sum = v + (T.erase v).sum := by
      rw [← Multiset.sum_cons, Multiset.cons_erase hv]
    by_cases hvr : v = r
    · rw [if_pos hvr] at hne
      obtain ⟨h1, h2, h3⟩ := ih hne
      subst hvr
      refine ⟨by simp; omega, by simp; omega, fun hc => ?_⟩
      have := h3 (by simp at hc; omega)
      rw [← Multiset.cons_erase hv, this]
      rfl
    · rw [if_neg hvr] at hne
      obtain ⟨h1, h2, h3⟩ := ih hne
      simp only [Multiset.card_cons, Multiset.sum_cons] at h1 h2 h3
      refine ⟨by simp; omega, by simp; omega, fun hc => ?_⟩
      exfalso; simp at hc; omega

theorem F_self (l : List ℕ) : 0 < F l (l : Multiset ℕ) := by
  induction l with
  | nil => simp [F]
  | cons r l ih =>
    rw [F]
    refine lt_of_lt_of_le ?_ (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _
      (show r ∈ ((r :: l : List ℕ) : Multiset ℕ) by simp)))
    rw [if_pos le_rfl, if_pos rfl, ← Multiset.cons_coe, Multiset.erase_cons_head]
    exact ih

theorem prod_map_X {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul, one_mul,
      ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

theorem typ_toFinsupp {N : ℕ} (s : Multiset (Fin N)) :
    typ (Multiset.toFinsupp s) = s.dedup.map (fun a => s.count a) := by
  unfold typ
  simp only [Multiset.toFinsupp_apply]
  rw [Multiset.filter_map]
  congr 1
  rw [← Finset.filter_val]
  have : Finset.univ.filter ((fun x => x ≠ 0) ∘ fun a => Multiset.count a s) = s.toFinset := by
    ext a; simp [Multiset.count_ne_zero]
  rw [this, Multiset.toFinset_val]

theorem sum_typ_id {N : ℕ} (e : Fin N →₀ ℕ) : (typ e).sum = ∑ i, e i := by
  have := sum_typ e id rfl
  simpa using this

theorem coeff_msymm {R : Type*} [CommRing R] {N n : ℕ} (μ : n.Partition) (e : Fin N →₀ ℕ) :
    (msymm (Fin N) R μ).coeff e = if typ e = μ.parts then 1 else 0 := by
  classical
  rw [msymm, coeff_sum]
  simp only [prod_map_X, coeff_monomial]
  by_cases h : typ e = μ.parts
  · have hcard : Multiset.card (Finsupp.toMultiset e) = n := by
      rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [id]
      rw [← sum_typ_id, h, μ.parts_sum]
    let s0 : Sym (Fin N) n := ⟨Finsupp.toMultiset e, hcard⟩
    have hs0 : Nat.Partition.ofSym s0 = μ := by
      ext1
      change (Finsupp.toMultiset e).dedup.map (fun a => (Finsupp.toMultiset e).count a) = μ.parts
      rw [← typ_toFinsupp, Finsupp.toMultiset_toFinsupp, h]
    rw [if_pos h, Fintype.sum_eq_single ⟨s0, hs0⟩]
    · simp [s0, Finsupp.toMultiset_toFinsupp]
    · intro s hs
      rw [if_neg]
      intro heq
      apply hs
      apply Subtype.ext
      apply Sym.coe_injective
      change s.1.1 = Finsupp.toMultiset e
      rw [← heq, Multiset.toFinsupp_toMultiset]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    intro heq
    apply h
    rw [← heq, typ_toFinsupp]
    exact congrArg Nat.Partition.parts s.2



noncomputable def sample (d : ℕ) (κ : Nat.Partition d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0

noncomputable def Amat (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
  Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff (sample d κ)

theorem card_parts_le {d : ℕ} (κ : Nat.Partition d) : Multiset.card κ.parts ≤ d := by
  have := Multiset.card_nsmul_le_sum (s := κ.parts) (a := 1) (fun x hx => κ.parts_pos hx)
  simpa [κ.parts_sum] using this

theorem typ_sample {d : ℕ} (κ : Nat.Partition d) : typ (sample d κ) = κ.parts := by
  set L := κ.parts.sort (· ≥ ·) with hL
  have hlen : L.length = Multiset.card κ.parts := Multiset.length_sort _
  have hle := card_parts_le κ
  have hof : List.ofFn (fun i : Fin d => (L[i.val]?).getD 0) =
      L ++ List.replicate (d - L.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      simp only [List.getElem_ofFn]
      by_cases hn : n < L.length
      · rw [List.getElem_append_left hn, List.getElem?_eq_getElem hn]; rfl
      · rw [List.getElem_append_right (by omega), List.getElem?_eq_none (by omega)]
        simp
  unfold typ
  have : (fun i : Fin d => (sample d κ) i) = fun i : Fin d => (L[i.val]?).getD 0 := by
    funext i; simp [sample, L]
  rw [this, Fin.univ_val_map, hof, Multiset.filter_coe, List.filter_append]
  have h1 : L.filter (fun x => decide (x ≠ 0)) = L := by
    rw [List.filter_eq_self]
    intro a ha
    have : a ∈ κ.parts := by rw [hL] at ha; exact (Multiset.mem_sort _).1 ha
    have := κ.parts_pos this
    simp; omega
  have h2 : (List.replicate (d - L.length) 0).filter (fun x => decide (x ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.eq_of_mem_replicate ha]; simp
  rw [h1, h2, List.append_nil, hL, Multiset.sort_eq]

theorem coeff_psumPart {R : Type*} [CommRing R] {N d : ℕ} (ρ : Nat.Partition d) (e : Fin N →₀ ℕ) :
    (psumPart (Fin N) R ρ).coeff e = (F ρ.parts.toList (typ e) : R) := by
  rw [psumPart]
  conv_lhs => rw [← Multiset.coe_toList ρ.parts, Multiset.map_coe, Multiset.prod_coe]
  exact coeff_prod_psum _ (fun r hr => ρ.parts_pos (Multiset.mem_toList.1 hr)) e

theorem Amat_eq {d : ℕ} (ρ κ : Nat.Partition d) : Amat d ρ κ = (F ρ.parts.toList κ.parts : ℚ) := by
  simp only [Amat, Matrix.of_apply, coeff_psumPart, typ_sample]

theorem Amat_ne_zero {d : ℕ} {ρ κ : Nat.Partition d} (h : Amat d ρ κ ≠ 0) :
    Multiset.card κ.parts < Multiset.card ρ.parts ∨ κ = ρ := by
  rw [Amat_eq] at h
  have h' : F ρ.parts.toList κ.parts ≠ 0 := by exact_mod_cast h
  obtain ⟨h1, -, h3⟩ := F_ne_zero _ h'
  rw [Multiset.length_toList] at h1 h3
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · right
    apply Nat.Partition.ext
    rw [h3 h, Multiset.coe_toList]

theorem Amat_diag {d : ℕ} (ρ : Nat.Partition d) : Amat d ρ ρ ≠ 0 := by
  rw [Amat_eq]
  have := F_self ρ.parts.toList
  rw [Multiset.coe_toList] at this
  exact_mod_cast this.ne'

theorem Amat_isUnit (d : ℕ) : IsUnit (Amat d) := by
  rw [← Matrix.vecMul_injective_iff_isUnit]
  intro x y hxy
  have hz : Matrix.vecMul (x - y) (Amat d) = 0 := by
    have hxy' : Matrix.vecMul x (Amat d) = Matrix.vecMul y (Amat d) := hxy
    rw [Matrix.sub_vecMul, hxy', sub_self]
  suffices x - y = 0 from sub_eq_zero.1 this
  set z := x - y
  by_contra hne
  have hS : (Finset.univ.filter (fun ρ => z ρ ≠ 0)).Nonempty := by
    by_contra hc
    apply hne
    funext ρ
    by_contra h0
    exact hc ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨ρ0, hρ0, hmax⟩ := Finset.exists_max_image _ (fun ρ : Nat.Partition d => Multiset.card ρ.parts) hS
  have hρ0' : z ρ0 ≠ 0 := (Finset.mem_filter.1 hρ0).2
  have hv := congrFun hz ρ0
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hv
  rw [Finset.sum_eq_single ρ0] at hv
  · exact mul_ne_zero hρ0' (Amat_diag ρ0) hv
  · intro ρ _ hρ
    by_contra hc
    have hzρ : z ρ ≠ 0 := left_ne_zero_of_mul hc
    have hA : Amat d ρ ρ0 ≠ 0 := right_ne_zero_of_mul hc
    have := hmax ρ (by simp [hzρ])
    rcases Amat_ne_zero hA with h | h
    · omega
    · exact hρ h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

theorem psum_expand {N d : ℕ} (ρ : Nat.Partition d) :
    psumPart (Fin N) ℝ ρ = ∑ κ : Nat.Partition d, ((Amat d ρ κ : ℚ) : ℝ) • msymm (Fin N) ℝ κ := by
  ext e
  rw [coeff_psumPart, coeff_sum]
  simp only [coeff_smul, coeff_msymm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ∃ κ : Nat.Partition d, typ e = κ.parts
  · obtain ⟨κ, hκ⟩ := h
    rw [Finset.sum_eq_single κ]
    · rw [if_pos hκ, Amat_eq, hκ]; push_cast; rfl
    · intro κ' _ hne
      rw [if_neg]
      intro h'
      exact hne (Nat.Partition.ext (h'.symm.trans hκ))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_contra hF
      have hF' : F ρ.parts.toList (typ e) ≠ 0 := by
        intro h0; apply hF; rw [h0]; simp
      obtain ⟨-, h2, -⟩ := F_ne_zero _ hF'
      apply h
      refine ⟨⟨typ e, ?_, ?_⟩, rfl⟩
      · intro i hi
        simp only [typ, Multiset.mem_filter] at hi
        omega
      · rw [h2, Multiset.sum_toList, ρ.parts_sum]
    · intro κ _
      rw [if_neg]
      intro h'
      exact h ⟨κ, h'⟩

end PsumM

theorem OMA.solution : OMA.R_mo_169046_R1.H1 := by
  unfold OMA.R_mo_169046_R1.H1
  intro m d
  have hm : m d = (PsumM.Amat d)⁻¹ := rfl
  refine ⟨?_, fun N _ lam => ?_⟩
  · rw [hm, Matrix.isUnit_nonsing_inv_iff]
    exact PsumM.Amat_isUnit d
  · have hinv : (m d) * PsumM.Amat d = 1 := by
      rw [hm]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (PsumM.Amat_isUnit d))
    simp_rw [PsumM.psum_expand (N := N), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ κ : Nat.Partition d, (∑ ρ, ((m d lam ρ : ℚ) : ℝ) * ((PsumM.Amat d ρ κ : ℚ) : ℝ)) =
        (((1 : Matrix (Nat.Partition d) (Nat.Partition d) ℚ) lam κ : ℚ) : ℝ) := by
      intro κ
      rw [← hinv, Matrix.mul_apply]
      push_cast
      rfl
    simp_rw [hc]
    rw [Finset.sum_eq_single lam]
    · simp
    · intro κ _ hne
      rw [Matrix.one_apply_ne (Ne.symm hne)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
