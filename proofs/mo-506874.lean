import OMAStatements.S_mo_506874

open scoped DirectSum
open exteriorPower Module

namespace OMA.S_mo_506874

variable {R : Type*} [CommRing R]

abbrev EA (R : Type*) [CommRing R] (n : ℕ) := ExteriorAlgebra R (Fin n → R)

noncomputable def cx (n : ℕ) (x : Fin n) : EA R n →ₗ[R] EA R n :=
  CliffordAlgebra.contractLeft (LinearMap.proj x)

noncomputable def CL (n : ℕ) : List (Fin n) → (EA R n →ₗ[R] EA R n)
  | [] => LinearMap.id
  | x :: L => CL n L ∘ₗ cx n x

noncomputable def ev (n : ℕ) (t : Fin n) : EA R n :=
  ExteriorAlgebra.ι R (Pi.single t 1 : Fin n → R)

noncomputable def eT (n : ℕ) (T : Finset (Fin n)) : EA R n :=
  ((T.sort).map (ev (R := R) n)).prod

lemma CL_nil (n : ℕ) (z : EA R n) : CL n [] z = z := rfl

lemma CL_cons (n : ℕ) (x : Fin n) (L : List (Fin n)) (z : EA R n) :
    CL n (x :: L) z = CL n L (cx n x z) := rfl

lemma CL_append_single (n : ℕ) (x : Fin n) (L : List (Fin n)) (z : EA R n) :
    CL n (L ++ [x]) z = cx n x (CL n L z) := by
  induction L generalizing z with
  | nil => rfl
  | cons y L ih => simp only [List.cons_append, CL_cons, ih]

lemma cx_ev_mul (n : ℕ) (x a : Fin n) (z : EA R n) :
    cx n x (ev n a * z) = ((Pi.single a (1 : R) : Fin n → R) x) • z - ev n a * cx n x z := by
  unfold cx ev
  exact CliffordAlgebra.contractLeft_ι_mul _ _ _

lemma cx_one (n : ℕ) (x : Fin n) : cx (R := R) n x 1 = 0 := by
  unfold cx
  exact CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm R (Fin n → R))) _

lemma ι_anticomm (n : ℕ) (m m' : Fin n → R) :
    ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R m' =
      -(ExteriorAlgebra.ι R m' * ExteriorAlgebra.ι R m) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (m + m')
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma ev_anticomm (n : ℕ) (a b : Fin n) : ev (R := R) n a * ev n b = -(ev n b * ev n a) :=
  ι_anticomm n _ _

lemma ev_sq (n : ℕ) (a : Fin n) : ev (R := R) n a * ev n a = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma eT_empty (n : ℕ) : eT (R := R) n ∅ = 1 := by simp [eT]

lemma eT_singleton (n : ℕ) (a : Fin n) : eT (R := R) n {a} = ev n a := by
  simp [eT, Finset.sort_singleton]

lemma eT_insert_min (n : ℕ) (a : Fin n) (s : Finset (Fin n)) (h : ∀ x ∈ s, a < x) :
    eT (R := R) n (insert a s) = ev n a * eT n s := by
  have ha : a ∉ s := fun h' => lt_irrefl _ (h a h')
  unfold eT
  rw [Finset.sort_insert (h₁ := fun b hb => (h b hb).le) (h₂ := ha)]
  simp

lemma basis_coe (n k : ℕ) (T : Set.powersetCard (Fin n) k) :
    (((Pi.basisFun R (Fin n)).exteriorPower k T : ⋀[R]^k (Fin n → R)) : EA R n) = eT n T.1 := by
  rw [basis_apply]
  unfold ιMulti_family
  simp only [Function.comp_def]
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.basisFun_apply, eT]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, ev]
    congr 2

lemma eT_mem (n : ℕ) (T : Finset (Fin n)) : eT (R := R) n T ∈ ⋀[R]^T.card (Fin n → R) := by
  rw [← basis_coe n T.card ⟨T, Set.powersetCard.mem_iff.mpr rfl⟩]
  exact Submodule.coe_mem _

lemma cx_eT (n : ℕ) (x : Fin n) (T : Finset (Fin n)) :
    cx (R := R) n x (eT n T) =
      if x ∈ T then ((-1 : R) ^ (T.filter (· < x)).card) • eT n (T.erase x) else 0 := by
  induction T using Finset.induction_on_min with
  | empty => simp [eT_empty, cx_one]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [eT_insert_min n a s hs, cx_ev_mul, ih]
    by_cases hxa : x = a
    · subst hxa
      have hf : s.filter (· < x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy
        exact not_lt.mpr (hs y hy).le
      simp [ha, Finset.filter_insert, hf, Finset.erase_insert ha]
    · have h0 : ((Pi.single a (1 : R) : Fin n → R) x) = 0 := Pi.single_eq_of_ne hxa _
      rw [h0, zero_smul, zero_sub]
      by_cases hx : x ∈ s
      · have hax : a < x := hs x hx
        have hf : (insert a s).filter (· < x) = insert a (s.filter (· < x)) := by
          rw [Finset.filter_insert, if_pos hax]
        have hnot : a ∉ s.filter (· < x) := by simp [ha]
        rw [if_pos hx, if_pos (Finset.mem_insert_of_mem hx), hf, Finset.card_insert_of_notMem hnot,
          Finset.erase_insert_of_ne (Ne.symm hxa),
          eT_insert_min n a (s.erase x) (fun y hy => hs y (Finset.mem_of_mem_erase hy)),
          mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
      · have hx' : x ∉ insert a s := by simp [hxa, hx]
        rw [if_neg hx, if_neg hx', mul_zero, neg_zero]

lemma ev_mul_eT (n : ℕ) (x : Fin n) (T : Finset (Fin n)) :
    ev (R := R) n x * eT n T =
      if x ∈ T then 0 else ((-1 : R) ^ (T.filter (· < x)).card) • eT n (insert x T) := by
  induction T using Finset.induction_on_min with
  | empty => simp [eT_empty, eT_singleton]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [eT_insert_min n a s hs]
    rcases lt_trichotomy x a with hxa | hxa | hxa
    · have hx : x ∉ insert a s := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxa.ne, fun h => lt_asymm hxa (hs x h)⟩
      have hf : (insert a s).filter (· < x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact not_lt.mpr hxa.le
        · exact not_lt.mpr (hxa.trans (hs y hy)).le
      rw [if_neg hx, hf, Finset.card_empty, pow_zero, one_smul,
        eT_insert_min n x (insert a s), eT_insert_min n a s hs]
      intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hxa
      · exact hxa.trans (hs y hy)
    · subst hxa
      rw [if_pos (Finset.mem_insert_self _ _), ← mul_assoc, ev_sq, zero_mul]
    · rw [← mul_assoc, ev_anticomm, neg_mul, mul_assoc, ih]
      by_cases hx : x ∈ s
      · rw [if_pos hx, if_pos (Finset.mem_insert_of_mem hx), mul_zero, neg_zero]
      · have hx' : x ∉ insert a s := by simp [hxa.ne', hx]
        have hf : (insert a s).filter (· < x) = insert a (s.filter (· < x)) := by
          rw [Finset.filter_insert, if_pos hxa]
        have hnot : a ∉ s.filter (· < x) := by simp [ha]
        rw [if_neg hx, if_neg hx', hf, Finset.card_insert_of_notMem hnot, Finset.insert_comm,
          eT_insert_min n a (insert x s), mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
        intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact hxa
        · exact hs y hy

lemma CL_sort_eT (n : ℕ) (A T : Finset (Fin n)) :
    CL (R := R) n A.sort (eT n T) =
      if A ⊆ T then (∏ a ∈ A, (-1 : R) ^ ((T \ A).filter (· < a)).card) • eT n (T \ A)
      else 0 := by
  induction A using Finset.induction_on_min generalizing T with
  | empty => simp [CL_nil]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [Finset.sort_insert (h₁ := fun b hb => (hs b hb).le) (h₂ := ha), CL_cons, cx_eT]
    by_cases haT : a ∈ T
    · rw [if_pos haT, map_smul, ih]
      have hsub : s ⊆ T.erase a ↔ insert a s ⊆ T := by
        constructor
        · intro h
          exact Finset.insert_subset haT (h.trans (Finset.erase_subset _ _))
        · intro h y hy
          exact Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hy), h (Finset.mem_insert_of_mem hy)⟩
      have hdiff : T.erase a \ s = T \ insert a s := by
        ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      by_cases hs' : insert a s ⊆ T
      · have hfa : T.filter (· < a) = (T \ insert a s).filter (· < a) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨hy, hya⟩
            refine ⟨⟨hy, hya.ne, fun hys => lt_asymm hya (hs y hys)⟩, hya⟩
          · rintro ⟨⟨hy, _, _⟩, hya⟩
            exact ⟨hy, hya⟩
        rw [if_pos (hsub.mpr hs'), if_pos hs', hdiff, smul_smul, Finset.prod_insert ha, hfa]
      · rw [if_neg (fun h => hs' (hsub.mp h)), if_neg hs', smul_zero]
    · have : ¬ insert a s ⊆ T := fun h => haT (h (Finset.mem_insert_self _ _))
      rw [if_neg haT, if_neg this, map_zero]

lemma CL_sort_eT_same (n : ℕ) (A T : Finset (Fin n)) (h : A.card = T.card) :
    CL (R := R) n A.sort (eT n T) = if A = T then 1 else 0 := by
  rw [CL_sort_eT]
  by_cases hAT : A ⊆ T
  · have he : A = T := Finset.eq_of_subset_of_card_le hAT h.ge
    subst he
    simp [eT_empty]
  · rw [if_neg hAT, if_neg (fun e => hAT (by rw [e]))]

lemma CL_sort_eT_insert (n : ℕ) (I : Finset (Fin n)) (x : Fin n) (hx : x ∉ I) :
    CL (R := R) n I.sort (eT n (insert x I)) =
      ((-1 : R) ^ (I.filter (x < ·)).card) • ev n x := by
  rw [CL_sort_eT, if_pos (Finset.subset_insert _ _)]
  have h1 : insert x I \ I = {x} := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · rintro rfl
      exact ⟨Or.inl rfl, hx⟩
  rw [h1, eT_singleton, Finset.prod_pow_eq_pow_sum, Finset.card_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.filter_singleton]
  split_ifs <;> simp

lemma homog_ind {n d : ℕ} (P : EA R n → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a)) (hb : ∀ T : Finset (Fin n), T.card = d → P (eT n T))
    (z : EA R n) (hz : z ∈ ⋀[R]^d (Fin n → R)) : P z := by
  have hs := ((Pi.basisFun R (Fin n)).exteriorPower d).sum_repr ⟨z, hz⟩
  have hz' : z = ∑ T, ((Pi.basisFun R (Fin n)).exteriorPower d).repr ⟨z, hz⟩ T • eT n T.1 := by
    have := congrArg (fun w : ⋀[R]^d (Fin n → R) => (w : EA R n)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, basis_coe] at this
    exact this.symm
  rw [hz']
  apply Finset.sum_induction _ P hadd h0
  intro T _
  exact hsmul _ _ (hb T.1 (Set.powersetCard.mem_iff.mp T.2))

lemma F1 (n k : ℕ) (w : ⋀[R]^k (Fin n → R)) (S : Finset (Fin n)) (hS : S.card = k) :
    CL n S.sort (w : EA R n) = algebraMap R (EA R n) (pluckerCoord n k w S) := by
  have key : (CL n S.sort) ∘ₗ (⋀[R]^k (Fin n → R)).subtype =
      (Algebra.linearMap R (EA R n)) ∘ₗ
        ((Pi.basisFun R (Fin n)).exteriorPower k).coord ⟨S, Set.powersetCard.mem_iff.mpr hS⟩ := by
    apply ((Pi.basisFun R (Fin n)).exteriorPower k).ext
    intro T
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, basis_coe, Module.Basis.coord_apply,
      Module.Basis.repr_self, Algebra.linearMap_apply]
    rw [CL_sort_eT_same n S T.1 (by rw [hS]; exact (Set.powersetCard.mem_iff.mp T.2).symm)]
    rw [Finsupp.single_apply]
    by_cases h : S = T.1
    · rw [if_pos h, if_pos (Subtype.ext h.symm), map_one]
    · rw [if_neg h, if_neg (fun e => h (congrArg Subtype.val e).symm), map_zero]
  have := LinearMap.congr_fun key w
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]
  simp [pluckerCoord, hS, Module.Basis.coord_apply]

lemma cx_mem (n d : ℕ) (x : Fin n) (z : EA R n) (hz : z ∈ ⋀[R]^d (Fin n → R)) :
    cx n x z ∈ ⋀[R]^(d-1) (Fin n → R) ∧ (d = 0 → cx n x z = 0) := by
  refine homog_ind (fun z => cx n x z ∈ ⋀[R]^(d-1) (Fin n → R) ∧ (d = 0 → cx n x z = 0))
    ?_ ?_ ?_ ?_ z hz
  · simp
  · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by rw [map_add]; exact add_mem ha1 hb1, fun hd => by rw [map_add, ha2 hd, hb2 hd, add_zero]⟩
  · rintro r a ⟨ha1, ha2⟩
    refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ ha1,
      fun hd => by rw [map_smul, ha2 hd, smul_zero]⟩
  · intro T hT
    rw [cx_eT]
    split_ifs with hx
    · refine ⟨Submodule.smul_mem _ _ ?_, fun hd => ?_⟩
      · have := eT_mem (R := R) n (T.erase x)
        rwa [Finset.card_erase_of_mem hx, hT] at this
      · exfalso
        rw [hd, Finset.card_eq_zero] at hT
        rw [hT] at hx
        simp at hx
    · exact ⟨Submodule.zero_mem _, fun _ => rfl⟩

lemma CL_mem (n : ℕ) (L : List (Fin n)) : ∀ (d : ℕ) (z : EA R n), z ∈ ⋀[R]^d (Fin n → R) →
    CL n L z ∈ ⋀[R]^(d - L.length) (Fin n → R) ∧ (d < L.length → CL n L z = 0) := by
  induction L with
  | nil => intro d z hz; exact ⟨by simp only [List.length_nil, Nat.sub_zero]; exact hz, fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons x L ih =>
    intro d z hz
    obtain ⟨h1, h2⟩ := cx_mem n d x z hz
    obtain ⟨h3, h4⟩ := ih (d-1) _ h1
    rw [CL_cons]
    refine ⟨?_, fun hd => ?_⟩
    · have : d - 1 - L.length = d - (x :: L).length := by simp; omega
      rwa [this] at h3
    · rcases Nat.eq_zero_or_pos d with h | h
      · rw [h2 h, map_zero]
      · apply h4
        simp at hd
        omega

lemma cx_prod_mul (n : ℕ) (x : Fin n) (L : List (Fin n)) (b : EA R n) :
    cx n x ((L.map (ev n)).prod * b) = cx n x (L.map (ev n)).prod * b +
      ((-1 : R) ^ L.length) • ((L.map (ev n)).prod * cx n x b) := by
  induction L with
  | nil => simp [cx_one]
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, cx_ev_mul, ih, cx_ev_mul]
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, pow_succ, mul_neg_one,
      neg_smul]
    abel

lemma cx_mul (n d : ℕ) (x : Fin n) (a b : EA R n) (ha : a ∈ ⋀[R]^d (Fin n → R)) :
    cx n x (a * b) = cx n x a * b + ((-1 : R) ^ d) • (a * cx n x b) := by
  refine homog_ind (fun a => cx n x (a * b) = cx n x a * b + ((-1 : R) ^ d) • (a * cx n x b))
    ?_ ?_ ?_ ?_ a ha
  · simp
  · intro a a' h h'
    simp only [add_mul, map_add, h, h', smul_add]
    abel
  · intro r a h
    simp only [smul_mul_assoc, map_smul, h, smul_add]
    rw [smul_comm r]
  · intro T hT
    have := cx_prod_mul (R := R) n x T.sort b
    rw [Finset.length_sort, hT] at this
    exact this

lemma ev_mul_prod (n : ℕ) (t : Fin n) (L : List (Fin n)) :
    ev (R := R) n t * (L.map (ev n)).prod =
      ((-1 : R) ^ L.length) • ((L.map (ev n)).prod * ev n t) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, ev_anticomm, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_neg_one,
      neg_smul, mul_assoc]

lemma deg_one_comm (n d : ℕ) (y z : EA R n) (hy : y ∈ ⋀[R]^1 (Fin n → R))
    (hz : z ∈ ⋀[R]^d (Fin n → R)) : y * z = ((-1 : R) ^ d) • (z * y) := by
  refine homog_ind (fun y => y * z = ((-1 : R) ^ d) • (z * y)) ?_ ?_ ?_ ?_ y hy
  · simp
  · intro a b h h'
    rw [add_mul, mul_add, h, h', smul_add]
  · intro r a h
    rw [smul_mul_assoc, h, mul_smul_comm, smul_comm]
  · intro T hT
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hT
    rw [eT_singleton]
    refine homog_ind (fun z => ev n t * z = ((-1 : R) ^ d) • (z * ev n t)) ?_ ?_ ?_ ?_ z hz
    · simp
    · intro a b h h'
      rw [add_mul, mul_add, h, h', smul_add]
    · intro r a h
      rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]
    · intro T' hT'
      have := ev_mul_prod (R := R) n t T'.sort
      rw [Finset.length_sort, hT'] at this
      exact this

def gen (n : ℕ) (u v : EA R n) (P : List (Fin n)) : Set (EA R n) :=
  {g | ∃ A B : List (Fin n), A.Sublist P ∧ B.Sublist P ∧ A.length + B.length = P.length ∧
    g = CL n A u * CL n B v}

lemma span_claim (n i : ℕ) (u v : EA R n) (hu : u ∈ ⋀[R]^i (Fin n → R)) (P : List (Fin n)) :
    CL n P (u * v) ∈ Submodule.span R (gen n u v P) := by
  induction P using List.reverseRecOn with
  | nil => exact Submodule.subset_span ⟨[], [], List.Sublist.slnil, List.Sublist.slnil, rfl, rfl⟩
  | append_singleton P x ih =>
    rw [CL_append_single]
    have hle : Submodule.span R (gen n u v P) ≤
        (Submodule.span R (gen n u v (P ++ [x]))).comap (cx n x) := by
      rw [Submodule.span_le]
      rintro g ⟨A, B, hA, hB, hlen, rfl⟩
      show cx n x (CL n A u * CL n B v) ∈ Submodule.span R (gen n u v (P ++ [x]))
      rw [cx_mul n (i - A.length) x _ _ (CL_mem n A i u hu).1]
      refine add_mem (Submodule.subset_span ⟨A ++ [x], B, hA.append (List.Sublist.refl _),
        hB.trans (List.sublist_append_left _ _), by simp; omega, by rw [CL_append_single]⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, B ++ [x],
          hA.trans (List.sublist_append_left _ _), hB.append (List.Sublist.refl _),
          by simp; omega, by rw [CL_append_single]⟩))
    exact hle ih

lemma sorted_eq_sort {n : ℕ} (A : List (Fin n)) (h : A.Pairwise (· < ·)) :
    (A.toFinset).sort = A ∧ A.toFinset.card = A.length := by
  have hnd : A.Nodup := h.imp ne_of_lt
  exact ⟨(List.toFinset_sort (r := (· ≤ ·)) (hl := hnd)).mpr (h.imp le_of_lt), List.toFinset_card_of_nodup hnd⟩

lemma deg0 (n : ℕ) (z : EA R n) (hz : z ∈ ⋀[R]^0 (Fin n → R)) :
    ∃ r : R, algebraMap R (EA R n) r = z := by
  refine homog_ind (fun z => ∃ r : R, algebraMap R (EA R n) r = z) ⟨0, map_zero _⟩ ?_ ?_ ?_ z hz
  · rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, map_add _ _ _⟩
  · rintro c a ⟨r, rfl⟩
    exact ⟨c * r, by rw [map_mul, Algebra.smul_def]⟩
  · intro T hT
    rw [Finset.card_eq_zero] at hT
    subst hT
    exact ⟨1, by rw [map_one, eT_empty]⟩

lemma gen_kill (n i j : ℕ) (u v : EA R n) (hu : u ∈ ⋀[R]^i (Fin n → R))
    (hv : v ∈ ⋀[R]^j (Fin n → R))
    (hU : ∀ S : Finset (Fin n), S.card + 1 = i → CL n S.sort u * u = 0)
    (hV : ∀ S : Finset (Fin n), S.card + 1 = j → CL n S.sort v * v = 0)
    (P : List (Fin n)) (hP : P.Pairwise (· < ·)) (hlen : P.length + 1 = i + j) :
    ∀ g ∈ gen n u v P, g * (u * v) = 0 := by
  rintro g ⟨A, B, hA, hB, hAB, rfl⟩
  obtain ⟨hAs, hAc⟩ := sorted_eq_sort A (hP.sublist hA)
  obtain ⟨hBs, hBc⟩ := sorted_eq_sort B (hP.sublist hB)
  obtain ⟨hAm, hA0⟩ := CL_mem n A i u hu
  obtain ⟨hBm, hB0⟩ := CL_mem n B j v hv
  by_cases h1 : i < A.length
  · rw [hA0 h1, zero_mul, zero_mul]
  by_cases h2 : A.length = i
  · have hBj : B.length + 1 = j := by omega
    rw [show i - A.length = 0 by omega] at hAm
    obtain ⟨r, hr⟩ := deg0 n _ hAm
    rw [show j - B.length = 1 by omega] at hBm
    have hc := deg_one_comm n i _ u hBm hu
    have hVB := hV B.toFinset (by rw [hBc]; exact hBj)
    rw [hBs] at hVB
    rw [← hr, mul_assoc, ← mul_assoc (CL n B v), hc, smul_mul_assoc, mul_assoc u, hVB]
    simp
  by_cases h3 : A.length + 1 = i
  · rw [show j - B.length = 0 by omega] at hBm
    obtain ⟨r, hr⟩ := deg0 n _ hBm
    have hUA := hU A.toFinset (by rw [hAc]; exact h3)
    rw [hAs] at hUA
    rw [← hr, ← Algebra.commutes, mul_assoc, ← mul_assoc (CL n A u), hUA, zero_mul, mul_zero]
  · have : j < B.length := by omega
    rw [hB0 this, mul_zero, zero_mul]

noncomputable def pcL (n k : ℕ) (S : Finset (Fin n)) : ⋀[R]^k (Fin n → R) →ₗ[R] R :=
  if h : S.card = k then
    ((Pi.basisFun R (Fin n)).exteriorPower k).coord ⟨S, Set.powersetCard.mem_iff.mpr h⟩
  else 0

lemma pcL_apply (n k : ℕ) (S : Finset (Fin n)) (w : ⋀[R]^k (Fin n → R)) :
    pcL n k S w = pluckerCoord n k w S := by
  unfold pcL pluckerCoord
  split_ifs <;> simp [Module.Basis.coord_apply]

lemma pcL_basis (n k : ℕ) (S : Finset (Fin n)) (T : Set.powersetCard (Fin n) k) :
    pcL (R := R) n k S ((Pi.basisFun R (Fin n)).exteriorPower k T) = if S = T.1 then 1 else 0 := by
  unfold pcL
  by_cases h : S.card = k
  · rw [dif_pos h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h' : S = T.1
    · rw [if_pos (Subtype.ext h'.symm), if_pos h']
    · rw [if_neg (fun e => h' (congrArg Subtype.val e).symm), if_neg h']
  · rw [dif_neg h, if_neg (fun e => h (by rw [e]; exact Set.powersetCard.mem_iff.mp T.2))]
    rfl

lemma B1_core (n k : ℕ) (I J S T : Finset (Fin n)) (hI : I.card + 1 = k) (hJ : J.card = k + 1)
    (hS : S.card = k) (hT : T.card = k) :
    CL (R := R) n J.sort (CL n I.sort (eT n S) * eT n T) =
      algebraMap R (EA R n) (∑ x ∈ J \ I,
        (-1 : R) ^ ((I.filter (· > x)).card + (J.filter (· < x)).card) *
        ((if insert x I = S then 1 else 0) * (if J.erase x = T then 1 else 0))) := by
  by_cases hIS : I ⊆ S
  · obtain ⟨x, hxI, rfl⟩ : ∃ x, x ∉ I ∧ S = insert x I := by
      have hc : (S \ I).card = 1 := by rw [Finset.card_sdiff_of_subset hIS]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have hxS : x ∈ S \ I := by rw [hx]; exact Finset.mem_singleton_self x
      refine ⟨x, (Finset.mem_sdiff.mp hxS).2, ?_⟩
      ext y
      simp only [Finset.mem_insert]
      constructor
      · intro hy
        by_cases hyI : y ∈ I
        · exact Or.inr hyI
        · left
          have : y ∈ S \ I := Finset.mem_sdiff.mpr ⟨hy, hyI⟩
          rw [hx] at this
          simpa using this
      · rintro (rfl | hy)
        · exact (Finset.mem_sdiff.mp hxS).1
        · exact hIS hy
    rw [CL_sort_eT_insert n I x hxI, smul_mul_assoc, ev_mul_eT]
    have hsum : ∀ y ∈ J \ I, y ≠ x →
        (-1 : R) ^ ((I.filter (· > y)).card + (J.filter (· < y)).card) *
        ((if insert y I = insert x I then 1 else 0) * (if J.erase y = T then 1 else 0)) = 0 := by
      intro y hy hyx
      have : insert y I ≠ insert x I := by
        intro e
        have : y ∈ insert x I := e ▸ Finset.mem_insert_self y I
        rcases Finset.mem_insert.mp this with h | h
        · exact hyx h
        · exact (Finset.mem_sdiff.mp hy).2 h
      rw [if_neg this]; ring
    rw [Finset.sum_eq_single x hsum ?_]
    · rw [if_pos rfl, one_mul]
      by_cases hxT : x ∈ T
      · rw [if_pos hxT, smul_zero, map_zero,
          if_neg (fun e => by rw [← e] at hxT; simp at hxT), mul_zero, map_zero]
      · rw [if_neg hxT, smul_smul, map_smul,
          CL_sort_eT_same n J (insert x T) (by rw [Finset.card_insert_of_notMem hxT]; omega)]
        by_cases hJx : J = insert x T
        · subst hJx
          have hc2 : (insert x T).filter (· < x) = T.filter (· < x) := by
            rw [Finset.filter_insert, if_neg (lt_irrefl x)]
          rw [Finset.erase_insert hxT, hc2]
          simp only [↓reduceIte, mul_one]
          rw [Algebra.algebraMap_eq_smul_one, pow_add]
        · rw [if_neg hJx, if_neg ?_, smul_zero, mul_zero, map_zero]
          intro e
          apply hJx
          have hxJ : x ∈ J := by
            by_contra hxJ
            rw [Finset.erase_eq_of_notMem hxJ] at e
            rw [e] at hJ; omega
          rw [← e, Finset.insert_erase hxJ]
    · intro hx
      have hxJ : x ∉ J := fun h => hx (Finset.mem_sdiff.mpr ⟨h, hxI⟩)
      rw [Finset.erase_eq_of_notMem hxJ, if_pos rfl, if_neg (fun e => by rw [e] at hJ; omega)]
      ring
  · rw [CL_sort_eT, if_neg hIS, zero_mul, map_zero, Finset.sum_eq_zero, map_zero]
    intro y _
    rw [if_neg (fun e => hIS (by rw [← e]; exact Finset.subset_insert y I))]
    ring

lemma B1 (n k : ℕ) (I J : Finset (Fin n)) (hI : I.card + 1 = k) (hJ : J.card = k + 1)
    (w w' : ⋀[R]^k (Fin n → R)) :
    CL n J.sort (CL n I.sort (w : EA R n) * (w' : EA R n)) =
      algebraMap R (EA R n) (∑ x ∈ J \ I,
        (-1 : R) ^ ((I.filter (· > x)).card + (J.filter (· < x)).card) *
          pluckerCoord n k w (insert x I) * pluckerCoord n k w' (J.erase x)) := by
  let F : ⋀[R]^k (Fin n → R) →ₗ[R] ⋀[R]^k (Fin n → R) →ₗ[R] EA R n :=
    ((LinearMap.mul R (EA R n)).compl₁₂ (CL n I.sort ∘ₗ (⋀[R]^k (Fin n → R)).subtype)
      (⋀[R]^k (Fin n → R)).subtype).compr₂ (CL n J.sort)
  let G : ⋀[R]^k (Fin n → R) →ₗ[R] ⋀[R]^k (Fin n → R) →ₗ[R] EA R n :=
    (∑ x ∈ J \ I, ((-1 : R) ^ ((I.filter (· > x)).card + (J.filter (· < x)).card)) •
      (LinearMap.mul R R).compl₁₂ (pcL n k (insert x I)) (pcL n k (J.erase x))).compr₂
      (Algebra.linearMap R (EA R n))
  have hFG : F = G := by
    apply LinearMap.ext_basis ((Pi.basisFun R (Fin n)).exteriorPower k)
      ((Pi.basisFun R (Fin n)).exteriorPower k)
    intro S T
    simp only [F, G, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.comp_apply, Submodule.subtype_apply, basis_coe, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul, pcL_basis]
    exact B1_core n k I J S.1 T.1 hI hJ (Set.powersetCard.mem_iff.mp S.2)
      (Set.powersetCard.mem_iff.mp T.2)
  have := LinearMap.congr_fun (LinearMap.congr_fun hFG w) w'
  simp only [F, G, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul] at this
  rw [this]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [pcL_apply, pcL_apply]
  ring

theorem gp_join_closed : ∀ (n i j : ℕ) (u : ⋀[R]^i (Fin n → R)) (v : ⋀[R]^j (Fin n → R)),
    SatisfiesGrassmannPlucker u → SatisfiesGrassmannPlucker v →
      SatisfiesGrassmannPlucker (join u v) := by
  intro n i j u v hu hv
  have key : ∀ (k : ℕ) (w : ⋀[R]^k (Fin n → R)), SatisfiesGrassmannPlucker w →
      ∀ S : Finset (Fin n), S.card + 1 = k → CL n S.sort (w : EA R n) * w = 0 := by
    intro k w hw S hS
    have hz : CL n S.sort (w : EA R n) * w ∈ ⋀[R]^(k+1) (Fin n → R) := by
      have h1 := (CL_mem n S.sort k _ w.2).1
      rw [Finset.length_sort, show k - S.card = 1 by omega] at h1
      rw [add_comm]
      exact SetLike.mul_mem_graded h1 w.2
    let z : ⋀[R]^(k+1) (Fin n → R) := ⟨_, hz⟩
    have hz0 : z = 0 := by
      apply ((Pi.basisFun R (Fin n)).exteriorPower (k+1)).repr.injective
      ext T
      rw [map_zero, Finsupp.zero_apply]
      have hT := Set.powersetCard.mem_iff.mp T.2
      have h1 := F1 n (k+1) z T.1 hT
      have h2 := B1 n k S T.1 hS hT w w
      have h3 := hw S T.1 hS hT
      rw [h3, map_zero] at h2
      have h4 : algebraMap R (EA R n) (pluckerCoord n (k+1) z T.1) = 0 := by
        rw [← h1]; exact h2
      rw [ExteriorAlgebra.algebraMap_eq_zero_iff] at h4
      simpa [pluckerCoord, hT] using h4
    exact congrArg Subtype.val hz0
  intro I J hI hJ
  have hU := key i u hu
  have hV := key j v hv
  have hspan := span_claim n i (u : EA R n) (v : EA R n) u.2 I.sort
  have hzero : CL n I.sort ((u : EA R n) * (v : EA R n)) * ((u : EA R n) * (v : EA R n)) = 0 := by
    have hle : Submodule.span R (gen n (u : EA R n) (v : EA R n) I.sort) ≤
        LinearMap.ker (LinearMap.mulRight R ((u : EA R n) * (v : EA R n))) := by
      rw [Submodule.span_le]
      intro g hg
      exact gen_kill n i j (u : EA R n) (v : EA R n) u.2 v.2 hU hV I.sort
        (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort I))
        (by rw [Finset.length_sort]; omega) g hg
    exact hle hspan
  have h2 := B1 n (i+j) I J hI hJ (join u v) (join u v)
  have : (join u v : EA R n) = (u : EA R n) * v := rfl
  rw [this, hzero, map_zero] at h2
  exact (ExteriorAlgebra.algebraMap_eq_zero_iff _ _).mp h2.symm

end OMA.S_mo_506874

theorem OMA.solution : type_of% @OMA.S_mo_506874.main := by
  intro R _
  exact OMA.S_mo_506874.gp_join_closed
