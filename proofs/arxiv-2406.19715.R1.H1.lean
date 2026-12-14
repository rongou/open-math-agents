import OMAReductions.R_arxiv_2406_19715_R1

-- Credit: @longvvy

open scoped TensorProduct BigOperators
open OMA.S_arxiv_2406_19715

namespace Arxiv240619715H1Proof

private abbrev MyMonomialKey (n : ℕ) :=
  (Fin n → Fin (2 * n)) × (Fin n × Fin 2 → Bool)

private noncomputable def myOddVariable (n : ℕ) (i : Fin n × Fin 2) : Anticommuting n :=
  ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))

private noncomputable def myBoxFermion (n : ℕ) (s : Fin n × Fin 2 → Bool) : Anticommuting n :=
  (List.ofFn fun i : Fin n =>
    (if s (i, 0) then myOddVariable n (i, 0) else 1) *
    (if s (i, 1) then myOddVariable n (i, 1) else 1)).prod

private noncomputable def myBoxMonomial (n : ℕ) (u : MyMonomialKey n) : SuperPolynomial n :=
  TensorProduct.tmul ℂ
    (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (u.1 i).val)
    (myBoxFermion n u.2)

private noncomputable def myOverflow (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  Submodule.span ℂ {z | ∃ (i : Fin n) (a b : SuperPolynomial n),
    z = a * TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * n))
      (1 : Anticommuting n) * b}

private def kidx {n : ℕ} (k : Fin n × Fin 2) : ℕ := 2 * k.1.val + k.2.val

private lemma kidx_inj {n : ℕ} : Function.Injective (kidx (n := n)) := by
  intro a b hab
  dsimp only [kidx] at hab
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private noncomputable def bosonProj (n : ℕ) :
    Commuting n →ₗ[ℂ] ((Fin n → Fin (2 * n)) → ℂ) where
  toFun p f := MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)) p
  map_add' p q := by ext f; simp
  map_smul' c p := by ext f; simp

private lemma bosonProj_box (n : ℕ) (f g : Fin n → Fin (2 * n)) :
    bosonProj n (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (f i).val) g =
      if f = g then 1 else 0 := by
  have hprod : (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (f i).val) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)) (1 : ℂ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff] at hi
    change (Finsupp.equivFunOnFinite.symm (fun j => (f j).val)) i = 0 at hi
    have hfi : (f i).val = 0 := hi
    simp [hfi]
  rw [hprod]
  change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => (g i).val))
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)) (1 : ℂ)) =
    if f = g then 1 else 0
  rw [MvPolynomial.coeff_monomial]
  by_cases h : f = g
  · subst h; simp
  · have hne : Finsupp.equivFunOnFinite.symm (fun i => (f i).val) ≠
        Finsupp.equivFunOnFinite.symm (fun i => (g i).val) := by
      intro heq
      apply h
      ext i
      exact congrArg (fun x : Fin n →₀ ℕ => x i) heq
    simp [h, hne]

private lemma bosonProj_mul_X_pow (n : ℕ) (i : Fin n) (a b : Commuting n) :
    bosonProj n (a * (MvPolynomial.X i : Commuting n) ^ (2 * n) * b) = 0 := by
  ext f
  simp only [bosonProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hmul : a * (MvPolynomial.X i : Commuting n) ^ (2 * n) * b =
      (MvPolynomial.X i : Commuting n) ^ (2 * n) * (a * b) := by ring
  rw [hmul, MvPolynomial.X_pow_eq_monomial]
  set p := a * b
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [mul_add, MvPolynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial d c =>
    rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
    intro heq
    have hval := congrArg (fun g : Fin n →₀ ℕ => g i) heq
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hval
    have hfi : (Finsupp.equivFunOnFinite.symm (fun j => (f j).val)) i = (f i).val := rfl
    have hlt : (f i).val < 2 * n := (f i).isLt
    omega

private noncomputable def wedgeSign {n : ℕ} (k : Fin n × Fin 2) (S : Fin n × Fin 2 → Bool) : ℂ :=
  if (Finset.univ.filter (fun m : Fin n × Fin 2 =>
      kidx m < kidx k ∧ S m = true)).card % 2 = 0
  then 1 else -1

private noncomputable def wedgeOp {n : ℕ} (k : Fin n × Fin 2) :
    Module.End ℂ ((Fin n × Fin 2 → Bool) → ℂ) where
  toFun g S := if S k then wedgeSign k S * g (Function.update S k false) else 0
  map_add' g₁ g₂ := by
    ext S
    by_cases hS : S k = true <;> simp [hS, mul_add]
  map_smul' c g := by
    ext S
    by_cases hS : S k = true <;> simp [hS]
    ring

private lemma wedgeOp_self {n : ℕ} (k : Fin n × Fin 2) :
    wedgeOp k * wedgeOp k = 0 := by
  refine LinearMap.ext fun g => funext fun S => ?_
  change wedgeOp k (wedgeOp k g) S = 0
  dsimp only [wedgeOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases hS : S k = true
  · simp [hS, Function.update_self]
  · simp [hS]

private lemma wedgeSign_update_of_lt {n : ℕ} {a b : Fin n × Fin 2} (hab : kidx b < kidx a)
    (S : Fin n × Fin 2 → Bool) (hSb : S b = true) :
    wedgeSign a (Function.update S b false) = - wedgeSign a S := by
  let F₁ := Finset.univ.filter (fun m : Fin n × Fin 2 =>
    kidx m < kidx a ∧ Function.update S b false m = true)
  let F₂ := Finset.univ.filter (fun m : Fin n × Fin 2 => kidx m < kidx a ∧ S m = true)
  have hF : F₂ = insert b F₁ := by
    ext m
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne m b with rfl | hmb
    · simp [hab, hSb]
    · simp [hmb]
  have hbnot : b ∉ F₁ := by simp [F₁, Function.update_self]
  have hcard : F₂.card = F₁.card + 1 := by rw [hF, Finset.card_insert_of_notMem hbnot]
  dsimp only [wedgeSign]
  change (if F₁.card % 2 = 0 then (1 : ℂ) else -1) = -(if F₂.card % 2 = 0 then 1 else -1)
  rw [hcard]
  rcases Nat.mod_two_eq_zero_or_one F₁.card with h | h <;> simp [Nat.add_mod, h]

private lemma wedgeSign_update_of_gt {n : ℕ} {a b : Fin n × Fin 2} (hab : kidx a < kidx b)
    (S : Fin n × Fin 2 → Bool) :
    wedgeSign a (Function.update S b false) = wedgeSign a S := by
  dsimp only [wedgeSign]
  have hfilt : Finset.univ.filter (fun m : Fin n × Fin 2 =>
      kidx m < kidx a ∧ Function.update S b false m = true) =
      Finset.univ.filter (fun m : Fin n × Fin 2 => kidx m < kidx a ∧ S m = true) := by
    refine Finset.filter_congr fun m _ => ?_
    rcases eq_or_ne m b with rfl | hmb
    · have hnot : ¬ kidx m < kidx a := by omega
      simp [hnot]
    · simp [hmb]
  rw [hfilt]

private lemma wedgeOp_anticomm {n : ℕ} {k l : Fin n × Fin 2} (hkl : k ≠ l) :
    wedgeOp k * wedgeOp l + wedgeOp l * wedgeOp k = 0 := by
  refine LinearMap.ext fun g => funext fun S => ?_
  change wedgeOp k (wedgeOp l g) S + wedgeOp l (wedgeOp k g) S = 0
  dsimp only [wedgeOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases hSk : S k = true <;> by_cases hSl : S l = true
  · have hkl' : Function.update S k false l = true := by
      rw [Function.update_of_ne hkl.symm]; exact hSl
    have hlk' : Function.update S l false k = true := by
      rw [Function.update_of_ne hkl]; exact hSk
    simp only [hSk, hSl, hkl', hlk', ↓reduceIte]
    have hcomm_upd : Function.update (Function.update S k false) l false =
        Function.update (Function.update S l false) k false :=
      Function.update_comm hkl false false S
    rw [hcomm_upd]
    rcases lt_or_gt_of_ne (fun h => hkl (kidx_inj h)) with hlt | hlt
    · rw [wedgeSign_update_of_lt hlt S hSk, wedgeSign_update_of_gt hlt S]
      ring
    · rw [wedgeSign_update_of_gt hlt S, wedgeSign_update_of_lt hlt S hSl]
      ring
  · simp [hSk, hSl, Function.update_of_ne hkl.symm]
  · simp [hSk, hSl, Function.update_of_ne hkl]
  · simp [hSk, hSl]

private noncomputable def wedgeLin (n : ℕ) :
    FermionSpace n →ₗ[ℂ] Module.End ℂ ((Fin n × Fin 2 → Bool) → ℂ) where
  toFun v := ∑ k : Fin n × Fin 2, v k • wedgeOp k
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma wedgeLin_sq_zero (n : ℕ) (v : FermionSpace n) :
    wedgeLin n v * wedgeLin n v = 0 := by
  dsimp only [wedgeLin, LinearMap.coe_mk, AddHom.coe_mk]
  set E := ∑ k : Fin n × Fin 2, v k • wedgeOp k
  have htwo : (2 : ℂ) • (E * E) = 0 := by
    have h1 : E * E = ∑ k : Fin n × Fin 2, ∑ l : Fin n × Fin 2,
        (v k * v l) • (wedgeOp k * wedgeOp l) := by
      dsimp only [E]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_smul]
    have h2 : E * E = ∑ k : Fin n × Fin 2, ∑ l : Fin n × Fin 2,
        (v k * v l) • (wedgeOp l * wedgeOp k) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (v l) (v k)]
    calc (2 : ℂ) • (E * E)
        = E * E + E * E := two_smul ℂ (E * E)
      _ = ∑ k : Fin n × Fin 2, ∑ l : Fin n × Fin 2,
            (v k * v l) • (wedgeOp k * wedgeOp l + wedgeOp l * wedgeOp k) := by
          conv_lhs => lhs; rw [h1]
          conv_lhs => rhs; rw [h2]
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
      _ = 0 := by
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hkl : k = l
          · subst hkl; rw [wedgeOp_self, add_zero, smul_zero]
          · rw [wedgeOp_anticomm hkl, smul_zero]
  have htwo_ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp htwo).resolve_left htwo_ne

private noncomputable def wedgeAlgHom (n : ℕ) :
    Anticommuting n →ₐ[ℂ] Module.End ℂ ((Fin n × Fin 2 → Bool) → ℂ) :=
  ExteriorAlgebra.lift ℂ ⟨wedgeLin n, wedgeLin_sq_zero n⟩

private noncomputable def fermionProj (n : ℕ) :
    Anticommuting n →ₗ[ℂ] ((Fin n × Fin 2 → Bool) → ℂ) where
  toFun q := wedgeAlgHom n q (fun S => if S = (fun _ => false) then 1 else 0)
  map_add' q₁ q₂ := by simp [map_add]
  map_smul' c q := by simp [map_smul]

private lemma wedgeAlgHom_oddVariable {n : ℕ} (k : Fin n × Fin 2) :
    wedgeAlgHom n (myOddVariable n k) = wedgeOp k := by
  dsimp only [myOddVariable, wedgeAlgHom]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [wedgeLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private def listVars (n : ℕ) (s : Fin n × Fin 2 → Bool) : List (Fin n × Fin 2) :=
  ((List.finRange n).flatMap fun i => [(i, 0), (i, 1)]).filter (fun k => s k)

private lemma list_ofFn_eq_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp

private lemma boxFermion_eq_listVars (n : ℕ) (s : Fin n × Fin 2 → Bool) :
    myBoxFermion n s = ((listVars n s).map (myOddVariable n)).prod := by
  dsimp only [myBoxFermion, listVars]
  rw [list_ofFn_eq_map_finRange]
  have hgen : ∀ (L : List (Fin n)),
      (L.map fun i => (if s (i, 0) then myOddVariable n (i, 0) else 1) *
        (if s (i, 1) then myOddVariable n (i, 1) else 1)).prod =
      (((L.flatMap fun i => [(i, 0), (i, 1)]).filter (fun k => s k)).map (myOddVariable n)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.filter_append,
        List.filter_cons, List.filter_nil, List.map_append, List.prod_append, ih]
      congr 1
      cases h0 : s (i, 0) <;> cases h1 : s (i, 1) <;> simp
  exact hgen (List.finRange n)

private lemma listVars_pairwise_lt (n : ℕ) (s : Fin n × Fin 2 → Bool) :
    (listVars n s).Pairwise (fun a b => kidx a < kidx b) := by
  dsimp only [listVars]
  refine List.Pairwise.filter _ ?_
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [Fin.lt_def, hij]
  have hflat : ∀ (L : List (Fin n)), L.Pairwise (· < ·) →
      (L.flatMap fun i => [(i, 0), (i, 1)]).Pairwise (fun a b => kidx a < kidx b) := by
    intro L hL
    induction L with
    | nil => simp
    | cons i t ih =>
      rw [List.pairwise_cons] at hL
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (ih hL.2))
      · intro b hb
        simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | ⟨j, hj, rfl | rfl⟩
        · dsimp only [kidx]; omega
        · have hij := hL.1 j hj; dsimp only [kidx]; omega
        · have hij := hL.1 j hj; dsimp only [kidx]; omega
      · intro b hb
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
        obtain ⟨j, hj, rfl | rfl⟩ := hb
        · have hij := hL.1 j hj; dsimp only [kidx]; omega
        · have hij := hL.1 j hj; dsimp only [kidx]; omega
  exact hflat (List.finRange n) hfin

private lemma mem_listVars_iff (n : ℕ) (s : Fin n × Fin 2 → Bool) (k : Fin n × Fin 2) :
    k ∈ listVars n s ↔ s k = true := by
  simp only [listVars, List.mem_filter, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false, true_and]
  constructor
  · rintro ⟨_, hk⟩; exact hk
  · intro hk
    refine ⟨⟨k.1, ?_⟩, hk⟩
    rcases k with ⟨k1, ⟨k2, hk2⟩⟩
    have : k2 = 0 ∨ k2 = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma wedgeAlgHom_sorted_prod {n : ℕ} :
    ∀ L : List (Fin n × Fin 2), L.Pairwise (fun a b => kidx a < kidx b) →
      ∀ S : Fin n × Fin 2 → Bool,
        wedgeAlgHom n ((L.map (myOddVariable n)).prod)
          (fun T => if T = (fun _ => false) then 1 else 0) S =
          if (∀ k, S k = true ↔ k ∈ L) then 1 else 0
  | [], _, S => by
    simp only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, List.not_mem_nil,
      iff_false]
    by_cases hS : S = fun _ => false
    · subst hS; simp
    · have hex : ∃ k, S k = true := by
        by_contra hno
        apply hS
        ext k
        exact Bool.eq_false_iff.mpr fun hk => hno ⟨k, hk⟩
      have hnot : ¬ ∀ k, S k ≠ true := fun h => by
        obtain ⟨k, hk⟩ := hex; exact h k hk
      rw [if_neg hS, if_neg hnot]
  | k :: L', hpair, S => by
    rw [List.pairwise_cons] at hpair
    have ih := wedgeAlgHom_sorted_prod L' hpair.2
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, wedgeAlgHom_oddVariable]
    dsimp only [wedgeOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hSk : S k = true
    · rw [if_pos hSk, ih (Function.update S k false)]
      by_cases hL' : ∀ m, Function.update S k false m = true ↔ m ∈ L'
      · have hS_all : ∀ m, S m = true ↔ m ∈ k :: L' := by
          intro m
          rcases eq_or_ne m k with rfl | hmk
          · simp [hSk]
          · simp [hmk, ← hL' m]
        have hfilter_empty : Finset.univ.filter (fun m : Fin n × Fin 2 =>
            kidx m < kidx k ∧ S m = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m _ ⟨hlt, hmS⟩
          have hmk : m ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          have hmL' : m ∈ L' := (hL' m).mp (by rw [Function.update_of_ne hmk]; exact hmS)
          exact Nat.lt_asymm hlt (hpair.1 m hmL')
        have hws : wedgeSign k S = 1 := by simp [wedgeSign, hfilter_empty]
        rw [if_pos hL', if_pos hS_all, hws, mul_one]
      · have hS_not : ¬ ∀ m, S m = true ↔ m ∈ k :: L' := by
          intro hall
          apply hL'
          intro m
          rcases eq_or_ne k m with rfl | hmk
          · have hk_not : k ∉ L' := fun h => Nat.lt_irrefl _ (hpair.1 k h)
            simp [Function.update_self, hk_not]
          · rw [Function.update_of_ne hmk.symm, hall m]
            simp [hmk.symm]
        rw [if_neg hL', if_neg hS_not, mul_zero]
    · have hnot : ¬ ∀ m, S m = true ↔ m ∈ k :: L' := by
        intro hall
        have := (hall k).mpr List.mem_cons_self
        exact hSk this
      rw [if_neg hSk, if_neg hnot]

private lemma fermionProj_box (n : ℕ) (s t : Fin n × Fin 2 → Bool) :
    fermionProj n (myBoxFermion n s) t = if s = t then 1 else 0 := by
  dsimp only [fermionProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [boxFermion_eq_listVars]
  rw [wedgeAlgHom_sorted_prod (listVars n s) (listVars_pairwise_lt n s) t]
  have heq : (∀ k, t k = true ↔ k ∈ listVars n s) ↔ s = t := by
    simp_rw [mem_listVars_iff]
    constructor
    · intro h
      ext k
      exact Bool.eq_iff_iff.mpr (h k).symm
    · intro h k
      subst h
      rfl
  simp_rw [heq]

private noncomputable def totalProj (n : ℕ) :
    SuperPolynomial n →ₗ[ℂ] (MyMonomialKey n → ℂ) :=
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun q u => bosonProj n p u.1 * fermionProj n q u.2
          map_add' := fun q₁ q₂ => by ext u; simp [mul_add]
          map_smul' := fun c q => by ext u; simp; ring }
      map_add' := fun p₁ p₂ => by ext q u; simp [add_mul]
      map_smul' := fun c p => by ext q u; simp; ring }

private lemma totalProj_tmul (n : ℕ) (p : Commuting n) (q : Anticommuting n)
    (u : MyMonomialKey n) :
    totalProj n (p ⊗ₜ[ℂ] q) u = bosonProj n p u.1 * fermionProj n q u.2 := by
  simp [totalProj]

private lemma totalProj_box (n : ℕ) (u v : MyMonomialKey n) :
    totalProj n (myBoxMonomial n u) v = if u = v then 1 else 0 := by
  dsimp only [myBoxMonomial]
  rw [totalProj_tmul, bosonProj_box, fermionProj_box]
  by_cases h : u = v
  · subst h; simp
  · have hne : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
      by_contra hboth
      push Not at hboth
      exact h (Prod.ext hboth.1 hboth.2)
    rcases hne with h1 | h2
    · simp [h, h1]
    · simp [h, h2]

private lemma totalProj_overflow_le (n : ℕ) :
    myOverflow n ≤ LinearMap.ker (totalProj n) := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨i, a, b, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, add_mul, map_add, ih₁, ih₂, add_zero]
  | tmul p₁ q₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, add_zero]
    | tmul p₂ q₂ =>
      have hmul : (p₁ ⊗ₜ[ℂ] q₁) * (((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ]
          (1 : Anticommuting n)) * (p₂ ⊗ₜ[ℂ] q₂) =
          (p₁ * (MvPolynomial.X i : Commuting n) ^ (2 * n) * p₂) ⊗ₜ[ℂ] (q₁ * 1 * q₂) := by
        erw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul]
      ext u
      rw [totalProj_tmul, bosonProj_mul_X_pow, Pi.zero_apply, zero_mul, Pi.zero_apply]

private lemma oddVariable_sq_zero {n : ℕ} (k : Fin n × Fin 2) :
    myOddVariable n k * myOddVariable n k = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma oddVariable_anticomm {n : ℕ} (k l : Fin n × Fin 2) :
    myOddVariable n k * myOddVariable n l = - (myOddVariable n l * myOddVariable n k) := by
  have hsum : (myOddVariable n k + myOddVariable n l) * (myOddVariable n k + myOddVariable n l) = 0 := by
    dsimp only [myOddVariable]
    rw [← map_add, ExteriorAlgebra.ι_sq_zero]
  have hexp : (myOddVariable n k + myOddVariable n l) * (myOddVariable n k + myOddVariable n l) =
      myOddVariable n k * myOddVariable n k + myOddVariable n k * myOddVariable n l +
      myOddVariable n l * myOddVariable n k + myOddVariable n l * myOddVariable n l := by
    noncomm_ring
  rw [hexp, oddVariable_sq_zero, oddVariable_sq_zero, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private def invCount {n : ℕ} : List (Fin n × Fin 2) → ℕ
  | [] => 0
  | x :: t => (t.filter (fun y => decide (kidx y < kidx x))).length + invCount t

private lemma invCount_swap {n : ℕ} {a b : Fin n × Fin 2} (hab : kidx b < kidx a) :
    ∀ (A B : List (Fin n × Fin 2)),
      invCount (A ++ b :: a :: B) + 1 = invCount (A ++ a :: b :: B)
  | [], B => by
    simp only [List.nil_append, invCount]
    have h1 : (List.filter (fun y => decide (kidx y < kidx a)) (b :: B)).length =
        (List.filter (fun y => decide (kidx y < kidx a)) B).length + 1 := by
      rw [List.filter_cons]; simp [hab]
    have h2 : (List.filter (fun y => decide (kidx y < kidx b)) (a :: B)).length =
        (List.filter (fun y => decide (kidx y < kidx b)) B).length := by
      rw [List.filter_cons]; simp [Nat.not_lt_of_gt hab]
    omega
  | x :: A', B => by
    simp only [List.cons_append, invCount]
    have hperm : (A' ++ b :: a :: B).Perm (A' ++ a :: b :: B) :=
      (List.Perm.swap a b B).append_left A'
    have hfilt : ((A' ++ b :: a :: B).filter (fun y => decide (kidx y < kidx x))).length =
        ((A' ++ a :: b :: B).filter (fun y => decide (kidx y < kidx x))).length :=
      (hperm.filter _).length_eq
    have ih := invCount_swap hab A' B
    omega

private lemma pairwise_lt_nodup {n : ℕ} :
    ∀ {L : List (Fin n × Fin 2)}, L.Pairwise (fun a b => kidx a < kidx b) → L.Nodup
  | [], _ => by simp
  | x :: t, h => by
    rw [List.pairwise_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => Nat.lt_irrefl _ (h.1 x hx), pairwise_lt_nodup h.2⟩

private lemma sorted_perm_eq {n : ℕ} :
    ∀ {L₁ L₂ : List (Fin n × Fin 2)},
      L₁.Pairwise (fun a b => kidx a < kidx b) →
      L₂.Pairwise (fun a b => kidx a < kidx b) →
      L₁.Perm L₂ → L₁ = L₂
  | [], L₂, _, _, hperm => hperm.nil_eq
  | _ :: _, [], _, _, hperm => (hperm.symm.nil_eq).symm
  | x :: t₁, y :: t₂, h₁, h₂, hperm => by
    rw [List.pairwise_cons] at h₁ h₂
    have hx_mem : x ∈ y :: t₂ := hperm.subset List.mem_cons_self
    have hy_mem : y ∈ x :: t₁ := hperm.symm.subset List.mem_cons_self
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_mem with rfl | hx'
      · rfl
      · rcases List.mem_cons.mp hy_mem with rfl | hy'
        · rfl
        · exfalso
          exact Nat.lt_asymm (h₁.1 y hy') (h₂.1 x hx')
    subst hxy
    congr 1
    exact sorted_perm_eq h₁.2 h₂.2 ((List.perm_cons x).mp hperm)

private lemma prod_list_in_span_boxFermion (n : ℕ) :
    ∀ M : ℕ, ∀ L : List (Fin n × Fin 2),
      L.length * (L.length + 1) + invCount L ≤ M →
      (L.map (myOddVariable n)).prod ∈ Submodule.span ℂ (Set.range (myBoxFermion n)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro L hM
    by_cases hsorted : L.Pairwise (fun a b => kidx a < kidx b)
    · let s : Fin n × Fin 2 → Bool := fun k => decide (k ∈ L)
      have hnodup : L.Nodup := pairwise_lt_nodup hsorted
      have hperm : L.Perm (listVars n s) := by
        refine List.perm_iff_count.mpr fun k => ?_
        have hkL : k ∈ L ↔ s k = true := by simp [s]
        have hkV : k ∈ listVars n s ↔ s k = true := mem_listVars_iff n s k
        have hnodupV : (listVars n s).Nodup := pairwise_lt_nodup (listVars_pairwise_lt n s)
        by_cases hm : k ∈ L
        · have hmV : k ∈ listVars n s := hkV.mpr (hkL.mp hm)
          rw [List.count_eq_one_of_mem hnodup hm, List.count_eq_one_of_mem hnodupV hmV]
        · have hmV : k ∉ listVars n s := fun h => hm (hkL.mpr (hkV.mp h))
          rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr hmV]
      have heq : L = listVars n s := sorted_perm_eq hsorted (listVars_pairwise_lt n s) hperm
      have hmem : (L.map (myOddVariable n)).prod = myBoxFermion n s := by
        rw [heq, boxFermion_eq_listVars]
      rw [hmem]
      exact Submodule.subset_span ⟨s, rfl⟩
    · have hnot : ∃ A B a b, L = A ++ a :: b :: B ∧ kidx b ≤ kidx a := by
        clear hM ih
        induction L with
        | nil => exact absurd List.Pairwise.nil hsorted
        | cons x t ihL =>
          by_cases ht : t.Pairwise (fun a b => kidx a < kidx b)
          · rw [List.pairwise_cons] at hsorted
            have hnot_all : ¬ ∀ a' ∈ t, kidx x < kidx a' := fun h => hsorted ⟨h, ht⟩
            push Not at hnot_all
            obtain ⟨y, hy, hxy⟩ := hnot_all
            cases t with
            | nil => simp at hy
            | cons z t' =>
              by_cases hxz : kidx z ≤ kidx x
              · exact ⟨[], t', x, z, rfl, hxz⟩
              · exfalso
                rw [List.pairwise_cons] at ht
                rcases List.mem_cons.mp hy with rfl | hy'
                · omega
                · have hlt_yz := ht.1 y hy'; omega
          · obtain ⟨A, B, a, b, heq, hab⟩ := ihL ht
            exact ⟨x :: A, B, a, b, by simp [heq], hab⟩
      obtain ⟨A, B, a, b, rfl, hba⟩ := hnot
      rcases lt_or_eq_of_le hba with hlt | heq
      · have hswap_prod : ((A ++ a :: b :: B).map (myOddVariable n)).prod =
            - ((A ++ b :: a :: B).map (myOddVariable n)).prod := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          have hmid : myOddVariable n a * (myOddVariable n b * (B.map (myOddVariable n)).prod) =
              - (myOddVariable n b * (myOddVariable n a * (B.map (myOddVariable n)).prod)) := by
            rw [← mul_assoc, oddVariable_anticomm a b, neg_mul, mul_assoc]
          rw [hmid, mul_neg]
        have hinv_lt : invCount (A ++ b :: a :: B) + 1 = invCount (A ++ a :: b :: B) :=
          invCount_swap hlt A B
        have hlen_eq : (A ++ b :: a :: B).length = (A ++ a :: b :: B).length := by
          simp [List.length_append]
        have hlt_M : (A ++ b :: a :: B).length * ((A ++ b :: a :: B).length + 1) +
            invCount (A ++ b :: a :: B) < M := by
          rw [hlen_eq]
          omega
        rw [hswap_prod]
        exact Submodule.neg_mem _ (ih _ hlt_M (A ++ b :: a :: B) le_rfl)
      · have hab_eq : a = b := kidx_inj heq.symm
        subst hab_eq
        have hzero : ((A ++ a :: a :: B).map (myOddVariable n)).prod = 0 := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          have hmid : myOddVariable n a * (myOddVariable n a * (B.map (myOddVariable n)).prod) = 0 := by
            rw [← mul_assoc, oddVariable_sq_zero, zero_mul]
          rw [hmid, mul_zero]
        rw [hzero]
        exact Submodule.zero_mem _

private lemma anticommuting_span_boxFermion (n : ℕ) (q : Anticommuting n) :
    q ∈ Submodule.span ℂ (Set.range (myBoxFermion n)) := by
  let S := Submodule.span ℂ (Set.range (myBoxFermion n))
  have h1 : (1 : Anticommuting n) ∈ S := by
    have h0 : (([] : List (Fin n × Fin 2)).map (myOddVariable n)).prod ∈ S :=
      prod_list_in_span_boxFermion n _ [] le_rfl
    simpa using h0
  have hι_mem : ∀ v : FermionSpace n, ExteriorAlgebra.ι ℂ v ∈ S := by
    intro v
    have hv : v = ∑ k : Fin n × Fin 2, v k • Pi.single k (1 : ℂ) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hsingle : ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ)) =
        (([k] : List (Fin n × Fin 2)).map (myOddVariable n)).prod := by
      simp [myOddVariable]
    rw [hsingle]
    exact prod_list_in_span_boxFermion n _ [k] le_rfl
  have hmul : ∀ x y : Anticommuting n, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨sx, rfl⟩ := hx'
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨sy, rfl⟩ := hy'
        rw [boxFermion_eq_listVars, boxFermion_eq_listVars, ← List.prod_append, ← List.map_append]
        exact prod_list_in_span_boxFermion n _ (listVars n sx ++ listVars n sy) le_rfl
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y₁ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x₁ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  induction q using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1
  | ι v => exact hι_mem v
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx hy => exact hmul x y hx hy

end Arxiv240619715H1Proof

theorem OMA.solution : OMA.R_arxiv_2406_19715_R1.H1 := by
  intro n
  change ∃ B : Module.Basis (Arxiv240619715H1Proof.MyMonomialKey n) ℂ
      (SuperPolynomial n ⧸ Arxiv240619715H1Proof.myOverflow n),
    ∀ u, B u = (Arxiv240619715H1Proof.myOverflow n).mkQ (Arxiv240619715H1Proof.myBoxMonomial n u)
  let b : Arxiv240619715H1Proof.MyMonomialKey n →
      (SuperPolynomial n ⧸ Arxiv240619715H1Proof.myOverflow n) :=
    fun u => (Arxiv240619715H1Proof.myOverflow n).mkQ (Arxiv240619715H1Proof.myBoxMonomial n u)
  have hli : LinearIndependent ℂ b := by
    let φ : (SuperPolynomial n ⧸ Arxiv240619715H1Proof.myOverflow n) →ₗ[ℂ]
        (Arxiv240619715H1Proof.MyMonomialKey n → ℂ) :=
      (Arxiv240619715H1Proof.myOverflow n).liftQ (Arxiv240619715H1Proof.totalProj n)
        (Arxiv240619715H1Proof.totalProj_overflow_le n)
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have h0 := congrArg (fun x => φ x u) hc
    simp only [map_sum, map_smul, LinearMap.map_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h0
    have hφ : ∀ v : Arxiv240619715H1Proof.MyMonomialKey n,
        φ (b v) u = if v = u then 1 else 0 := fun v =>
      Arxiv240619715H1Proof.totalProj_box n v u
    simp_rw [hφ] at h0
    simpa using h0
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x hx
    clear hx
    obtain ⟨z, rfl⟩ := (Arxiv240619715H1Proof.myOverflow n).mkQ_surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | tmul p q =>
      have hq := Arxiv240619715H1Proof.anticommuting_span_boxFermion n q
      induction hq using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        induction p using MvPolynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul, map_add]
          exact Submodule.add_mem _ ih₁ ih₂
        | monomial d c =>
          have hsmul : MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
          refine Submodule.smul_mem _ c ?_
          by_cases hlt : ∀ i : Fin n, d i < 2 * n
          · let f : Fin n → Fin (2 * n) := fun i => ⟨d i, hlt i⟩
            have hmon : MvPolynomial.monomial d (1 : ℂ) =
                ∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (f i).val := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
              rw [Finsupp.notMem_support_iff] at hi
              rw [hi, pow_zero]
            rw [hmon]
            exact Submodule.subset_span ⟨(f, s), rfl⟩
          · push Not at hlt
            obtain ⟨i, hi⟩ := hlt
            let d' : Fin n →₀ ℕ := d - Finsupp.single i (2 * n)
            have hd : d = d' + Finsupp.single i (2 * n) := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [d', hi]
              · simp [d', hji]
            have hmon : MvPolynomial.monomial d (1 : ℂ) =
                MvPolynomial.monomial d' (1 : ℂ) * (MvPolynomial.X i : Commuting n) ^ (2 * n) := by
              rw [hd, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
            have hover : (MvPolynomial.monomial d (1 : ℂ)) ⊗ₜ[ℂ]
                (Arxiv240619715H1Proof.myBoxFermion n s) ∈ Arxiv240619715H1Proof.myOverflow n := by
              rw [hmon]
              have hfac : (MvPolynomial.monomial d' (1 : ℂ) *
                  (MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ]
                  (Arxiv240619715H1Proof.myBoxFermion n s) =
                  ((MvPolynomial.monomial d' (1 : ℂ)) ⊗ₜ[ℂ] (1 : Anticommuting n)) *
                  (((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ] (1 : Anticommuting n)) *
                  ((1 : Commuting n) ⊗ₜ[ℂ] (Arxiv240619715H1Proof.myBoxFermion n s)) := by
                erw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
                simp
              rw [hfac]
              exact Submodule.subset_span ⟨i, _, _, rfl⟩
            have hq0 : (Arxiv240619715H1Proof.myOverflow n).mkQ ((MvPolynomial.monomial d (1 : ℂ)) ⊗ₜ[ℂ]
                (Arxiv240619715H1Proof.myBoxFermion n s)) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hover
            rw [hq0]
            exact Submodule.zero_mem _
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih =>
        rw [TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ c ih
  refine ⟨Module.Basis.mk hli hspan.ge, fun u => ?_⟩
  exact Module.Basis.mk_apply hli hspan.ge u
