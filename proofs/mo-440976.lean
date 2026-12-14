import OMAStatements.S_mo_440976
import Mathlib
-- Credit: @pankajarm
open Finset

universe u

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

/-! ## Part 1 -/

lemma std_sign (n : ℕ) (i j : Fin n) (s : Bool) :
    (if s then -stdIntVec n i j else stdIntVec n i j) =
      if j = i then (if s then -1 else 1) else 0 := by
  cases s <;> by_cases h : j = i <;> simp [stdIntVec, h]

lemma std_sign2 (n : ℕ) (i j : Fin n) (s : Bool) :
    (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) =
      if j = i then (if s then -2 else 2) else 0 := by
  cases s <;> by_cases h : j = i <;> simp [stdIntVec, h]

lemma std_self (n : ℕ) (i : Fin n) : stdIntVec n i i = 1 := by simp [stdIntVec]

lemma sum_one_ind (n : ℕ) (i : Fin n) (a : ℤ) (g : Fin n → ℤ) :
    ∑ j : Fin n, g j * (if j = i then a else 0) = g i * a := by
  simp [mul_ite]

lemma sum_two_ind (n : ℕ) (i k : Fin n) (a b : ℤ) (g : Fin n → ℤ) :
    ∑ j : Fin n, g j * ((if j = i then a else 0) + (if j = k then b else 0)) =
      g i * a + g k * b := by
  simp [mul_add, Finset.sum_add_distrib, mul_ite]

lemma sgn_sq (s : Bool) : (if s then (-1 : ℤ) else 1) * (if s then -1 else 1) = 1 := by
  cases s <;> simp

lemma sgn_cases (s : Bool) : (if s then (-1 : ℤ) else 1) = 1 ∨ (if s then (-1 : ℤ) else 1) = -1 := by
  cases s <;> simp

lemma halfB_gen (n : ℕ) (v : Fin n → ℤ) (α : Fin n → ℤ) (hα : IsRootB n α)
    (hv : ∀ i k : Fin n, i ≠ k → ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      2 ∣ v i * a + v k * b) :
    (∑ i : Fin n, α i * α i) ∣ (∑ i : Fin n, v i * α i) := by
  rcases hα with ⟨i, s, rfl⟩ | ⟨i, k, s₁, s₂, hik, rfl⟩
  · simp only [std_sign]
    rw [sum_one_ind, sum_one_ind]
    simp only [↓reduceIte, sgn_sq]
    exact one_dvd _
  · simp only [std_sign]
    rw [sum_two_ind, sum_two_ind]
    have hki : k ≠ i := fun h => hik h.symm
    simp only [↓reduceIte, if_neg hik, if_neg hki, add_zero, zero_add, sgn_sq]
    rw [show (1:ℤ) + 1 = 2 by norm_num]
    exact hv i k hik _ _ (sgn_cases _) (sgn_cases _)

lemma part1 : ∀ (n : ℕ), 1 ≤ n →
      (∀ v : Fin n → ℤ, IsHalfIntegralWeight n (IsRootBC n) v ↔ ∀ i, 2 ∣ v i) ∧
      IsHalfIntegralWeight n (IsRootB n) (fun _ => 1) ∧
      ¬ IsHalfIntegralWeight n (IsRootBC n) (fun _ => 1) := by
  intro n hn
  have long_sum : ∀ (i : Fin n) (s : Bool) (g : Fin n → ℤ),
      ∑ j : Fin n, g j * (if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j) =
        g i * (if s then -2 else 2) := by
    intro i s g
    simp only [std_sign2]
    exact sum_one_ind n i _ g
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · intro h i
      have h1 := h (fun j => if false then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j)
        (Or.inr ⟨i, false, rfl⟩)
      rw [long_sum, long_sum] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, std_self] at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by linarith⟩
    · intro h α hα
      rcases hα with hB | ⟨i, s, rfl⟩
      · apply halfB_gen n v α hB
        intro i k _ a b ha hb
        obtain ⟨c, hc⟩ := h i
        obtain ⟨d, hd⟩ := h k
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          [exact ⟨c + d, by rw [hc, hd]; ring⟩; exact ⟨c - d, by rw [hc, hd]; ring⟩;
           exact ⟨-c + d, by rw [hc, hd]; ring⟩; exact ⟨-c - d, by rw [hc, hd]; ring⟩]
      · rw [long_sum, long_sum]
        simp only [std_sign2, ↓reduceIte]
        obtain ⟨c, hc⟩ := h i
        cases s
        · exact ⟨c, by simp [hc]; ring⟩
        · exact ⟨-c, by simp [hc]; ring⟩
  · intro α hα
    apply halfB_gen n _ α hα
    intro i k _ a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  · intro h
    have i : Fin n := ⟨0, hn⟩
    have h1 := h (fun j => if false then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j)
      (Or.inr ⟨i, false, rfl⟩)
    rw [long_sum, long_sum] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, std_self] at h1
    omega

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

/-! ## Group algebra transfer -/

abbrev LL (R : Type*) [CommRing R] (n : ℕ) := AddMonoidAlgebra R (Fin n → ℤ)

lemma ofCoeff_laurentMul {R : Type*} [CommRing R] {n : ℕ} (f g : (Fin n → ℤ) →₀ R) :
    (AddMonoidAlgebra.ofCoeff (laurentMul f g) : LL R n) =
      AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g := by
  rw [AddMonoidAlgebra.mul_def]
  simp only [laurentMul, AddMonoidAlgebra.ofCoeff_finsuppSum, AddMonoidAlgebra.ofCoeff_single,
    AddMonoidAlgebra.coeff_ofCoeff]

lemma ofCoeff_laurentOne {R : Type*} [CommRing R] {n : ℕ} :
    (AddMonoidAlgebra.ofCoeff (laurentOne (R := R) (n := n)) : LL R n) = 1 := rfl

lemma ofCoeff_laurentPow {R : Type*} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R) (k : ℕ) :
    (AddMonoidAlgebra.ofCoeff (laurentPow f k) : LL R n) = (AddMonoidAlgebra.ofCoeff f) ^ k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [laurentPow, ofCoeff_laurentMul, ih, pow_succ]

lemma ofCoeff_inj {R : Type*} [CommRing R] {n : ℕ} {f g : (Fin n → ℤ) →₀ R}
    (h : (AddMonoidAlgebra.ofCoeff f : LL R n) = AddMonoidAlgebra.ofCoeff g) : f = g := by
  have := congrArg AddMonoidAlgebra.coeff h
  simpa using this

def wHom {n : ℕ} (w : SignedPerm n) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun := weylActWeight w
  map_zero' := by
    funext i; simp [weylActWeight]
  map_add' := by
    intro a b; funext i
    simp only [weylActWeight, Pi.add_apply]
    split_ifs <;> ring

noncomputable def rho (R : Type*) [CommRing R] {n : ℕ} (w : SignedPerm n) : LL R n →ₐ[R] LL R n :=
  AddMonoidAlgebra.mapDomainAlgHom R R (wHom w)

lemma ofCoeff_weylAct {R : Type*} [CommRing R] {n : ℕ} (w : SignedPerm n)
    (f : (Fin n → ℤ) →₀ R) :
    (AddMonoidAlgebra.ofCoeff (weylAct w f) : LL R n) = rho R w (AddMonoidAlgebra.ofCoeff f) := by
  simp only [rho, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain]
  rfl

lemma rho_single {R : Type*} [CommRing R] {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) (r : R) :
    rho R w (AddMonoidAlgebra.single μ r) = AddMonoidAlgebra.single (weylActWeight w μ) r := by
  simp [rho, AddMonoidAlgebra.mapDomain_single, wHom]

lemma inv_iff {R : Type*} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R) :
    IsWeylInvariant f ↔ ∀ w, rho R w (AddMonoidAlgebra.ofCoeff f) = AddMonoidAlgebra.ofCoeff f := by
  constructor
  · intro h w; rw [← ofCoeff_weylAct, h w]
  · intro h w; exact ofCoeff_inj (by rw [ofCoeff_weylAct, h w])

/-! ## Orbits -/

def Qk (n k : ℕ) (μ : Fin n → ℤ) : Prop :=
  (∀ i, μ i = 0 ∨ μ i = 1 ∨ μ i = -1) ∧ (univ.filter (fun i => μ i ≠ 0)).card = k + 1

def Om (n k : ℕ) : Finset (Fin n → ℤ) :=
  (univ.filter (fun c : Fin n → Fin 3 => (univ.filter (fun i => c i ≠ 0)).card = k + 1)).image
    (fun c i => decodeSign (c i))

lemma dec_inj : Function.Injective decodeSign := by decide

lemma dec_zero_iff (a : Fin 3) : decodeSign a = 0 ↔ a = 0 := by revert a; decide

lemma dec_vals (a : Fin 3) : decodeSign a = 0 ∨ decodeSign a = 1 ∨ decodeSign a = -1 := by
  revert a; decide

def enc (x : ℤ) : Fin 3 := if x = 1 then 1 else if x = -1 then 2 else 0

lemma dec_enc (x : ℤ) (hx : x = 0 ∨ x = 1 ∨ x = -1) : decodeSign (enc x) = x := by
  rcases hx with rfl | rfl | rfl <;> rfl

lemma enc_zero_iff (x : ℤ) (hx : x = 0 ∨ x = 1 ∨ x = -1) : enc x = 0 ↔ x = 0 := by
  rcases hx with rfl | rfl | rfl <;> decide

lemma mem_Om (n k : ℕ) (μ : Fin n → ℤ) : μ ∈ Om n k ↔ Qk n k μ := by
  constructor
  · intro h
    simp only [Om, mem_image, mem_filter, mem_univ, true_and] at h
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨fun i => dec_vals _, ?_⟩
    rw [← hc]
    congr 1
    ext i
    simp [dec_zero_iff]
  · intro h
    simp only [Om, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun i => enc (μ i), ?_, ?_⟩
    · rw [← h.2]
      congr 1
      ext i
      simp [enc_zero_iff _ (h.1 i)]
    · funext i
      exact dec_enc _ (h.1 i)

lemma fos_eq (R : Type*) [CommRing R] (n : ℕ) (k : Fin n) :
    fundOrbitSum R n k = ∑ μ ∈ Om n k.val, Finsupp.single μ (1 : R) := by
  rw [fundOrbitSum, Om, sum_image]
  intro a _ b _ h
  funext i
  exact dec_inj (congrFun h i)

lemma fos_apply (R : Type*) [CommRing R] (n : ℕ) (k : Fin n) (μ : Fin n → ℤ) :
    fundOrbitSum R n k μ = if μ ∈ Om n k.val then 1 else 0 := by
  classical
  rw [fos_eq, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma wact_apply {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) (i : Fin n) :
    weylActWeight w μ i = if w.sign i then -μ (w.perm.symm i) else μ (w.perm.symm i) := rfl

lemma wact_ne_zero {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) (i : Fin n) :
    weylActWeight w μ i ≠ 0 ↔ μ (w.perm.symm i) ≠ 0 := by
  rw [wact_apply]; split_ifs <;> simp

lemma Qk_act {n k : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) (h : Qk n k μ) :
    Qk n k (weylActWeight w μ) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [wact_apply]
    rcases h.1 (w.perm.symm i) with h1 | h1 | h1 <;> rw [h1] <;> split_ifs <;> simp
  · rw [← h.2]
    have : univ.filter (fun i => weylActWeight w μ i ≠ 0) =
        (univ.filter (fun i => μ i ≠ 0)).map w.perm.toEmbedding := by
      ext i
      rw [Finset.mem_map_equiv]
      simp [wact_ne_zero]
    rw [this, card_map]

lemma wact_inj {n : ℕ} (w : SignedPerm n) : Function.Injective (weylActWeight w) := by
  intro a b h
  funext j
  have := congrFun h (w.perm j)
  simp only [wact_apply, Equiv.symm_apply_apply] at this
  split_ifs at this <;> linarith

lemma card_fw (n : ℕ) (k : Fin n) :
    (univ.filter (fun i : Fin n => fundWeight n k i ≠ 0)).card = k.val + 1 := by
  have : (univ.filter (fun i : Fin n => fundWeight n k i ≠ 0)).map Fin.valEmbedding =
      range (k.val + 1) := by
    ext j
    simp [fundWeight]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hj
      exact ⟨⟨j, by omega⟩, by omega, rfl⟩
  rw [← card_map, this, card_range]

lemma Qk_fw (n : ℕ) (k : Fin n) : Qk n k.val (fundWeight n k) := by
  refine ⟨fun i => ?_, card_fw n k⟩
  simp only [fundWeight]
  split_ifs <;> simp

lemma orbit_iff (n : ℕ) (k : Fin n) (μ : Fin n → ℤ) :
    (∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) ↔ Qk n k.val μ := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    exact Qk_act w _ (Qk_fw n k)
  · intro h
    have hc : Fintype.card {i // μ i ≠ 0} = Fintype.card {j : Fin n // fundWeight n k j ≠ 0} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, h.2, card_fw]
    let e : {i // μ i ≠ 0} ≃ {j : Fin n // fundWeight n k j ≠ 0} := Fintype.equivOfCardEq hc
    let τ : Equiv.Perm (Fin n) := e.extendSubtype
    refine ⟨⟨fun i => decide (μ i = -1), τ.symm⟩, ?_⟩
    funext i
    rw [wact_apply]
    simp only [Equiv.symm_symm]
    by_cases hp : μ i ≠ 0
    · have hq : fundWeight n k (τ i) ≠ 0 := Equiv.extendSubtype_mem e i hp
      have h1 : fundWeight n k (τ i) = 1 := by
        simp only [fundWeight] at hq ⊢
        split_ifs at hq ⊢ <;> simp_all
      rw [h1]
      rcases h.1 i with h2 | h2 | h2
      · exact absurd h2 hp
      · simp [h2]
      · simp [h2]
    · have hq : ¬ fundWeight n k (τ i) ≠ 0 := Equiv.extendSubtype_not_mem e i hp
      push Not at hp hq
      rw [hq, hp]
      simp

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

/-! ## Products of one-variable pieces -/

lemma prod_pieces {R : Type*} [CommRing R] {n : ℕ} (T : Fin n → Finset ℤ) (a : Fin n → ℤ → R) :
    ∏ i, (∑ s ∈ T i, (AddMonoidAlgebra.single (Pi.single i s) (a i s) : LL R n)) =
      ∑ c ∈ Fintype.piFinset T, AddMonoidAlgebra.single c (∏ i, a i (c i)) := by
  rw [prod_univ_sum]
  refine sum_congr rfl (fun c _ => ?_)
  rw [AddMonoidAlgebra.prod_single, Finset.univ_sum_single]

lemma coeff_sum_single {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → R) (μ : Fin n → ℤ) :
    (∑ c ∈ S, (AddMonoidAlgebra.single c (A c) : LL R n)).coeff μ = if μ ∈ S then A μ else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

noncomputable def psi (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    AddMonoidAlgebra R ℤ →ₐ[R] LL R n :=
  AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.single (fun _ : Fin n => ℤ) i)

lemma psi_expand {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (x : AddMonoidAlgebra R ℤ) :
    psi R n i x = ∑ s ∈ x.coeff.support, AddMonoidAlgebra.single (Pi.single i s) (x.coeff s) := by
  simp only [psi, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain,
    Finsupp.mapDomain, Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum, AddMonoidAlgebra.ofCoeff_single]
  rfl

noncomputable def z1 (R : Type*) [CommRing R] : AddMonoidAlgebra R ℤ :=
  AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1

noncomputable def yv (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) : LL R n := psi R n i (z1 R)

lemma yv_eq {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    yv R n i = AddMonoidAlgebra.single (Pi.single i 1) 1 +
      AddMonoidAlgebra.single (Pi.single i (-1)) 1 := by
  simp only [yv, z1, map_add, psi, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidHom.single_apply]

lemma z_pow_coeff {R : Type*} [CommRing R] (m : ℕ) :
    (∀ s : ℤ, m < |s| → ((z1 R) ^ m).coeff s = 0) ∧ ((z1 R) ^ m).coeff (m : ℤ) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg]
      intro h; subst h; simp at hs
    · rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_same
  | succ k ih =>
    have hc : ∀ s : ℤ, ((z1 R) ^ (k + 1)).coeff s =
        ((z1 R) ^ k).coeff (s - 1) + ((z1 R) ^ k).coeff (s + 1) := by
      intro s
      rw [pow_succ, z1, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply]
      simp [sub_eq_add_neg]
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hc, ih.1, ih.1, add_zero]
      · rw [lt_abs] at hs ⊢; push_cast at hs; omega
      · rw [lt_abs] at hs ⊢; push_cast at hs; omega
    · rw [hc, ih.1 ((k + 1 : ℕ) + 1 : ℤ), add_zero]
      · push_cast; rw [show (k : ℤ) + 1 - 1 = k by ring]; exact ih.2
      · push_cast; rw [abs_of_nonneg (by positivity)]; omega

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

lemma prod_psi_coeff {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → AddMonoidAlgebra R ℤ)
    (μ : Fin n → ℤ) :
    (∏ i, psi R n i (x i)).coeff μ = ∏ i, (x i).coeff (μ i) := by
  classical
  simp only [psi_expand]
  rw [prod_pieces (fun i => (x i).coeff.support) (fun i s => (x i).coeff s), coeff_sum_single]
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finsupp.notMem_support_iff] at hi
    exact (Finset.prod_eq_zero (mem_univ i) hi).symm

lemma aeval_yv_coeff {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R)
    (μ : Fin n → ℤ) :
    (MvPolynomial.aeval (yv R n) P).coeff μ =
      ∑ d ∈ P.support, P.coeff d * ∏ i, ((z1 R) ^ (d i)).coeff (μ i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl (fun d _ => ?_)
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  congr 1
  rw [← prod_psi_coeff (fun i => (z1 R) ^ (d i)) μ]
  simp only [map_pow, yv]

lemma aeval_yv_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (MvPolynomial.aeval (R := R) (yv R n)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro D hD
  by_contra hne
  have hs : D.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hne
  obtain ⟨b, hb⟩ := D.support.exists_maximal hs
  have h0 := aeval_yv_coeff D (fun i => (b i : ℤ))
  rw [hD] at h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single b] at h0
  · have h1 : ∏ i, ((z1 R) ^ (b i)).coeff ((b i : ℕ) : ℤ) = 1 :=
      Finset.prod_eq_one (fun i _ => (z_pow_coeff (b i)).2)
    rw [h1, mul_one] at h0
    exact (MvPolynomial.mem_support_iff.1 hb.1) h0.symm
  · intro d hd hdb
    have : ∃ i, d i < b i := by
      by_contra hc
      push Not at hc
      have hle : b ≤ d := fun i => hc i
      exact hdb (le_antisymm (hb.2 hd hle) hle)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (mem_univ i), mul_zero]
    apply (z_pow_coeff (d i)).1
    rw [Nat.abs_cast]; exact_mod_cast hi
  · intro h; exact absurd hb.1 h

/-! ## Elementary symmetric functions -/

def Spm {n : ℕ} (t : Finset (Fin n)) (i : Fin n) : Finset ℤ := if i ∈ t then {1, -1} else {0}

lemma mem_pi_Spm {n : ℕ} (t : Finset (Fin n)) (μ : Fin n → ℤ) :
    μ ∈ Fintype.piFinset (Spm t) ↔ ∀ i, (i ∈ t → μ i = 1 ∨ μ i = -1) ∧ (i ∉ t → μ i = 0) := by
  rw [Fintype.mem_piFinset]
  refine forall_congr' (fun i => ?_)
  by_cases h : i ∈ t <;> simp [Spm, h]

lemma pi_Spm_eq {n : ℕ} (t : Finset (Fin n)) (μ : Fin n → ℤ) (h : μ ∈ Fintype.piFinset (Spm t)) :
    t = univ.filter (fun i => μ i ≠ 0) := by
  rw [mem_pi_Spm] at h
  ext i
  simp only [mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ t
  · simp only [hi, true_iff]; rcases (h i).1 hi with h1 | h1 <;> rw [h1] <;> norm_num
  · simp only [hi, false_iff, not_not]; exact (h i).2 hi

lemma prod_yv_t {R : Type*} [CommRing R] {n : ℕ} (t : Finset (Fin n)) :
    ∏ i ∈ t, yv R n i = ∑ c ∈ Fintype.piFinset (Spm t), AddMonoidAlgebra.single c (1 : R) := by
  classical
  have h1 : ∏ i ∈ t, yv R n i = ∏ i, (if i ∈ t then yv R n i else 1) := by
    rw [Finset.prod_ite_mem, univ_inter]
  have h2 := prod_pieces (R := R) (Spm t) (fun _ _ => (1 : R))
  simp only [prod_const_one] at h2
  rw [h1, ← h2]
  refine prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ t
  · rw [if_pos hi, Spm, if_pos hi, sum_pair (by norm_num), yv_eq]
  · rw [if_neg hi, Spm, if_neg hi, sum_singleton, Pi.single_zero]
    rfl

lemma esymm_yv {R : Type*} [CommRing R] {n : ℕ} (k : Fin n) :
    MvPolynomial.aeval (yv R n) (MvPolynomial.esymm (Fin n) R (k.val + 1)) =
      AddMonoidAlgebra.ofCoeff (fundOrbitSum R n k) := by
  classical
  rw [MvPolynomial.esymm, map_sum]
  simp_rw [map_prod, MvPolynomial.aeval_X, prod_yv_t]
  rw [← sum_biUnion]
  · rw [fos_eq, AddMonoidAlgebra.ofCoeff_sum]
    simp_rw [AddMonoidAlgebra.ofCoeff_single]
    congr 1
    ext μ
    rw [mem_biUnion, mem_Om]
    constructor
    · rintro ⟨t, ht, hμ⟩
      rw [mem_powersetCard] at ht
      have he := pi_Spm_eq t μ hμ
      rw [mem_pi_Spm] at hμ
      refine ⟨fun i => ?_, by rw [← he, ht.2]⟩
      by_cases hi : i ∈ t
      · rcases (hμ i).1 hi with h | h <;> simp [h]
      · simp [(hμ i).2 hi]
    · intro h
      refine ⟨univ.filter (fun i => μ i ≠ 0), ?_, ?_⟩
      · rw [mem_powersetCard]; exact ⟨subset_univ _, h.2⟩
      · rw [mem_pi_Spm]
        intro i
        simp only [mem_filter, mem_univ, true_and, not_not]
        refine ⟨fun hi => ?_, id⟩
        rcases h.1 i with h1 | h1 | h1
        · exact absurd h1 hi
        · exact Or.inl h1
        · exact Or.inr h1
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro μ h1 h2
    exact htt' ((pi_Spm_eq t μ h1).trans (pi_Spm_eq t' μ h2).symm)

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

lemma LL_ext {R : Type*} [CommRing R] {n : ℕ} (x y : LL R n)
    (h : ∀ μ, x.coeff μ = y.coeff μ) : x = y := by
  cases x; cases y; congr; ext μ; exact h μ

/-! ## Sign invariants -/

noncomputable def wv (R : Type*) [CommRing R] (m : ℕ) : AddMonoidAlgebra R ℤ :=
  AddMonoidAlgebra.single (m : ℤ) 1 + AddMonoidAlgebra.single (-(m : ℤ)) 1

lemma wv_rec (R : Type*) [CommRing R] (m : ℕ) :
    wv R (m + 2) = z1 R * wv R (m + 1) - wv R m := by
  rw [z1, wv, wv, wv, add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, one_mul]
  have e1 : (1 : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -((m : ℕ) : ℤ) := by push_cast; ring
  have e3 : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m : ℕ) : ℤ) := by push_cast; ring
  have e4 : (-1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  abel

noncomputable def Arange (R : Type*) [CommRing R] (n : ℕ) : Subalgebra R (LL R n) :=
  (MvPolynomial.aeval (R := R) (yv R n)).range

lemma yv_mem {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) : yv R n i ∈ Arange R n :=
  ⟨MvPolynomial.X i, by simp⟩

lemma psi_wv_mem {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (m : ℕ) :
    psi R n i (wv R m) ∈ Arange R n := by
  have key : ∀ m, psi R n i (wv R m) ∈ Arange R n ∧ psi R n i (wv R (m + 1)) ∈ Arange R n := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [wv, Nat.cast_zero, neg_zero, map_add, ← AddMonoidAlgebra.one_def, map_one]
        exact add_mem (one_mem _) (one_mem _)
      · have : wv R (0 + 1) = z1 R := by simp [wv, z1]
        rw [this]
        exact yv_mem i
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [wv_rec, map_sub, map_mul]
      exact sub_mem (mul_mem (yv_mem i) ih.2) ih.1
  exact (key m).1

noncomputable def ov (R : Type*) [CommRing R] (m : ℕ) : AddMonoidAlgebra R ℤ :=
  if m = 0 then 1 else wv R m

lemma ov_mem {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (m : ℕ) :
    psi R n i (ov R m) ∈ Arange R n := by
  rw [ov]; split_ifs
  · rw [map_one]; exact one_mem _
  · exact psi_wv_mem i m

lemma ov_coeff (R : Type*) [CommRing R] (m : ℕ) (s : ℤ) :
    (ov R m).coeff s = if s.natAbs = m then 1 else 0 := by
  classical
  rw [ov]
  split_ifs with h1 h2 h2
  · subst h1
    rw [Int.natAbs_eq_zero] at h2; subst h2
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · subst h1
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h; apply h2; rw [← h]; rfl
  · rw [wv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    rcases Int.natAbs_eq s with hs | hs
    · rw [if_pos (by rw [hs, h2]), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos (by rw [hs, h2]), zero_add]
  · rw [wv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply,
      if_neg (by omega), if_neg (by omega), add_zero]

lemma Oa_coeff {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → ℕ) (μ : Fin n → ℤ) :
    (∏ i, psi R n i (ov R (a i))).coeff μ = if (fun i => (μ i).natAbs) = a then 1 else 0 := by
  classical
  rw [prod_psi_coeff (fun i => ov R (a i)) μ]
  simp only [ov_coeff]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma weylAct_apply_act {R : Type*} [CommRing R] {n : ℕ} (w : SignedPerm n)
    (f : (Fin n → ℤ) →₀ R) (μ : Fin n → ℤ) : weylAct w f (weylActWeight w μ) = f μ := by
  show Finsupp.mapDomain (weylActWeight w) f (weylActWeight w μ) = f μ
  exact Finsupp.mapDomain_apply (wact_inj w) f μ

lemma sign_inv_mem {R : Type*} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R)
    (hf : IsWeylInvariant f) : (AddMonoidAlgebra.ofCoeff f : LL R n) ∈ Arange R n := by
  classical
  let absv : (Fin n → ℤ) → (Fin n → ℕ) := fun μ i => (μ i).natAbs
  have key : ∀ μ, f (fun i => ((absv μ i : ℕ) : ℤ)) = f μ := by
    intro μ
    let w : SignedPerm n := ⟨fun i => decide (μ i < 0), Equiv.refl _⟩
    have hw : weylActWeight w μ = fun i => ((absv μ i : ℕ) : ℤ) := by
      funext i
      rw [wact_apply]
      simp only [w, Equiv.refl_symm, Equiv.refl_apply, absv, Int.natCast_natAbs]
      split_ifs with h
      · simp at h; rw [abs_of_neg h]
      · simp at h; rw [abs_of_nonneg h]
    rw [← hw, ← weylAct_apply_act w f μ, hf w]
  have hrepr : (AddMonoidAlgebra.ofCoeff f : LL R n) =
      ∑ a ∈ f.support.image absv,
        f (fun i => ((a i : ℕ) : ℤ)) • ∏ i, psi R n i (ov R (a i)) := by
    apply LL_ext
    intro μ
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_smul_apply, Oa_coeff, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rw [key]
    · show f μ = 0
      by_contra hne
      exact h (mem_image_of_mem absv (Finsupp.mem_support_iff.2 hne))
  rw [hrepr]
  refine Subalgebra.sum_mem _ (fun a _ => Subalgebra.smul_mem _ ?_ _)
  exact Subalgebra.prod_mem _ (fun i _ => ov_mem i (a i))

/-! ## Permutations -/

def wperm {n : ℕ} (σ : Equiv.Perm (Fin n)) : SignedPerm n := ⟨fun _ => false, σ⟩

lemma wact_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (s : ℤ) :
    weylActWeight (wperm σ) (Pi.single i s) = Pi.single (σ i) s := by
  funext j
  rw [wact_apply]
  simp only [wperm, Bool.false_eq_true, if_false, Pi.single_apply, Equiv.symm_apply_eq]

lemma rho_yv {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rho R (wperm σ) (yv R n i) = yv R n (σ i) := by
  rw [yv_eq, map_add, rho_single, rho_single, wact_single, wact_single, yv_eq]

lemma rho_aeval {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Q : MvPolynomial (Fin n) R) :
    rho R (wperm σ) (MvPolynomial.aeval (yv R n) Q) =
      MvPolynomial.aeval (yv R n) (MvPolynomial.rename σ Q) := by
  have : (rho R (wperm σ)).comp (MvPolynomial.aeval (yv R n)) =
      (MvPolynomial.aeval (yv R n)).comp (MvPolynomial.rename σ) :=
    MvPolynomial.algHom_ext (fun i => by simp [rho_yv])
  exact DFunLike.congr_fun this Q

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

noncomputable def Mk (R : Type*) [CommRing R] (n : ℕ) (k : Fin n) : LL R n :=
  AddMonoidAlgebra.ofCoeff (fundOrbitSum R n k)

lemma fos_inv {R : Type*} [CommRing R] {n : ℕ} (k : Fin n) (w : SignedPerm n) :
    rho R w (Mk R n k) = Mk R n k := by
  classical
  have himg : (Om n k.val).image (weylActWeight w) = Om n k.val := by
    apply eq_of_subset_of_card_le
    · intro ν hν
      rw [mem_image] at hν
      obtain ⟨μ, hμ, rfl⟩ := hν
      rw [mem_Om] at hμ ⊢
      exact Qk_act w μ hμ
    · rw [card_image_of_injective _ (wact_inj w)]
  rw [Mk, fos_eq, AddMonoidAlgebra.ofCoeff_sum, map_sum]
  simp_rw [AddMonoidAlgebra.ofCoeff_single, rho_single]
  conv_rhs => rw [← himg]
  rw [sum_image (fun a _ b _ h => wact_inj w h)]

lemma fos_invariant {R : Type*} [CommRing R] {n : ℕ} (k : Fin n) :
    IsWeylInvariant (fundOrbitSum R n k) := by
  rw [inv_iff]; intro w; exact fos_inv k w

lemma aevalM_eq {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (Mk R n) P =
      MvPolynomial.aeval (yv R n)
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i.val + 1)) P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have : (Mk R n) = fun i : Fin n =>
      MvPolynomial.aeval (yv R n) (MvPolynomial.esymm (Fin n) R (i.val + 1)) := by
    funext k; rw [esymm_yv]; rfl
  rw [this]

lemma aevalM_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (MvPolynomial.aeval (R := R) (Mk R n)) := by
  intro P Q h
  rw [aevalM_eq, aevalM_eq] at h
  have h2 := aeval_yv_injective R n h
  rw [← MvPolynomial.esymmAlgHom_apply, ← MvPolynomial.esymmAlgHom_apply] at h2
  exact MvPolynomial.esymmAlgHom_injective (σ := Fin n) R (Fintype.card_fin n).ge
    (Subtype.ext h2)

lemma aevalM_inv {R : Type*} [CommRing R] {n : ℕ} (w : SignedPerm n)
    (P : MvPolynomial (Fin n) R) :
    rho R w (MvPolynomial.aeval (Mk R n) P) = MvPolynomial.aeval (Mk R n) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have : (fun i => rho R w (Mk R n i)) = Mk R n := funext (fun k => fos_inv k w)
  rw [this]

lemma inv_surj {R : Type*} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R)
    (hf : IsWeylInvariant f) :
    ∃ P : MvPolynomial (Fin n) R, MvPolynomial.aeval (Mk R n) P = AddMonoidAlgebra.ofCoeff f := by
  obtain ⟨Q, hQ⟩ := sign_inv_mem f hf
  have hQ' : MvPolynomial.aeval (yv R n) Q = AddMonoidAlgebra.ofCoeff f := hQ
  have hsym : Q ∈ MvPolynomial.symmetricSubalgebra (Fin n) R := by
    intro σ
    apply aeval_yv_injective R n
    rw [← rho_aeval, hQ', ← ofCoeff_weylAct, hf]
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) R
    (n := n) (le_of_eq (Fintype.card_fin n)) ⟨Q, hsym⟩
  refine ⟨P, ?_⟩
  rw [aevalM_eq, ← MvPolynomial.esymmAlgHom_apply, hP]
  exact hQ'

/-! ## Polynomial side -/

noncomputable def toMvHom (R : Type*) [CommRing R] (n : ℕ) :
    ((Fin n → ℕ) →₀ R) →+ MvPolynomial (Fin n) R :=
  Finsupp.liftAddHom (fun e => (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e)).toAddMonoidHom)

lemma toMv_apply {R : Type*} [CommRing R] {n : ℕ} (p : (Fin n → ℕ) →₀ R) :
    toMvHom R n p = p.sum (fun e a => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) a) := by
  rw [toMvHom, Finsupp.liftAddHom_apply]; rfl

lemma toMv_single {R : Type*} [CommRing R] {n : ℕ} (e : Fin n → ℕ) (a : R) :
    toMvHom R n (Finsupp.single e a) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) a := by
  rw [toMvHom, Finsupp.liftAddHom_apply_single]; rfl

lemma eqv_add {n : ℕ} (e₁ e₂ : Fin n → ℕ) :
    Finsupp.equivFunOnFinite.symm (e₁ + e₂) =
      Finsupp.equivFunOnFinite.symm e₁ + Finsupp.equivFunOnFinite.symm e₂ := by
  ext i; rfl

lemma toMv_mul {R : Type*} [CommRing R] {n : ℕ} (p q : (Fin n → ℕ) →₀ R) :
    toMvHom R n (polyMul p q) = toMvHom R n p * toMvHom R n q := by
  rw [polyMul, map_finsuppSum, toMv_apply, toMv_apply, Finsupp.sum_mul]
  refine Finsupp.sum_congr (fun e₁ _ => ?_)
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun e₂ _ => ?_)
  rw [toMv_single, MvPolynomial.monomial_mul, eqv_add]

lemma toMv_one {R : Type*} [CommRing R] {n : ℕ} : toMvHom R n (polyOne) = 1 := by
  rw [polyOne, toMv_single]
  have : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext i; rfl
  rw [this, MvPolynomial.monomial_zero', map_one]

lemma toMv_coeff {R : Type*} [CommRing R] {n : ℕ} (p : (Fin n → ℕ) →₀ R) (e : Fin n → ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm e) (toMvHom R n p) = p e := by
  classical
  rw [toMv_apply, Finsupp.sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

lemma toMv_injective (R : Type*) [CommRing R] (n : ℕ) : Function.Injective (toMvHom R n) := by
  intro p q h
  ext e
  rw [← toMv_coeff p e, ← toMv_coeff q e, h]

lemma toMv_surjective (R : Type*) [CommRing R] (n : ℕ) : Function.Surjective (toMvHom R n) := by
  intro P
  refine ⟨∑ d ∈ P.support, Finsupp.single (⇑d) (MvPolynomial.coeff d P), ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [toMv_single, Finsupp.equivFunOnFinite_symm_coe]

lemma foldl_eq {R : Type*} [CommRing R] {n : ℕ} (e : Fin n → ℕ) (l : List (Fin n))
    (acc : (Fin n → ℤ) →₀ R) :
    (AddMonoidAlgebra.ofCoeff (l.foldl
        (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e k))) acc) : LL R n) =
      AddMonoidAlgebra.ofCoeff acc * (l.map (fun k => Mk R n k ^ e k)).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons k l ih =>
    rw [List.foldl_cons, ih, ofCoeff_laurentMul, ofCoeff_laurentPow, List.map_cons,
      List.prod_cons, mul_assoc]
    rfl

lemma evalFund_eq {R : Type*} [CommRing R] {n : ℕ} (p : (Fin n → ℕ) →₀ R) :
    (AddMonoidAlgebra.ofCoeff (evalFund p) : LL R n) =
      MvPolynomial.aeval (Mk R n) (toMvHom R n p) := by
  rw [evalFund, AddMonoidAlgebra.ofCoeff_finsuppSum, toMv_apply, map_finsuppSum]
  refine Finsupp.sum_congr (fun e _ => ?_)
  rw [ofCoeff_laurentMul, foldl_eq, ofCoeff_laurentOne, one_mul, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Fin.prod_univ_def]
  rfl

lemma part2 (R : Type*) [CommRing R] (n : ℕ) (_hn : 1 ≤ n) :
      (∀ k : Fin n,
        IsWeylInvariant (fundOrbitSum R n k) ∧
        (∀ μ : Fin n → ℤ, (∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 1) ∧
        (∀ μ : Fin n → ℤ, (¬ ∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 0)) ∧
      evalFund (R := R) (n := n) polyOne = laurentOne ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (p + q) = evalFund p + evalFund q) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (polyMul p q) = laurentMul (evalFund p) (evalFund q)) ∧
      (∀ p : (Fin n → ℕ) →₀ R, IsWeylInvariant (evalFund (R := R) (n := n) p)) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) p = evalFund q → p = q) ∧
      (∀ f : (Fin n → ℤ) →₀ R, IsWeylInvariant f →
        ∃ p : (Fin n → ℕ) →₀ R, evalFund p = f) := by
  refine ⟨fun k => ⟨fos_invariant k, fun μ hμ => ?_, fun μ hμ => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fos_apply, if_pos ((mem_Om _ _ _).2 ((orbit_iff n k μ).1 hμ))]
  · rw [fos_apply, if_neg (fun h => hμ ((orbit_iff n k μ).2 ((mem_Om _ _ _).1 h)))]
  · apply ofCoeff_inj
    rw [evalFund_eq, toMv_one, map_one, ofCoeff_laurentOne]
  · intro p q
    apply ofCoeff_inj
    rw [evalFund_eq, map_add, map_add, AddMonoidAlgebra.ofCoeff_add, evalFund_eq, evalFund_eq]
  · intro p q
    apply ofCoeff_inj
    rw [evalFund_eq, toMv_mul, map_mul, ofCoeff_laurentMul, evalFund_eq, evalFund_eq]
  · intro p
    rw [inv_iff]
    intro w
    rw [evalFund_eq, aevalM_inv]
  · intro p q h
    have h2 := congrArg (fun x => (AddMonoidAlgebra.ofCoeff x : LL R n)) h
    simp only [evalFund_eq] at h2
    exact toMv_injective R n (aevalM_injective R n h2)
  · intro f hf
    obtain ⟨P, hP⟩ := inv_surj f hf
    obtain ⟨p, rfl⟩ := toMv_surjective R n P
    exact ⟨p, ofCoeff_inj (by rw [evalFund_eq, hP])⟩

end OMA.S_mo_440976.Pf

namespace OMA.S_mo_440976.Pf
open OMA.S_mo_440976

lemma mul_supp {R : Type*} [CommRing R] {n : ℕ} (f g : (Fin n → ℤ) →₀ R) (μ : Fin n → ℤ)
    (h : laurentMul f g μ ≠ 0) : ∃ a b, f a ≠ 0 ∧ g b ≠ 0 ∧ a + b = μ := by
  classical
  by_contra hc
  push Not at hc
  apply h
  rw [laurentMul, Finsupp.sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a ha
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro b hb
  rw [Finsupp.single_apply, if_neg]
  exact hc a b (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb)

def IsOddSupp {R : Type*} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R) : Prop :=
  ∀ μ : Fin n → ℤ, f μ ≠ 0 → ¬ 2 ∣ (∑ i : Fin n, μ i)

lemma odd_mul_even {R : Type*} [CommRing R] {n : ℕ} (f g : (Fin n → ℤ) →₀ R)
    (hf : IsOddSupp f) (hg : IsOddSupp g) : InEvenSublattice (laurentMul f g) := by
  intro μ hμ
  obtain ⟨a, b, ha, hb, rfl⟩ := mul_supp f g μ hμ
  have h1 := hf a ha
  have h2 := hg b hb
  simp only [Pi.add_apply, sum_add_distrib]
  omega

lemma parity_Qk {n k : ℕ} (μ : Fin n → ℤ) (h : Qk n k μ) :
    2 ∣ (∑ i : Fin n, μ i) - ((k + 1 : ℕ) : ℤ) := by
  classical
  rw [← h.2, Finset.card_filter, Nat.cast_sum, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rcases h.1 i with h1 | h1 | h1 <;> rw [h1] <;> norm_num

lemma fos_odd (K : Type*) [CommRing K] (k : Fin 3) (hk : k.val = 0 ∨ k.val = 2) :
    IsOddSupp (fundOrbitSum K 3 k) := by
  intro μ hμ
  rw [fos_apply] at hμ
  split_ifs at hμ with hm
  · have := parity_Qk μ ((mem_Om _ _ _).1 hm)
    rcases hk with hk | hk <;> rw [hk] at this <;> push_cast at this <;> omega
  · exact absurd rfl hμ

lemma inv_mul {R : Type*} [CommRing R] {n : ℕ} (f g : (Fin n → ℤ) →₀ R)
    (hf : IsWeylInvariant f) (hg : IsWeylInvariant g) : IsWeylInvariant (laurentMul f g) := by
  rw [inv_iff] at *
  intro w
  rw [ofCoeff_laurentMul, map_mul, hf w, hg w]

lemma unit_right {K : Type*} [Field K] (B B' : MvPolynomial (Fin 3) K) (h : B * B' = 1)
    (b : (Fin 3 → ℤ) →₀ K) (hb : MvPolynomial.aeval (Mk K 3) B = AddMonoidAlgebra.ofCoeff b) :
    ∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne := by
  refine ⟨(MvPolynomial.aeval (Mk K 3) B').coeff, ofCoeff_inj ?_⟩
  rw [ofCoeff_laurentMul, ← hb, AddMonoidAlgebra.ofCoeff_coeff, ← map_mul, h, map_one,
    ofCoeff_laurentOne]

lemma fw0_val (K : Type*) [Field K] : fundOrbitSum K 3 0 (fundWeight 3 0) = 1 := by
  refine ((part2 K 3 (by norm_num)).1 0).2.1 (fundWeight 3 0) ⟨⟨fun _ => false, Equiv.refl _⟩, ?_⟩
  funext i
  rw [wact_apply]
  simp

lemma fw0_sum : ∑ i : Fin 3, fundWeight 3 0 i = 1 := by
  simp [fundWeight, Fin.sum_univ_three]

lemma odd_contra {K : Type*} [Field K] (a : (Fin 3 → ℤ) →₀ K) (ha : InEvenSublattice a)
    (A' A'' : MvPolynomial (Fin 3) K)
    (hA : MvPolynomial.aeval (Mk K 3) (MvPolynomial.X 0 * A') = AddMonoidAlgebra.ofCoeff a)
    (hu : A' * A'' = 1) : False := by
  have hunit : IsUnit A'' := ⟨⟨A'', A', by rw [mul_comm]; exact hu, hu⟩, rfl⟩
  obtain ⟨r, _, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hunit
  have h1 : (AddMonoidAlgebra.ofCoeff a : LL K 3) * algebraMap K (LL K 3) r = Mk K 3 0 := by
    rw [← hA, ← MvPolynomial.aeval_C (Mk K 3) r, ← map_mul, mul_assoc, hu, mul_one,
      MvPolynomial.aeval_X]
  rw [mul_comm, ← Algebra.smul_def] at h1
  have h2 := congrArg (fun x : LL K 3 => x.coeff (fundWeight 3 0)) h1
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h2
  have h4 : (Mk K 3 0).coeff (fundWeight 3 0) = 1 := fw0_val K
  rw [h4] at h2
  have h3 : a (fundWeight 3 0) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
  have := ha _ h3
  rw [fw0_sum] at this
  omega

lemma aevalX (K : Type*) [Field K] (k : Fin 3) :
    MvPolynomial.aeval (Mk K 3) (MvPolynomial.X k : MvPolynomial (Fin 3) K) =
      AddMonoidAlgebra.ofCoeff (fundOrbitSum K 3 k) := by
  rw [MvPolynomial.aeval_X]; rfl

lemma part3 (K : Type*) [Field K] :
      let u := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨0, by omega⟩)
      let v := laurentMul (fundOrbitSum K 3 ⟨2, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      let w := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      IsWeylInvariant u ∧ InEvenSublattice u ∧
      IsWeylInvariant v ∧ InEvenSublattice v ∧
      IsWeylInvariant w ∧ InEvenSublattice w ∧
      laurentMul w w = laurentMul u v ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = u) ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = v) ∧
      (∀ a b : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant a → InEvenSublattice a →
        IsWeylInvariant b → InEvenSublattice b →
        laurentMul a b = w →
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul a c = laurentOne) ∨
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne)) := by
  intro u v w
  have i0 := fos_invariant (R := K) (0 : Fin 3)
  have i2 := fos_invariant (R := K) (2 : Fin 3)
  have o0 := fos_odd K 0 (Or.inl rfl)
  have o2 := fos_odd K 2 (Or.inr rfl)
  have hX0 := aevalX K 0
  have hX2 := aevalX K 2
  have p0 : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) := MvPolynomial.X_prime
  have p2 : Prime (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) := MvPolynomial.X_prime
  have n0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ≠ 0 := p0.ne_zero
  have n2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ≠ 0 := p2.ne_zero
  refine ⟨inv_mul _ _ i0 i0, odd_mul_even _ _ o0 o0, inv_mul _ _ i2 i2, odd_mul_even _ _ o2 o2,
    inv_mul _ _ i0 i2, odd_mul_even _ _ o0 o2, ?_, ?_, ?_, ?_⟩
  · apply ofCoeff_inj
    simp only [u, v, w, ofCoeff_laurentMul]
    ring
  · rintro ⟨g, hg, _, hwg⟩
    obtain ⟨P, hP⟩ := inv_surj g hg
    have h1 : MvPolynomial.X 0 * MvPolynomial.X 2 * P =
        (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 3) K) := by
      apply aevalM_injective K 3
      rw [map_mul, map_mul, map_mul, hP, hX0, hX2, ← ofCoeff_laurentMul, ← ofCoeff_laurentMul,
        ← ofCoeff_laurentMul]
      exact congrArg _ hwg
    have h2 : MvPolynomial.X 2 * P = (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) :=
      mul_left_cancel₀ n0 (by rw [← mul_assoc, h1])
    have h3 := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 2 then (0 : K) else 1)) h2
    simp at h3
  · rintro ⟨g, hg, _, hwg⟩
    obtain ⟨P, hP⟩ := inv_surj g hg
    have h1 : MvPolynomial.X 0 * MvPolynomial.X 2 * P =
        (MvPolynomial.X 2 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) := by
      apply aevalM_injective K 3
      rw [map_mul, map_mul, map_mul, hP, hX0, hX2, ← ofCoeff_laurentMul, ← ofCoeff_laurentMul,
        ← ofCoeff_laurentMul]
      exact congrArg _ hwg
    have h2 : MvPolynomial.X 0 * P = (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) :=
      mul_left_cancel₀ n2 (by linear_combination h1)
    have h3 := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (0 : K) else 1)) h2
    simp at h3
  · intro a b ha hae hb hbe hab
    obtain ⟨A, hA⟩ := inv_surj a ha
    obtain ⟨B, hB⟩ := inv_surj b hb
    have hAB : A * B = MvPolynomial.X 0 * MvPolynomial.X 2 := by
      apply aevalM_injective K 3
      rw [map_mul, map_mul, hA, hB, hX0, hX2, ← ofCoeff_laurentMul, ← ofCoeff_laurentMul]
      exact congrArg _ hab
    have hd0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ∣ A * B := ⟨MvPolynomial.X 2, hAB⟩
    rcases p0.dvd_or_dvd hd0 with ⟨A', rfl⟩ | ⟨B', rfl⟩
    · have h1 : A' * B = MvPolynomial.X 2 := mul_left_cancel₀ n0 (by linear_combination hAB)
      have hd2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ∣ A' * B := ⟨1, by rw [h1, mul_one]⟩
      rcases p2.dvd_or_dvd hd2 with ⟨A'', rfl⟩ | ⟨B', rfl⟩
      · have h2 : B * A'' = 1 := mul_left_cancel₀ n2 (by linear_combination h1)
        exact Or.inr (unit_right B A'' h2 b hB)
      · have h2 : A' * B' = 1 := mul_left_cancel₀ n2 (by linear_combination h1)
        exact (odd_contra a hae A' B' hA h2).elim
    · have h1 : A * B' = MvPolynomial.X 2 := mul_left_cancel₀ n0 (by linear_combination hAB)
      have hd2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ∣ A * B' := ⟨1, by rw [h1, mul_one]⟩
      rcases p2.dvd_or_dvd hd2 with ⟨A', rfl⟩ | ⟨B'', rfl⟩
      · have h2 : B' * A' = 1 := mul_left_cancel₀ n2 (by linear_combination h1)
        exact (odd_contra b hbe B' A' hB h2).elim
      · have h2 : A * B'' = 1 := mul_left_cancel₀ n2 (by linear_combination h1)
        exact Or.inl (unit_right A B'' h2 a hA)

theorem sol : (∀ (n : ℕ), 1 ≤ n →
      (∀ v : Fin n → ℤ, IsHalfIntegralWeight n (IsRootBC n) v ↔ ∀ i, 2 ∣ v i) ∧
      IsHalfIntegralWeight n (IsRootB n) (fun _ => 1) ∧
      ¬ IsHalfIntegralWeight n (IsRootBC n) (fun _ => 1)) ∧
    (∀ (R : Type u) [CommRing R] (n : ℕ), 1 ≤ n →
      (∀ k : Fin n,
        IsWeylInvariant (fundOrbitSum R n k) ∧
        (∀ μ : Fin n → ℤ, (∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 1) ∧
        (∀ μ : Fin n → ℤ, (¬ ∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 0)) ∧
      evalFund (R := R) (n := n) polyOne = laurentOne ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (p + q) = evalFund p + evalFund q) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (polyMul p q) = laurentMul (evalFund p) (evalFund q)) ∧
      (∀ p : (Fin n → ℕ) →₀ R, IsWeylInvariant (evalFund (R := R) (n := n) p)) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) p = evalFund q → p = q) ∧
      (∀ f : (Fin n → ℤ) →₀ R, IsWeylInvariant f →
        ∃ p : (Fin n → ℕ) →₀ R, evalFund p = f)) ∧
    (∀ (K : Type u) [Field K],
      let u := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨0, by omega⟩)
      let v := laurentMul (fundOrbitSum K 3 ⟨2, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      let w := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      IsWeylInvariant u ∧ InEvenSublattice u ∧
      IsWeylInvariant v ∧ InEvenSublattice v ∧
      IsWeylInvariant w ∧ InEvenSublattice w ∧
      laurentMul w w = laurentMul u v ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = u) ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = v) ∧
      (∀ a b : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant a → InEvenSublattice a →
        IsWeylInvariant b → InEvenSublattice b →
        laurentMul a b = w →
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul a c = laurentOne) ∨
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne))) :=
  ⟨part1, fun R _ n hn => part2 R n hn, fun K _ => part3 K⟩

end OMA.S_mo_440976.Pf

theorem OMA.solution : type_of% @OMA.S_mo_440976.main := OMA.S_mo_440976.Pf.sol
