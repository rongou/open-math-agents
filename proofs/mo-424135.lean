import OMAStatements.S_mo_424135
import Mathlib

namespace OMA.P424135
open OMA.S_mo_424135 Polynomial

section Poly
variable {K : Type} [Field K]

noncomputable def toP : S_mo_424135.Poly K → K[X]
  | [] => 0
  | a :: p => C a + X * toP p

lemma coeff_toP : ∀ (p : S_mo_424135.Poly K) (i : ℕ), (toP p).coeff i = polyCoeff p i
  | [], i => by simp [toP, polyCoeff]
  | a :: p, 0 => by simp [toP, polyCoeff]
  | a :: p, i+1 => by simp [toP, polyCoeff, coeff_toP p i, coeff_C]

lemma toP_add : ∀ p q : S_mo_424135.Poly K, toP (polyAdd p q) = toP p + toP q
  | [], q => by simp [polyAdd, toP]
  | a :: p, [] => by simp [polyAdd, toP]
  | a :: p, b :: q => by simp [polyAdd, toP, toP_add p q]; ring

lemma toP_smul (c : K) : ∀ p : S_mo_424135.Poly K, toP (polySmul c p) = C c * toP p
  | [] => by simp [polySmul, toP]
  | a :: p => by simp [polySmul, toP, toP_smul c p]; ring

lemma toP_mul : ∀ p q : S_mo_424135.Poly K, toP (polyMul p q) = toP p * toP q
  | [], q => by simp [polyMul, toP]
  | a :: p, q => by
      simp only [polyMul, toP_add, toP_smul, toP, toP_mul p q, map_zero]; ring

lemma eval_toP : ∀ (p : S_mo_424135.Poly K) (x : K), polyEval p x = (toP p).eval x
  | [], x => by simp [polyEval, toP]
  | a :: p, x => by simp [polyEval, toP, eval_toP p x]

lemma toP_surj (q : K[X]) : ∃ p : S_mo_424135.Poly K, toP p = q := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨[a], by simp [toP]⟩
  | add p q hp hq =>
      obtain ⟨p1, h1⟩ := hp
      obtain ⟨q1, h2⟩ := hq
      exact ⟨polyAdd p1 q1, by rw [toP_add, h1, h2]⟩
  | monomial n a h =>
      obtain ⟨p1, h1⟩ := h
      exact ⟨0 :: p1, by simp only [toP, h1, map_zero, zero_add]; ring⟩

lemma finSum_eq : ∀ {n : ℕ} (f : Fin n → K), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, finSum_eq, Fin.sum_univ_succ]

lemma altSign_eq : ∀ r : ℕ, (altSign r : K) = (-1) ^ r
  | 0 => by simp [altSign]
  | r + 1 => by rw [altSign, altSign_eq r, pow_succ]; ring

lemma pas_sum : ∀ (P : S_mo_424135.Poly K) {d : ℕ} (c : Fin d → K) (t : Fin d → ℕ → K),
    polyApplySeq P (fun k => ∑ s, c s * t s k) = ∑ s, c s * polyApplySeq P (t s)
  | [], d, c, t => by simp [polyApplySeq]
  | a :: P, d, c, t => by
      simp only [polyApplySeq]
      rw [pas_sum P c (fun s k => t s (k + 1)), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring

lemma part1a (n : Nat) (w : Fin n → K) (hw : ∀ i j : Fin n, i ≠ j → w i ≠ w j) (r : Fin n) :
    ∃ P : S_mo_424135.Poly K, polyEval P (w r) = 1 ∧ ∀ s : Fin n, s ≠ r → polyEval P (w s) = 0 := by
  obtain ⟨P, hP⟩ := toP_surj (Lagrange.basis Finset.univ w r)
  have hinj : Set.InjOn w (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    by_contra h
    exact hw i j h hij
  refine ⟨P, ?_, ?_⟩
  · rw [eval_toP, hP]; exact Lagrange.eval_basis_self hinj (Finset.mem_univ r)
  · intro s hs
    rw [eval_toP, hP]; exact Lagrange.eval_basis_of_ne (Ne.symm hs) (Finset.mem_univ s)

lemma part1b (d : Nat) (P : Fin d → S_mo_424135.Poly K) (tr1 tr2 : Fin d → Nat → K)
    (h1 : ∀ r s : Fin d, polyApplySeq (P r) (tr1 s) = if s = r then tr1 r 0 else 0)
    (h2 : ∀ r s : Fin d, polyApplySeq (P r) (tr2 s) = if s = r then tr2 r 0 else 0)
    (h3 : ∀ k : Nat, finSum (fun s : Fin d => altSign s.1 * tr1 s k) =
                    finSum (fun s : Fin d => altSign s.1 * tr2 s k))
    (r : Fin d) : tr1 r 0 = tr2 r 0 := by
  have hS : (fun k => ∑ s : Fin d, (altSign s.1 : K) * tr1 s k) =
      (fun k => ∑ s : Fin d, (altSign s.1 : K) * tr2 s k) := by
    funext k; have := h3 k; rwa [finSum_eq, finSum_eq] at this
  have e := congrArg (polyApplySeq (P r)) hS
  rw [pas_sum, pas_sum] at e
  simp only [h1, h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  have hne : (altSign r.1 : K) ≠ 0 := by
    rw [altSign_eq]; exact pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hne e

end Poly

lemma part2 (C D : RigidMonoidalCat) (F : RigidMonoidalFunctor C D) {X : C.Obj}
    (f : C.Hom X X) :
    D.comp F.unitIsoInv (D.comp (F.map (catTrace C f)) F.unitIso) = catTrace D (F.map f) := by
  unfold catTrace
  rw [F.map_comp, F.map_comp]
  rw [F.comp_assoc, F.comp_assoc, F.coev_compat]
  rw [← F.comp_assoc (F.map (C.tensorHom f (C.id (C.dual X)))), F.tensorIso_natural, F.map_id]
  rw [F.comp_assoc (F.tensorIso X (C.dual X))]
  rw [← F.comp_assoc (F.map (C.ev X)) (F.tensorIso X (C.dual X))]
  rw [← F.comp_assoc F.unitIsoInv]
  rw [F.ev_compat]
  rw [F.comp_assoc (D.ev _)]
  rw [← F.comp_assoc (D.tensorHom (D.id (F.obj X)) (F.dualIsoInv X))
    (D.tensorHom (F.map f) (D.id _))]
  rw [F.tensor_comp_id, F.id_comp]
  rw [← F.comp_assoc (D.tensorHom (F.map f) (F.dualIsoInv X))]
  rw [F.tensor_id_comp, F.dual_inv_right]

section Sym
variable {K : Type} [Field K]

lemma esymm_cons (a : K) (s : Multiset K) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

lemma elemSym_eq : ∀ {n : ℕ} (k : ℕ) (x : Fin n → K),
    elemSym k x = (Finset.univ.val.map x).esymm k
  | 0, 0, x => by simp [elemSym, Multiset.esymm, Multiset.powersetCard_zero_left]
  | 0, k + 1, x => by
      show (0 : K) = _
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]; simp
  | n + 1, 0, x => by simp [elemSym, Multiset.esymm, Multiset.powersetCard_zero_left]
  | n + 1, k + 1, x => by
      rw [elemSym, elemSym_eq (k + 1), elemSym_eq k, Fin.univ_val_map, Fin.univ_val_map,
        List.ofFn_succ, ← Multiset.cons_coe, esymm_cons]

lemma powSum_eq : ∀ {n : ℕ} (j : ℕ) (x : Fin n → K), powSum j x = ∑ i, x i ^ j
  | 0, j, x => by simp [powSum]
  | n + 1, j, x => by rw [powSum, powSum_eq j, Fin.sum_univ_succ]

lemma newton (n k : Nat) (x : Fin n → K) : (k : K) * elemSym k x = newtonSum k x := by
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  rw [elemSym_eq, h, newtonSum, finSum_eq]
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i < k then (-1 : K) ^ i * (Finset.univ.val.map x).esymm i * ∑ l, x l ^ j
      else 0) k]
  rw [Finset.sum_range_succ, if_neg (lt_irrefl k), add_zero]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi))]
  rw [← Finset.sum_range_reflect, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := j.2
  rw [altSign_eq, elemSym_eq, powSum_eq]
  obtain ⟨m, hm⟩ : ∃ m, k = j.1 + 1 + m := ⟨k - (j.1 + 1), by omega⟩
  have e1 : k - 1 - j.1 = m := by omega
  have e2 : k - (k - 1 - j.1) = j.1 + 1 := by omega
  have e3 : k - (j.1 + 1) = m := by omega
  rw [e2, e1, e3, show k + 1 = j.1 + 1 + m + 1 by omega]
  have : ((-1 : K) ^ (j.1 + 1 + m + 1) * (-1) ^ m) = (-1) ^ j.1 := by
    rw [← pow_add, show j.1 + 1 + m + 1 + m = j.1 + 2 * (m + 1) by ring, pow_add, pow_mul]
    simp
  rw [← this]; ring

lemma elemSym_zero : ∀ {n : ℕ} (x : Fin n → K), elemSym 0 x = 1
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma elemSym_big {n : ℕ} (k : ℕ) (hk : n < k) (x : Fin n → K) : elemSym k x = 0 := by
  rw [elemSym_eq, Multiset.esymm, Multiset.powersetCard_eq_empty]
  · simp
  · simpa using hk

lemma toP_charPoly : ∀ {n : ℕ} (x : Fin n → K),
    toP (charPolyOfRoots x) = ((Finset.univ.val.map x).map fun t => X - C t).prod
  | 0, x => by simp [charPolyOfRoots, toP]
  | n + 1, x => by
      rw [charPolyOfRoots, toP_mul, toP_charPoly, Fin.univ_val_map, Fin.univ_val_map,
        List.ofFn_succ, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]
      simp only [toP, map_neg, map_one, mul_zero, add_zero, mul_one]; ring

lemma part3b (hK : CharZeroField K) (n : Nat) (lam mu : Fin n → K)
    (h : ∀ j : Nat, 1 ≤ j → j ≤ n → powSum j lam = powSum j mu) :
    (∀ k : Nat, elemSym k lam = elemSym k mu) ∧
      polyEquiv (charPolyOfRoots lam) (charPolyOfRoots mu) := by
  have hE : ∀ k : Nat, elemSym k lam = elemSym k mu := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [elemSym_zero, elemSym_zero]
      by_cases hkn : n < k
      · rw [elemSym_big k hkn, elemSym_big k hkn]
      simp only [not_lt] at hkn
      have e1 := newton n k lam
      have e2 := newton n k mu
      have heq : newtonSum k lam = newtonSum k mu := by
        unfold newtonSum
        rw [finSum_eq, finSum_eq]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [ih (k - (j.1 + 1)) (by omega), h (j.1 + 1) (by omega) (by omega)]
      have hk0 : (k : K) ≠ 0 := hK k (by omega)
      exact mul_left_cancel₀ hk0 (by rw [e1, e2, heq])
  refine ⟨hE, ?_⟩
  intro i
  rw [← coeff_toP, ← coeff_toP, toP_charPoly, toP_charPoly]
  by_cases hi : i ≤ n
  · rw [Multiset.prod_X_sub_C_coeff _ (by simpa using hi),
      Multiset.prod_X_sub_C_coeff _ (by simpa using hi)]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [← elemSym_eq, ← elemSym_eq, hE]
  · simp only [not_le] at hi
    rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;>
      rw [natDegree_multiset_prod_X_sub_C_eq_card] <;> simpa using hi

end Sym

section Rep

lemma listSum_eq {K : Type} [Field K] : ∀ l : List K, listSum l = l.sum
  | [] => rfl
  | a :: l => by rw [listSum, listSum_eq l, List.sum_cons]

lemma listSum_vec {K : Type} [Field K] {d : ℕ} {G : Type} (l : List G) (F : G → Fin d → K)
    (i : Fin d) : listSum (l.map fun g => F g i) = (l.map F).sum i := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listSum, ih]

variable {G K : Type} [DecidableEq G] [Field K] (gG : FiniteGroup G)

lemma listsum_lin {t : ℕ} (l : List G) (F : Fin t → G → K) :
    (l.map fun g => ∑ j, F j g).sum = ∑ j, (l.map (F j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

lemma act_sum {d : ℕ} (ρ : LinRep G gG K d) (h : G) :
    ∀ l : List (Fin d → K), ρ.act h l.sum = (l.map (ρ.act h)).sum
  | [] => by simp only [List.sum_nil, List.map_nil]; exact ρ.act_zero h
  | a :: l => by
      rw [List.sum_cons, List.map_cons, List.sum_cons, ← act_sum ρ h l]
      have := ρ.act_add h a l.sum
      exact this

lemma len_pos : 0 < gG.elems.length := List.length_pos_of_mem (gG.mem_elems gG.one)

lemma sum_reindex {M : Type} [AddCommMonoid M] (σ : G → G) (τ : G → G)
    (h1 : ∀ g, τ (σ g) = g) (h2 : ∀ g, σ (τ g) = g) (F : G → M) :
    (gG.elems.map F).sum = (gG.elems.map (fun g => F (σ g))).sum := by
  have hp : (gG.elems.map σ).Perm gG.elems := by
    refine (List.perm_ext_iff_of_nodup
      (gG.nodup_elems.map (fun a b hab => by rw [← h1 a, hab, h1 b])) gG.nodup_elems).2 ?_
    intro a; simp only [List.mem_map]
    exact ⟨fun _ => gG.mem_elems a, fun _ => ⟨τ a, gG.mem_elems _, h2 a⟩⟩
  rw [← (hp.map F).sum_eq, List.map_map]
  rfl

lemma part4 (hK : CharZeroField K) :
    (∀ (d : Nat) (ρ : LinRep G gG K d) (W : (Fin d → K) → Prop)
        (π : (Fin d → K) → (Fin d → K)),
        (∀ v, W v → ∀ g, W (ρ.act g v)) →
        (∀ v, W v → π v = v) →
        (∀ v, W (π v)) →
        (∀ v, W v → maschkeAvg ρ π v = v) ∧
        (∀ h v, maschkeAvg ρ π (ρ.act h v) = ρ.act h (maschkeAvg ρ π v))) ∧
      (∀ (t : Nat) (irred : Fin t → G → K) (a b : Fin t → Nat) (χV χW : G → K),
        (∀ i j : Fin t, charInner gG (irred i) (irred j) =
          if i = j then (gG.elems.length : K) else 0) →
        (∀ g : G, χV g = finSum (fun i : Fin t => (a i : K) * irred i g)) →
        (∀ g : G, χW g = finSum (fun i : Fin t => (b i : K) * irred i g)) →
        (∀ g : G, χV g = χW g) →
        ∀ i : Fin t, a i = b i) := by
  have hL : (gG.elems.length : K) ≠ 0 := hK _ (len_pos gG).ne'
  have inv_mul_mul : ∀ h g, gG.mul (gG.inv (gG.mul h g)) h = gG.inv g := by
    intro h g
    calc gG.mul (gG.inv (gG.mul h g)) h
        = gG.mul (gG.mul (gG.inv (gG.mul h g)) h) (gG.mul g (gG.inv g)) := by
          rw [gG.mul_inv_cancel, gG.mul_one]
      _ = gG.mul (gG.mul (gG.inv (gG.mul h g)) (gG.mul h g)) (gG.inv g) := by
          simp only [gG.mul_assoc]
      _ = gG.inv g := by rw [gG.inv_mul_cancel, gG.one_mul]
  refine ⟨?_, ?_⟩
  · intro d ρ W π hW hπ _
    refine ⟨?_, ?_⟩
    · intro v hv
      funext i
      unfold maschkeAvg
      have : ∀ g, ρ.act g (π (ρ.act (gG.inv g) v)) i = v i := by
        intro g
        rw [hπ _ (hW v hv _), ← ρ.act_mul, gG.mul_inv_cancel, ρ.act_one]
      simp only [this, listSum_eq, List.map_const', List.sum_replicate, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]
    · intro h v
      have hm : ∀ u, maschkeAvg ρ π u = fun i => (gG.elems.length : K)⁻¹ *
          (gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) u)))).sum i := by
        intro u; funext i; unfold maschkeAvg; rw [listSum_vec]
      rw [hm, hm, ρ.act_smul]
      funext i
      congr 2
      rw [act_sum, List.map_map]
      rw [sum_reindex gG (gG.mul h) (gG.mul (gG.inv h))
        (fun g => by rw [← gG.mul_assoc, gG.inv_mul_cancel, gG.one_mul])
        (fun g => by rw [← gG.mul_assoc, gG.mul_inv_cancel, gG.one_mul])]
      have hf : (fun g => ρ.act (gG.mul h g) (π (ρ.act (gG.inv (gG.mul h g)) (ρ.act h v)))) =
          (ρ.act h ∘ fun g => ρ.act g (π (ρ.act (gG.inv g) v))) := by
        funext g
        simp only [Function.comp_apply]
        rw [← ρ.act_mul (gG.inv (gG.mul h g)) h v, inv_mul_mul, ← ρ.act_mul h g]
      rw [hf]
  · intro t irred a b χV χW horth hV hW hVW i
    have lin : ∀ (c : Fin t → K) (χ : G → K), (∀ g, χ g = finSum (fun j => c j * irred j g)) →
        charInner gG χ (irred i) = c i * (gG.elems.length : K) := by
      intro c χ hχ
      have : charInner gG χ (irred i) = ∑ j, c j * charInner gG (irred j) (irred i) := by
        unfold charInner
        simp only [listSum_eq, hχ, finSum_eq]
        rw [show (fun g => (∑ j, c j * irred j g) * irred i (gG.inv g)) =
            (fun g => ∑ j, c j * (irred j g * irred i (gG.inv g))) from
          funext fun g => by rw [Finset.sum_mul]; simp only [mul_assoc]]
        rw [listsum_lin]
        simp only [List.sum_map_mul_left]
      rw [this]
      simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e : charInner gG χV (irred i) = charInner gG χW (irred i) := by
      unfold charInner; simp only [hVW]
    rw [lin (fun j => (a j : K)) χV hV, lin (fun j => (b j : K)) χW hW] at e
    have hab := mul_right_cancel₀ hL e
    have : CharZero K := charZero_of_inj_zero (fun n hn => by
      by_contra h; exact hK n h hn)
    exact_mod_cast hab

end Rep

end OMA.P424135

open OMA.P424135 in
/-- Lagrange interpolation, linearity, Newton identities (Mathlib), Maschke averaging and
orthogonality of characters, all transported to the list-based definitions. -/
theorem OMA.solution : type_of% @OMA.S_mo_424135.main := by
  refine ⟨fun K _ => ⟨part1a, part1b⟩, fun C D F X f => part2 C D F f,
    fun K _ => ⟨fun n k x => newton n k x, fun hK n lam mu h => part3b hK n lam mu h⟩,
    fun G K _ _ gG hK => part4 gG hK⟩
