import OMAStatements.S_mo_209818

open OMA.S_mo_209818 Polynomial

namespace OMA.P_mo_209818

lemma frame {K : Type} [Field K] (p : K[X]) (Z : Finset K)
    (hp : p ≠ 0) (h : ∀ x ∈ Z, p.eval x = 0) : Z.card ≤ p.natDegree :=
  Polynomial.card_le_degree_of_subset_roots fun x hx => (Polynomial.mem_roots hp).2 (h x hx)

lemma repr_eq {K : Type} [Field K] {E : K[X]} (hm : E.Monic) (z : AdjoinRoot E) :
    representative E z = AdjoinRoot.modByMonicHom hm z := by
  unfold representative
  rw [← AdjoinRoot.modByMonicHom_mk hm, Classical.choose_spec (AdjoinRoot.mk_surjective z)]

lemma decode : Decoder := by
  classical
  intro K I _ _ E _ hm m D B A r d a e hcard hinj hd hw hb
  let L : (I → K) →ₗ[K] (A → K) :=
    { toFun := fun c x => ∑ i, c i * (x : K) ^ d i * ∏ j, r x j ^ a i j
      map_add' := by
        intro c b
        funext x
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro k c
        funext x
        simp [mul_assoc, Finset.mul_sum] }
  have hn : ¬ Function.Injective L := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  obtain ⟨u,v,huv,hnuv⟩ := Function.not_injective_iff.mp hn
  let c := u - v
  have hc : c ≠ 0 := sub_ne_zero.mpr hnuv
  have hLc : L c = 0 := by simp [c, huv]
  have hi : interpolates A r d a c := fun x hx => congrFun hLc ⟨x,hx⟩
  have hmod (i : I) : (monomial (d i) (c i)) %ₘ E = monomial (d i) (c i) :=
    (modByMonic_eq_self_iff hm).2 (degree_lt_degree ((natDegree_monomial_le _).trans_lt (hd i)))
  have hnon : collapsed E d a e c ≠ 0 := by
    intro hz
    apply hc
    funext i
    have h := congrArg (fun p : (AdjoinRoot E)[X] =>
      (AdjoinRoot.modByMonicHom hm (p.coeff (powerWeight (a i) e))).coeff (d i)) hz
    simp only [collapsed, finset_sum_coeff, coeff_monomial, coeff_zero, map_zero] at h
    rw [map_sum, finset_sum_coeff] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [AdjoinRoot.modByMonicHom_mk, hmod] using h
    · intro k _ hki
      by_cases heq : powerWeight (a k) e = powerWeight (a i) e
      · have hne : d k ≠ d i := fun hdi => hki (hinj (Prod.ext hdi heq))
        simp [heq, hmod, coeff_monomial, hne]
      · simp [heq]
    · simp
  have hdeg : (collapsed E d a e c).natDegree ≤ B := by
    unfold collapsed
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hb i)
  have hroot (z : AdjoinRoot E) (hz : D < (agreements A r (encoded E e z)).card) :
      (collapsed E d a e c).eval z = 0 := by
    let p : Fin m → K[X] := fun j => representative E (z ^ e j)
    have hp (j : Fin m) : (p j).natDegree ≤ E.natDegree - 1 := by
      unfold p representative
      apply Nat.le_pred_of_lt
      exact natDegree_modByMonic_lt _ hm (fun h => (Fact.out : Irreducible E).not_isUnit (h ▸ isUnit_one))
    let Q : K[X] := ∑ i, monomial (d i) (c i) * ∏ j, p j ^ a i j
    have hQ : Q.natDegree ≤ D := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine natDegree_mul_le.trans (le_trans (Nat.add_le_add (natDegree_monomial_le _) ?_) (hw i))
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => natDegree_pow_le_of_le _ (hp j))
    have hzero : Q = 0 := by
      by_contra hq
      have hbound := frame Q (agreements A r (encoded E e z)) hq (fun x hx => by
        have hx' : x ∈ A ∧ r x = encoded E e z x := by simpa [agreements] using hx
        have H := hi x hx'.1
        change (∑ i, c i * x ^ d i * ∏ j, r x j ^ a i j) = 0 at H
        rw [hx'.2] at H
        simpa [Q, eval_finset_sum, eval_monomial, eval_mul, eval_prod, eval_pow, p, encoded] using H)
      omega
    have hmk (j : Fin m) : AdjoinRoot.mk E (p j) = z ^ e j := by
      dsimp [p]
      rw [repr_eq hm, AdjoinRoot.mk_leftInverse hm]
    have h := congrArg (AdjoinRoot.mk E) hzero
    simpa [Q, collapsed, eval_finset_sum, eval_monomial, map_sum, map_mul, map_prod, map_pow,
      hmk, powerWeight, ← Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm] using h
  exact ⟨c, hc, hi, hnon, hdeg, hroot, fun Z hZ =>
    (frame _ Z hnon fun z hz => hroot z (hZ z hz)).trans hdeg⟩

lemma digit_split {m h : ℕ} (a : Fin (m+1) → ℕ) :
    powerWeight a (digitPowers h (m+1)) =
      a 0 + h * powerWeight (fun i => a i.succ) (digitPowers h m) := by
  simp [powerWeight, digitPowers, Fin.sum_univ_succ, pow_succ, Finset.mul_sum, mul_comm, mul_left_comm]

lemma digit_bound {h m : ℕ} (hh : 1 < h) (a : Fin m → ℕ) (ha : ∀ j, a j < h) :
    powerWeight a (digitPowers h m) < h ^ m := by
  induction m with
  | zero => simp [powerWeight]
  | succ m ih =>
    rw [digit_split, pow_succ']
    have hi := ih (fun i => a i.succ) (fun i => ha i.succ)
    have hk := ha 0
    calc
      _ < h + h * powerWeight (fun i => a i.succ) (digitPowers h m) :=
        Nat.add_lt_add_right hk _
      _ = h * (powerWeight (fun i => a i.succ) (digitPowers h m) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi

lemma digit_inj {h m : ℕ} (hh : 1 < h) (a b : Fin m → ℕ)
    (ha : ∀ j, a j < h) (hb : ∀ j, b j < h)
    (he : powerWeight a (digitPowers h m) = powerWeight b (digitPowers h m)) : a = b := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [digit_split, digit_split] at he
    have h0 := congrArg (fun n => n % h) he
    simp [Nat.add_mod, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at h0
    have ht : powerWeight (fun i => a i.succ) (digitPowers h m) =
        powerWeight (fun i => b i.succ) (digitPowers h m) := by
      rw [h0, Nat.add_left_cancel_iff, Nat.mul_right_inj (by omega : h ≠ 0)] at he
      exact he
    have htail := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) ht
    funext i
    exact Fin.cases h0 (congrFun htail) i

lemma linear_weight {m : ℕ} (o : Option (Fin m)) (e : Fin m → ℕ) :
    powerWeight (linearMonomial o) e = o.elim 0 e := by
  classical
  cases o with
  | none => simp [powerWeight, linearMonomial]
  | some j => simp [powerWeight, linearMonomial, Option.elim, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma con_inj {m : ℕ} : Function.Injective (fun o : Option (Fin m) =>
    o.elim 0 (consecutivePowers m)) := by
  intro x y h
  cases x <;> cases y <;> simp [consecutivePowers] at h ⊢
  exact Fin.ext h

lemma strict : StrictGain := by
  classical
  constructor
  · refine ⟨fun x j => if j = 0 then x^3 else x^5, ?_⟩
    intro c hc
    let p : (ZMod 7)[X] := ∑ i : Fin 7, monomial i.val (c i)
    have hd : p.natDegree ≤ 6 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (by omega)
    have he (x : ZMod 7) : p.eval x = 0 := by
      have H := hc x (Finset.mem_univ x)
      simp [p, eval_finset_sum, eval_monomial, Fin.sum_univ_succ] 
      simp [Fin.sum_univ_succ, Fin.prod_univ_succ, linearX, linearY] at H
      convert H using 1 <;> ring
    have hp : p = 0 := by
      by_contra hn
      have h := frame p Finset.univ hn (fun x _ => he x)
      simp at h
      omega
    funext i
    have H := congrArg (fun p : (ZMod 7)[X] => p.coeff i.val) hp
    simpa [p, finset_sum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq'] using H
  · intro E _ hm hd r
    obtain ⟨c,hc,hi,hn,hdeg,_,hZ⟩ := decode (ZMod 7) (Fin 9) E hm 2 2 6 Finset.univ r radixX radixY (digitPowers 3 2)
      (by decide) (by decide) (by rw [hd]; decide) (by rw [hd]; decide) (by decide)
    exact ⟨c,hc,hi,hn,hdeg,hZ⟩

end OMA.P_mo_209818

open OMA.P_mo_209818

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_209818.main := by
  refine ⟨decode, ?_, ?_, by unfold ConsecutiveCollision; decide, ?_, strict⟩
  · intro K I _ _ E _ hm m D h A r d a hh hc hi ha hd hw
    refine decode K I E hm m D (h^m-1) A r d a (digitPowers h m) hc ?_ hd hw ?_
    · intro i j he
      exact hi (Prod.ext (congrArg (fun p : ℕ × ℕ => p.1) he) (digit_inj hh _ _ (ha i) (ha j) (congrArg (fun p : ℕ × ℕ => p.2) he)))
    · intro i
      exact Nat.le_pred_of_lt (digit_bound hh _ (ha i))
  · intro K I _ _ E _ hm m D A r d o hc hi hd hw
    refine decode K I E hm m D m A r d (fun i => linearMonomial (o i)) (consecutivePowers m) hc ?_ hd ?_ ?_
    · intro i j he
      exact hi (Prod.ext (congrArg (fun p : ℕ × ℕ => p.1) he) (con_inj (by simpa only [linear_weight] using congrArg (fun p : ℕ × ℕ => p.2) he)))
    · intro i
      simpa [linear_weight] using hw i
    · intro i
      rw [linear_weight]
      cases o i with
      | none => simp
      | some j => exact j.isLt
  · intro K _ E _ hm m f e x j
    simp [encoded, repr_eq hm, ← map_pow]
