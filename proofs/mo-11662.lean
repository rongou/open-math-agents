import OMAStatements.S_mo_11662
import Mathlib

open OMA.S_mo_11662 Function

namespace OMA.P_mo_11662

variable {K V : Type} [Field K] [AddCommGroup V] {n : ℕ}
variable (M : RightWeylModule K n V)

lemma iter_eq {W : Type*} (T : W → W) (p : ℕ) (v : W) :
    iterEnd T p v = T^[p] v := by
  induction p with
  | zero => rfl
  | succ p ih => rw [iterEnd, ih, iterate_succ_apply']

lemma xpow_eq (i : Fin n) (k : ℕ) (u : V) :
    actXPow M i k u = (M.actX i)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [actXPow, ih, iterate_succ_apply']

lemma xcomm (i : Fin n) (m : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) (u : V) :
    M.actX i (actMonomialAux M m k hk u) = actMonomialAux M m k hk (M.actX i u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Function.Commute (M.actX i) (M.actX ⟨k, hk⟩) := fun v => M.actX_comm _ _ v
    simp only [actMonomialAux, xpow_eq]
    rw [h.iterate_right _ _, ih]

lemma deriv (m : Fin n → ℕ) (i : Fin n) (u : V) :
    M.actX i (actDerivMonomial M m i u) = M.smul (m i : K) (actMonomial M m u) := by
  letI : SMul K V := ⟨M.smul⟩
  letI : Module K V := Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul
  let X : V →+ V := AddMonoidHom.mk' (M.actX i) (M.actX_add i)
  by_cases h : m i = 0
  · rw [actDerivMonomial, if_pos h, h, Nat.cast_zero, show ∀ v, M.smul 0 v = 0 from zero_smul K]
    exact X.map_zero
  rw [actDerivMonomial, if_neg h, M.actX_smul]
  congr 1
  let m' : Fin n → ℕ := fun j => if j = i then m i - 1 else m j
  change M.actX i (actMonomialAux M m' n (le_refl n) u) = _
  have aux (k : ℕ) (hk : k ≤ n) :
      (if i.val < k then M.actX i (actMonomialAux M m' k hk u)
       else actMonomialAux M m' k hk u) = actMonomialAux M m k hk u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let a : Fin n := ⟨k, hk⟩
      have hc : Function.Commute (M.actX i) (M.actX a) := fun v => M.actX_comm _ _ v
      rcases lt_trichotomy i.val k with hl | he | hg
      · have ha : a ≠ i := fun e => by have := congrArg Fin.val e; dsimp [a] at this; omega
        simp only [if_pos (by omega : i.val < k + 1), actMonomialAux, xpow_eq]
        change M.actX i ((M.actX a)^[m' a] _) = (M.actX a)^[m a] _
        rw [hc.iterate_right _ _, show m' a = m a by simp [m', ha]]
        rw [← ih (by omega), if_pos hl]
      · have ha : a = i := Fin.ext he.symm
        have hp := ih (by omega : k ≤ n)
        rw [if_neg (by omega : ¬ i.val < k)] at hp
        simp only [if_pos (by omega : i.val < k + 1), actMonomialAux]
        change M.actX i (actXPow M a (m' a) _) = actXPow M a (m a) _
        rw [ha, show m' i = m i - 1 by simp [m'], hp, ← actXPow,
          show (m i - 1).succ = m i by omega]
      · have ha : a ≠ i := fun e => by have := congrArg Fin.val e; dsimp [a] at this; omega
        have hp := ih (by omega : k ≤ n)
        rw [if_neg (by omega : ¬ i.val < k)] at hp
        simp only [if_neg (by omega : ¬ i.val < k + 1), actMonomialAux]
        change actXPow M a (m' a) _ = actXPow M a (m a) _
        rw [show m' a = m a by simp [m', ha], hp]
  simpa only [if_pos i.isLt, actMonomial] using aux n (le_refl n)

lemma euler (m : Fin n → ℕ) (i : Fin n) (u : V) :
    M.actD i (M.actX i (actMonomial M m u)) =
      actMonomial M m (M.actD i (M.actX i u)) - M.smul (m i : K) (actMonomial M m u) := by
  letI : SMul K V := ⟨M.smul⟩
  letI : Module K V := Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul
  let E : V → V := fun v => M.actD i (M.actX i v)
  let X (a : Fin n) : V →+ V :=
    AddMonoidHom.mk' (M.actX a) (M.actX_add a)
  have step (a : Fin n) (v : V) :
      E (X a v) = X a (E v) - (if a = i then X a v else 0) := by
    change M.actD i (M.actX i (M.actX a v)) =
      M.actX a (M.actD i (M.actX i v)) - (if a = i then M.actX a v else 0)
    rw [M.actX_comm a i]
    have hw := M.weyl_comm a i (M.actX i v)
    by_cases h : a = i
    · subst a
      simp only [if_pos rfl] at hw ⊢
      rw [eq_sub_iff_add_eq, add_comm]
      exact (sub_eq_iff_eq_add.mp hw).symm
    · simp only [if_neg h] at hw ⊢
      simpa only [sub_zero] using (sub_eq_zero.mp hw).symm
  have pw (a : Fin n) (q : ℕ) (v : V) :
      E (actXPow M a q v) =
        actXPow M a q (E v) - (if a = i then q else 0) • actXPow M a q v := by
    induction q with
    | zero => simp [actXPow]
    | succ q ih =>
      simp only [actXPow]
      change E (X a _) = X a _ - _
      rw [step, ih, map_sub, map_nsmul]
      by_cases ha : a = i
      · simp only [if_pos ha, succ_nsmul]
        abel
      · simp [ha]
  have aux (k : ℕ) (hk : k ≤ n) :
      E (actMonomialAux M m k hk u) =
        actMonomialAux M m k hk (E u) -
          (if i.val < k then m i else 0) • actMonomialAux M m k hk u := by
    induction k with
    | zero => simp [actMonomialAux]
    | succ k ih =>
      let a : Fin n := ⟨k, hk⟩
      simp only [actMonomialAux]
      change E (actXPow M a (m a) (actMonomialAux M m k _ u)) =
        actXPow M a (m a) (actMonomialAux M m k _ (E u)) -
          (if i.val < k + 1 then m i else 0) • actXPow M a (m a) (actMonomialAux M m k _ u)
      rw [pw, ih]
      let L : Module.End K V := ⟨⟨M.actX a, M.actX_add a⟩, M.actX_smul a⟩
      let P := L ^ m a
      have hp (w : V) : actXPow M a (m a) w = P w := by
        rw [xpow_eq, Module.End.pow_apply]
        rfl
      simp only [hp, map_sub, map_nsmul]
      by_cases he : a = i
      · have hv : i.val = k := (congrArg Fin.val he).symm
        simp [he, hv]
      · have hv : i.val ≠ k := fun h => he (Fin.ext h.symm)
        have hh : i.val < k + 1 ↔ i.val < k := by omega
        simp [he, hh]
  change E (actMonomial M m u) = actMonomial M m (E u) -
    (m i : K) • actMonomial M m u
  simpa only [if_pos i.isLt, Nat.cast_smul_eq_nsmul K, actMonomial] using aux n (le_refl n)

lemma graph (m : Fin n → ℕ) (i : Fin n) (u : V) (j : ℕ) (ν α : K) :
      let Niu := M.actD i (M.actX i u) - M.smul ν u
      graphActD M m i (graphActX M i (graphSingle u j)) =
        (fun r => graphSingle Niu j r + graphSmul M ν (graphSingle u j) r -
          graphSmul M (m i : K) (fun r' =>
            graphActS M m (graphSingle u j) r' -
              graphSmul M (j : K) (graphSingle u j) r') r) ∧
      (ν = (m i : K) * (α - (j : K)) →
        graphActD M m i (graphActX M i (graphSingle u j)) =
          fun r => graphSingle Niu j r -
            graphSmul M (m i : K) (fun r' =>
              graphActS M m (graphSingle u j) r' -
                graphSmul M α (graphSingle u j) r') r) := by
  letI : SMul K V := ⟨M.smul⟩
  letI : Module K V := Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul
  have sz (c : K) : M.smul c 0 = 0 := smul_zero c
  have zs (v : V) : M.smul 0 v = 0 := zero_smul K v
  have xs (a : Fin n) : M.actX a 0 = 0 :=
    (AddMonoidHom.mk' (M.actX a) (M.actX_add a)).map_zero
  have ds : M.actD i 0 = 0 :=
    (AddMonoidHom.mk' (M.actD i) (M.actD_add i)).map_zero
  have mz (k : ℕ) (hk : k ≤ n) (b : Fin n → ℕ) : actMonomialAux M b k hk 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [actMonomialAux, ih]
      generalize b ⟨k, hk⟩ = q
      induction q with
      | zero => rfl
      | succ q hq => simp [actXPow, hq, xs]
  have az (b : Fin n → ℕ) : actMonomial M b 0 = 0 := mz _ _ _
  have dz : actDerivMonomial M m i 0 = 0 := by simp [actDerivMonomial, az, sz]
  have dc : actDerivMonomial M m i (M.actX i u) = M.smul (m i : K) (actMonomial M m u) := by
    rw [← deriv M]
    simp only [actDerivMonomial]
    split_ifs
    · simp [xs]
    · simp only [M.actX_smul, actMonomial, xcomm]
  dsimp only
  have basic : graphActD M m i (graphActX M i (graphSingle u j)) =
        (fun r => graphSingle (M.actD i (M.actX i u) - M.smul ν u) j r +
          graphSmul M ν (graphSingle u j) r -
          graphSmul M (m i : K) (fun r' =>
            graphActS M m (graphSingle u j) r' -
              graphSmul M (j : K) (graphSingle u j) r') r) := by
    funext r
    cases r with
    | zero =>
      by_cases h : 0 = j
      · subst j
        simp [graphActD, graphActX, graphSingle, graphSmul, graphActS, graphActDt, zs, sz]
      · simp [graphActD, graphActX, graphSingle, graphSmul, graphActS, graphActDt, h, sz, xs, ds]
    | succ r =>
      by_cases hr : r = j <;> by_cases hs : r + 1 = j
      · omega
      · simp [graphActD, graphActX, graphSingle, graphSmul, graphActS, graphActDt,
          graphActT, hr, hs, sz, xs, ds, dc]
      · simp [graphActD, graphActX, graphSingle, graphSmul, graphActS, graphActDt,
          graphActT, hr, hs, sz, xs, dz, az]
      · simp [graphActD, graphActX, graphSingle, graphSmul, graphActS, graphActDt,
          graphActT, hr, hs, sz, xs, ds, dz, az]
  refine ⟨basic, fun h => ?_⟩
  rw [basic]
  funext r
  dsimp only [graphSmul]
  generalize graphSingle (M.actD i (M.actX i u) - M.smul ν u) j r = a
  generalize graphSingle u j r = b
  generalize graphActS M m (graphSingle u j) r = c
  change a + ν • b - (m i : K) • (c - (j : K) • b) =
    a - (m i : K) • (c - α • b)
  rw [h]
  module

lemma prod_comm {W : Type*} (I : Finset (Fin n)) (F : Fin n → W → W)
    (T : W → W) (h : ∀ i, Function.Commute T (F i)) (k : ℕ) (hk : k ≤ n) :
    Function.Commute T (applyProdAux I F k hk) := by
  intro v
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [applyProdAux]
    split_ifs
    · rw [h _ _, ih]
    · exact ih _

open scoped BigOperators

lemma nilp {W : Type} [AddCommGroup W] [Module K W]
    (I : Finset (Fin n)) (m : Fin n → K) (p : Fin n → ℕ)
    (S : W →ₗ[K] W) (N : Fin n → W →ₗ[K] W)
    (hs : ∀ i, Function.Commute S (N i)) (hn : ∀ i j, Function.Commute (N i) (N j))
    (hm : ∀ i ∈ I, m i ≠ 0) (v : W)
    (hv : ∀ i ∈ I, (N i)^[p i] v = 0)
    (hp : applyProd I (fun i u => N i u - m i • S u) v = 0) :
    S^[∑ i ∈ I, p i] v = 0 := by
  let F (i : Fin n) : W →ₗ[K] W := N i - m i • S
  have cf (i j : Fin n) : Function.Commute (N i) (F j) := by
    intro u
    change N i (N j u - m j • S u) = N j (N i u) - m j • S (N i u)
    rw [map_sub, map_smul, hn i j u, hs i u]
  have sf (i : Fin n) : Function.Commute S (F i) := by
    intro u
    change S (N i u - m i • S u) = N i (S u) - m i • S (S u)
    rw [map_sub, map_smul, hs i u]
  have kill (i : Fin n) (hi : i ∈ I) (z : W) (hf : F i z = 0)
      (hz : (N i)^[p i] z = 0) : S^[p i] z = 0 := by
    have he : N i z = m i • S z := sub_eq_zero.mp hf
    have eq (q : ℕ) : (N i)^[q] z = m i ^ q • S^[q] z := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [iterate_succ_apply, he]
        have sm (w : W) : (N i)^[q] (m i • w) = m i • (N i)^[q] w :=
          ((show Function.Commute (N i) (fun x : W => m i • x) from fun u => map_smul (N i) _ _).iterate_left q) w
        rw [sm, ((hs i).symm.iterate_left q) _, ih, iterate_succ_apply', map_smul, smul_smul, pow_succ']
    rw [eq] at hz
    exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (hm i hi))
  let J (k : ℕ) := I.filter (fun i => i.val < k)
  have pz (k : ℕ) (hk : k ≤ n) : applyProdAux I (fun a u => F a u) k hk 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [applyProdAux, ih]
  have sz (q : ℕ) : S^[q] (0 : W) = 0 := by
    induction q with
    | zero => rfl
    | succ q ih => simp [iterate_succ_apply', ih]
  have aux (k : ℕ) (hk : k ≤ n) (w : W) :
      (∀ i ∈ I, (N i)^[p i] w = 0) →
      applyProdAux I (fun i u => F i u) k hk w = 0 →
      S^[∑ i ∈ J k, p i] w = 0 := by
    induction k generalizing w with
    | zero => simp [J, applyProdAux]
    | succ k ih =>
      intro hw hprod
      let i : Fin n := ⟨k, hk⟩
      let P := applyProdAux I (fun a u => F a u) k (Nat.le_of_succ_le hk)
      have hJ : J (k + 1) = if i ∈ I then insert i (J k) else J k := by
        ext a
        have e : a = i ↔ a.val = k := Fin.ext_iff
        by_cases hi : i ∈ I
        · by_cases h : a = i
          · subst a
            simp [J, i, hi]
          · simp [J, hi, h, show a.val ≤ k ↔ a.val < k by have := mt e.mpr h; omega]
        · by_cases h : a = i
          · subst a
            simp [J, hi]
          · simp [J, hi, show a.val ≤ k ↔ a.val < k by have := mt e.mpr h; omega]
      by_cases hi : i ∈ I
      · have hni : i ∉ J k := by simp [J, i]
        have hf : F i (P w) = 0 := by simpa only [applyProdAux, if_pos (show (⟨k, hk⟩ : Fin n) ∈ I from hi)] using hprod
        have hnp : (N i)^[p i] (P w) = 0 := by
          rw [((prod_comm I (fun a u => F a u) (N i) (cf i) k _).iterate_left _) w, hw i hi]
          exact pz _ _
        have hpp : P (S^[p i] w) = 0 := by
          dsimp only [P]
          rw [← ((prod_comm I (fun a u => F a u) S sf k _).iterate_left _) w]
          exact kill i hi (P w) hf hnp
        have hz := ih (Nat.le_of_succ_le hk) (S^[p i] w) (fun a ha => by
          rw [((hs a).symm.iterate_iterate _ _) _, hw a ha]
          exact sz _) hpp
        rw [hJ, if_pos hi, Finset.sum_insert hni, add_comm, iterate_add_apply]
        exact hz
      · rw [hJ, if_neg hi]
        exact ih (Nat.le_of_succ_le hk) w hw (by simpa only [applyProdAux, if_neg (show (⟨k, hk⟩ : Fin n) ∉ I from hi)] using hprod)
  have hj : J n = I := Finset.filter_true_of_mem (fun a _ => a.isLt)
  rw [← hj]
  exact aux n (le_refl n) v hv hp

end OMA.P_mo_11662

open OMA.P_mo_11662

theorem OMA.solution : type_of% @OMA.S_mo_11662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n V _ M m i u
    exact ⟨deriv M m i u, euler M m i u⟩
  · intro K _ n V _ M
    exact graph M
  · intro n m α ν j h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have := h i
      linarith
    · intro hj i
      change ν i ≤ _ * (α - 1 - ((j - 1 : ℕ) : ℚ))
      rw [Nat.cast_sub hj, Nat.cast_one]
      have := h i
      linarith
    · intro i
      change ν i ≤ _ * (α + 1 - ((j + 1 : ℕ) : ℚ))
      push_cast
      convert h i using 1 <;> ring
    · intro i
      change ν i - _ ≤ _ * (α - ((j + 1 : ℕ) : ℚ))
      push_cast
      have := h i
      linarith
    · intro i hi hm
      have hpos : (0 : ℚ) < m i := by exact_mod_cast hm
      refine ⟨α - (m i : ℚ)⁻¹, sub_lt_self _ (inv_pos.mpr hpos), ?_⟩
      rw [hi, show α - (m i : ℚ)⁻¹ - j = α - j - (m i : ℚ)⁻¹ by ring,
        mul_sub (m i : ℚ) (α - j), mul_inv_cancel₀ hpos.ne']
  · intro K _ W _ sm sa as ms os n I m p S N v sAdd sSmul nAdd nSmul hS hN hm hv hp
    letI : SMul K W := ⟨sm⟩
    letI : Module K W := Module.ofMinimalAxioms sa as ms os
    let L : W →ₗ[K] W := ⟨⟨S, sAdd⟩, sSmul⟩
    let A (i : Fin n) : W →ₗ[K] W := ⟨⟨N i, nAdd i⟩, nSmul i⟩
    simp only [iter_eq] at hv ⊢
    exact nilp I m p L A hS hN hm v hv hp
