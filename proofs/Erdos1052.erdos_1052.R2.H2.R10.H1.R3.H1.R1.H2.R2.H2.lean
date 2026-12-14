import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2

private lemma residualValuation {p N D : ℕ} {W : Finset ℕ} (hp : p.Prime)
    (hn : 0 < N) (hd : 0 < D)
    (hw : ∀ q ∈ W, q.Prime ∧ q ≠ 2 ∧ q < p)
    (bal : D*(∏ q ∈ W,(q+1)) = N*(∏ q ∈ W,q)) :
    D.factorization p = N.factorization p := by
  have pos (q) (hq : q ∈ W) := (hw q hq).1.pos
  have e := congrArg (fun x : ℕ => x.factorization p) bal
  simp only [Nat.factorization_mul hd.ne' (Finset.prod_ne_zero_iff.mpr
    (fun q _ => Nat.succ_ne_zero q)), Nat.factorization_mul hn.ne'
    (Finset.prod_ne_zero_iff.mpr (fun q hq => (pos q hq).ne')),
    Finsupp.add_apply, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_prod_apply (fun q hq => (pos q hq).ne')] at e
  have z (q) (hq : q ∈ W) : (q+1).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    have le := Nat.le_of_dvd (Nat.succ_pos q) dvd
    obtain ⟨pr,ne,lt⟩ := hw q hq
    have eq : p = q+1 := by omega
    have ho := pr.eq_two_or_odd.resolve_left ne
    have lower := pr.two_le
    rcases hp.eq_two_or_odd with h | h <;> omega
  simpa [Finset.sum_eq_zero z, Finset.sum_eq_zero (fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => ((hw q hq).2.2).not_ge
      (Nat.le_of_dvd (pos q hq) h)))] using e

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2.H2 := by
  intro N D B F V hn hd hv bal
  let step := fun (s : ℕ × ℕ) (p : ℕ) =>
    if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
      (s.1*p,s.2*(p+1)) else s
  have scan (k N D : ℕ) (V : Finset ℕ) (hn : 0 < N) (hd : 0 < D)
      (hv : ∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ∉ F ∧ p < k)
      (bal : D*(∏ p ∈ V,(p+1)) = N*(∏ p ∈ V,p)) :
      let r := (List.range k).reverse.foldl step (N,D)
      r.1 = r.2 := by
    induction k generalizing N D V with
    | zero =>
      have emp : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun p h => (Nat.not_lt_zero p) (hv p h).2.2.2)
      simpa [emp] using bal.symm
    | succ p ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.foldl_cons]
      by_cases m : p ∈ V
      · obtain ⟨pr,ne,free,_⟩ := hv p m
        let W := V.erase p
        have hw (q) (h : q ∈ W) : q.Prime ∧ q ≠ 2 ∧ q ∉ F ∧ q < p := by
          obtain ⟨dif,mem⟩ := Finset.mem_erase.mp h
          obtain ⟨a,b,c,d⟩ := hv q mem
          exact ⟨a,b,c,by omega⟩
        have b : (D*(p+1))*(∏ q ∈ W,(q+1)) = (N*p)*(∏ q ∈ W,q) := by
          simpa only [W, Nat.mul_assoc, Finset.mul_prod_erase _ _ m] using
            (show D*((p+1)*(∏ q ∈ V.erase p,(q+1))) =
              N*(p*(∏ q ∈ V.erase p,q)) by
                rwa [Finset.mul_prod_erase _ (fun q => q+1) m,
                  Finset.mul_prod_erase _ (fun q => q) m])
        have e := residualValuation pr (Nat.mul_pos hn pr.pos) (Nat.mul_pos hd (Nat.succ_pos p))
          (fun q h => ⟨(hw q h).1,(hw q h).2.1,(hw q h).2.2.2⟩) b
        have nd : ¬ p ∣ p+1 := by
          simpa [Nat.dvd_add_right (dvd_refl p)] using pr.not_dvd_one
        simp [Nat.factorization_mul, hd.ne', hn.ne', pr.ne_zero,
          Nat.factorization_eq_zero_of_not_dvd nd, pr.factorization_self] at e
        have lt : N.factorization p < D.factorization p := by omega
        simpa [step,pr,free,lt] using ih (N*p) (D*(p+1)) W
          (Nat.mul_pos hn pr.pos) (Nat.mul_pos hd (Nat.succ_pos p)) hw b
      · have hw (q) (h : q ∈ V) : q.Prime ∧ q ≠ 2 ∧ q ∉ F ∧ q < p := by
          obtain ⟨a,b,c,d⟩ := hv q h
          have dif : q ≠ p := fun e => m (e ▸ h)
          exact ⟨a,b,c,by omega⟩
        have skip : ¬ (p.Prime ∧ p ∉ F ∧ N.factorization p < D.factorization p) := by
          rintro ⟨pr,_,lt⟩
          have e := residualValuation pr hn hd
            (fun q h => ⟨(hw q h).1,(hw q h).2.1,(hw q h).2.2.2⟩) bal
          omega
        simpa [step,skip] using ih N D V hn hd hw bal
  exact scan (B+1) N D V hn hd (fun p h =>
    ⟨(hv p h).1,(hv p h).2.1,(hv p h).2.2.1,Nat.lt_succ_of_le (hv p h).2.2.2⟩) bal
