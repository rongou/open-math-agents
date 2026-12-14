import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2.H2 := by
  classical
  intro C D B hC
  let T (k : ℕ) : Set ℕ := {a | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
    (2^a+1)*C*(∏ i, (1+v i)) = 2^a*D*(∏ i, v i)}
  have finiteLength (k : ℕ) : (T k).Finite := by
    by_contra hinf
    have : Infinite (T k) := Set.infinite_coe_iff.mpr hinf
    let a := Nat.Subtype.orderIsoOfNat (T k)
    choose v hv eqn using fun n : ℕ => (a n).property
    obtain ⟨m,n,hmn,hle⟩ := wellQuasiOrdered_le v
    let x := 2^((a m).val)
    let y := 2^((a n).val)
    have hxy : x < y := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show (a m).val < (a n).val from a.strictMono hmn)
    let P (j : ℕ) := ∏ i, (1+v j i)
    let Q (j : ℕ) := ∏ i, v j i
    have hp : P n * Q m ≤ P m * Q n := by
      dsimp [P,Q]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro i _
      simp only [add_mul, one_mul, Nat.mul_comm (v n i) (v m i)]
      exact Nat.add_le_add_right (hle i) _
    have pos : 0 < P m * Q n := Nat.mul_pos
      (Finset.prod_pos fun i _ => by positivity) (Finset.prod_pos fun i _ => hv n i)
    have hs : (y+1)*x * (P n * Q m) < (x+1)*y * (P m * Q n) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hp)
        (Nat.mul_lt_mul_of_pos_right (by nlinarith : (y+1)*x < (x+1)*y) pos)
    have em : (x+1)*C*P m = x*D*Q m := eqn m
    have en : (y+1)*C*P n = y*D*Q n := eqn n
    have he : C*((y+1)*x*(P n*Q m)) = C*((x+1)*y*(P m*Q n)) := by
      calc
        _ = ((y+1)*C*P n)*(x*Q m) := by ac_rfl
        _ = ((x+1)*C*P m)*(y*Q n) := by rw [en, em]; ac_rfl
        _ = _ := by ac_rfl
    exact (Nat.mul_lt_mul_of_pos_left hs hC).ne he
  apply ((Set.finite_Iic B).biUnion fun k _ => finiteLength k).subset
  rintro a ⟨S,hB,hpos,he⟩
  refine Set.mem_iUnion₂.mpr ⟨S.card,hB,?_⟩
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card by simp)).symm
  refine ⟨fun i => (e i).val, fun i => hpos _ (e i).property, ?_⟩
  have prod (f : ℕ → ℕ) : (∏ i, f (e i).val) = ∏ q ∈ S, f q := by
    rw [← Finset.prod_coe_sort S f]
    exact Fintype.prod_equiv e (fun i => f (e i).val) (fun q => f q.val) fun _ => rfl
  rw [prod (fun q => 1+q), prod (fun q => q)]
  exact he
