import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3
import Mathlib.Order.WellQuasiOrder

/-! Finiteness for bounded-length products via the well-quasi-order on tuples. -/

private lemma tupleFinite (c U k : ℕ) (hU : 0 < U) :
    {a : ℕ | ∃ f : Fin k → ℕ, (∀ t, 0 < f t) ∧
      ((2^a+1)*U)*(∏ t, (1+f t)) = (2*(2^a*c))*(∏ t, f t)}.Finite := by
  classical
  by_contra hinf
  let A := {a : ℕ | ∃ f : Fin k → ℕ, (∀ t, 0 < f t) ∧
      ((2^a+1)*U)*(∏ t, (1+f t)) = (2*(2^a*c))*(∏ t, f t)}
  have : Infinite A := Set.Infinite.to_subtype hinf
  let e := Nat.Subtype.orderIsoOfNat A
  choose f hp he using fun n : ℕ => (e n).property
  obtain ⟨i,j,hij,hf⟩ := wellQuasiOrdered_le f
  let x := 2 ^ (e i).val
  let y := 2 ^ (e j).val
  have hxy : x < y := Nat.pow_lt_pow_right (by decide) (e.strictMono hij)
  let P := fun n => ∏ t, (1 + f n t)
  let Q := fun n => ∏ t, f n t
  have hle : P j * Q i ≤ P i * Q j := by
    dsimp [P,Q]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro t ht
    have h := hf t
    simpa only [add_mul, one_mul, mul_comm (f j t) (f i t)] using
      Nat.add_le_add_right h (f i t * f j t)
  have hpos : 0 < U * (P j * Q i) := by
    dsimp [P,Q]
    exact Nat.mul_pos hU (Nat.mul_pos (Finset.prod_pos fun t _ => by omega)
      (Finset.prod_pos fun t _ => hp i t))
  have ei : ((x+1)*U)*P i = (2*(x*c))*Q i := he i
  have ej : ((y+1)*U)*P j = (2*(y*c))*Q j := he j
  have eq : (x*(y+1)) * (U*(P j*Q i)) = (y*(x+1)) * (U*(P i*Q j)) := by
    calc
      _ = (((y+1)*U)*P j)*(x*Q i) := by ring
      _ = (((x+1)*U)*P i)*(y*Q j) := by rw [ei,ej]; ring
      _ = _ := by ring
  have lt := Nat.mul_lt_mul_of_pos_right (show x*(y+1) < y*(x+1) by nlinarith) hpos
  exact (ne_of_lt (lt_of_lt_of_le lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left U hle)))) eq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3.H2 := by
  classical
  intro c U K _ hU
  apply (Set.Finite.biUnion (Finset.range (K+1)).finite_toSet
    (fun k _ => tupleFinite c U k hU)).subset
  rintro a ⟨S,hK,hp,he⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
  let e := S.equivFin.symm
  refine ⟨fun t => (e t).val, fun t => hp _ (e t).property, ?_⟩
  have prod (g : ℕ → ℕ) : (∏ t, g (e t).val) = ∏ p ∈ S, g p := by
    rw [← Finset.prod_coe_sort S g]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  rw [prod (fun n => 1+n), prod (fun n => n)]
  exact he
