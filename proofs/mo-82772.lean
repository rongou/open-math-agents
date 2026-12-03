import OMAStatements.S_mo_82772
import Mathlib
open OMA.S_mo_82772 MeasureTheory Set
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_82772.main := by
 intro μ _ h
 let hit (k : ℕ) : Set X := {x | x.val (modulus k) ≤ k}
 have hn (p : Cond) (a : ℕ) : ¬ Forces p (sentence a) := by
   intro bad
   let k := a+p.m
   have hr := p.valid
   have hm : 0 < p.m := by omega
   have hd : p.m ∣ modulus k := Nat.dvd_factorial hm (by dsimp [k]; omega)
   have hb : p.r < modulus k := by have := Nat.self_le_factorial (k+3); dsimp [modulus,k] at *; omega
   let q : Cond := ⟨modulus k,p.r,hb⟩
   apply bad q ⟨hd, Nat.mod_eq_of_lt hr⟩
   refine ⟨p.m,p.r,Nat.factorial_pos _,dvd_rfl,?_⟩
   change p.r % modulus k = p.r % (k+1)
   rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show p.r < k+1 by dsimp [k]; omega)]
 have subg : {x : X | ∀ a, TrueAt x (sentence a) → ∃ p, Fits x p ∧ Forces p (sentence a)} ⊆ ⋂ a, ⋃ k ≥ a, hit k := by
   intro x hx
   apply mem_iInter.mpr
   intro a
   by_contra no
   have ht : TrueAt x (sentence a) := by
     rintro ⟨j,t,ht⟩
     apply no
     apply mem_iUnion.mpr
     refine ⟨a+j,mem_iUnion.mpr ⟨by omega,?_⟩⟩
     change x.val (modulus (a+j)) = t % (a+j+1) at ht
     change x.val (modulus (a+j)) ≤ a+j
     rw [ht]; exact Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos (a+j)))
   obtain ⟨p,_,hp⟩ := hx a ht
   exact hn p a hp
 have bound (k : ℕ) : μ (hit k) ≤ (2⁻¹ : ℝ≥0∞)^k := by
     have fac : 2^k * (k+1) ≤ modulus k := by
       induction k with
       | zero => decide
       | succ k ih =>
         change _ ≤ (k+4)*((k+3).factorial)
         change _ ≤ (k+3).factorial at ih
         rw [pow_succ]
         nlinarith [Nat.mul_le_mul_left (k+4) ih, Nat.zero_le (2^k*k*k), Nat.zero_le (2^k*k)]
     have sub : hit k ⊆ ⋃ r : Fin (k+1), {x : X | x.val (modulus k) = r.val} := by
       intro x hx
       exact mem_iUnion.mpr ⟨⟨_, Nat.lt_succ_of_le hx⟩, rfl⟩
     have he (r : Fin (k+1)) := h (modulus k) (Nat.factorial_pos _) r.val (by have := r.isLt; have := Nat.self_le_factorial (k+3); unfold modulus; omega)
     calc
       _ ≤ _ := measure_mono sub
       _ ≤ _ := measure_iUnion_le _
       _ = (k+1 : ℝ≥0∞) / (modulus k) := by simp [he, tsum_fintype, div_eq_mul_inv]
       _ ≤ _ := by
         rw [ENNReal.div_le_iff (by simp [modulus, Nat.factorial_ne_zero]) (by simp), ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
         apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inr (by simp))).2
         rw [mul_comm]
         exact_mod_cast fac
 have hs : (∑' k : ℕ, μ (hit k)) ≠ ⊤ := ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞)^k) ≠ ⊤) (ENNReal.tsum_le_tsum bound)
 apply measure_mono_null subg
 simpa [Filter.limsup_eq_iInf_iSup_of_nat] using measure_limsup_atTop_eq_zero hs
