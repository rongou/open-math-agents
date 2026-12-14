import OMAStatements.S_mo_363258
import Mathlib

-- Problem: mo-363258
-- Upstream: https://mathoverflow.net/questions/363258
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d i b j p hd hi hb hj hp hq D B T
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w
      refine ⟨hd _, ?_⟩
      intro k
      cases k <;> simp [D, hd, hi] <;> abel
    · intro c
      refine ⟨hb _, ?_⟩
      intro k
      cases k <;> simp [B, hb, hj] <;> abel
    · intro c k
      simp [T, hb, hj]
      abel
    · intro c x
      simp [hp, hq, add_comm]
    · intro n c w hn
      have aux (m : ℕ) :
          (∑ k : Fin (m+1), p (T c k.val) (w k.val)) =
          (∑ k : Fin (m+1), p (c k.val) (D w k.val)) - p (c (m+1)) (i (w m)) := by
        induction m with
        | zero => simp [T, D, hp, hq]
        | succ m ih =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun k : Fin (m+2) =>
            p (c k.val) (D w k.val))]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          simp [T, D, hp, hq]
          abel
      cases n with
      | zero => simp
      | succ m => simpa [hn] using aux m
  · intro R C _ _ _ r b j u hb hj ha E x
    have hz : (∑ a, ∑ t, u a • u t • j a (j t x)) = 0 := by
      rw [← Fintype.sum_prod_type']
      apply Finset.sum_involution (fun p _ => Prod.swap p)
      · rintro ⟨a,t⟩ _
        change u a • u t • j a (j t x) + u t • u a • j t (j a x) = 0
        rw [smul_comm (u t) (u a), ← smul_add, ← smul_add, ha, smul_zero, smul_zero]
      · rintro ⟨a,t⟩ _ h he
        have : t = a := congrArg Prod.fst he
        subst t
        exact h (by simp [hj])
      · intros
        exact Finset.mem_univ _
      · intros
        rfl
    simp only [E, map_sub, hb, map_sum, map_smul, smul_sub, Finset.smul_sum,
      Finset.sum_sub_distrib, hz, smul_add, Finset.sum_add_distrib]
    abel
  · intro b j E N S e s
    have first (z : ℕ → Fin 4 → ℤ) (k : ℕ) : E z k 0 = z k 2 := by
      cases k <;> simp [E,b,j]
    have second (z : ℕ → Fin 4 → ℤ) (k : ℕ) : E z k 1 = -z k 2 := by
      cases k <;> simp [E,b,j]
    have third (z : ℕ → Fin 4 → ℤ) (k : ℕ) : E z k 2 = 0 := by
      cases k <;> simp [E,b,j]
    have cycle (z : ℕ → Fin 4 → ℤ) (h : E z = 0) (k : ℕ) : z k 2 = 0 := by
      rw [← first z k, h]
      rfl
    have vanish (z : ℕ → Fin 4 → ℤ) (h : ∀ k, z k 2 = 0) : E z = 0 := by
      funext k i
      cases k <;> fin_cases i <;> simp [E,b,j,h]
    refine ⟨?_, ?_, ?_, fun c => vanish _ (third c), ?_, ?_, ?_, ?_⟩
    · intro v
      funext i
      fin_cases i <;> simp [b]
    · intro v
      funext i
      fin_cases i <;> simp [j]
    · intro v i
      fin_cases i <;> simp [b,j]
    · intro f
      refine ⟨?_, ?_, ?_⟩
      · funext i
        fin_cases i <;> decide
      · funext i
        fin_cases i <;> decide
      · intro k
        funext i
        fin_cases i <;> simp [E,b,j,f]
    · intro z hz k
      refine ⟨cycle z hz k, ?_⟩
      funext i
      fin_cases i <;> simp [b, cycle z hz]
    · intro z hz
      let w : ℕ → Fin 4 → ℤ := fun k _ => z k 1
      have h (k : ℕ) : (z + E w) k 2 = 0 := by simp [third, cycle z hz]
      refine ⟨z + E w, w, vanish _ h, fun k => ⟨?_, h k⟩, fun _ _ => rfl, ?_⟩
      · simp [second,w]
      · intro K hK k hk
        obtain _ | k := k
        · omega
        have h₁ := hK k (by omega)
        have h₂ := hK (k+1) (by omega)
        funext i
        fin_cases i <;> simp [E,b,j,w,h₁,h₂]
    · intro x y w hx hy hw
      have h (k : ℕ) : w k 2 = 0 := by
        have t := hw k 1
        simpa [second, (hx k).1, (hy k).1] using t.symm
      funext k i
      apply sub_eq_zero.mp
      rw [hw, vanish w h]
      rfl
