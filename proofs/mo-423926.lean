import OMAStatements.S_mo_423926
import Mathlib
open CategoryTheory OMA.S_mo_423926
theorem OMA.solution : type_of% @OMA.S_mo_423926.main := by
  intro C inst H g nat n T i U
  let x : ℕ → (H ⟶ T) := fun k => i (⟨min k n, by omega⟩ : Fin (n+1)).rev
  have hx (j : Fin (n+1)) : x j.val = i j.rev := by simp [x, Nat.min_eq_left (by omega : j.val ≤ n)]
  obtain ⟨p,hp',_⟩ := U T (fun j => cum x j.rev.val)
  obtain ⟨q,hq',_⟩ := U T (fun j => diff x j.rev.val)
  have hp (j : Fin (n+1)) : i j.rev ≫ p = cum x j.val := by simpa using hp' j.rev
  have hq (j : Fin (n+1)) : i j.rev ≫ q = diff x j.val := by simpa using hq' j.rev
  have laws (R : C) (f : T ⟶ R) (a : ℕ → (H ⟶ R)) (ha : ∀ j : Fin (n+1), i j.rev ≫ f = a j.val) (j : Fin (n+1)) :
      (i j.rev ≫ p ≫ f = cum a j.val) ∧ (i j.rev ≫ q ≫ f = diff a j.val) := by
    let m : (H ⟶ T) →* (H ⟶ R) := MonoidHom.mk' (fun z => z ≫ f) (nat f)
    have hh (k : ℕ) (hk : k ≤ n) : m (x k) = a k := by simpa [m,x,Nat.min_eq_left hk] using ha ⟨k,by omega⟩
    have hc (k : ℕ) (hk : k ≤ n) : m (cum x k) = cum a k := by
      induction k with
      | zero => exact hh 0 hk
      | succ k ih => rw [cum,cum,map_mul,ih (by omega),hh _ hk]
    rw [← Category.assoc, ← Category.assoc,hp,hq]
    refine ⟨hc _ (by omega), ?_⟩
    change m (diff x j.val) = _
    obtain ⟨k,hk⟩ := j
    cases k with
    | zero => exact hh 0 (by omega)
    | succ k => simp only [diff, map_mul, map_inv,hh k (by omega),hh (k+1) (by omega)]
  have extid (r : T ⟶ T) (h : ∀ j : Fin (n+1), i j.rev ≫ r = i j.rev) : r = 𝟙 T := by
    obtain ⟨z,_,hz⟩ := U T i
    exact (hz r (fun j => by simpa using h j.rev)).trans (hz _ (by simp)).symm
  have cd (k : ℕ) : cum (diff x) k = x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [cum,diff,ih]
  have dc (k : ℕ) : diff (cum x) k = x k := by cases k <;> simp [diff,cum]
  exact ⟨⟨p,q,extid _ (fun j => ((laws T q _ hq j).1.trans (cd _)).trans (hx j)),extid _ (fun j => ((laws T p _ hp j).2.trans (dc _)).trans (hx j))⟩, laws⟩

