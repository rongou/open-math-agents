import OMAStatements.S_mo_132792
import Mathlib
open OMA.S_mo_132792
theorem OMA.solution : type_of% @OMA.S_mo_132792.main := by
 intro L M
 classical
 let j (s) (x : M.D s) : Option (Sigma M.D) := some ⟨s, x⟩
 have hj (s) : Function.Injective (j s) := fun x y h => by simpa [j] using h
 have I (k) (S : Fin k → L.S) : Function.Injective fun (b : ∀ i, M.D (S i)) i => j _ (b i) := fun b b' h => funext fun i => hj _ (congrFun h i)
 let N : Flat L := ⟨_, fun f => Function.extend (fun b i => j _ (b i)) (fun b => j _ (M.fn f b)) fun _ => none, fun r a => ∃ b, (fun i => j _ (b i)) = a ∧ M.rel r b, fun s x => ∃ y, j s y = x⟩
 have tm {n c s} (t : @T L n c s) (e) : eval N (fun i => j _ (e i)) (erase t) = j _ (val M e t) := by
   induction t with
   | var => rfl
   | app f a ih => simp only [erase, eval, val, ih]; exact (I _ _).extend_apply (fun b => j _ (M.fn f b)) (fun _ => none) _
 refine ⟨N, j, fun p => ?_⟩
 induction p with
 | eq => intro e; simp only [tr, holds, sat, tm]; exact (hj _).eq_iff
 | rel => intro e; simp only [tr, holds, sat, tm]; exact ⟨fun ⟨b, h, hb⟩ => I _ _ h ▸ hb, fun h => ⟨_, rfl, h⟩⟩
 | neg _ ih => exact fun e => not_congr (ih e)
 | conj _ _ h k => exact fun e => and_congr (h e) (k e)
 | @ex n c s p ih =>
   intro e
   have a (y) : (fun i => Fin.cases (j s y) (fun i => j _ (e i)) i) = fun i => j (Fin.cases s c i) (Fin.cases y e i) := funext fun i => i.cases rfl fun _ => rfl
   simp only [tr, holds, sat, eval, Fin.cases_zero]
   exact ⟨fun ⟨_, ⟨y, rfl⟩, k⟩ => ⟨y, (ih _).1 (a y ▸ k)⟩, fun ⟨y, k⟩ => ⟨_, ⟨y, rfl⟩, a y ▸ (ih _).2 k⟩⟩
