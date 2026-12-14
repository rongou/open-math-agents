import OMAStatements.S_mo_270718
import Mathlib
open OMA.S_mo_270718
open SemidirectProduct
theorem OMA.solution : type_of% @OMA.S_mo_270718.main := by
 intro G H _ _ φ
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · intro P Q
   refine ⟨?_, ?_, ?_⟩
   · intro z; ext t <;> simp [act,P.one,Q.one]
   · intro a b z; apply Prod.ext
     · funext t; simp only [act, mul_left, mul_right, mul_inv_rev, inv_inv, map_mul, P.mul, mul_assoc, MulAut.mul_apply]
     · simp [act,Q.mul]
   · intro a x y h; exact ⟨fun t => P.mono _ (h.1 _), Q.mono _ h.2⟩
 · intro P R Q T a b
   exact ⟨fun _ _ h => ⟨fun t => a.mono (h.1 t), b.mono h.2⟩, fun s z => Prod.ext (funext fun t => a.eqv _ _) (b.eqv _ _)⟩
 · intros; rfl
 · intros; rfl
 · intro X P Q; constructor
   · rintro ⟨e, he⟩
     refine ⟨fun x => (e x).1 1, fun x => (e x).2, ?_, ?_, ?_⟩
     · intro g x; simp [he,act]; rfl
     · intro s x; exact congrArg Prod.snd (he s x)
     · dsimp only
       have hv (x t) : (e (X.act (inr t⁻¹) x)).1 1 = (e x).1 t := by simp [he,act,P.one]
       simp only [hv]; exact ⟨fun f y => ⟨e.symm (f,y), by simp, by simp⟩, fun x y => e.le_iff_le.symm⟩
   · rintro ⟨p,q,hp,hq,hs,ho⟩
     let F (x) := (fun t => p (X.act (inr t⁻¹) x), q x)
     have ord (x y) : F x ≤ F y ↔ x ≤ y := (ho x y).symm
     let e : X.X ≃o ((H → P.X) × Q.X) := { toEquiv := Equiv.ofBijective F ⟨fun x y h => le_antisymm ((ord _ _).mp h.le) ((ord _ _).mp h.ge), fun ⟨f,y⟩ => let ⟨x,h,k⟩ := hs f y; ⟨x,Prod.ext h k⟩⟩, map_rel_iff' := ord _ _ }
     refine ⟨e, fun s x => Prod.ext ?_ (hq s x)⟩
     funext t
     change p (X.act _ (X.act s x)) = P.act _ (p (X.act _ x))
     rw [← X.mul, ← hp, ← X.mul]
     congr 2
     apply SemidirectProduct.ext <;> simp
