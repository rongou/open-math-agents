import OMAStatements.S_arxiv_2210_14883
import Mathlib
open OMA.S_arxiv_2210_14883
namespace YProof
variable {K : Type*} [Field K] {n : ℕ}
noncomputable def L : Mat2 K n →* Mat3 K n where
 toFun:=e12
 map_one':=by ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [e12,Matrix.one_apply,Prod.ext_iff]; split_ifs <;> simp_all
 map_mul' x y:=by ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [e12,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,Finset.sum_ite_irrel]
noncomputable def R : Mat2 K n →* Mat3 K n where
 toFun:=e23
 map_one':=by ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [e23,Matrix.one_apply,Prod.ext_iff]; split_ifs <;> simp_all
 map_mul' x y:=by ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [e23,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,Finset.sum_ite_irrel]
lemma canc (F : Mat2 K n →* Mat3 K n) (u : (Mat2 K n)ˣ) : F u.val * F (↑u⁻¹) = 1 := by rw [← F.map_mul,Units.mul_inv,F.map_one]
lemma ids (u w v : (Mat2 K n)ˣ) :
 (ybc u.val w.val v.val*R (↑u⁻¹)+L u.val*ybc u⁻¹.val v.val w.val=0) ∧
 (ybc u.val w.val v.val*L (↑v⁻¹)+R v.val*ybc w.val u.val v⁻¹.val=0) := by
 unfold ybc
 change ((L _*R _*L _-R _*L _*R _)*R _+L _*(L _*R _*L _-R _*L _*R _)=0) ∧ ((L _*R _*L _-R _*L _*R _)*L _+R _*(L _*R _*L _-R _*L _*R _)=0)
 constructor <;> simp only [sub_mul,mul_sub,mul_assoc,canc,mul_one] <;> simp only [←mul_assoc,canc,one_mul] <;> abel
lemma nexts (u w v : (Mat2 K n)ˣ) (h : ybc u.val w.val v.val=0) : ybc w.val u.val v⁻¹.val=0 ∧ ybc u⁻¹.val v.val w.val=0 := by
 obtain ⟨a,b⟩:=ids u w v; rw [h,zero_mul,zero_add] at a b; constructor
 · have q:=congrArg (fun x=>R (↑v⁻¹)*x) b; rw [←mul_assoc,←R.map_mul,Units.inv_mul,R.map_one,one_mul,mul_zero] at q; exact q
 · have q:=congrArg (fun x=>L (↑u⁻¹)*x) a; rw [←mul_assoc,←L.map_mul,Units.inv_mul,L.map_one,one_mul,mul_zero] at q; exact q
end YProof
open YProof
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
 intro K _ n u v w
 have A (x y z:(Mat2 K n)ˣ): ybc x.val y.val z.val=0 ↔ ybc y.val x.val z⁻¹.val=0 := ⟨fun h=>(nexts x y z h).1,fun h=>by simpa only [inv_inv] using (nexts y x z⁻¹ h).1⟩
 have B (x y z:(Mat2 K n)ˣ): ybc x.val y.val z.val=0 ↔ ybc x⁻¹.val z.val y.val=0 := ⟨fun h=>(nexts x y z h).2,fun h=>by simpa only [inv_inv] using (nexts x⁻¹ z y h).2⟩
 refine ⟨ids u w v,A u w v,B u w v,(B u w v).trans ((A u⁻¹ v w).trans (B v u⁻¹ w⁻¹)),(B u w v).trans (A u⁻¹ v w),(A u w v).trans (B w u v⁻¹),?_⟩
 unfold ybc
 change (L 1*R _*L _-R _*L _*R 1=0) ∧ (L _*R _*L 1-R 1*L _*R _=0) ∧ (L _*R 1*L _-R _*L 1*R _=0) ∧ (L _*R 1*L _-R _*L 1*R _=0)
 simp only [L.map_one,R.map_one,one_mul,mul_one,←L.map_mul,←R.map_mul,Units.inv_mul,Units.mul_inv,sub_self,and_self]
