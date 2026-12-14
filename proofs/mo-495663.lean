import OMAStatements.S_mo_495663
import Mathlib
open OMA.S_mo_495663
open Algebra
private theorem d {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (a b : R) (h : algebraMap R K a ≠ 0) (x : K) (k : x ∈ adjoin R ({algebraMap R K b / algebraMap R K a} : Set K)) : ∃ i : ℕ, ∃ c : R, algebraMap R K a ^ i * x = algebraMap R K c := by
 induction k using adjoin_induction with
 | mem y l =>
   obtain rfl := Set.mem_singleton_iff.mp l
   exact ⟨1,b,by field_simp⟩
 | algebraMap r => exact ⟨0,r,by simp⟩
 | add x y _ _ m n =>
   obtain ⟨i,c,o⟩ := m
   obtain ⟨j,d,p⟩ := n
   exact ⟨i+j,a^j*c+a^i*d,by simp only [map_add,map_mul,map_pow,←o,←p,pow_add]; ring⟩
 | mul x y _ _ m n =>
   obtain ⟨i,c,q⟩ := m
   obtain ⟨j,d,r⟩ := n
   exact ⟨i+j,c*d,by simp only [map_mul,←q,←r,pow_add]; ring⟩
theorem OMA.solution : type_of% @OMA.S_mo_495663.main := by
 intro R K _ _ _ _ _ _ a b v w u n q
 have l := IsFractionRing.injective R K
 have s : algebraMap R K a ≠ 0 := fun h => v (l (h.trans (map_zero _).symm))
 have t : algebraMap R K b ≠ 0 := fun h => w (l (h.trans (map_zero _).symm))
 constructor
 · rintro ⟨h,k⟩
   obtain ⟨i,c,o⟩ := d a b s _ h
   obtain ⟨j,d,f⟩ := d b a t _ k
   rw [←mul_assoc,←pow_add] at o f
   have g : b^(j+n)*c = a^(i+n)*d := by
     apply l
     simp only [map_mul,map_pow,←o,←f]; ring
   obtain ⟨e,h⟩ := (u.pow_left.pow_right : IsRelPrime (a^(i+n)) (b^(j+n))).dvd_of_dvd_mul_left ⟨d,g⟩
   refine ⟨e,?_⟩
   rw [h,map_mul,map_pow] at o
   exact (mul_left_cancel₀ (pow_ne_zero _ s) o).symm
 · rintro ⟨e,rfl⟩
   constructor <;> rw [←map_pow,←map_mul] <;> apply Subalgebra.algebraMap_mem
