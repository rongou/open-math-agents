import OMAStatements.S_mo_492780

open OMA.S_mo_492780

namespace OMA.P_mo_492780
def rep {H : Type*} [Group H] (a b : H) (j : Fin 4) : H :=
  if j = 0 then 1 else if j = 1 then b else if j = 2 then b * a else b * b

def words {H : Type*} [Group H] (a b : H) (p : Fin 6 × Fin 4) : H :=
  a ^ p.1.val * rep a b p.2

lemma stepAux {H : Type*} [Group H] {a b g : H} (ha : a ^ 6 = 1)
    (i : Fin 6) (j k : Fin 4) (n : ℕ) (h : rep a b j * g = a ^ n * rep a b k) :
    words a b (i,j) * g ∈ Set.range (words a b) := by
  refine ⟨(⟨(i.val+n)%6, Nat.mod_lt _ (by decide)⟩, k), ?_⟩
  simp only [words]
  rw [← pow_eq_pow_mod (i.val+n) ha, pow_add, mul_assoc, ← h, mul_assoc]

def pa : Equiv.Perm (Fin 9) where
  toFun := ![0,8,4,6,5,1,3,2,7]
  invFun := ![0,5,7,6,2,4,3,8,1]
  left_inv := by decide
  right_inv := by decide

def pb : Equiv.Perm (Fin 9) where
  toFun := ![0,2,1,7,6,8,5,4,3]
  invFun := ![0,2,1,8,7,6,4,3,5]
  left_inv := by decide
  right_inv := by decide

def pc : Equiv.Perm (Fin 9) where
  toFun := ![0,6,3,4,1,7,8,5,2]
  invFun := ![0,4,8,2,3,7,1,5,6]
  left_inv := by decide
  right_inv := by decide

def pf (i : Fin 3) : Equiv.Perm (Fin 9) :=
  if i = 0 then pa else if i = 1 then pb else pc

def hom : G →* Equiv.Perm (Fin 9) :=
  PresentedGroup.toGroup (f := pf) (by
    intro r hr
    rcases hr with ⟨i,j,rfl⟩ | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact (show ∀ i j : Fin 3, pf i * pf j * pf i * (pf j * pf i * pf j)⁻¹ = 1 from by decide) i j
    · simp only [map_mul, FreeGroup.lift_apply_of]
      decide)

lemma invStep {H : Type*} [Group H] {S : Set H} {g : H} (h6 : g ^ 6 = 1)
    (h : ∀ x ∈ S, x * g ∈ S) (x : H) (hx : x ∈ S) : x * g⁻¹ ∈ S := by
  have hh : g ^ 5 = g⁻¹ := by
    calc g ^ 5 = g ^ 6 * g⁻¹ := by group
         _ = g⁻¹ := by rw [h6, one_mul]
  rw [← hh]
  have h' := h _ (h _ (h _ (h _ (h x hx))))
  convert h' using 1 <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

end OMA.P_mo_492780

open OMA.P_mo_492780

theorem OMA.solution : type_of% @OMA.S_mo_492780.main := by
  let a : G := PresentedGroup.of 0
  let b : G := PresentedGroup.of 1
  let c : G := PresentedGroup.of 2
  have br (i j : Fin 3) : (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : G) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
    have h := PresentedGroup.one_of_mem (rels := relations)
      (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) (Or.inl ⟨i,j,rfl⟩)
    exact eq_of_mul_inv_eq_one (by simpa only [map_mul, map_inv, PresentedGroup.of] using h)
  have habc : a*b*c = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relations)
      (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) (Or.inr rfl)
    simpa only [a,b,c,map_mul, PresentedGroup.of] using h
  have hc : c = b⁻¹ * a⁻¹ := by
    calc c = (a*b)⁻¹ * (a*b*c) := by group
         _ = _ := by rw [habc]; group
  have hab : a*b*a = b*a*b := br 0 1
  have hac : a*c*a = c*a*c := br 0 2
  have hbc : b*c*b = c*b*c := br 1 2
  rw [hc] at hac hbc
  have hA : a*b⁻¹*a = (b^2)⁻¹ := by
    convert congrArg (fun x : G => x*a) hac using 1 <;> group
  have hB : b*a⁻¹*b = (a^2)⁻¹ := by
    convert congrArg (fun x : G => b*x) hbc using 1 <;> group
  have hX : (a*b⁻¹)^2 = (b^3)⁻¹ := by
    calc (a*b⁻¹)^2 = (a*b⁻¹*a)*b⁻¹ := by simp only [pow_two, mul_assoc]
         _ = _ := by rw [hA]; group
  have hY : (b*a⁻¹)^2 = (a^3)⁻¹ := by
    calc (b*a⁻¹)^2 = (b*a⁻¹*b)*a⁻¹ := by simp only [pow_two, mul_assoc]
         _ = _ := by rw [hB]; group
  have hCube : a^3 = (b^3)⁻¹ := by
    calc a^3 = ((b*a⁻¹)^2)⁻¹ := by rw [hY]; group
         _ = (a*b⁻¹)^2 := by simp only [pow_two, mul_inv_rev, inv_inv]
         _ = _ := hX
  have hcomm : (a*b)*a^3 = a^3*(a*b) := by
    calc (a*b)*a^3 = a*(b*a^3) := by group
         _ = a*(a^3*b) := by rw [hCube]; group
         _ = _ := by group
  have hsem : SemiconjBy (a*b) a b := by
    show a*b*a = b*(a*b)
    rw [← mul_assoc, hab]
  have hsame : a^3 = b^3 := mul_right_cancel (hcomm.symm.trans (hsem.pow_right 3))
  have ha6 : a^6 = 1 := by
    calc a^6 = a^3 * a^3 := by group
         _ = (b^3)⁻¹ * b^3 := congrArg₂ (· * ·) hCube hsame
         _ = 1 := by group
  have hb6 : b^6 = 1 := by
    rw [show b^6 = b^3*b^3 by group, ← hsame, ← show a^6 = a^3*a^3 by group, ha6]
  have h5 : a^5 = a⁻¹ := by
    calc a^5 = a^6*a⁻¹ := by group
         _ = _ := by rw [ha6,one_mul]
  have h4 : a^4 = (a^2)⁻¹ := by
    calc a^4 = a^6*(a^2)⁻¹ := by group
         _ = _ := by rw [ha6,one_mul]
  have h1 : a⁻¹*b*a⁻¹ = b^2 := by
    convert congrArg (fun x : G => x⁻¹) hA using 1 <;> group
  have haa : b*a*a = a^4*(b*b) := by
    calc b*a*a = b*a^2 := by simp [pow_two, mul_assoc]
         _ = b*a⁻¹*a^3 := by group
         _ = b*a⁻¹*b^3 := by rw [hsame]
         _ = (b*a⁻¹*b)*b^2 := by group
         _ = _ := by rw [hB, ← h4, pow_two]
  have hba : b*b*a = a^5*b := by
    rw [h5, ← pow_two, ← h1]; group
  let S := Set.range (words a b)
  have sa : ∀ x ∈ S, x*a ∈ S := by
    rintro x ⟨⟨i,j⟩,rfl⟩
    fin_cases j
    · exact stepAux ha6 i 0 0 1 (by simp [rep])
    · exact stepAux ha6 i 1 2 0 (by simp [rep])
    · exact stepAux ha6 i 2 3 4 (by simpa [rep] using haa)
    · exact stepAux ha6 i 3 1 5 (by simpa [rep] using hba)
  have sb : ∀ x ∈ S, x*b ∈ S := by
    rintro x ⟨⟨i,j⟩,rfl⟩
    fin_cases j
    · exact stepAux ha6 i 0 1 0 (by simp [rep])
    · exact stepAux ha6 i 1 3 0 (by simp [rep])
    · exact stepAux ha6 i 2 2 1 (by simpa [rep, ← mul_assoc] using hab.symm)
    · exact stepAux ha6 i 3 0 3 (by simpa [rep, pow_succ] using hsame.symm)
  let H : Subgroup G :=
    { carrier := {g | ∀ x ∈ S, x*g ∈ S ∧ x*g⁻¹ ∈ S}
      one_mem' := by simp
      mul_mem' := by intro g h hg hh x hx; exact ⟨by simpa [mul_assoc] using (hh _ (hg x hx).1).1,
        by simpa [mul_assoc] using (hg _ (hh x hx).2).2⟩
      inv_mem' := by intro g hg x hx; simpa using (hg x hx).symm }
  have ma : a ∈ H := fun x hx => ⟨sa x hx, invStep ha6 sa x hx⟩
  have mb : b ∈ H := fun x hx => ⟨sb x hx, invStep hb6 sb x hx⟩
  have mc : c ∈ H := by rw [hc]; exact H.mul_mem (H.inv_mem mb) (H.inv_mem ma)
  have sur : Function.Surjective (words a b) := by
    intro g
    have hg := PresentedGroup.generated_by relations H (by intro j; fin_cases j; exact ma; exact mb; exact mc) g
    have hOne : (1 : G) ∈ S := ⟨(0,0), by simp [words, rep]⟩
    change g ∈ S
    simpa only [one_mul] using (hg 1 hOne).1
  have hm (p : Fin 6 × Fin 4) : hom (words a b p) = words pa pb p := by
    simp only [words, map_mul, map_pow]
    have ha : hom a = pa := by simp [a, hom, pf]
    have hb : hom b = pb := by simp [b, hom, pf]
    have hr : hom (rep a b p.2) = rep pa pb p.2 := by
      unfold rep
      split
      · exact hom.map_one
      · split
        · exact hb
        · split
          · rw [map_mul, ha, hb]
          · rw [map_mul, hb]
    rw [ha, hr]
  have inj : Function.Injective (words a b) := by
    intro p q h
    apply (show Function.Injective (words pa pb) from by decide)
    rw [← hm, ← hm, h]
  refine ⟨by simpa using Nat.card_congr (Equiv.ofBijective _ ⟨inj,sur⟩).symm, ?_⟩
  change c*b*b*c*(c*a) = 1
  rw [hc]
  calc (b⁻¹*a⁻¹)*b*b*(b⁻¹*a⁻¹)*((b⁻¹*a⁻¹)*a) = b⁻¹*(a⁻¹*b*a⁻¹)*b⁻¹ := by group
       _ = 1 := by rw [h1]; group
