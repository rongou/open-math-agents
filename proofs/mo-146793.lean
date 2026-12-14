import OMAStatements.S_mo_146793

open OMA.S_mo_146793

namespace OMA.P_mo_146793

universe u

theorem key {A : Type u} [Ring A] (B : Subring A) (K : Ideal A) [K.IsTwoSided] (c : A)
    (hc : ∀ a, c * a = a * c) (hcc : c * c = c) (hK : ∀ x ∈ K, c * x = 0)
    (hS : Sep (B.map (Ideal.Quotient.mk K))) :
    ∃ l : List (A × A), (l.map (fun p => p.1 * p.2)).sum = c ∧
      ∀ (a : A) (G : Type u) [AddCommGroup G] (f : A → A → G), Balanced B f →
        (l.map (fun p => f (a*p.1) p.2)).sum = (l.map (fun p => f p.1 (p.2*a))).sum := by
  obtain ⟨l, hl1, hl2⟩ := hS
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := K))
  have hs : ∀ u, Ideal.Quotient.mk K (s u) = u := Function.surjInv_eq _
  have hwd : ∀ x y, Ideal.Quotient.mk K x = Ideal.Quotient.mk K y → c * x = c * y := by
    intro x y h
    rw [Ideal.Quotient.eq] at h
    have := hK _ h
    rwa [mul_sub, sub_eq_zero] at this
  refine ⟨l.map (fun p => (c * s p.1, c * s p.2)), ?_, ?_⟩
  · rw [List.map_map]
    have hfun : ((fun p : A × A => p.1 * p.2) ∘ (fun p : (A ⧸ K) × (A ⧸ K) => (c * s p.1, c * s p.2)))
        = fun p => c * (s p.1 * s p.2) := by
      funext p
      simp only [Function.comp]
      rw [mul_assoc, ← mul_assoc (s p.1), ← hc, mul_assoc, ← mul_assoc, hcc]
    rw [hfun, List.sum_map_mul_left]
    have : c * (l.map (fun p => s p.1 * s p.2)).sum = c * 1 := by
      apply hwd
      rw [map_list_sum, List.map_map, map_one, ← hl1]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [hs]
    rw [this, mul_one]
  · intro a G _ f hf
    let g : (A ⧸ K) → (A ⧸ K) → G := fun u v => f (c * s u) (c * s v)
    have hbal : Balanced (B.map (Ideal.Quotient.mk K)) g := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y z
        show f (c * s (x + y)) (c * s z) = f (c * s x) (c * s z) + f (c * s y) (c * s z)
        rw [hwd (s (x + y)) (s x + s y) (by rw [map_add, hs, hs, hs]), mul_add, hf.1]
      · intro x y z
        show f (c * s x) (c * s (y + z)) = f (c * s x) (c * s y) + f (c * s x) (c * s z)
        rw [hwd (s (y + z)) (s y + s z) (by rw [map_add, hs, hs, hs]), mul_add, hf.2.1]
      · intro b x y
        obtain ⟨b0, hb0, hb⟩ := Subring.mem_map.1 b.2
        show f (c * s (x * b)) (c * s y) = f (c * s x) (c * s (b * y))
        rw [hwd (s (x * b)) (s x * b0) (by rw [map_mul, hs, hs, hb]),
          hwd (s (b * y)) (b0 * s y) (by rw [map_mul, hs, hs, hb]), ← mul_assoc,
          hf.2.2 ⟨b0, hb0⟩ (c * s x) (c * s y)]
        congr 1
        show b0 * (c * s y) = c * (b0 * s y)
        rw [← mul_assoc, ← hc, mul_assoc]
    have := hl2 (Ideal.Quotient.mk K a) G g hbal
    rw [List.map_map, List.map_map]
    convert this using 2
    · apply List.map_congr_left
      intro p _
      show f (a * (c * s p.1)) (c * s p.2) = f (c * s (Ideal.Quotient.mk K a * p.1)) (c * s p.2)
      rw [hwd (s (Ideal.Quotient.mk K a * p.1)) (a * s p.1) (by rw [map_mul, hs, hs]),
        ← mul_assoc, ← mul_assoc, hc a]
    · apply List.map_congr_left
      intro p _
      show f (c * s p.1) (c * s p.2 * a) = f (c * s p.1) (c * s (p.2 * Ideal.Quotient.mk K a))
      rw [hwd (s (p.2 * Ideal.Quotient.mk K a)) (s p.2 * a) (by rw [map_mul, hs, hs]),
        mul_assoc]

end OMA.P_mo_146793

theorem OMA.solution : type_of% @OMA.S_mo_146793.main := by
  intro A _ B I J _ _ hIJ e heB heI heJ hSJ hSI
  have hz : ∀ x, x ∈ I → x ∈ J → x = 0 := by
    intro x hxI hxJ
    have : x ∈ I ⊓ J := ⟨hxI, hxJ⟩
    rw [hIJ] at this
    exact (Submodule.mem_bot A).1 this
  have hc : ∀ a, e * a = a * e := by
    intro a
    have h1 : e * a * (1 - e) = 0 :=
      hz _ (I.mul_mem_right _ (I.mul_mem_right a heI)) (J.mul_mem_left _ heJ)
    have h2 : (1 - e) * a * e = 0 :=
      hz _ (I.mul_mem_left _ heI) (J.mul_mem_right _ (J.mul_mem_right a heJ))
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
    exact h1.trans h2.symm
  have hee : e * e = e := by
    have h : e * (1 - e) = 0 := hz _ (I.mul_mem_right _ heI) (J.mul_mem_left _ heJ)
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  obtain ⟨l1, h11, h12⟩ := OMA.P_mo_146793.key B J e hc hee
    (fun x hx => hz _ (I.mul_mem_right x heI) (J.mul_mem_left e hx)) hSJ
  obtain ⟨l2, h21, h22⟩ := OMA.P_mo_146793.key B I (1 - e)
    (fun a => by rw [sub_mul, mul_sub, one_mul, mul_one, hc])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hee, sub_self, sub_zero])
    (fun x hx => hz _ (I.mul_mem_left _ hx) (J.mul_mem_right x heJ)) hSI
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, h11, h21, add_sub_cancel]
  · intro a G _ f hf
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      h12 a G f hf, h22 a G f hf]
