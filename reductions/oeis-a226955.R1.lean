import OMAStatements.S_oeis_a226955
import Mathlib

namespace OMA.R_oeis_a226955_R1

open OMA.S_oeis_a226955 Finset Filter

/-- The normalized major-arc contribution grows along the factorials. The
frequency h/M is selected if some q ≤ n+1 has distance from qh to Mℤ at most n+1. -/
def H1 : Prop := ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
  let N := n.factorial
  let M := 3*N+1
  let I := (Icc 1 N).filter (fun x => x^3≤N)
  let W := fun h : ZMod M => ZMod.stdAddChar (h*(-(N : ZMod M))) *
    (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3
  let major := univ.filter (fun h : ZMod M => ((Icc 1 (n+1)).filter
    (fun q => let r := (q*h.val)%M; min r (M-r) ≤ n+1)).Nonempty)
  (M : ℝ)*B < (∑ h ∈ major, W h).re

/-- Complementary frequencies cancel at most half of the real main term. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let N := n.factorial
  let M := 3*N+1
  let I := (Icc 1 N).filter (fun x => x^3≤N)
  let W := fun h : ZMod M => ZMod.stdAddChar (h*(-(N : ZMod M))) *
    (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3
  let major := univ.filter (fun h : ZMod M => ((Icc 1 (n+1)).filter
    (fun q => let r := (q*h.val)%M; min r (M-r) ≤ n+1)).Nonempty)
  (-(∑ h ∈ major, W h).re ≤ 2*(∑ h ∈ majorᶜ, W h).re)

/-- Exact cubic Fourier inversion on the finite cyclic group. The cube
cutoff ensures that congruence detects integer equality. -/
lemma inversion (N : ℕ) (I : Finset ℕ) (small : ∀ x ∈ I, x^3≤N) :
    let M := 3*N+1
    (∑ h : ZMod M, ZMod.stdAddChar (h*(-(N : ZMod M))) *
      (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3) =
      (M:ℂ)*((I ×ˢ I ×ˢ I).filter (fun t => t.1^3+t.2.1^3+t.2.2^3=N)).card := by
  let M := 3*N+1
  let box := I ×ˢ I ×ˢ I
  let s := fun t : ℕ × ℕ × ℕ => t.1^3+t.2.1^3+t.2.2^3
  let phase := fun (h : ZMod M) (t : ℕ × ℕ × ℕ) =>
    ZMod.stdAddChar (h*((s t : ZMod M)-(N : ZMod M)))
  let W := fun h : ZMod M => ZMod.stdAddChar (h*(-(N : ZMod M))) *
    (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3
  have expand (h : ZMod M) : W h=∑ t ∈ box, phase h t := by
    dsimp only [W,box,phase,s]
    rw [show (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3 =
      (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))*
      (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))*
      (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M))) by ring]
    simp only [sum_mul, mul_sum, sum_product]
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy
    apply sum_congr rfl; intro z hz
    simp only [← AddChar.map_add_eq_mul, Nat.cast_add]
    congr 1
    ring
  have orth (t : ℕ×ℕ×ℕ) (ht : t∈box) : (∑ h : ZMod M, phase h t) =
      if s t=N then (M:ℂ) else 0 := by
    obtain ⟨hx,hy,hz⟩ := (show t.1∈I ∧ t.2.1∈I ∧ t.2.2∈I by simpa [box] using ht)
    have sm : s t<M := by dsimp [s,M]; have := small _ hx; have := small _ hy; have := small _ hz; omega
    have nm : N<M := by dsimp [M]; omega
    have iffEq : (s t : ZMod M)-(N : ZMod M)=0 ↔ s t=N := by
      rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt nm]
    dsimp only [phase]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M),ZMod.card]
    by_cases h : s t=N <;> simp [iffEq,h]
  change (∑ h, W h) = (M:ℂ)*(box.filter (fun t => s t=N)).card
  calc
    _ = ∑ h, ∑ t ∈ box, phase h t := sum_congr rfl (fun h _ => expand h)
    _ = ∑ t ∈ box, ∑ h, phase h t := sum_comm
    _ = ∑ t ∈ box, (if s t=N then (M:ℂ) else 0) := sum_congr rfl orth
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

/-- Each unordered solution gives at least one and at most six ordered ones,
including solutions with a repeated coordinate. -/
lemma compare_counts (n : ℕ) :
    let N := n.factorial
    let I := (Icc 1 N).filter (fun x => x^3≤N)
    let U := (I ×ˢ I ×ˢ I).filter (fun t => t.1^3+t.2.1^3+t.2.2^3=N)
    a n ≤ U.card ∧ U.card ≤ 6*a n := by
  let N := n.factorial
  let J := Icc 1 N
  let I := J.filter (fun x => x^3≤N)
  let U := (I ×ˢ I ×ˢ I).filter (fun t => t.1^3+t.2.1^3+t.2.2^3=N)
  let T := (J ×ˢ J ×ˢ J).filter (fun t => t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ t.1^3+t.2.1^3+t.2.2^3=N)
  let ways := fun t : ℕ×ℕ×ℕ =>
    let (x,y,z) := t
    [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)].toFinset
  change T.card≤U.card ∧ U.card≤6*T.card
  constructor
  · apply card_le_card
    rintro ⟨x,y,z⟩ h
    simp only [T, mem_filter, mem_product] at h
    simp only [U,I,mem_filter,mem_product]
    exact ⟨⟨⟨h.1.1,by omega⟩,⟨h.1.2.1,by omega⟩,h.1.2.2,by omega⟩,h.2.2.2⟩
  have cover : U ⊆ T.biUnion ways := by
    rintro ⟨x,y,z⟩ h
    simp only [U,I,mem_filter,mem_product] at h
    obtain ⟨⟨⟨hx,_⟩,⟨hy,_⟩,hz,_⟩,sum⟩ := h
    have place (i j k : ℕ) (hi : i∈J) (hj : j∈J) (hk : k∈J) (ij : i≤j) (jk : j≤k)
        (eq : i^3+j^3+k^3=N) (perm : (x,y,z)∈ways (i,j,k)) : (x,y,z)∈T.biUnion ways := by
      apply mem_biUnion.mpr
      refine ⟨(i,j,k),?_,perm⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,ij,jk,eq⟩
    rcases le_total x y with hxy|hyx <;> rcases le_total y z with hyz|hzy <;>
      rcases le_total x z with hxz|hzx
    all_goals first
      | exact place x y z hx hy hz (by omega) (by omega) (by omega) (by simp [ways])
      | exact place x z y hx hz hy (by omega) (by omega) (by omega) (by simp [ways])
      | exact place y x z hy hx hz (by omega) (by omega) (by omega) (by simp [ways])
      | exact place y z x hy hz hx (by omega) (by omega) (by omega) (by simp [ways])
      | exact place z x y hz hx hy (by omega) (by omega) (by omega) (by simp [ways])
      | exact place z y x hz hy hx (by omega) (by omega) (by omega) (by simp [ways])
  have size (t : ℕ×ℕ×ℕ) : (ways t).card ≤ 6 := by
    obtain ⟨x,y,z⟩ := t
    exact List.toFinset_card_le [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ t ∈ T, (ways t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, 6 := sum_le_sum (fun t _ => size t)
    _ = _ := by simp [Nat.mul_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226955.main := by
  intro mainArc errorArc t
  have growth : ∀ᶠ n : ℕ in atTop, t<a n := by
    filter_upwards [mainArc (12*(t+1)),errorArc] with n large err
    let N := n.factorial
    let M := 3*N+1
    let I := (Icc 1 N).filter (fun x => x^3≤N)
    let W := fun h : ZMod M => ZMod.stdAddChar (h*(-(N : ZMod M))) *
      (∑ x ∈ I, ZMod.stdAddChar (h*((x^3 : ℕ) : ZMod M)))^3
    let major := univ.filter (fun h : ZMod M => ((Icc 1 (n+1)).filter
      (fun q => let r := (q*h.val)%M; min r (M-r) ≤ n+1)).Nonempty)
    let U := (I ×ˢ I ×ˢ I).filter (fun t => t.1^3+t.2.1^3+t.2.2^3=N)
    let A := (∑ h ∈ major,W h).re
    let E := (∑ h ∈ majorᶜ,W h).re
    change (M:ℝ)*(12*(t+1):ℕ)<A at large
    change -A≤2*E at err
    have inv : (∑ h, W h)=(M:ℂ)*U.card :=
      inversion N I (fun x hx => (mem_filter.mp hx).2)
    have eq : A+E=(M:ℝ)*U.card := by
      change (∑ h ∈ major,W h).re+(∑ h ∈ majorᶜ,W h).re=_
      rw [←Complex.add_re, sum_add_sum_compl, inv]
      simp
    have upper : U.card ≤ 6*a n := (compare_counts n).2
    by_contra! le
    have num : (U.card:ℝ)≤6*t := by exact_mod_cast upper.trans (Nat.mul_le_mul_left 6 le)
    have mp : 0<(M:ℝ) := by dsimp [M]; positivity
    push_cast at large
    nlinarith only [large, err, eq, mul_le_mul_of_nonneg_left num mp.le, mp]
  obtain ⟨B,hB⟩ := eventually_atTop.mp growth
  apply (Set.finite_Iio B).subset
  rintro n ⟨_,eq⟩
  change n<B
  by_contra! ge
  have := hB n ge
  omega

end OMA.R_oeis_a226955_R1
