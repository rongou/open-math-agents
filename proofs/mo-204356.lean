import OMAStatements.S_mo_204356

open OMA.S_mo_204356

namespace OMA.P_mo_204356

lemma prog_mem (p q i j : ℤ) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    i*p+j*q ∈ progression p q := by
  unfold progression
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr hj⟩, rfl⟩

lemma prog_card (a d : ℤ) (ha : 3 ≤ a) (hd : 0 < d) :
    (progression (a*d) ((a+1)*d)).card = 9 := by
  unfold progression
  rw [Finset.card_image_of_injOn]
  · norm_num [Finset.card_product, Int.card_Icc] <;> decide
  · intro i hi j hj he
    have hi' := Finset.mem_product.mp hi
    have hj' := Finset.mem_product.mp hj
    have h₁ := Finset.mem_Icc.mp hi'.1
    have h₂ := Finset.mem_Icc.mp hi'.2
    have h₃ := Finset.mem_Icc.mp hj'.1
    have h₄ := Finset.mem_Icc.mp hj'.2
    change i.1*(a*d)+i.2*((a+1)*d) = j.1*(a*d)+j.2*((a+1)*d) at he
    have h : ((i.1+i.2-j.1-j.2)*a+(i.2-j.2))*d = 0 := by
      linear_combination he
    have h := (mul_eq_zero.mp h).resolve_right (ne_of_gt hd)
    have hs : i.1+i.2-j.1-j.2 = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have : i.1+i.2-j.1-j.2 ≤ -1 := by omega
        nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -1-(i.1+i.2-j.1-j.2) by omega)]
      · have : 1 ≤ i.1+i.2-j.1-j.2 := by omega
        nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ i.1+i.2-j.1-j.2-1 by omega)]
    rw [hs, zero_mul, zero_add] at h
    exact Prod.ext (by omega) (by omega)

lemma many (A : ℕ) (k z N : ℤ) (α ε : ℝ) (hk : 0 < k)
    (hN : (A:ℤ)*k ≤ N) (he : (A:ℝ)*|(k:ℝ)*α-z| ≤ ε) :
    A+1 ≤ (truncatedBohr α ε N).card := by
  classical
  let S := (Finset.Icc (0:ℤ) (A:ℤ)).image (fun i => i*k)
  have hc : S.card = A+1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun x y h => by
      exact mul_right_cancel₀ (ne_of_gt hk) h), Int.card_Icc]
    simp
  rw [← hc]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  have hi := Finset.mem_Icc.mp hi
  unfold truncatedBohr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, i*z, ?_⟩
  · have := mul_nonneg hi.1 (le_of_lt hk)
    have := mul_nonneg (Int.natCast_nonneg A) (le_of_lt hk)
    omega
  · exact (mul_le_mul_of_nonneg_right hi.2 hk.le).trans hN
  · push_cast
    rw [show (i:ℝ)*(k:ℝ)*α-(i:ℝ)*(z:ℝ) = (i:ℝ)*((k:ℝ)*α-z) by ring,
      abs_mul, abs_of_nonneg (by exact_mod_cast hi.1)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.2) (abs_nonneg _)).trans he

lemma ordered_case (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q)
    (L R : ℕ) (hLR : (L:ℤ)*p ≤ (R:ℤ)*q) :
      ∃ (α ε : ℝ) (N : ℤ), 0 < ε ∧
        boundedProgression p q L R ⊆ truncatedBohr α ε N ∧
        (truncatedBohr α ε N).card ≤ 3*(boundedProgression p q L R).card := by
  classical
  obtain ⟨u,v,huv⟩ := hc
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have huv' : (u:ℝ)*p+(v:ℝ)*q=1 := by exact_mod_cast huv
  let N : ℤ := (L:ℤ)*p+(R:ℤ)*q
  let α : ℝ := (u:ℝ)/q
  let ε : ℝ := ((L:ℝ)+1/2)/q
  refine ⟨α, ε, N, div_pos (by positivity) hq', ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hi := Finset.mem_Icc.mp hi
    have hj := Finset.mem_Icc.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, j*u-i*v, ?_⟩
    · dsimp [N]
      nlinarith [mul_le_mul_of_nonneg_right hi.1 hp.le, mul_le_mul_of_nonneg_right hj.1 hq.le]
    · dsimp [N]
      exact add_le_add (mul_le_mul_of_nonneg_right hi.2 hp.le) (mul_le_mul_of_nonneg_right hj.2 hq.le)
    · dsimp [α, ε]
      push_cast
      rw [show ((i:ℝ)*p+(j:ℝ)*q)*((u:ℝ)/q)-((j:ℝ)*u-(i:ℝ)*v) = (i:ℝ)/q by
        field_simp; linear_combination (i:ℝ)*huv', abs_div, abs_of_pos hq']
      apply div_le_div_of_nonneg_right _ hq'.le
      have h : |(i:ℝ)| ≤ (L:ℝ) := by
        apply abs_le.mpr
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      linarith
  · let P := boundedProgression p q L R
    let U := P ∪ P.image (fun n => n+2*(R:ℤ)*q) ∪ P.image (fun n => n-2*(R:ℤ)*q)
    have hU : truncatedBohr α ε N ⊆ U := by
      intro n hn
      obtain ⟨hn,hz⟩ := Finset.mem_filter.mp hn
      obtain ⟨z,hz⟩ := hz
      have hn := Finset.mem_Icc.mp hn
      let i : ℤ := n*u-z*q
      let j : ℤ := n*v+z*p
      have hnij : n=i*p+j*q := by dsimp [i,j]; linear_combination -n*huv
      have hi' : |(i:ℝ)| ≤ (L:ℝ)+1/2 := by
        dsimp [α,ε] at hz
        rw [show (n:ℝ)*((u:ℝ)/q)-(z:ℝ) = (i:ℝ)/q by dsimp [i]; push_cast; field_simp,
          abs_div, abs_of_pos hq', div_le_div_iff_of_pos_right hq'] at hz
        exact hz
      have hi : -(L:ℤ) ≤ i ∧ i ≤ (L:ℤ) := by
        have hh := abs_le.mp hi'
        constructor
        · by_contra! h
          have h' : i ≤ -(L:ℤ)-1 := by omega
          have h'' : (i:ℝ) ≤ -(L:ℝ)-1 := by exact_mod_cast h'
          linarith [hh.1]
        · by_contra! h
          have h' : (L:ℤ)+1 ≤ i := by omega
          have h'' : (L:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h'
          linarith [hh.2]
      have hj : -3*(R:ℤ) ≤ j ∧ j ≤ 3*(R:ℤ) := by
        dsimp [N] at hn
        constructor
        · by_contra! h
          nlinarith [mul_lt_mul_of_pos_right h hq, mul_le_mul_of_nonneg_right hi.2 hp.le, hn.1]
        · by_contra! h
          nlinarith [mul_lt_mul_of_pos_right h hq, mul_le_mul_of_nonneg_right hi.1 hp.le, hn.2]
      have memP (t : ℤ) (ht : -(R:ℤ) ≤ t ∧ t ≤ (R:ℤ)) : i*p+t*q ∈ P :=
        Finset.mem_image.mpr ⟨(i,t), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ht⟩, rfl⟩
      dsimp [U]
      by_cases h₁ : j < -(R:ℤ)
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨_, memP (j+2*(R:ℤ)) (by omega), by rw [hnij]; ring⟩
      · by_cases h₂ : (R:ℤ) < j
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          exact Finset.mem_image.mpr ⟨_, memP (j-2*(R:ℤ)) (by omega), by rw [hnij]; ring⟩
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hnij ▸ memP j (by omega)))))
    have hcard := Finset.card_le_card hU
    have h₁ := Finset.card_union_le P (P.image (fun n => n+2*(R:ℤ)*q))
    have h₂ := Finset.card_union_le (P ∪ P.image (fun n => n+2*(R:ℤ)*q)) (P.image (fun n => n-2*(R:ℤ)*q))
    have h₃ := Finset.card_image_le (s := P) (f := fun n => n+2*(R:ℤ)*q)
    have h₄ := Finset.card_image_le (s := P) (f := fun n => n-2*(R:ℤ)*q)
    dsimp [U] at hcard
    change _ ≤ 3*P.card
    omega

lemma swap (p q : ℤ) (L R : ℕ) :
    boundedProgression p q L R = boundedProgression q p R L := by
  ext n
  constructor <;> intro h <;> obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp h <;>
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij <;>
    exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_product.mpr ⟨hj,hi⟩,by dsimp; ring⟩

end OMA.P_mo_204356

open OMA.P_mo_204356

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  classical
  constructor
  · intro C hC
    obtain ⟨A,hA⟩ := exists_nat_gt (max (3:ℝ) (9*C))
    have hA₁ : (3:ℝ) < A := (le_max_left _ _).trans_lt hA
    have hA₂ : 9*C < (A:ℝ) := (le_max_right _ _).trans_lt hA
    have ha : (3:ℤ) ≤ A := by exact_mod_cast hA₁.le
    let M := A*(A+1)
    let d : ℤ := M
    have hd : 0 < d := by dsimp [d,M]; positivity
    refine ⟨(A:ℤ)*d, ((A:ℤ)+1)*d, prog_card A d ha hd, ?_⟩
    intro α ε N hε hsub
    rw [prog_card A d ha hd]
    have hp : (A:ℤ)*d ∈ truncatedBohr α ε N := hsub (by simpa using
      (prog_mem ((A:ℤ)*d) (((A:ℤ)+1)*d) 1 0 (by norm_num) (by norm_num)))
    have hdd : d ∈ truncatedBohr α ε N := hsub (by
      convert prog_mem ((A:ℤ)*d) (((A:ℤ)+1)*d) (-1) 1 (by norm_num) (by norm_num) using 1 <;> ring)
    obtain ⟨hN,⟨w,hw⟩⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,⟨z,hz⟩⟩ := Finset.mem_filter.mp hdd
    have hN := (Finset.mem_Icc.mp hN).2
    have hh : A+1 ≤ (truncatedBohr α ε N).card := by
      by_cases hsmall : ε < 1/((A:ℝ)+1)
      · have hlt : ((A:ℝ)+1)*ε < 1 := by
          have := (lt_div_iff₀ (show 0 < (A:ℝ)+1 by positivity)).mp hsmall
          linarith
        push_cast at hw
        have heq : (A:ℤ)*z=w := by
          have habs : |((A:ℝ)*(z:ℝ)-(w:ℝ))| < 1 := by
            apply abs_lt.mpr
            obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
            obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
            constructor <;> nlinarith [mul_le_mul_of_nonneg_left hz₁ (show 0 ≤ (A:ℝ) by positivity),
              mul_le_mul_of_nonneg_left hz₂ (show 0 ≤ (A:ℝ) by positivity)]
          have habs' : |(A:ℤ)*z-w| < 1 := by exact_mod_cast habs
          exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp habs')
        rw [← heq] at hw
        push_cast at hw
        rw [show (A:ℝ)*(d:ℝ)*α-(A:ℝ)*(z:ℝ) = (A:ℝ)*((d:ℝ)*α-z) by ring,
          abs_mul, abs_of_nonneg (show 0 ≤ (A:ℝ) by positivity)] at hw
        exact many A d z N α ε hd hN hw
      · obtain ⟨w,k,hk,hkM,hkε⟩ := Real.exists_int_int_abs_mul_sub_le α (n := M) (by dsimp [M]; exact Nat.mul_pos (by omega) (by omega))
        apply many A k w N α ε hk
        · exact (mul_le_mul_of_nonneg_left hkM (Int.natCast_nonneg A)).trans hN
        · apply (mul_le_mul_of_nonneg_left hkε (show 0 ≤ (A:ℝ) by positivity)).trans
          apply le_trans _ (le_of_not_gt hsmall)
          dsimp [M]
          push_cast
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          ring_nf
          linarith
    have hh' : (A:ℝ)+1 ≤ ((truncatedBohr α ε N).card:ℝ) := by exact_mod_cast hh
    push_cast
    linarith
  · intro p q hp hq hc L R
    by_cases h : (L:ℤ)*p ≤ (R:ℤ)*q
    · exact ordered_case p q hp hq hc L R h
    · rw [swap p q L R]
      exact ordered_case q p hq hp hc.symm R L (le_of_not_ge h)
