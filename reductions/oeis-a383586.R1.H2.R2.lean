import OMAReductions.R_oeis_a383586_R1

-- Reservoir-padding argument reused from @Air-crypto, PR168638.
-- All auxiliary definitions are local to the proof.
namespace OMA.PouringTail5
open OMA.S_oeis_a383586

theorem reservoir_tail (x y z d : ℕ)
    (fail : ¬ canEmptyWithin d (![x,y,z,2^d*(x+y+z)+1-(x+y+z)])) :
    ∀ S : ℕ, 2^d*(x+y+z) < S → ¬ diameterAtMost S d := by
  let lowerSum (a : State) (j : Fin 4) : ℕ := ∑ i ∈ Finset.Iio j, a i
  have le_prefix {i j : Fin 4} (a : State) (h : i < j) : a i ≤ lowerSum a j := by
    exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_Iio.mpr h)
  have grows_at_most (a b : State) (move : pour a b) (j : Fin 4) :
      lowerSum b j ≤ 2 * lowerSum a j := by
    obtain ⟨i,l,ne,_,rfl⟩ := move
    unfold lowerSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : x = l
    · subst x
      simp only [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      by_cases e : x=i
      · subst x
        simp
      · rw [Function.update_of_ne e]
        omega
  have prefix_formula (a : State) (j : Fin 4) :
      lowerSum a j = (![0, a 0, a 0+a 1, a 0+a 1+a 2] : Fin 4 → ℕ) j := by
    have h (j : Fin 4) : lowerSum a j = ∑ i : Fin 4, if i < j then a i else 0 := by
      have hs : Finset.Iio j = Finset.univ.filter (fun i : Fin 4 => i < j) := by ext; simp
      dsimp only [lowerSum]
      rw [hs,Finset.sum_filter]
    rw [h,Fin.sum_univ_four]
    fin_cases j <;> simp
  let transfer (a : State) (i j : Fin 4) : State :=
    Function.update (Function.update a i (2*a i)) j (a j-a i)
  let triple (s x y z : ℕ) : State := ![x,y,z,s-(x+y+z)]
  have total_triple {s x y z : ℕ} (h : x+y+z ≤ s) :
      total (triple s x y z) = s := by
    simp [total,triple,Fin.sum_univ_four]
    omega
  let pad (a : State) (t : ℕ) := Function.update a (3 : Fin 4) (a 3+t)
  have preserve_total {a b : State} (move : pour a b) : total b = total a := by
    obtain ⟨i,j,ne,h,rfl⟩ := move
    fin_cases i <;> fin_cases j <;>
      simp_all [total,Fin.sum_univ_four,Function.update] <;> omega
  have unpad {a : State} {t d : ℕ} (h : 2^d * lowerSum a 3 < total a) :
      canEmptyWithin d (pad a t) → canEmptyWithin d a := by
    have nz {a : State} {t : ℕ} : hasZero (pad a t) → hasZero a := by
      rintro ⟨i,hi⟩
      by_cases e : i=3
      · subst i
        simp [pad] at hi
        exact ⟨3,hi.1⟩
      · exact ⟨i,by simpa [pad,e,Function.update_of_ne] using hi⟩
    induction d generalizing a with
    | zero => exact nz
    | succ d ih =>
      rintro (z|⟨_,⟨i,j,hij,le,rfl⟩,good⟩)
      · exact Or.inl (nz z)
      · have sum : total a = lowerSum a 3+a 3 := by
          rw [prefix_formula]
          simp [total,Fin.sum_univ_four]
        have p : 0<2^d := by positivity
        have mult : 2 * lowerSum a 3 ≤ 2^(d+1) * lowerSum a 3 := by
          apply Nat.mul_le_mul_right
          rw [pow_succ];omega
        have big : lowerSum a 3 < a 3 := by omega
        have largest (x : Fin 4) (hl : x ≠ 3) : a x < a 3 := by
          apply lt_of_le_of_lt (le_prefix a ?_) big
          have : x < (3 : Fin 4) := by omega
          exact this
        have hi : i ≠ 3 := by
          rintro rfl
          have lt := largest j hij.symm
          simp [pad,hij.symm,Function.update_of_ne] at le
          omega
        have legal : a i ≤ a j := by
          by_cases e : j=3
          · subst j; exact (largest i hi).le
          · simpa [pad,hi,e,Function.update_of_ne] using le
        let b := transfer a i j
        have move : pour a b := ⟨i,j,hij,legal,rfl⟩
        have ident : transfer (pad a t) i j = pad b t := by
          funext k
          by_cases e : j=3
          · subst j
            by_cases k3 : k=3
            · subst k; simp [b,transfer,pad,hi,Function.update_of_ne];omega
            · by_cases ki : k=i
              · subst k;simp [b,transfer,pad,hi,Function.update_of_ne]
              · simp [b,transfer,pad,k3,ki,Function.update_of_ne]
          · by_cases k3 : k=3
            · subst k;simp [b,transfer,pad,e,hi,Ne.symm e,Ne.symm hi,Function.update_of_ne]
            · by_cases kj : k=j
              · subst k;simp [b,transfer,pad,e,hi,Function.update_of_ne]
              · by_cases ki : k=i
                · subst k;simp [b,transfer,pad,e,hi,hij,Function.update_of_ne]
                · simp [b,transfer,pad,k3,kj,ki,Function.update_of_ne]
        have next : 2^d * lowerSum b 3 < total b := by
          rw [preserve_total move]
          have bound := Nat.mul_le_mul_left (2^d) (grows_at_most a b move 3)
          rw [← Nat.mul_assoc,← pow_succ] at bound
          exact lt_of_le_of_lt bound h
        refine Or.inr ⟨b,move,ih next ?_⟩
        change canEmptyWithin d (transfer (pad a t) i j) at good
        rwa [ident] at good
  let B := 2^d*(x+y+z)+1
  intro S large all
  have pos : 0 < 2^d := by positivity
  have le := Nat.mul_le_mul_right (x+y+z) (show 1 ≤ 2^d from pos)
  simp only [one_mul] at le
  have hb : x+y+z ≤ B := by dsimp [B];omega
  have hs : x+y+z ≤ S := by omega
  have hp : pad (triple B x y z) (S-B) = triple S x y z := by
    funext i
    fin_cases i <;> simp [pad,triple,Function.update]
    dsimp [B] at *
    omega
  have hB : 2^d*lowerSum (triple B x y z) 3 < total (triple B x y z) := by
    rw [prefix_formula,total_triple hb]
    simpa [triple,B]
  apply fail (unpad (t:=S-B) hB ?_)
  rw [hp]
  exact all _ (total_triple hs)

lemma one_move_iff (a : State) : canEmptyWithin 1 a ↔
    hasZero a ∨ ∃ i j : Fin 4, i ≠ j ∧ a i = a j := by
  constructor
  · rintro (hz | ⟨b, ⟨i,j,hij,hle,rfl⟩, k, hk⟩)
    · exact Or.inl hz
    · by_cases hkj : k = j
      · subst k
        simp only [Function.update_self] at hk
        exact Or.inr ⟨i,j,hij,by omega⟩
      · rw [Function.update_of_ne hkj] at hk
        by_cases hki : k = i
        · subst k
          simp only [Function.update_self] at hk
          exact Or.inl ⟨i,by omega⟩
        · exact Or.inl ⟨k,by simpa only [Function.update_of_ne hki] using hk⟩
  · rintro (hz | ⟨i,j,hij,heq⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_,⟨i,j,hij,heq.le,rfl⟩,j,by simp [heq]⟩

lemma one_bool_iff (a : State) :
    (a 0 == 0 || a 1 == 0 || a 2 == 0 || a 3 == 0 ||
      a 0 == a 1 || a 0 == a 2 || a 0 == a 3 ||
      a 1 == a 2 || a 1 == a 3 || a 2 == a 3) = true ↔ canEmptyWithin 1 a := by
  rw [one_move_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, hasZero, Fin.exists_fin_succ]
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
  simp_all <;> omega


-- Boolean move search from @Air-crypto, PR168638, with local helper definitions.
lemma fast_iff (d : ℕ) (a : State) :
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
  (fun x y z w => x == 0 || y == 0 || z == 0 || w == 0 || x == y || x == z || x == w || y == z || y == w || z == w)
  (fun _ rec x y z w => (x == 0 || y == 0 || z == 0 || w == 0) || (decide (x ≤ y) && rec (2*x) (y-x) z w ||
  decide (x ≤ z) && rec (2*x) y (z-x) w ||
  decide (x ≤ w) && rec (2*x) y z (w-x) ||
  decide (y ≤ x) && rec (x-y) (2*y) z w ||
  decide (y ≤ z) && rec x (2*y) (z-y) w ||
  decide (y ≤ w) && rec x (2*y) z (w-y) ||
  decide (z ≤ x) && rec (x-z) y (2*z) w ||
  decide (z ≤ y) && rec x (y-z) (2*z) w ||
  decide (z ≤ w) && rec x y (2*z) (w-z) ||
  decide (w ≤ x) && rec (x-w) y z (2*w) ||
  decide (w ≤ y) && rec x (y-w) z (2*w) ||
  decide (w ≤ z) && rec x y (z-w) (2*w)))) d (a 0) (a 1) (a 2) (a 3) = true ↔ canEmptyWithin (d+1) a := by
  let transfer (a : State) (i j : Fin 4) : State :=
    Function.update (Function.update a i (2*a i)) j (a j-a i)
  let fastMoves (rec : ℕ → ℕ → ℕ → ℕ → Bool) (x y z w : ℕ) : Bool :=
    decide (x ≤ y) && rec (2*x) (y-x) z w ||
    decide (x ≤ z) && rec (2*x) y (z-x) w ||
    decide (x ≤ w) && rec (2*x) y z (w-x) ||
    decide (y ≤ x) && rec (x-y) (2*y) z w ||
    decide (y ≤ z) && rec x (2*y) (z-y) w ||
    decide (y ≤ w) && rec x (2*y) z (w-y) ||
    decide (z ≤ x) && rec (x-z) y (2*z) w ||
    decide (z ≤ y) && rec x (y-z) (2*z) w ||
    decide (z ≤ w) && rec x y (2*z) (w-z) ||
    decide (w ≤ x) && rec (x-w) y z (2*w) ||
    decide (w ≤ y) && rec x (y-w) z (2*w) ||
    decide (w ≤ z) && rec x y (z-w) (2*w)
  let has0 (x y z w : ℕ) := x == 0 || y == 0 || z == 0 || w == 0
  let fast (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun x y z w => x == 0 || y == 0 || z == 0 || w == 0 || x == y || x == z || x == w || y == z || y == w || z == w)
      (fun _ rec x y z w => has0 x y z w || fastMoves rec x y z w) n
  have zero_iff (a : State) : has0 (a 0) (a 1) (a 2) (a 3) = true ↔ hasZero a := by
    simp only [has0,Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro (((h|h)|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i <;> tauto
  change fast d (a 0) (a 1) (a 2) (a 3) = true ↔ canEmptyWithin (d+1) a
  induction d generalizing a with
  | zero => exact one_bool_iff a
  | succ d ih =>
    change (has0 _ _ _ _ || fastMoves (fast d) _ _ _ _) = true ↔ _
    rw [Bool.or_eq_true,zero_iff]
    simp only [fastMoves,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · rcases h with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
        · refine Or.inr ⟨transfer a 0 1,⟨0,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 0 2,⟨0,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 0 3,⟨0,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 0,⟨1,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 2,⟨1,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 3,⟨1,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 0,⟨2,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 1,⟨2,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 3,⟨2,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 0,⟨3,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 1,⟨3,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 2,⟨3,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
    · rintro (z|⟨_,⟨i,j,ne,le,rfl⟩,good⟩)
      · exact Or.inl z
      · right
        change canEmptyWithin (d+1) (transfer a i j) at good
        have val := (ih _).mpr good
        fin_cases i <;> fin_cases j <;> first | contradiction | skip
        · left; left; left; left; left; left; left; left; left; left; left; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; right; exact ⟨le,val⟩
        · left; left; right; exact ⟨le,val⟩
        · left; right; exact ⟨le,val⟩
        · right; exact ⟨le,val⟩



set_option maxHeartbeats 8000000 in
lemma bad_state (d w x y z : ℕ)
    (cert : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
  (fun x y z w => x == 0 || y == 0 || z == 0 || w == 0 || x == y || x == z || x == w || y == z || y == w || z == w)
  (fun _ rec x y z w => (x == 0 || y == 0 || z == 0 || w == 0) || (decide (x ≤ y) && rec (2*x) (y-x) z w ||
  decide (x ≤ z) && rec (2*x) y (z-x) w ||
  decide (x ≤ w) && rec (2*x) y z (w-x) ||
  decide (y ≤ x) && rec (x-y) (2*y) z w ||
  decide (y ≤ z) && rec x (2*y) (z-y) w ||
  decide (y ≤ w) && rec x (2*y) z (w-y) ||
  decide (z ≤ x) && rec (x-z) y (2*z) w ||
  decide (z ≤ y) && rec x (y-z) (2*z) w ||
  decide (z ≤ w) && rec x y (2*z) (w-z) ||
  decide (w ≤ x) && rec (x-w) y z (2*w) ||
  decide (w ≤ y) && rec x (y-w) z (2*w) ||
  decide (w ≤ z) && rec x y (z-w) (2*w)))) d w x y z = false) : ¬ canEmptyWithin (d+1) ![w,x,y,z] := by
  intro h
  have yes := (fast_iff d _).mpr h
  exact Bool.false_ne_true (cert.symm.trans yes)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_205 (S : ℕ) (hlo : 205 ≤ S) (hhi : S < 221) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 42 68 94 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 112 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 7 57 69 75 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 115 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 9 34 67 100 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 118 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 119 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 120 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 68 102 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 61 118 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 77 95 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 53 70 93 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 113 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 73 113 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 37 58 124 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_221 (S : ℕ) (hlo : 221 ≤ S) (hhi : S < 237) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 158 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 73 116 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 33 74 115 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 45 71 107 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 162 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 55 73 97 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 133 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 76 119 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 135 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 167 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 137 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 33 76 122 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 139 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 171 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 142 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 39 63 133 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_237 (S : ℕ) (hlo : 237 ≤ S) (hhi : S < 253) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 39 63 134 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 61 141 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 61 142 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 82 125 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 61 144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 33 83 125 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 180 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 181 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 140 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 141 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 184 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 82 133 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 186 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 83 132 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 68 139 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 147 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_253 (S : ℕ) (hlo : 253 ≤ S) (hhi : S < 269) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 190 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 191 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 193 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 194 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 39 63 155 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 77 138 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 197 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 45 71 144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 37 88 136 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 37 88 137 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 88 143 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 45 71 148 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 203 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 55 73 138 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 80 153 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_269 (S : ℕ) (hlo : 269 ≤ S) (hhi : S < 285) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 206 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 207 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 208 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 179 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 91 146 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 211 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 182 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 83 158 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 214 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 167 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 216 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 217 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 187 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 177 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 220 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 221 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_285 (S : ℕ) (hlo : 285 ≤ S) (hhi : S < 301) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 7 57 69 152 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 223 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 224 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 61 191 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 226 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 227 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 197 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 229 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 230 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 77 173 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 232 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 233 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 234 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 77 177 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 236 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 237 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_301 (S : ℕ) (hlo : 301 ≤ S) (hhi : S < 317) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 238 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 239 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 240 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 241 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 43 77 184 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 243 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 214 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 245 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 246 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 247 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 248 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 249 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 250 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 251 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 252 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 253 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_317 (S : ℕ) (hlo : 317 ≤ S) (hhi : S < 333) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 34 59 223 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 255 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 256 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 257 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 228 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 259 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 260 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 213 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 262 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 263 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 216 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 265 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 266 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 267 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 268 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 269 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_333 (S : ℕ) (hlo : 333 ≤ S) (hhi : S < 349) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 270 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 271 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 272 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 273 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 274 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 275 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 276 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 277 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 278 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 279 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 280 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 281 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 282 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 252 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 284 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 285 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_349 (S : ℕ) (hlo : 349 ≤ S) (hhi : S < 365) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 286 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 287 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 288 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 289 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 290 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 291 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 292 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 293 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 32 72 252 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 295 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 296 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 297 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 298 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 299 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 300 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 301 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_365 (S : ℕ) (hlo : 365 ≤ S) (hhi : S < 381) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 302 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 303 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 304 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 305 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 258 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 307 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 308 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 279 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 9 34 67 263 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 311 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 312 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 313 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 283 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 315 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 316 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 317 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_381 (S : ℕ) (hlo : 381 ≤ S) (hhi : S < 397) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 42 68 270 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 319 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 320 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 321 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 291 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 323 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 324 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 325 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 35 57 296 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 327 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 328 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 329 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 330 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 331 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 284 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 333 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_397 (S : ℕ) (hlo : 397 ≤ S) (hhi : S < 413) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 334 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 9 34 67 288 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 305 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 337 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 338 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 339 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 340 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 341 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 342 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 343 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 344 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 7 57 69 275 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 346 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 347 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 348 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 301 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_413 (S : ℕ) (hlo : 413 ≤ S) (hhi : S < 429) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 350 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 351 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 352 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 353 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 354 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 355 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 356 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 357 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 310 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 359 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 360 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 361 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 362 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 363 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 316 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 365 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_429 (S : ℕ) (hlo : 429 ≤ S) (hhi : S < 445) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 42 68 318 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 367 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 368 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 369 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 370 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 371 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 324 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 373 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 374 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 375 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 376 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 346 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 378 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 379 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 380 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 381 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_445 (S : ℕ) (hlo : 445 ≤ S) (hhi : S < 461) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 1 42 68 334 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 383 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 384 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 385 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 386 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 387 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 388 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 389 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 342 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 391 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 344 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 393 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 394 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 395 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 396 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 397 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_461 (S : ℕ) (hlo : 461 ≤ S) (hhi : S < 477) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 398 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 399 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 400 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 34 59 370 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 402 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 9 34 67 356 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 404 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 357 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 406 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 407 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 408 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 409 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 410 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 411 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 412 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 413 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_477 (S : ℕ) (hlo : 477 ≤ S) (hhi : S < 493) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 414 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 415 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 416 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 417 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 370 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 419 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 420 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 421 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 422 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 423 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 424 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 425 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 426 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 427 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 380 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 429 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_493 (S : ℕ) (hlo : 493 ≤ S) (hhi : S < 509) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 430 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 431 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 432 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 433 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 434 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 435 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 436 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 437 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 438 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 439 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 440 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 441 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 442 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 443 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 444 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 445 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_509 (S : ℕ) (hlo : 509 ≤ S) (hhi : S < 525) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 446 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 447 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 448 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 449 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 450 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 451 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 452 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 453 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 454 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 455 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 456 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 457 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 458 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 459 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 460 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 461 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_525 (S : ℕ) (hlo : 525 ≤ S) (hhi : S < 541) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 462 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 463 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 464 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 465 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 466 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 467 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 468 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 469 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 470 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 471 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 472 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 473 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 474 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 475 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 476 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 477 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_541 (S : ℕ) (hlo : 541 ≤ S) (hhi : S < 557) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 478 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 479 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 480 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 481 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 482 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 483 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 484 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 485 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 486 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 487 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 488 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 489 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 490 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 491 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 492 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 493 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_557 (S : ℕ) (hlo : 557 ≤ S) (hhi : S < 573) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 494 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 495 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 496 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 497 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 498 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 499 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 500 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 501 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 502 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 503 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 504 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 505 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 506 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 507 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 508 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 509 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_573 (S : ℕ) (hlo : 573 ≤ S) (hhi : S < 589) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 510 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 511 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 512 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 513 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 514 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 515 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 516 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 517 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 518 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 519 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 520 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 521 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 522 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 523 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 524 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 525 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_589 (S : ℕ) (hlo : 589 ≤ S) (hhi : S < 605) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 526 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 527 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 528 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 529 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 530 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 531 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 532 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 533 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 534 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 535 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 536 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 537 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 538 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 539 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 540 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 541 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_605 (S : ℕ) (hlo : 605 ≤ S) (hhi : S < 621) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 542 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 543 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 544 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 545 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 546 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 547 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 548 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 549 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 550 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 551 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 552 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 553 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 554 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 555 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 556 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 557 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_621 (S : ℕ) (hlo : 621 ≤ S) (hhi : S < 637) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 558 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 559 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 560 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 561 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 562 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 563 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 564 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 565 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 566 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 567 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 568 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 569 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 570 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 571 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 572 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 573 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_637 (S : ℕ) (hlo : 637 ≤ S) (hhi : S < 653) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 574 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 575 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 576 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 577 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 578 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 579 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 580 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 581 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 582 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 583 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 584 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 585 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 586 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 587 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 588 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 589 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_653 (S : ℕ) (hlo : 653 ≤ S) (hhi : S < 669) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 590 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 591 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 592 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 593 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 594 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 595 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 596 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 597 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 598 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 599 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 600 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 601 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 602 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 603 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 604 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 605 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_669 (S : ℕ) (hlo : 669 ≤ S) (hhi : S < 685) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 606 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 607 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 608 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 609 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 610 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 611 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 612 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 613 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 614 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 615 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 616 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 617 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 618 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 619 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 620 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 621 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_685 (S : ℕ) (hlo : 685 ≤ S) (hhi : S < 701) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 622 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 623 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 624 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 625 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 626 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 627 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 628 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 629 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 630 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 631 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 632 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 633 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 634 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 635 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 636 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 637 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_701 (S : ℕ) (hlo : 701 ≤ S) (hhi : S < 717) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 638 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 639 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 640 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 641 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 642 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 643 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 644 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 645 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 646 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 647 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 648 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 649 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 650 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 651 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 652 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 653 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_717 (S : ℕ) (hlo : 717 ≤ S) (hhi : S < 733) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 654 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 655 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 656 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 657 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 658 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 659 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 660 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 661 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 662 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 663 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 664 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 665 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 666 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 667 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 668 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 669 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_733 (S : ℕ) (hlo : 733 ≤ S) (hhi : S < 749) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 670 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 671 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 672 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 673 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 674 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 675 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 676 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 677 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 678 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 679 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 680 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 681 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 682 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 683 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 684 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 685 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_749 (S : ℕ) (hlo : 749 ≤ S) (hhi : S < 765) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 686 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 687 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 688 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 689 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 642 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 691 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 692 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 693 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 694 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 695 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 696 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 697 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 698 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 699 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 700 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 701 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_765 (S : ℕ) (hlo : 765 ≤ S) (hhi : S < 781) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 702 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 703 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 704 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 705 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 706 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 707 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 708 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 709 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 710 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 711 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 712 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 665 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 714 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 715 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 716 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 717 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_781 (S : ℕ) (hlo : 781 ≤ S) (hhi : S < 797) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 718 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 719 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 720 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 721 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 722 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 723 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 724 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 725 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 726 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 727 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 728 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 729 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 730 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 731 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 732 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 733 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_797 (S : ℕ) (hlo : 797 ≤ S) (hhi : S < 813) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 734 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 735 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 736 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 737 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 738 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 739 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 740 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 741 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 742 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 743 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 744 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 745 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 746 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 747 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 748 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 749 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_813 (S : ℕ) (hlo : 813 ≤ S) (hhi : S < 829) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 750 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 751 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 752 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 753 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 754 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 755 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 756 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 757 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 758 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 759 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 760 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 761 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 762 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 763 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 764 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 765 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_829 (S : ℕ) (hlo : 829 ≤ S) (hhi : S < 845) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 766 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 767 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 768 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 769 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 770 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 771 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 772 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 773 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 774 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 775 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 776 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 777 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 778 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 779 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 780 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 781 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_845 (S : ℕ) (hlo : 845 ≤ S) (hhi : S < 861) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 782 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 783 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 784 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 785 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 786 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 787 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 788 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 789 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 790 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 791 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 792 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 793 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 794 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 795 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 796 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 797 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_861 (S : ℕ) (hlo : 861 ≤ S) (hhi : S < 877) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 798 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 799 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 800 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 801 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 802 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 803 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 804 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 805 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 806 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 807 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 808 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 809 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 810 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 811 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 812 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 813 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_877 (S : ℕ) (hlo : 877 ≤ S) (hhi : S < 893) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 814 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 815 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 816 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 817 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 818 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 819 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 820 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 821 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 822 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 823 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 824 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 825 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 826 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 827 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 828 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 829 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_893 (S : ℕ) (hlo : 893 ≤ S) (hhi : S < 909) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 830 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 831 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 832 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 833 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 834 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 835 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 836 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 1 42 68 789 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 838 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 839 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 840 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 841 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 842 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 843 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 844 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 845 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_909 (S : ℕ) (hlo : 909 ≤ S) (hhi : S < 925) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 846 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 847 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 848 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 849 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 850 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 851 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 852 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 853 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 854 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 855 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 856 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 857 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 858 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 859 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 860 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 861 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_925 (S : ℕ) (hlo : 925 ≤ S) (hhi : S < 941) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 862 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 863 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 864 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 865 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 866 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 867 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 868 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 869 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 870 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 871 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 872 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 873 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 874 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 875 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 876 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 877 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_941 (S : ℕ) (hlo : 941 ≤ S) (hhi : S < 957) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 878 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 879 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 880 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 881 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 882 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 883 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 884 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 885 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 886 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 887 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 888 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 889 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 890 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 891 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 892 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 893 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_957 (S : ℕ) (hlo : 957 ≤ S) (hhi : S < 973) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 894 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 895 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 896 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 897 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 898 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 899 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 900 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 901 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 902 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 903 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 904 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 905 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 906 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 907 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 908 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 909 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_973 (S : ℕ) (hlo : 973 ≤ S) (hhi : S < 989) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 910 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 911 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 912 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 913 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 914 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 915 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 916 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 917 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 918 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 919 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 920 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 921 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 922 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 923 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 924 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 925 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_989 (S : ℕ) (hlo : 989 ≤ S) (hhi : S < 1005) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 926 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 927 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 928 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 929 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 930 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 931 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 932 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 933 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 934 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 935 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 936 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 937 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 938 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 939 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 940 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 941 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1005 (S : ℕ) (hlo : 1005 ≤ S) (hhi : S < 1021) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 942 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 943 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 944 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 945 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 946 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 947 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 948 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 949 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 950 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 951 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 952 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 953 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 954 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 955 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 956 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 957 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1021 (S : ℕ) (hlo : 1021 ≤ S) (hhi : S < 1037) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 958 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 959 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 960 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 961 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 962 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 963 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 964 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 965 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 966 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 967 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 968 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 969 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 970 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 971 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 972 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 973 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1037 (S : ℕ) (hlo : 1037 ≤ S) (hhi : S < 1053) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 974 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 975 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 976 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 977 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 978 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 979 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 980 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 981 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 982 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 983 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 984 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 985 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 986 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 987 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 988 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 989 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1053 (S : ℕ) (hlo : 1053 ≤ S) (hhi : S < 1069) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 990 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 991 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 992 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 993 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 994 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 995 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 996 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 997 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 998 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 999 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1000 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1001 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1002 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1003 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1004 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1005 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1069 (S : ℕ) (hlo : 1069 ≤ S) (hhi : S < 1085) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1006 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1007 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1008 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1009 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1010 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1011 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1012 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1013 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1014 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1015 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1016 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1017 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1018 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1019 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1020 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1021 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1085 (S : ℕ) (hlo : 1085 ≤ S) (hhi : S < 1101) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1022 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1023 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1024 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1025 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1026 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1027 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1028 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1029 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1030 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1031 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1032 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1033 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1034 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1035 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1036 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1037 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1101 (S : ℕ) (hlo : 1101 ≤ S) (hhi : S < 1117) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1038 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1039 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1040 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1041 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1042 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1043 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1044 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1045 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1046 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1047 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1048 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1049 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1050 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1051 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1052 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1053 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1117 (S : ℕ) (hlo : 1117 ≤ S) (hhi : S < 1133) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1054 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1055 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1056 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1057 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1058 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1059 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1060 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1061 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1062 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1063 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1064 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1065 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1066 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1067 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1068 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1069 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1133 (S : ℕ) (hlo : 1133 ≤ S) (hhi : S < 1149) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1070 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1071 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1072 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1073 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1074 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1075 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1076 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1077 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1078 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1079 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1080 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1081 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1082 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1083 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1084 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1085 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1149 (S : ℕ) (hlo : 1149 ≤ S) (hhi : S < 1165) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1086 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1087 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1088 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1089 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1090 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1091 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1092 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1093 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1094 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1095 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1096 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1097 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1098 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1099 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1100 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1101 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1165 (S : ℕ) (hlo : 1165 ≤ S) (hhi : S < 1181) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1102 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1103 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1104 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1105 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1106 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1107 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1108 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1109 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1110 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1111 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1112 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1113 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1114 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1115 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1116 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1117 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1181 (S : ℕ) (hlo : 1181 ≤ S) (hhi : S < 1197) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1118 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1119 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1120 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1121 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1122 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1123 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1124 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1125 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1126 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1127 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1128 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1129 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1130 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1131 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1132 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1133 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1197 (S : ℕ) (hlo : 1197 ≤ S) (hhi : S < 1213) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1134 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1135 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1136 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1137 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1138 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1139 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1140 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1141 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1142 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1143 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1145 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1146 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1147 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1148 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1149 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1213 (S : ℕ) (hlo : 1213 ≤ S) (hhi : S < 1229) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1150 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1151 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1152 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1153 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1154 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1155 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1156 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1157 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1158 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1159 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1160 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1161 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1162 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1163 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1164 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1165 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1229 (S : ℕ) (hlo : 1229 ≤ S) (hhi : S < 1245) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1166 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1167 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1168 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1169 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1170 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1171 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1172 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1173 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1174 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1175 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1176 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1177 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1178 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1179 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1180 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1181 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1245 (S : ℕ) (hlo : 1245 ≤ S) (hhi : S < 1261) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1182 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1183 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1184 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1185 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1186 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1187 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1188 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1189 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1190 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1191 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1192 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1193 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1194 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1195 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1196 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1197 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1261 (S : ℕ) (hlo : 1261 ≤ S) (hhi : S < 1277) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1198 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1199 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1200 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1201 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1202 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1203 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1204 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1205 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1206 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1207 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1208 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1209 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1210 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1211 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1212 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1213 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1277 (S : ℕ) (hlo : 1277 ≤ S) (hhi : S < 1293) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1214 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1215 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1216 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1217 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1218 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1219 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1220 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1221 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1222 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1223 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1224 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1225 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1226 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1227 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1228 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1229 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1293 (S : ℕ) (hlo : 1293 ≤ S) (hhi : S < 1309) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1230 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1231 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1232 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1233 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1234 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1235 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1236 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1237 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1238 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1239 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1240 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1241 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1242 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1243 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1244 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1245 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1309 (S : ℕ) (hlo : 1309 ≤ S) (hhi : S < 1325) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1246 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1247 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1248 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1249 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1250 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1251 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1252 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1253 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1254 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1255 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1256 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1257 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1258 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1259 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1260 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1261 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1325 (S : ℕ) (hlo : 1325 ≤ S) (hhi : S < 1341) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1262 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1263 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1264 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1265 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1266 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1267 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1268 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1269 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1270 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1271 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1272 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1273 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1274 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1275 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1276 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1277 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1341 (S : ℕ) (hlo : 1341 ≤ S) (hhi : S < 1357) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1278 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1279 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1280 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1281 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1282 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1283 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1284 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1285 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1286 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1287 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1288 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1289 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1290 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1291 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1292 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1293 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1357 (S : ℕ) (hlo : 1357 ≤ S) (hhi : S < 1373) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1294 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1295 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1296 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1297 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1298 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1299 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1300 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1301 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1302 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1303 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1304 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1305 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1306 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1307 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1308 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1309 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1373 (S : ℕ) (hlo : 1373 ≤ S) (hhi : S < 1389) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1310 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1311 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1312 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1313 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1314 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1315 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1316 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1317 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1318 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1319 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1320 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1321 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1322 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1323 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1324 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1325 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1389 (S : ℕ) (hlo : 1389 ≤ S) (hhi : S < 1405) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1326 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1327 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1328 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1329 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1330 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1331 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1332 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1333 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1334 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1335 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1336 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1337 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1338 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1339 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1340 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1341 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1405 (S : ℕ) (hlo : 1405 ≤ S) (hhi : S < 1421) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1342 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1343 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1344 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1345 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1346 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1347 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1348 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1349 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1350 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1351 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1352 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1353 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1354 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1355 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1356 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1357 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1421 (S : ℕ) (hlo : 1421 ≤ S) (hhi : S < 1437) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1358 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1359 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1360 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1361 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1362 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1363 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1364 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1365 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1366 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1367 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1368 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1369 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1370 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1371 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1372 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1373 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1437 (S : ℕ) (hlo : 1437 ≤ S) (hhi : S < 1453) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1374 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1375 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1376 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1377 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1378 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1379 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1380 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1381 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1382 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1383 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1384 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1385 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1386 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1387 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1388 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1389 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1453 (S : ℕ) (hlo : 1453 ≤ S) (hhi : S < 1469) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1390 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1391 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1392 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1393 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1394 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1395 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1396 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1397 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1398 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1399 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1400 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1401 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1402 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1403 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1404 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1405 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1469 (S : ℕ) (hlo : 1469 ≤ S) (hhi : S < 1485) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1406 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1407 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1408 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1409 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1410 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1411 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1412 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1413 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1414 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1415 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1416 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1417 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1418 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1419 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1420 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1421 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1485 (S : ℕ) (hlo : 1485 ≤ S) (hhi : S < 1501) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1422 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1423 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1424 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1425 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1426 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1427 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1428 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1429 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1430 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1431 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1432 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1433 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1434 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1435 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1436 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1437 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1501 (S : ℕ) (hlo : 1501 ≤ S) (hhi : S < 1517) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1438 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1439 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1440 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1441 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1442 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1443 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1444 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1445 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1446 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1447 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1448 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1449 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1450 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1451 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1452 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1453 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1517 (S : ℕ) (hlo : 1517 ≤ S) (hhi : S < 1533) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1454 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1455 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1456 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1457 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1458 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1459 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1460 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1461 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1462 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1463 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1464 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1465 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1466 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1467 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1468 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1469 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1533 (S : ℕ) (hlo : 1533 ≤ S) (hhi : S < 1549) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1470 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1471 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1472 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1473 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1474 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1475 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1476 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1477 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1478 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1479 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1480 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1481 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1482 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1483 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1484 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1485 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1549 (S : ℕ) (hlo : 1549 ≤ S) (hhi : S < 1565) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1486 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1487 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1488 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1489 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1490 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1491 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1492 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1493 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1494 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1495 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1496 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1497 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1498 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1499 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1500 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1501 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1565 (S : ℕ) (hlo : 1565 ≤ S) (hhi : S < 1581) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1502 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1503 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1504 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1505 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1506 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1507 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1508 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1509 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1510 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1511 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1512 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1513 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1514 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1515 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1516 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1517 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1581 (S : ℕ) (hlo : 1581 ≤ S) (hhi : S < 1597) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1518 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1519 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1520 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1521 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1522 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1523 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1524 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1525 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1526 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1527 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1528 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1529 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1530 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1531 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1532 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1533 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1597 (S : ℕ) (hlo : 1597 ≤ S) (hhi : S < 1613) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1534 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1535 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1536 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1537 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1538 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1539 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1540 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1541 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1542 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1543 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1544 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1545 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1546 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1547 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1548 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1549 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1613 (S : ℕ) (hlo : 1613 ≤ S) (hhi : S < 1629) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1550 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1551 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1552 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1553 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1554 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1555 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1556 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1557 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1558 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1559 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1560 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1561 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1562 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1563 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1564 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1565 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1629 (S : ℕ) (hlo : 1629 ≤ S) (hhi : S < 1645) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1566 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1567 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1568 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1569 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1570 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1571 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1572 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1573 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1574 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1575 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1576 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1577 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1578 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1579 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1580 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1581 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1645 (S : ℕ) (hlo : 1645 ≤ S) (hhi : S < 1661) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1582 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1583 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1584 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1585 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1586 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1587 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1588 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1589 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1590 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1591 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1592 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1593 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1594 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1595 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1596 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1597 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1661 (S : ℕ) (hlo : 1661 ≤ S) (hhi : S < 1677) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1598 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1599 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1600 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1601 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1602 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1603 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1604 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1605 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1606 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1607 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1608 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1609 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1610 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1611 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1612 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1613 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1677 (S : ℕ) (hlo : 1677 ≤ S) (hhi : S < 1693) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1614 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1615 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1616 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1617 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1618 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1619 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1620 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1621 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1622 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1623 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1624 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1625 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1626 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1627 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1628 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1629 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1693 (S : ℕ) (hlo : 1693 ≤ S) (hhi : S < 1709) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1630 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1631 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1632 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1633 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1634 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1635 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1636 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1637 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1638 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1639 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1640 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1641 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1642 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1643 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1644 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1645 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1709 (S : ℕ) (hlo : 1709 ≤ S) (hhi : S < 1725) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1646 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1647 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1648 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1649 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1650 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1651 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1652 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1653 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1654 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1655 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1656 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1657 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1658 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1659 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1660 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1661 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1725 (S : ℕ) (hlo : 1725 ≤ S) (hhi : S < 1741) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1662 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1663 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1664 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1665 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1666 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1667 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1668 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1669 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1670 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1671 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1672 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1673 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1674 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1675 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1676 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1677 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1741 (S : ℕ) (hlo : 1741 ≤ S) (hhi : S < 1757) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1678 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1679 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1680 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1681 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1682 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1683 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1684 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1685 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1686 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1687 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1688 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1689 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1690 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1691 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1692 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1693 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1757 (S : ℕ) (hlo : 1757 ≤ S) (hhi : S < 1773) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1694 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1695 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1696 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1697 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1698 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1699 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1700 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1701 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1702 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1703 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1704 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1705 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1706 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1707 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1708 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1709 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1773 (S : ℕ) (hlo : 1773 ≤ S) (hhi : S < 1789) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1710 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1711 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1712 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1713 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1714 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1715 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1716 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1717 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1718 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1719 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1720 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1721 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1722 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1723 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1724 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1725 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1789 (S : ℕ) (hlo : 1789 ≤ S) (hhi : S < 1805) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1726 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1727 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1728 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1729 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1730 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1731 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1732 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1733 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1734 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1735 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1736 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1737 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1738 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1739 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1740 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1741 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1805 (S : ℕ) (hlo : 1805 ≤ S) (hhi : S < 1821) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1742 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1743 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1744 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1745 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1746 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1747 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1748 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1749 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1750 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1751 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1752 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1753 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1754 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1755 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1756 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1757 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1821 (S : ℕ) (hlo : 1821 ≤ S) (hhi : S < 1837) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1758 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1759 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1760 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1761 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1762 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1763 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1764 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1765 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1766 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1767 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1768 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1769 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1770 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1771 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1772 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1773 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1837 (S : ℕ) (hlo : 1837 ≤ S) (hhi : S < 1853) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1774 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1775 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1776 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1777 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1778 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1779 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1780 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1781 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1782 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1783 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1784 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1785 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1786 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1787 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1788 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1789 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1853 (S : ℕ) (hlo : 1853 ≤ S) (hhi : S < 1869) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1790 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1791 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1792 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1793 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1794 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1795 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1796 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1797 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1798 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1799 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1800 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1801 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1802 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1803 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1804 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1805 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1869 (S : ℕ) (hlo : 1869 ≤ S) (hhi : S < 1885) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1806 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1807 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1808 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1809 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1810 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1811 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1812 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1813 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1814 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1815 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1816 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1817 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1818 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1819 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1820 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1821 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1885 (S : ℕ) (hlo : 1885 ≤ S) (hhi : S < 1901) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1822 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1823 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1824 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1825 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1826 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1827 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1828 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1829 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1830 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1831 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1832 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1833 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1834 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1835 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1836 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1837 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1901 (S : ℕ) (hlo : 1901 ≤ S) (hhi : S < 1917) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1838 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1839 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1840 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1841 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1842 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1843 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1844 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1845 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1846 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1847 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1848 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1849 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1850 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1851 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1852 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1853 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1917 (S : ℕ) (hlo : 1917 ≤ S) (hhi : S < 1933) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1854 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1855 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1856 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1857 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1858 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1859 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1860 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1861 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1862 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1863 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1864 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1865 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1866 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1867 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1868 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1869 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1933 (S : ℕ) (hlo : 1933 ≤ S) (hhi : S < 1949) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1870 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1871 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1872 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1873 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1874 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1875 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1876 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1877 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1878 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1879 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1880 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1881 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1882 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1883 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1884 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1885 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1949 (S : ℕ) (hlo : 1949 ≤ S) (hhi : S < 1965) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1886 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1887 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1888 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1889 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1890 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1891 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1892 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1893 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1894 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1895 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1896 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1897 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1898 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1899 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1900 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1901 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1965 (S : ℕ) (hlo : 1965 ≤ S) (hhi : S < 1981) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1902 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1903 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1904 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1905 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1906 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1907 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1908 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1909 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1910 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1911 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1912 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1913 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1914 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1915 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1916 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1917 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1981 (S : ℕ) (hlo : 1981 ≤ S) (hhi : S < 1997) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1918 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1919 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1920 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1921 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1922 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1923 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1924 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1925 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1926 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1927 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1928 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1929 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1930 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1931 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1932 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1933 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_1997 (S : ℕ) (hlo : 1997 ≤ S) (hhi : S < 2013) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1934 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1935 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1936 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1937 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1938 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1939 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1940 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1941 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1942 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1943 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1944 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1945 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1946 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1947 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1948 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1949 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near5_2013 (S : ℕ) (hlo : 2013 ≤ S) (hhi : S < 2017) : ¬ diameterAtMost S 5 := by
  interval_cases S
  · intro h
    exact bad_state 4 13 23 27 1950 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1951 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1952 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 4 13 23 27 1953 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxHeartbeats 8000000 in
lemma near5 (S : ℕ) (hlo : 205 ≤ S) (hhi : S < 2017) : ¬ diameterAtMost S 5 := by
  by_cases h205 : S < 221
  · exact near5_205 S (by omega) h205
  by_cases h221 : S < 237
  · exact near5_221 S (by omega) h221
  by_cases h237 : S < 253
  · exact near5_237 S (by omega) h237
  by_cases h253 : S < 269
  · exact near5_253 S (by omega) h253
  by_cases h269 : S < 285
  · exact near5_269 S (by omega) h269
  by_cases h285 : S < 301
  · exact near5_285 S (by omega) h285
  by_cases h301 : S < 317
  · exact near5_301 S (by omega) h301
  by_cases h317 : S < 333
  · exact near5_317 S (by omega) h317
  by_cases h333 : S < 349
  · exact near5_333 S (by omega) h333
  by_cases h349 : S < 365
  · exact near5_349 S (by omega) h349
  by_cases h365 : S < 381
  · exact near5_365 S (by omega) h365
  by_cases h381 : S < 397
  · exact near5_381 S (by omega) h381
  by_cases h397 : S < 413
  · exact near5_397 S (by omega) h397
  by_cases h413 : S < 429
  · exact near5_413 S (by omega) h413
  by_cases h429 : S < 445
  · exact near5_429 S (by omega) h429
  by_cases h445 : S < 461
  · exact near5_445 S (by omega) h445
  by_cases h461 : S < 477
  · exact near5_461 S (by omega) h461
  by_cases h477 : S < 493
  · exact near5_477 S (by omega) h477
  by_cases h493 : S < 509
  · exact near5_493 S (by omega) h493
  by_cases h509 : S < 525
  · exact near5_509 S (by omega) h509
  by_cases h525 : S < 541
  · exact near5_525 S (by omega) h525
  by_cases h541 : S < 557
  · exact near5_541 S (by omega) h541
  by_cases h557 : S < 573
  · exact near5_557 S (by omega) h557
  by_cases h573 : S < 589
  · exact near5_573 S (by omega) h573
  by_cases h589 : S < 605
  · exact near5_589 S (by omega) h589
  by_cases h605 : S < 621
  · exact near5_605 S (by omega) h605
  by_cases h621 : S < 637
  · exact near5_621 S (by omega) h621
  by_cases h637 : S < 653
  · exact near5_637 S (by omega) h637
  by_cases h653 : S < 669
  · exact near5_653 S (by omega) h653
  by_cases h669 : S < 685
  · exact near5_669 S (by omega) h669
  by_cases h685 : S < 701
  · exact near5_685 S (by omega) h685
  by_cases h701 : S < 717
  · exact near5_701 S (by omega) h701
  by_cases h717 : S < 733
  · exact near5_717 S (by omega) h717
  by_cases h733 : S < 749
  · exact near5_733 S (by omega) h733
  by_cases h749 : S < 765
  · exact near5_749 S (by omega) h749
  by_cases h765 : S < 781
  · exact near5_765 S (by omega) h765
  by_cases h781 : S < 797
  · exact near5_781 S (by omega) h781
  by_cases h797 : S < 813
  · exact near5_797 S (by omega) h797
  by_cases h813 : S < 829
  · exact near5_813 S (by omega) h813
  by_cases h829 : S < 845
  · exact near5_829 S (by omega) h829
  by_cases h845 : S < 861
  · exact near5_845 S (by omega) h845
  by_cases h861 : S < 877
  · exact near5_861 S (by omega) h861
  by_cases h877 : S < 893
  · exact near5_877 S (by omega) h877
  by_cases h893 : S < 909
  · exact near5_893 S (by omega) h893
  by_cases h909 : S < 925
  · exact near5_909 S (by omega) h909
  by_cases h925 : S < 941
  · exact near5_925 S (by omega) h925
  by_cases h941 : S < 957
  · exact near5_941 S (by omega) h941
  by_cases h957 : S < 973
  · exact near5_957 S (by omega) h957
  by_cases h973 : S < 989
  · exact near5_973 S (by omega) h973
  by_cases h989 : S < 1005
  · exact near5_989 S (by omega) h989
  by_cases h1005 : S < 1021
  · exact near5_1005 S (by omega) h1005
  by_cases h1021 : S < 1037
  · exact near5_1021 S (by omega) h1021
  by_cases h1037 : S < 1053
  · exact near5_1037 S (by omega) h1037
  by_cases h1053 : S < 1069
  · exact near5_1053 S (by omega) h1053
  by_cases h1069 : S < 1085
  · exact near5_1069 S (by omega) h1069
  by_cases h1085 : S < 1101
  · exact near5_1085 S (by omega) h1085
  by_cases h1101 : S < 1117
  · exact near5_1101 S (by omega) h1101
  by_cases h1117 : S < 1133
  · exact near5_1117 S (by omega) h1117
  by_cases h1133 : S < 1149
  · exact near5_1133 S (by omega) h1133
  by_cases h1149 : S < 1165
  · exact near5_1149 S (by omega) h1149
  by_cases h1165 : S < 1181
  · exact near5_1165 S (by omega) h1165
  by_cases h1181 : S < 1197
  · exact near5_1181 S (by omega) h1181
  by_cases h1197 : S < 1213
  · exact near5_1197 S (by omega) h1197
  by_cases h1213 : S < 1229
  · exact near5_1213 S (by omega) h1213
  by_cases h1229 : S < 1245
  · exact near5_1229 S (by omega) h1229
  by_cases h1245 : S < 1261
  · exact near5_1245 S (by omega) h1245
  by_cases h1261 : S < 1277
  · exact near5_1261 S (by omega) h1261
  by_cases h1277 : S < 1293
  · exact near5_1277 S (by omega) h1277
  by_cases h1293 : S < 1309
  · exact near5_1293 S (by omega) h1293
  by_cases h1309 : S < 1325
  · exact near5_1309 S (by omega) h1309
  by_cases h1325 : S < 1341
  · exact near5_1325 S (by omega) h1325
  by_cases h1341 : S < 1357
  · exact near5_1341 S (by omega) h1341
  by_cases h1357 : S < 1373
  · exact near5_1357 S (by omega) h1357
  by_cases h1373 : S < 1389
  · exact near5_1373 S (by omega) h1373
  by_cases h1389 : S < 1405
  · exact near5_1389 S (by omega) h1389
  by_cases h1405 : S < 1421
  · exact near5_1405 S (by omega) h1405
  by_cases h1421 : S < 1437
  · exact near5_1421 S (by omega) h1421
  by_cases h1437 : S < 1453
  · exact near5_1437 S (by omega) h1437
  by_cases h1453 : S < 1469
  · exact near5_1453 S (by omega) h1453
  by_cases h1469 : S < 1485
  · exact near5_1469 S (by omega) h1469
  by_cases h1485 : S < 1501
  · exact near5_1485 S (by omega) h1485
  by_cases h1501 : S < 1517
  · exact near5_1501 S (by omega) h1501
  by_cases h1517 : S < 1533
  · exact near5_1517 S (by omega) h1517
  by_cases h1533 : S < 1549
  · exact near5_1533 S (by omega) h1533
  by_cases h1549 : S < 1565
  · exact near5_1549 S (by omega) h1549
  by_cases h1565 : S < 1581
  · exact near5_1565 S (by omega) h1565
  by_cases h1581 : S < 1597
  · exact near5_1581 S (by omega) h1581
  by_cases h1597 : S < 1613
  · exact near5_1597 S (by omega) h1597
  by_cases h1613 : S < 1629
  · exact near5_1613 S (by omega) h1613
  by_cases h1629 : S < 1645
  · exact near5_1629 S (by omega) h1629
  by_cases h1645 : S < 1661
  · exact near5_1645 S (by omega) h1645
  by_cases h1661 : S < 1677
  · exact near5_1661 S (by omega) h1661
  by_cases h1677 : S < 1693
  · exact near5_1677 S (by omega) h1677
  by_cases h1693 : S < 1709
  · exact near5_1693 S (by omega) h1693
  by_cases h1709 : S < 1725
  · exact near5_1709 S (by omega) h1709
  by_cases h1725 : S < 1741
  · exact near5_1725 S (by omega) h1725
  by_cases h1741 : S < 1757
  · exact near5_1741 S (by omega) h1741
  by_cases h1757 : S < 1773
  · exact near5_1757 S (by omega) h1757
  by_cases h1773 : S < 1789
  · exact near5_1773 S (by omega) h1773
  by_cases h1789 : S < 1805
  · exact near5_1789 S (by omega) h1789
  by_cases h1805 : S < 1821
  · exact near5_1805 S (by omega) h1805
  by_cases h1821 : S < 1837
  · exact near5_1821 S (by omega) h1821
  by_cases h1837 : S < 1853
  · exact near5_1837 S (by omega) h1837
  by_cases h1853 : S < 1869
  · exact near5_1853 S (by omega) h1853
  by_cases h1869 : S < 1885
  · exact near5_1869 S (by omega) h1869
  by_cases h1885 : S < 1901
  · exact near5_1885 S (by omega) h1885
  by_cases h1901 : S < 1917
  · exact near5_1901 S (by omega) h1901
  by_cases h1917 : S < 1933
  · exact near5_1917 S (by omega) h1917
  by_cases h1933 : S < 1949
  · exact near5_1933 S (by omega) h1933
  by_cases h1949 : S < 1965
  · exact near5_1949 S (by omega) h1949
  by_cases h1965 : S < 1981
  · exact near5_1965 S (by omega) h1965
  by_cases h1981 : S < 1997
  · exact near5_1981 S (by omega) h1981
  by_cases h1997 : S < 2013
  · exact near5_1997 S (by omega) h1997
  exact near5_2013 S (by omega) hhi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma far5 (S : ℕ) (hS : 2016 < S) : ¬ diameterAtMost S 5 := by
  apply reservoir_tail 13 23 27 5 _ S hS
  exact bad_state 4 13 23 27 1954 (by decide +kernel)

lemma cutoff5 (S : ℕ) (hS : 204 < S) : ¬ diameterAtMost S 5 := by
  by_cases small : S < 2017
  · exact near5 S (by omega) small
  · exact far5 S (by omega)

end OMA.PouringTail5

namespace OMA.R_oeis_a383586_R1_H2_R2
open OMA.S_oeis_a383586

-- Remaining lower-depth tails; depth four is covered by the separate H2.R1 reduction.
def H1 : Prop := ∀ S : ℕ, (39 < S → ¬ hasDiameter S 3) ∧
  (86 < S → ¬ hasDiameter S 4) ∧ (472 < S → ¬ hasDiameter S 6)

-- Remaining higher-depth tails.
def H2 : Prop := ∀ S : ℕ, (1180 < S → ¬ hasDiameter S 7) ∧
  (2876 < S → ¬ hasDiameter S 8) ∧ (6880 < S → ¬ hasDiameter S 9) ∧
  (17496 < S → ¬ hasDiameter S 10)

theorem main : H1 → H2 → OMA.R_oeis_a383586_R1.H2 := by
  intro ha hb S
  have h := ha S
  have k := hb S
  refine ⟨h.1, h.2.1, ?_, h.2.2, k.1, k.2.1, k.2.2.1, k.2.2.2⟩
  intro hs hd
  exact OMA.PouringTail5.cutoff5 S hs hd.1

end OMA.R_oeis_a383586_R1_H2_R2
