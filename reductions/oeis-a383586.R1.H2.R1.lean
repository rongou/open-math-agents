import OMAReductions.R_oeis_a383586_R1

-- Reservoir-padding argument reused from @Air-crypto, PR168638.
-- All auxiliary definitions are local to the proof.
namespace OMA.PouringTail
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
lemma bad_state (w x y z : ℕ)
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
  decide (w ≤ z) && rec x y (z-w) (2*w)))) 3 w x y z = false) : ¬ canEmptyWithin 4 ![w,x,y,z] := by
  intro h
  have yes := (fast_iff 3 _).mpr h
  exact Bool.false_ne_true (cert.symm.trans yes)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_87 (S : ℕ) (hlo : 87 ≤ S) (hhi : S < 103) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 7 19 29 32 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 29 41 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 11 27 44 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 18 29 42 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 18 29 43 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 22 30 39 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 22 31 39 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 19 29 39 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 18 26 50 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 59 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 19 31 46 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 61 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 2 13 34 50 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 27 55 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 64 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 29 55 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_103 (S : ℕ) (hlo : 103 ≤ S) (hhi : S < 119) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 66 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 29 57 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 68 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 29 59 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 21 34 51 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 71 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 56 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 11 27 65 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 74 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 17 29 65 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 2 13 34 64 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 19 31 63 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 62 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 79 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 80 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 81 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_119 (S : ℕ) (hlo : 119 ≤ S) (hhi : S < 135) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 82 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 18 29 72 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 18 29 73 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 85 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 70 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 87 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 88 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 89 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 90 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 11 27 83 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 92 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 93 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 19 29 76 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 95 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 22 31 79 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 11 27 89 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_135 (S : ℕ) (hlo : 135 ≤ S) (hhi : S < 151) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 1 16 36 82 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 99 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 100 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 101 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 102 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 103 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 104 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 105 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 106 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 107 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 108 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 109 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 94 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 111 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 112 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 113 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_151 (S : ℕ) (hlo : 151 ≤ S) (hhi : S < 167) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 114 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 115 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 116 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 117 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 19 29 100 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 119 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 104 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 121 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 122 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 123 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 124 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 125 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 126 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 19 29 109 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 7 19 29 110 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 129 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_167 (S : ℕ) (hlo : 167 ≤ S) (hhi : S < 183) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 130 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 131 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 132 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 117 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 134 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 135 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 136 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 137 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 122 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 139 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 140 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 141 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 142 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 143 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 144 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 145 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_183 (S : ℕ) (hlo : 183 ≤ S) (hhi : S < 199) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 1 16 36 130 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 147 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 148 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 149 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 150 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 151 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 152 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 153 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 154 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 155 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 156 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 157 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 158 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 159 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 160 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 161 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_199 (S : ℕ) (hlo : 199 ≤ S) (hhi : S < 215) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 162 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 163 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 164 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 165 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 166 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 167 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 168 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 169 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 170 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 171 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 172 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 173 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 174 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 175 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 176 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 177 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_215 (S : ℕ) (hlo : 215 ≤ S) (hhi : S < 231) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 178 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 179 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 180 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 181 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 166 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 183 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 184 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 185 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 186 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 187 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 188 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 189 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 190 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 191 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 192 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 193 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_231 (S : ℕ) (hlo : 231 ≤ S) (hhi : S < 247) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 194 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 179 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 196 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 197 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 198 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 199 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 200 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 201 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 202 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 203 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 204 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 205 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 206 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 207 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 208 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 209 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_247 (S : ℕ) (hlo : 247 ≤ S) (hhi : S < 263) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 210 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 211 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 212 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 213 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 214 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 215 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 216 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 217 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 218 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 219 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 220 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 221 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 222 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 223 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 224 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 225 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_263 (S : ℕ) (hlo : 263 ≤ S) (hhi : S < 279) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 226 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 227 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 228 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 229 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 230 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 231 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 232 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 233 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 234 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 235 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 236 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 237 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 238 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 239 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 240 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 241 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_279 (S : ℕ) (hlo : 279 ≤ S) (hhi : S < 295) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 242 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 243 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 244 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 245 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 246 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 247 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 248 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 249 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 250 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 251 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 252 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 253 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 254 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 255 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 256 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 257 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_295 (S : ℕ) (hlo : 295 ≤ S) (hhi : S < 311) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 258 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 259 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 260 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 261 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 262 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 263 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 264 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 265 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 266 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 267 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 268 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 269 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 270 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 271 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 272 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 273 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_311 (S : ℕ) (hlo : 311 ≤ S) (hhi : S < 327) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 274 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 275 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 276 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 277 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 278 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 279 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 280 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 281 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 282 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 283 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 284 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 1 16 36 269 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 286 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 287 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 288 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 289 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_327 (S : ℕ) (hlo : 327 ≤ S) (hhi : S < 343) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 290 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 291 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 292 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 293 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 294 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 295 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 296 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 297 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 298 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 299 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 300 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 301 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 302 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 303 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 304 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 305 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_343 (S : ℕ) (hlo : 343 ≤ S) (hhi : S < 359) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 306 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 307 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 308 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 309 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 310 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 311 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 312 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 313 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 314 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 315 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 316 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 317 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 318 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 319 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 320 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 321 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_359 (S : ℕ) (hlo : 359 ≤ S) (hhi : S < 375) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 322 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 323 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 324 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 325 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 326 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 327 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 328 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 329 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 330 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 331 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 332 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 333 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 334 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 335 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 336 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 337 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_375 (S : ℕ) (hlo : 375 ≤ S) (hhi : S < 391) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 338 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 339 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 340 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 341 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 342 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 343 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 344 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 345 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 346 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 347 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 348 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 349 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 350 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 351 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 352 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 353 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_391 (S : ℕ) (hlo : 391 ≤ S) (hhi : S < 407) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 354 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 355 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 356 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 357 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 358 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 359 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 360 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 361 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 362 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 363 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 364 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 365 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 366 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 367 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 368 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 369 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_407 (S : ℕ) (hlo : 407 ≤ S) (hhi : S < 423) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 370 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 371 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 372 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 373 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 374 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 375 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 376 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 377 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 378 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 379 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 380 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 381 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 382 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 383 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 384 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 385 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_423 (S : ℕ) (hlo : 423 ≤ S) (hhi : S < 439) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 386 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 387 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 388 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 389 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 390 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 391 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 392 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 393 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 394 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 395 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 396 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 397 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 398 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 399 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 400 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 401 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_439 (S : ℕ) (hlo : 439 ≤ S) (hhi : S < 455) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 402 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 403 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 404 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 405 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 406 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 407 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 408 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 409 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 410 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 411 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 412 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 413 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 414 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 415 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 416 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 417 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_455 (S : ℕ) (hlo : 455 ≤ S) (hhi : S < 471) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 418 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 419 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 420 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 421 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 422 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 423 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 424 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 425 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 426 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 427 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 428 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 429 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 430 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 431 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 432 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 433 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_471 (S : ℕ) (hlo : 471 ≤ S) (hhi : S < 487) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 434 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 435 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 436 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 437 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 438 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 439 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 440 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 441 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 442 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 443 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 444 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 445 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 446 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 447 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 448 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 449 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_487 (S : ℕ) (hlo : 487 ≤ S) (hhi : S < 503) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 450 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 451 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 452 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 453 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 454 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 455 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 456 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 457 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 458 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 459 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 460 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 461 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 462 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 463 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 464 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 465 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_503 (S : ℕ) (hlo : 503 ≤ S) (hhi : S < 519) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 466 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 467 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 468 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 469 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 470 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 471 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 472 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 473 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 474 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 475 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 476 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 477 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 478 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 479 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 480 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 481 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_519 (S : ℕ) (hlo : 519 ≤ S) (hhi : S < 535) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 482 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 483 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 484 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 485 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 486 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 487 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 488 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 489 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 490 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 491 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 492 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 493 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 494 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 495 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 496 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 497 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_535 (S : ℕ) (hlo : 535 ≤ S) (hhi : S < 551) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 498 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 499 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 500 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 501 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 502 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 503 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 504 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 505 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 506 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 507 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 508 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 509 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 510 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 511 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 512 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 513 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_551 (S : ℕ) (hlo : 551 ≤ S) (hhi : S < 567) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 514 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 515 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 516 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 517 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 518 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 519 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 520 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 521 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 522 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 523 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 524 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 525 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 526 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 527 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 528 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 529 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_567 (S : ℕ) (hlo : 567 ≤ S) (hhi : S < 583) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 530 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 531 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 532 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 533 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 534 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 535 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 536 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 537 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 538 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 539 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 540 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 541 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 542 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 543 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 544 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 545 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma near4_583 (S : ℕ) (hlo : 583 ≤ S) (hhi : S < 593) : ¬ diameterAtMost S 4 := by
  interval_cases S
  · intro h
    exact bad_state 5 13 19 546 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 547 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 548 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 549 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 550 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 551 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 552 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 553 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 554 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))
  · intro h
    exact bad_state 5 13 19 555 (by decide +kernel) (h _ (by rw [OMA.R_oeis_a383586_R1.total_eq]; decide))

lemma near4 (S : ℕ) (hlo : 87 ≤ S) (hhi : S < 593) : ¬ diameterAtMost S 4 := by
  by_cases h87 : S < 103
  · exact near4_87 S (by omega) h87
  by_cases h103 : S < 119
  · exact near4_103 S (by omega) h103
  by_cases h119 : S < 135
  · exact near4_119 S (by omega) h119
  by_cases h135 : S < 151
  · exact near4_135 S (by omega) h135
  by_cases h151 : S < 167
  · exact near4_151 S (by omega) h151
  by_cases h167 : S < 183
  · exact near4_167 S (by omega) h167
  by_cases h183 : S < 199
  · exact near4_183 S (by omega) h183
  by_cases h199 : S < 215
  · exact near4_199 S (by omega) h199
  by_cases h215 : S < 231
  · exact near4_215 S (by omega) h215
  by_cases h231 : S < 247
  · exact near4_231 S (by omega) h231
  by_cases h247 : S < 263
  · exact near4_247 S (by omega) h247
  by_cases h263 : S < 279
  · exact near4_263 S (by omega) h263
  by_cases h279 : S < 295
  · exact near4_279 S (by omega) h279
  by_cases h295 : S < 311
  · exact near4_295 S (by omega) h295
  by_cases h311 : S < 327
  · exact near4_311 S (by omega) h311
  by_cases h327 : S < 343
  · exact near4_327 S (by omega) h327
  by_cases h343 : S < 359
  · exact near4_343 S (by omega) h343
  by_cases h359 : S < 375
  · exact near4_359 S (by omega) h359
  by_cases h375 : S < 391
  · exact near4_375 S (by omega) h375
  by_cases h391 : S < 407
  · exact near4_391 S (by omega) h391
  by_cases h407 : S < 423
  · exact near4_407 S (by omega) h407
  by_cases h423 : S < 439
  · exact near4_423 S (by omega) h423
  by_cases h439 : S < 455
  · exact near4_439 S (by omega) h439
  by_cases h455 : S < 471
  · exact near4_455 S (by omega) h455
  by_cases h471 : S < 487
  · exact near4_471 S (by omega) h471
  by_cases h487 : S < 503
  · exact near4_487 S (by omega) h487
  by_cases h503 : S < 519
  · exact near4_503 S (by omega) h503
  by_cases h519 : S < 535
  · exact near4_519 S (by omega) h519
  by_cases h535 : S < 551
  · exact near4_535 S (by omega) h535
  by_cases h551 : S < 567
  · exact near4_551 S (by omega) h551
  by_cases h567 : S < 583
  · exact near4_567 S (by omega) h567
  exact near4_583 S (by omega) hhi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma far4 (S : ℕ) (hS : 592 < S) : ¬ diameterAtMost S 4 := by
  apply reservoir_tail 5 13 19 4 _ S hS
  exact bad_state 5 13 19 556 (by decide +kernel)

lemma cutoff4 (S : ℕ) (hS : 86 < S) : ¬ diameterAtMost S 4 := by
  by_cases small : S < 593
  · exact near4 S (by omega) small
  · exact far4 S (by omega)

end OMA.PouringTail

namespace OMA.R_oeis_a383586_R1_H2_R1
open OMA.S_oeis_a383586

-- Remaining lower-depth tails; the depth-three tail also appears in PR168638.
def H1 : Prop := ∀ S : ℕ, (39 < S → ¬ hasDiameter S 3) ∧
  (204 < S → ¬ hasDiameter S 5) ∧ (472 < S → ¬ hasDiameter S 6)

-- Remaining higher-depth tails.
def H2 : Prop := ∀ S : ℕ, (1180 < S → ¬ hasDiameter S 7) ∧
  (2876 < S → ¬ hasDiameter S 8) ∧ (6880 < S → ¬ hasDiameter S 9) ∧
  (17496 < S → ¬ hasDiameter S 10)

theorem main : H1 → H2 → OMA.R_oeis_a383586_R1.H2 := by
  intro ha hb S
  have h := ha S
  have k := hb S
  refine ⟨h.1, ?_, h.2.1, h.2.2, k.1, k.2.1, k.2.2.1, k.2.2.2⟩
  intro hs hd
  exact OMA.PouringTail.cutoff4 S hs hd.1

end OMA.R_oeis_a383586_R1_H2_R1
