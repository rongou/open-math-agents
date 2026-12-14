import OMAStatements.S_oeis_a182580

/-! First occurrences of dense Fibonacci expansions of squares.
The consecutive witnesses are the odd Lucas number L_(2k+1) and its predecessor.
The remaining questions exclude square values among bounded Fibonacci sums. -/

namespace OMA.R_oeis_a182580_R1
open Nat OMA.S_oeis_a182580

lemma cassini (k : ℕ) :
    fib (2*k+1)^2 = fib (2*k)^2+fib (2*k)*fib (2*k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=(2*k+1)+2 by omega]
    rw [fib_add_two (n:=2*k+1),fib_add_two (n:=2*k)]
    nlinarith

lemma square_cap (k : ℕ) : (fib (2*k)+fib (2*k+2)) ^ 2+2=fib (4*k+3)+fib (4*k+1) := by
  rw [show 4*k+3=2*(2*k+1)+1 by omega,show 4*k+1=2*(2*k)+1 by omega,
    Nat.fib_two_mul_add_one (2*k+1),Nat.fib_two_mul_add_one (2*k)]
  rw [show 2*k+1+1=2*k+2 by omega,fib_add_two (n:=2*k)]
  nlinarith [cassini k]

lemma missing (k : ℕ) (hk : 2≤k) :
    fib (2*(k-1))+fib (2*(k+2))=2*(fib (2*k)+fib (2*k+2)) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  subst k
  let j := 2*i+2
  have h1 : 2*(2+i-1)=j := by dsimp [j];omega
  have h2 : 2*(2+i+2)=j+6 := by dsimp [j];omega
  have h3 : 2*(2+i)=j+2 := by dsimp [j];omega
  rw [h1,h2,h3]
  simp only [show j+6=(j+4)+2 by omega,show j+4=(j+2)+2 by omega,
    fib_add_two]
  omega

lemma weight_of_rep {x : ℕ} {l : List ℕ} (ok : l.IsZeckendorfRep)
    (val : (l.map fib).sum=x^2) : A182576 x=l.length := by
  unfold A182576;rw [← val, Nat.zeckendorf_sum_fib ok]


lemma witnesses (k : ℕ) (hk : 2≤k) :
    A182576 (fib (2*k)+fib (2*k+2))=2*k ∧ A182576 ((fib (2*k)+fib (2*k+2))-1)=2*k-1 := by
  have exists_blocks : ∃ block : ℕ → ℕ → List ℕ, (∀ s, block s 0=[]) ∧
      (∀ s l, block s (l+1)=2*(s+l+1)::block s l) := by
    exact ⟨fun s l => Nat.rec (motive := fun _ => List ℕ) [] (fun j acc => 2*(s+j+1)::acc) l,
      fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨block,b0,bs⟩ := exists_blocks
  have length_block (s l : ℕ) : (block s l).length=l := by
    induction l with
    | zero => simp [b0]
    | succ l ih => simp [bs,ih]

  have bound_block {s l i : ℕ} (mem : i∈block s l) : i≤2*(s+l) := by
    induction l with
    | zero => simp [b0] at mem
    | succ l ih =>
      rw [bs] at mem
      rcases (List.mem_cons.mp mem) with e|h
      · omega
      · have := ih h;omega

  have cons_valid {v : List ℕ} {h : ℕ} (ok : v.IsZeckendorfRep) (h2 : 2≤h)
      (bounded : ∀ x ∈ v, x+2≤h) : (h::v).IsZeckendorfRep := by
    unfold List.IsZeckendorfRep at *
    rw [List.cons_append,List.isChain_cons]
    refine ⟨?_,ok⟩
    intro x hx
    have mem := List.mem_of_mem_head? hx
    rcases List.mem_append.mp mem with m|m
    · exact bounded x m
    · simp only [List.mem_singleton] at m;omega

  have append_block {v : List ℕ} (ok : v.IsZeckendorfRep) (s l : ℕ)
      (bounded : ∀ i∈v,i≤2*s) : (block s l++v).IsZeckendorfRep := by
    induction l with
    | zero => simpa [b0] using ok
    | succ l ih =>
      rw [bs,List.cons_append]
      apply cons_valid ih (by omega)
      intro x hx
      rcases List.mem_append.mp hx with b|b
      · have := bound_block b;omega
      · have := bounded x b;omega

  have sum_block (s l : ℕ) :
      ((block s l).map fib).sum + fib (2*s+1)=fib (2*(s+l)+1) := by
    induction l with
    | zero => simp [b0]
    | succ l ih =>
      simp only [bs,List.map_cons,List.sum_cons]
      rw [show 2*(s+(l+1))+1=(2*(s+l)+1)+2 by omega,fib_add_two]
      rw [show 2*(s+l+1)=(2*(s+l)+1)+1 by omega]
      omega

  have even_weight (k : ℕ) (hk : 1≤k) : A182576 ((fib (2*k)+fib (2*k+2)))=2*k := by
    let digits := (4*k+3)::block 1 (2*k-1)
    have ok : digits.IsZeckendorfRep := by
      refine cons_valid ?_ (by omega) ?_
      · simpa using append_block (v:=[]) (by simp) 1 (2*k-1) (by simp)
      · intro i hi;have := bound_block hi;omega
    have sum := sum_block 1 (2*k-1)
    have a : 2*(1+(2*k-1))+1=4*k+1 := by omega
    rw [a,show fib (2*1+1)=2 by decide] at sum
    have val : (digits.map fib).sum=(fib (2*k)+fib (2*k+2))^2 := by
      change fib (4*k+3) + ((block 1 (2*k-1)).map fib).sum = (fib (2*k)+fib (2*k+2))^2
      have := square_cap k
      omega
    have out := weight_of_rep ok val
    simpa only [digits,List.length_cons,length_block,show 2*k-1+1=2*k by omega] using out

  have odd_weight (k : ℕ) (hk : 2≤k) : A182576 ((fib (2*k)+fib (2*k+2))-1)=2*k-1 := by
    let low := block 0 (k-2)
    let mid := block (k-1) 2
    let high := block (k+2) (k-2)
    let digits := (4*k+3)::(high++(mid++low))
    have lowB (i : ℕ) (hi : i∈low) : i≤2*(k-2) := by
      simpa only [Nat.zero_add] using bound_block hi
    have midB (i : ℕ) (hi : i∈mid++low) : i≤2*(k+1) := by
      rcases List.mem_append.mp hi with hm|hl
      · have := bound_block hm;omega
      · have := lowB i hl;omega
    have ok : digits.IsZeckendorfRep := by
      refine cons_valid ?_ (by omega) ?_
      · apply append_block _ (k+2) (k-2) (fun i hi => (midB i hi).trans (by omega))
        apply append_block _ (k-1) 2 (fun i hi => (lowB i hi).trans (by omega))
        simpa [low] using append_block (v:=[]) (by simp) 0 (k-2) (by simp)
      · intro i hi
        rcases List.mem_append.mp hi with hh|hm
        · have := bound_block hh;omega
        · have := midB i hm;omega
    have a := sum_block 0 (k-2)
    have b := sum_block (k-1) 2
    have c := sum_block (k+2) (k-2)
    change (low.map fib).sum+fib 1=fib (2*(0+(k-2))+1) at a
    change (mid.map fib).sum+fib (2*(k-1)+1)=fib (2*(k-1+2)+1) at b
    change (high.map fib).sum+fib (2*(k+2)+1)=fib (2*(k+2+(k-2))+1) at c
    rw [show 2*(0+(k-2))+1=2*(k-2)+1 by omega,show fib 1=1 by decide] at a
    rw [show 2*(k-1)+1=(2*(k-2)+1)+2 by omega,fib_add_two (n:=2*(k-2)+1),
      show 2*(k-2)+1+1=2*(k-1) by omega,
      show 2*(k-1+2)+1=2*(k+1)+1 by omega] at b
    rw [show 2*(k+2)+1=(2*(k+1)+1)+2 by omega,fib_add_two (n:=2*(k+1)+1),
      show 2*(k+1)+1+1=2*(k+2) by omega,
      show 2*(k+2+(k-2))+1=4*k+1 by omega] at c
    have m := missing k hk
    have sq := square_cap k
    have hcap : 0<(fib (2*k)+fib (2*k+2)) := by
      have := Nat.fib_pos.mpr (show 0<2*k by omega)
      omega
    have identity : ((fib (2*k)+fib (2*k+2))-1)^2+2*(fib (2*k)+fib (2*k+2))=(fib (2*k)+fib (2*k+2))^2+1 := by
      have e : (fib (2*k)+fib (2*k+2))=(fib (2*k)+fib (2*k+2))-1+1 := by omega
      nth_rw 2 [e];nth_rw 3 [e];ring
    have val : (digits.map fib).sum=((fib (2*k)+fib (2*k+2))-1)^2 := by
      dsimp only [digits]
      simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
      omega
    have out := weight_of_rep ok val
    simp only [digits,List.length_cons,List.length_append,high,mid,low,length_block] at out
    omega

  exact ⟨even_weight k (by omega),odd_weight k hk⟩
/-- A square below the even witness cannot have this many nonadjacent summands
with largest Fibonacci index at most 4k+3. -/
def H1 : Prop := ∀ k : ℕ, 12<k → ∀ l : List ℕ, l.IsZeckendorfRep →
  l.length=2*k → (∀ i ∈ l, i≤4*k+3) → (l.map fib).sum < ((fib (2*k)+fib (2*k+2)))^2 →
  ¬ IsSquare (l.map fib).sum

/-- The corresponding exclusion below the preceding odd witness. -/
def H2 : Prop := ∀ k : ℕ, 12<k → ∀ l : List ℕ, l.IsZeckendorfRep →
  l.length=2*k-1 → (∀ i ∈ l, i≤4*k+3) → (l.map fib).sum < ((fib (2*k)+fib (2*k+2))-1)^2 →
  ¬ IsSquare (l.map fib).sum

lemma term_le {i : ℕ} {l : List ℕ} (hi : i∈l) : fib i≤(l.map fib).sum := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with h|h
    · subst j;omega
    · have := ih h;omega

lemma top_bound (k m : ℕ) (hm : m≤(fib (2*k)+fib (2*k+2))) :
    ∀ i ∈ zeckendorf (m^2), i≤4*k+3 := by
  intro i hi
  have t := term_le hi
  rw [sum_zeckendorf_fib] at t
  have u := square_cap k
  have u1 := fib_mono (show 4*k+1≤4*k+2 by omega)
  have u2 := fib_add_two (n:=4*k+2)
  rw [show 4*k+2+1=4*k+3 by omega] at u2
  have mm : m^2 ≤ ((fib (2*k)+fib (2*k+2)))^2 := Nat.pow_le_pow_left hm 2
  by_contra! h
  have big := fib_mono (show (4*k+2)+2 ≤ i by omega)
  omega

lemma first_of_exclusion (k w t : ℕ) (ht : t≤(fib (2*k)+fib (2*k+2))) (hw : A182576 t=w)
    (excl : ∀ l : List ℕ, l.IsZeckendorfRep → l.length=w →
      (∀ i∈l,i≤4*k+3) → (l.map fib).sum<t^2 → ¬ IsSquare (l.map fib).sum) :
    a w=t := by
  let S : Set ℕ := {m | A182576 m=w}
  have mem : t∈S := hw
  have le := Nat.sInf_le mem
  have attained : sInf S∈S := Nat.sInf_mem ⟨t,mem⟩
  change sInf S=t
  apply le_antisymm le
  by_contra! lt
  have sq : (sInf S)^2<t^2 := Nat.pow_lt_pow_left lt (by decide)
  have bad := excl (zeckendorf ((sInf S)^2)) (isZeckendorfRep_zeckendorf _)
    attained (top_bound k _ (le.trans ht)) (by simpa only [sum_zeckendorf_fib] using sq)
  rw [sum_zeckendorf_fib] at bad
  exact bad ⟨sInf S, by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182580.main := by
  intro even odd k hk
  obtain ⟨he,ho⟩ := witnesses k (by omega)
  have h : 0<(fib (2*k)+fib (2*k+2)) := by
    have := Nat.fib_pos.mpr (show 0<2*k by omega)
    omega
  rw [first_of_exclusion k _ _ le_rfl he (even k hk),
    first_of_exclusion k _ _ (Nat.sub_le _ _) ho (odd k hk)]
  omega

end OMA.R_oeis_a182580_R1
