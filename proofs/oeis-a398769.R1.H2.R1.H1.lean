import OMAReductions.R_oeis_a398769_R1_H2_R1
import Mathlib

/-!
# Gaps between eligible decimal rotations

If rotations a distance d apart are both divisible by nine times the digit
product P, the intervening positive decimal block u satisfies P ∣ L*u,
where L is the odd word length. Indeed 9*P divides (10^L-1)*u. Lifting
the exponent controls the factor 3, and neither 5 nor 7 divides 10^L-1.
Since u < 10^d, every such gap gives P < L*10^d.

Multiplying around a cycle of three gaps contradicts P ≥ 3^L for L ≥ 5.
Two gaps similarly contradict the stronger threshold in the target.
A nonzero period in odd length would give three distinct eligible offsets.

Credit: @drobison00
-/

namespace A398769Gap
private def Alpha (w : List ℕ) := ∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9

private theorem prod_pos {w : List ℕ} (h : Alpha w) : 0 < w.prod := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have h' : Alpha w := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hx := h x (List.mem_cons_self)
    exact Nat.mul_pos (by omega) (ih h')

private theorem factors {p : ℕ} (hp : p.Prime) {w : List ℕ} (h : Alpha w)
    (hd : p ∣ w.prod) : p = 3 ∨ p = 5 ∨ p = 7 := by
  induction w with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons x w ih =>
    rcases hp.dvd_mul.mp hd with hx | hw
    · rcases h x List.mem_cons_self with rfl | rfl | rfl | rfl
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hx)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hx))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hx))
      · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3^2 by exact hx)
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) hw

private theorem cancel_block {w : List ℕ} {L u : ℕ} (ha : Alpha w) (ho : Odd L)
    (hu : 0 < u) (hd : w.prod*9 ∣ (10^L-1)*u) : w.prod ∣ L*u := by
  have hL := ho.pos
  have hten : 1 < (10:ℕ)^L := one_lt_pow₀ (by decide) hL.ne'
  have hdiff : 10^L-1 ≠ 0 := by omega
  have hprod := prod_pos ha
  have hfac := (Nat.factorization_le_iff_dvd (by positivity) (mul_ne_zero hdiff hu.ne')).mpr hd
  apply (Nat.factorization_le_iff_dvd hprod.ne' (by positivity)).mp
  intro p
  have h := hfac p
  rw [Nat.factorization_mul hprod.ne' (by decide), Nat.factorization_mul hdiff hu.ne',
    Finsupp.add_apply, Finsupp.add_apply] at h
  rw [Nat.factorization_mul hL.ne' hu.ne', Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hw : p ∣ w.prod
    · rcases factors hp ha hw with rfl | rfl | rfl
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hlte := padicValNat.pow_sub_pow (p := 3) (x := 10) (y := 1)
          (by decide) (by decide) (by decide) (by decide) hL.ne'
        simp only [one_pow] at hlte
        simp only [Nat.factorization_def _ Nat.prime_three] at h ⊢
        change padicValNat 3 (10^L-1) = padicValNat 3 9 + padicValNat 3 L at hlte
        omega
      · have h5 : 5 ∣ 10^L := dvd_pow (by decide : 5 ∣ 10) hL.ne'
        have hh : ¬5 ∣ 10^L-1 := by omega
        rw [Nat.factorization_eq_zero_of_not_dvd hh] at h
        omega
      · have hn : ¬7 ∣ 10^L-1 := by
          intro h7
          have hm : (10:ZMod 7)^L=1 := by
            have hc := (ZMod.natCast_eq_zero_iff _ 7).mpr h7
            rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow] at hc
            exact sub_eq_zero.mp hc
          have hh := congrArg (fun x : ZMod 7 => x^3) hm
          change ((10:ZMod 7)^L)^3 = 1^3 at hh
          rw [← pow_mul, Nat.mul_comm, pow_mul, show (10:ZMod 7)^3 = -1 by decide,
            ho.neg_one_pow] at hh
          exact (by decide : (-1 : ZMod 7) ≠ 1^3) hh
        rw [Nat.factorization_eq_zero_of_not_dvd hn] at h
        omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hw]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private def Hit (w : List ℕ) (i : ℕ) := w.prod*9 ∣ Nat.ofDigits 10 (w.rotate i)

private theorem block_bound {w : List ℕ} (ha : Alpha w) (ho : Odd w.length)
    {i d : ℕ} (hd : 0 < d) (hsize : d ≤ w.length) (hi : Hit w i) (hj : Hit w (i+d)) :
    w.prod < w.length * 10^d := by
  let v := w.rotate i
  let u := Nat.ofDigits 10 (v.take d)
  let t := Nat.ofDigits 10 (v.drop d)
  have hv : v.length = w.length := List.length_rotate w i
  have hp : v.prod = w.prod := (List.rotate_perm w i).prod_eq
  have hvα : Alpha v := fun x hx => ha x ((List.rotate_perm w i).mem_iff.mp hx)
  have hs : d ≤ v.length := hv ▸ hsize
  have hlen := List.length_take_of_le hs
  have hu : 0 < u := by
    dsimp [u]
    generalize he : v.take d = l at *
    cases l with
    | nil => simp at hlen; omega
    | cons a l =>
      have hmem : a ∈ v.take d := he ▸ List.mem_cons_self
      have h := hvα a (List.mem_of_mem_take hmem)
      simp only [Nat.ofDigits_cons]
      omega
  have hub : u < 10^d := by
    rw [← hlen]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    have := hvα x (List.mem_of_mem_take hx)
    omega
  have orig : Nat.ofDigits 10 v = u + 10^d*t := by
    calc
      _ = Nat.ofDigits 10 (v.take d ++ v.drop d) := by rw [List.take_append_drop]
      _ = _ := by rw [Nat.ofDigits_append, hlen]
  have rot : Nat.ofDigits 10 (v.rotate d) = t + 10^(w.length-d)*u := by
    rw [List.rotate_eq_drop_append_take hs,Nat.ofDigits_append,List.length_drop,hv]
  change w.prod*9 ∣ Nat.ofDigits 10 v at hi
  change w.prod*9 ∣ Nat.ofDigits 10 (w.rotate (i+d)) at hj
  rw [← List.rotate_rotate] at hj
  change w.prod*9 ∣ Nat.ofDigits 10 (v.rotate d) at hj
  rw [orig] at hi
  rw [rot] at hj
  have heq : 10^d*(t + 10^(w.length-d)*u) = u + 10^d*t + (10^w.length-1)*u := by
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hsize]
    have hten : 1 ≤ 10^w.length := Nat.one_le_pow _ _ (by decide)
    rw [Nat.sub_mul, one_mul]
    have hle : u ≤ 10^w.length * u := by simpa using Nat.mul_le_mul_right u hten
    omega
  have hdiv := dvd_mul_of_dvd_right hj (10^d)
  rw [heq] at hdiv
  have hcancel := cancel_block ha ho hu ((Nat.dvd_add_right hi).mp hdiv)
  exact (Nat.le_of_dvd (Nat.mul_pos ho.pos hu) hcancel).trans_lt
    (Nat.mul_lt_mul_of_pos_left hub ho.pos)

private def hits (w : List ℕ) := (List.range w.length).filter
  (fun i => decide (w.prod*9 ∣ Nat.ofDigits 10 (w.rotate i)))

private theorem mem_hits {w : List ℕ} {i : ℕ} : i ∈ hits w ↔ i < w.length ∧ Hit w i := by
  simp [hits,Hit]

private theorem wrap {w : List ℕ} {i : ℕ} (hi : Hit w i) : Hit w (w.length+i) := by
  unfold Hit at *
  rwa [← List.rotate_rotate, List.rotate_length]

private theorem enough {w : List ℕ} (ha : Alpha w) (hL : 5 ≤ w.length) :
    w.length^3*10^w.length ≤ w.prod^3 := by
  have base : ∀ n : ℕ, 5 ≤ n → n^3 * 10^n ≤ 27^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have grow : 10*(n+1)^3 ≤ 27*n^3 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
        ring_nf
        omega
      rw [pow_succ 10, pow_succ 27]
      calc
        _ = (10*(n+1)^3)*10^n := by ring
        _ ≤ (27*n^3)*10^n := Nat.mul_le_mul_right _ grow
        _ = 27*(n^3*10^n) := by ring
        _ ≤ _ := by simpa only [mul_comm (27:ℕ)] using Nat.mul_le_mul_left 27 ih
  have pr (v : List ℕ) (h : Alpha v) : 3^v.length ≤ v.prod := by
    induction v with
    | nil => decide
    | cons a l ih =>
      have hx := h a List.mem_cons_self
      have ht : Alpha l := fun d hd => h d (List.mem_cons_of_mem _ hd)
      simpa [List.length_cons, List.prod_cons, pow_succ, mul_comm] using
        (Nat.mul_le_mul (show 3 ≤ a by omega) (ih ht))
  calc
    _ ≤ 27^w.length := base _ hL
    _ = (3^w.length)^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left (pr w ha) _

private theorem at_most_two {w : List ℕ} (ha : Alpha w) (ho : Odd w.length)
    (hsize : 5 ≤ w.length) : (hits w).length ≤ 2 := by
  by_contra! hn
  let l := hits w
  have get_mem (i : ℕ) (h : i < l.length) := mem_hits.mp (List.getElem_mem h : l[i] ∈ l)
  have sorted : l.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have h0 : 0 < l.length := by dsimp [l]; omega
  have h1 : 1 < l.length := by dsimp [l]; omega
  have h2 : 2 < l.length := by dsimp [l]; omega
  let i := l[0]
  let j := l[1]
  let k := l[2]
  have ij : i < j := List.pairwise_iff_getElem.mp sorted 0 1 h0 h1 (by decide)
  have jk : j < k := List.pairwise_iff_getElem.mp sorted 1 2 h1 h2 (by decide)
  obtain ⟨hi,I⟩ := get_mem 0 h0
  obtain ⟨hj,J⟩ := get_mem 1 h1
  obtain ⟨hk,K⟩ := get_mem 2 h2
  change i < _ at hi; change j < _ at hj; change k < _ at hk
  have b1 := block_bound ha ho (i:=i) (d:=j-i) (by omega) (by omega) I (by rwa [Nat.add_sub_of_le ij.le])
  have b2 := block_bound ha ho (i:=j) (d:=k-j) (by omega) (by omega) J (by rwa [Nat.add_sub_of_le jk.le])
  have b3 := block_bound ha ho (i:=k) (d:=w.length+i-k) (by omega) (by omega) K
    (by rw [Nat.add_sub_of_le (by omega : k ≤ w.length+i)]; exact wrap I)
  have p := Nat.mul_lt_mul_of_lt_of_le b1 b2.le (Nat.mul_pos ho.pos (by positivity))
  have pp := Nat.mul_lt_mul_of_lt_of_le p b3.le (by positivity)
  have eq : (w.length*10^(j-i))*(w.length*10^(k-j))*(w.length*10^(w.length+i-k)) =
      w.length^3*10^w.length := by
    rw [show (w.length*10^(j-i))*(w.length*10^(k-j))*(w.length*10^(w.length+i-k)) =
        w.length^3*(10^(j-i)*10^(k-j)*10^(w.length+i-k)) by ring, ← pow_add, ← pow_add,
      show (j-i)+(k-j)+(w.length+i-k)=w.length by omega]
  rw [eq] at pp
  have hbound := enough ha hsize
  nlinarith

private theorem at_most_one {w : List ℕ} (ha : Alpha w) (ho : Odd w.length)
    (hsize : w.length^2*10^w.length ≤ w.prod^2) : (hits w).length ≤ 1 := by
  by_contra! hn
  let l := hits w
  have h0 : 0 < l.length := by dsimp [l]; omega
  have h1 : 1 < l.length := by dsimp [l]; omega
  let i := l[0]
  let j := l[1]
  have sorted : l.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have ij : i < j := List.pairwise_iff_getElem.mp sorted 0 1 h0 h1 (by decide)
  obtain ⟨hi,I⟩ := mem_hits.mp (List.getElem_mem h0 : i ∈ l)
  obtain ⟨hj,J⟩ := mem_hits.mp (List.getElem_mem h1 : j ∈ l)
  have b1 := block_bound ha ho (i:=i) (d:=j-i) (by omega) (by omega) I (by rwa [Nat.add_sub_of_le ij.le])
  have b2 := block_bound ha ho (i:=j) (d:=w.length+i-j) (by omega) (by omega) J
    (by rw [Nat.add_sub_of_le (by omega : j ≤ w.length+i)]; exact wrap I)
  have p := Nat.mul_lt_mul_of_lt_of_le b1 b2.le (Nat.mul_pos ho.pos (by positivity))
  have eq : (w.length*10^(j-i))*(w.length*10^(w.length+i-j))=w.length^2*10^w.length := by
    rw [show (w.length*10^(j-i))*(w.length*10^(w.length+i-j))=
         w.length^2*(10^(j-i)*10^(w.length+i-j)) by ring, ← pow_add,
      show (j-i)+(w.length+i-j)=w.length by omega]
  rw [eq] at p
  nlinarith

private theorem two_bound {w : List ℕ} (ha : Alpha w) (ho : Odd w.length) :
    (hits w).length ≤ 2 := by
  by_cases hl : 5 ≤ w.length
  · exact at_most_two ha ho hl
  by_cases hs : w.length ≤ 2
  · unfold hits
    exact (List.length_filter_le ..).trans (by simpa using hs)
  have ht := Nat.odd_iff.mp ho
  have hlen : w.length = 3 := by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c : ℕ, w = [a,b,c] := by
    rcases w with _ | ⟨a,w⟩ <;> simp_all
    rcases w with _ | ⟨b,w⟩ <;> simp_all
    rcases w with _ | ⟨c,w⟩ <;> simp_all
  have aa := ha a (by simp)
  have bb := ha b (by simp)
  have cc := ha c (by simp)
  rcases aa with rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl | rfl | rfl <;>
    rcases cc with rfl | rfl | rfl | rfl <;> decide

private theorem primitive_of_hit {w : List ℕ} (ho : Odd w.length) (small : (hits w).length ≤ 2)
    (has : hits w ≠ []) {i : ℕ} (hi : i < w.length) (hp : w.rotate i = w) : i = 0 := by
  by_contra hn
  let L := w.length
  have hl : 0 < L := ho.pos
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ has
  obtain ⟨hkL, good⟩ := mem_hits.mp hk
  let f := fun a : ℕ => (k+a)%L
  have inj : ∀ {a b : ℕ}, a < L → b < L → f a = f b → a = b := by
    intro a b ha hb h
    exact (Nat.ModEq.add_left_cancel' k h).eq_of_lt_of_lt ha hb
  let c := (i+i)%L
  have hc : c < L := Nat.mod_lt _ hl
  have hi' : i < L := hi
  have hodd := Nat.odd_iff.mp ho
  change L%2=1 at hodd
  have diff : c ≠ 0 ∧ i ≠ c := by
    dsimp only [c]
    by_cases h : i+i<L
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega : L ≤ i+i), Nat.mod_eq_of_lt (by omega : i+i-L<L)]
      omega
  have d01 : f 0 ≠ f i := fun h => hn ((inj hl hi' h).symm)
  have d02 : f 0 ≠ f c := fun h => diff.1 ((inj hl hc h).symm)
  have d12 : f i ≠ f c := fun h => diff.2 (inj hi' hc h)
  have advance (j : ℕ) (h : Hit w j) : Hit w (j+i) := by
    unfold Hit at *
    rwa [Nat.add_comm, ← List.rotate_rotate, hp]
  have enter (a : ℕ) (h : Hit w (k+a)) : f a ∈ (hits w).toFinset := by
    apply List.mem_toFinset.mpr
    apply mem_hits.mpr
    refine ⟨Nat.mod_lt _ hl, ?_⟩
    change w.prod*9 ∣ Nat.ofDigits 10 (w.rotate ((k+a)%w.length))
    rwa [List.rotate_mod]
  have m0 := enter 0 (by simpa using good)
  have m1 := enter i (advance _ good)
  have m2 : f c ∈ (hits w).toFinset := by
    have hm := enter (i+i) (by simpa [Nat.add_assoc] using advance _ (advance _ good))
    simpa [f,c,Nat.add_mod_mod] using hm
  have sub : {f 0, f i, f c} ⊆ (hits w).toFinset := by
    simp [Finset.insert_subset_iff, m0, m1, m2]
  have hcard := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp [d01,d02,d12] at hcard
  omega

end A398769Gap

open A398769Gap

theorem OMA.solution : OMA.R_oeis_a398769_R1_H2_R1.H1 := by
  intro w
  dsimp only
  intro ha ho
  have hb := two_bound ha ho
  constructor
  · change (hits w).length ≤ (if w.length^2*10^w.length ≤ w.prod^2 then 1 else 2)
    split
    · exact at_most_one ha ho (by assumption)
    · exact hb
  · intro has
    apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true
    by_cases hp : w.rotate i = w
    · exact Or.inl (primitive_of_hit ho hb has (List.mem_range.mp hi) hp)
    · exact Or.inr hp
