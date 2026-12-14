import OMAReductions.R_oeis_a359736_R2
import Mathlib

-- Step oeis-a359736.R2.H1: hypothesis H1 of reduction oeis-a359736.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a359736
open OMA.S_oeis_a359736 SquareDigitStream


namespace OMA.AuxStep
open OMA.S_oeis_a359736 SquareDigitStream

noncomputable def D (n : ℕ) := cat (fun i => dsq (a i)) n

theorem nextD (n : ℕ) : D (n+1) = D n ++ dstr (dsq (a n)) := cat_succ _ _

theorem lag_bound {B : ℕ} (h : ∀ i≥B, 400 ≤ a i) (n : ℕ) :
    (D n).length + n ≤ (cat a n).length + B := by
  by_cases hn : B ≤ n
  · induction n, hn using Nat.le_induction with
    | base => exact Nat.add_le_add_right (global_length a B) _
    | succ n hn ih =>
      rw [nextD,cat_succ,List.length_append,List.length_append]
      have := wide_gap _ (h n hn)
      omega
  · exact Nat.add_le_add (global_length a n) (by omega)

theorem used {j m : ℕ} (lt : m < a j) (pre : dstr (dsq m) <+: dstr (dsq (a j)))
    (lag : (D j).length + (dstr (dsq m)).length ≤ (cat a j).length) :
    ∃ i < j, a i = m := by
  apply terms_mem.mp
  by_contra fresh
  apply (Nat.not_le_of_gt lt)
  apply opportunity fresh
  have p : D j ++ dstr (dsq m) <+: D (j+1) := by
    rw [nextD]
    exact (List.prefix_append_right_inj _).mpr pre
  have q : D (j+1) <+: cat a j ++ dstr (a j) := by
    rw [←cat_succ]
    exact emitted _
  exact (List.isPrefix_append_of_length (by rw [List.length_append]; exact lag)).mp (p.trans q)

theorem block {m r : ℕ} (hr : 0 < r) (le : r ≤ (dstr m).length) :
    ∃ d, (dstr d).length = r ∧ dstr d <+: dstr m := by
  by_cases z : m = 0
  · refine ⟨m,?_,List.prefix_rfl⟩
    rw [z,small_word (by decide),List.length_singleton] at le ⊢
    omega
  cases eq : dstr m with
  | nil => exact (word_nonempty _ eq).elim
  | cons h t =>
    have p : h :: t.take (r-1) <+: dstr m := by
      rw [eq]
      exact ⟨t.drop (r-1),by simp⟩
    obtain ⟨d,hd⟩ := read_word (positive_head (by omega) eq)
      (fun x hx => digit_bound (p.subset hx))
    refine ⟨d,?_,by rwa [hd,←eq]⟩
    rw [eq,List.length_cons] at le
    rw [hd,List.length_cons,List.length_take]
    omega

theorem sumD (j : ℕ) :
    (D j).length = ∑ i ∈ Finset.range j, (dstr (dsq (a i))).length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [nextD,List.length_append,ih,Finset.sum_range_succ]

-- A long distance word makes each of 500 shorter prefixes available.
-- For each prefix, Q smaller candidates must already have been used.
theorem count {j E Q C : ℕ} (hc : C = 500) (big : 1100 ≤ E) (q : 10^(E-2) = Q)
    (lag : (D j).length + E ≤ (cat a j).length)
    (long : E ≤ (dstr (dsq (a j))).length) :
    C * Q * (E-501) ≤ (D j).length := by
  classical
  have qp : 0 < Q := q ▸ (by positivity : 0 < (10:ℕ)^(E-2))
  have large : 10*Q ≤ dsq (a j) := by
    by_contra! h
    have eq : 10*Q = 10^(E-1) := by
      rw [←q,←pow_succ',show E-2+1=E-1 by omega]
    rw [eq] at h
    have := (Nat.digits_length_le_iff (by decide : 1 < (10:ℕ)) _).mpr h
    by_cases hz : dsq (a j) = 0
    · rw [hz,small_word (by decide),List.length_singleton] at long
      omega
    simp only [dstr,if_neg hz,List.length_reverse] at long
    omega
  have lower : (3*Q)^2 < a j := by
    by_contra! h
    have small : dsq (a j) ≤ 2 * Nat.sqrt (a j) := by
      have lo := Nat.sqrt_le' (a j)
      have hi := Nat.sqrt_le_add (a j)
      have cand : dsq (a j) ≤ a j - (Nat.sqrt (a j))^2 := by
        apply Nat.sInf_le
        refine ⟨Nat.sqrt (a j),?_⟩
        have l : (Nat.sqrt (a j) : ℤ)^2 ≤ (a j : ℤ) := by exact_mod_cast lo
        rw [Nat.cast_sub lo,Nat.cast_pow,abs_of_nonneg (by omega)]
      rw [pow_two] at cand
      omega
    have := Nat.sqrt_le' (a j)
    nlinarith
  have existsD (b : Fin C) := block (m:=dsq (a j)) (r:=E-501+b.val)
    (by omega) (by omega)
  choose d len pre using existsD
  have tiny (b : Fin C) : d b < Q := by
    rw [←q,←Nat.digits_length_le_iff (by decide : 1 < (10:ℕ))]
    have h := len b
    by_cases z : d b = 0
    · simp [z]
    simp only [dstr,if_neg z,List.length_reverse] at h
    omega
  let m (x : Fin C × Fin Q) := (Q+x.2.val)^2+d x.1
  have dist (x : Fin C × Fin Q) : dsq (m x) = d x.1 :=
    square_distance _ _ (by have := tiny x.1; omega)
  have hits (x : Fin C × Fin Q) : ∃ i < j, a i = m x := by
    apply used
    · unfold m
      have := tiny x.1
      nlinarith [Nat.pow_le_pow_left (show Q+x.2.val ≤ 2*Q by omega) 2]
    · rw [dist]; exact pre _
    · rw [dist,len]; omega
  choose f hf he using hits
  have inj : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨c,v⟩ eq
    have same := (he (b,u)).symm.trans ((congrArg a eq).trans (he (c,v)))
    have hd := congrArg dsq same
    rw [dist,dist] at hd
    change d b = d c at hd
    have hb := len b
    rw [hd,len] at hb
    have bc : b = c := Fin.ext (by omega)
    subst c
    change (Q+u.val)^2+d b = (Q+v.val)^2+d b at same
    have uv : u = v := Fin.ext (by nlinarith)
    rw [uv]
  rw [sumD]
  let S := Finset.univ.image f
  have sub : S ⊆ Finset.range j := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf x)
  calc
    _ = ∑ _i ∈ S, (E-501) := by simp [S,Finset.card_image_of_injective _ inj]
    _ ≤ ∑ i ∈ S, (dstr (dsq (a i))).length := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      rw [he,dist,len]
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

theorem upper {i E : ℕ} (big : 1100 ≤ E) (prev : ∀ n < i, a n ≤ 10^E+9) :
    (cat a i).length ≤ (10^E+10)*(E+2) := by
  have sub : (Finset.range i).image a ⊆ Finset.range (10^E+10) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (by have := prev n (Finset.mem_range.mp hn); omega)
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ digit_stream_valid.1,Finset.card_range,
    Finset.card_range] at size
  apply le_trans _ (Nat.mul_le_mul_right (E+2) size)
  clear size sub
  induction i with
  | zero => simp [cat]
  | succ i ih =>
    have h := ih (fun n hn => prev n (by omega))
    have sm : a i ≤ 10^(E+1) := by
      have := prev i (by omega)
      have := Nat.lt_pow_self (n:=E) (by decide : 1 < (10:ℕ))
      rw [pow_succ]
      omega
    have hh := length_mono sm
    rw [word_length (10^_),Nat.log_pow (by decide)] at hh
    rw [cat_succ,List.length_append,Nat.succ_mul]
    omega

theorem marked {E d : ℕ} (big : 1100 ≤ E) (pos : 0 < d) (lt : d < 10) :
    dstr (10^E+d) = 1 :: (List.replicate (E-1) 0 ++ [d]) := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=d) (m:=1)
    (k:=E-1) (by decide) (by decide)
  rw [Nat.digits_of_lt 10 d (by omega) lt,show Nat.digits 10 1 = [1] by decide,
    List.length_singleton,show 1+(E-1)=E by omega,Nat.mul_one,add_comm d] at h
  rw [dstr,if_neg (by positivity),←h]
  simp

theorem power_bound (t : ℕ) (ht : 10 ≤ t) : (3*t+10)^2+9 ≤ 10^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 10]; nlinarith

theorem zero_at {A L : List ℕ} {E d : ℕ} (p : L <+: A ++ (1 :: (List.replicate (E-1) 0 ++ [d])))
    (lo : A.length < L.length) (hi : L.length < A.length+E) :
    L ++ [0] <+: A ++ (1 :: (List.replicate (E-1) 0 ++ [d])) := by
  obtain ⟨u,hu⟩ := p
  have h := congrArg (List.drop L.length) hu
  rw [List.drop_left,List.drop_append, List.drop_eq_nil_of_le (by omega : A.length ≤ L.length),
    List.nil_append,show L.length-A.length = (L.length-A.length-1)+1 by omega,
    List.drop_succ_cons,List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
    List.drop_replicate] at h
  rw [show E-1-(L.length-A.length-1) = (E-1-(L.length-A.length-1)-1)+1 by omega,
    List.replicate_succ,List.cons_append] at h
  rw [←hu,h]
  exact ⟨List.replicate (E-1-(L.length-A.length-1)-1) 0 ++ [d],by simp⟩

-- Locate the distance word covering the initial 1. The count above
-- prevents it from covering all the zeros that follow.
theorem cross {r E d B : ℕ} (big : 1100 ≤ E) (late : B+E ≤ r)
    (esc : ∀ i≥B, 400 ≤ a i)
    (mark : dstr (a r) = 1 :: (List.replicate (E-1) 0 ++ [d]))
    (prev : ∀ n < r, a n ≤ 10^E+9) :
    ∃ n ≥ r, D n ++ [0] <+: cat a n := by
  classical
  have ex : ∃ j, (cat a r).length < (D (j+1)).length :=
    ⟨(cat a r).length,word_count _ _⟩
  let j := Nat.find ex
  have hi : (cat a r).length < (D (j+1)).length := Nat.find_spec ex
  have lo : (D j).length ≤ (cat a r).length := by
    by_cases h : j = 0
    · simp [h,D,cat]
    have hmin : ¬ (cat a r).length < (D (j-1+1)).length :=
      Nat.find_min ex (show j-1 < j by omega)
    rw [Nat.sub_add_cancel (by omega)] at hmin
    omega
  have jr : r ≤ j := by
    by_contra! h
    have le : D (j+1) <+: cat a r := (emitted _).trans (cat_prefix a h)
    exact (Nat.not_le_of_lt hi) le.length_le
  have lag : (D j).length + E ≤ (cat a j).length := by
    have := lag_bound esc j
    omega
  have small : (D (j+1)).length < (cat a r).length + E := by
    by_contra! h
    rw [nextD,List.length_append] at h
    let Q := 10^(E-2)
    have low := count (j:=j) (Q:=Q) (C:=500) rfl big rfl lag (by omega)
    have up := upper big prev
    have eq : 10^E = 100*Q := by
      unfold Q
      conv => lhs; rw [show E=2+(E-2) by omega,pow_add]
      rfl
    rw [eq] at up
    have qp : 1 ≤ Q := by unfold Q; exact Nat.one_le_pow _ _ (by decide)
    have ineq := Nat.mul_le_mul_right (E+2) (show 100*Q+10 ≤ 110*Q by omega)
    have diff := Nat.mul_lt_mul_of_pos_left (show 110*(E+2) < 500*(E-501) by omega) qp
    nlinarith only [lo,low,up,ineq,diff]
  have p : cat a (r+1) <+: cat a (j+1) := cat_prefix _ (by omega)
  have incl : D (j+1) <+: cat a (r+1) := by
    apply List.prefix_of_prefix_length_le (show D (j+1) <+: cat a (j+1) from emitted _) p
    rw [cat_succ a r,mark,List.length_append,List.length_cons,List.length_append,
      List.length_replicate,List.length_singleton]
    omega
  refine ⟨j+1,by omega,List.IsPrefix.trans ?_ p⟩
  rw [cat_succ a r,mark] at incl ⊢
  exact zero_at incl hi small

end OMA.AuxStep

open OMA.S_oeis_a359736 SquareDigitStream OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a359736_R2.H1 := by
  classical
  unfold OMA.R_oeis_a359736_R2.H1
  intro N
  obtain ⟨B,esc⟩ := escapes digit_stream_valid.1 400
  obtain ⟨t,ht⟩ : ∃ t : ℕ, B+N+600 ≤ t := ⟨_,le_rfl⟩
  let E := t*2
  have big : 1100 ≤ E := by unfold E; omega
  have late (i : ℕ) (h : 10^E ≤ a i) : B+E+N ≤ i := by
    by_contra! early
    have it : i ≤ 3*t := by unfold E at *; omega
    have p := Nat.pow_le_pow_left (show i+10 ≤ 3*t+10 by omega) 2
    have q := power_bound t (by omega)
    have z : 10^t < (10:ℕ)^E := Nat.pow_lt_pow_right (by decide) (by unfold E; omega)
    have := quadratic_growth i
    omega
  -- At the first crossing of the threshold, the leading distance digit d
  -- forces an earlier occurrence of the marker 10^E + d unless d is zero.
  obtain ⟨M,hm⟩ := escapes digit_stream_valid.1 (10^E+10)
  have ex : ∃ i, 10^E+9 < a i := ⟨M,hm M le_rfl⟩
  let i := Nat.find ex
  have large : 10^E+9 < a i := Nat.find_spec ex
  have il := late i (by omega)
  have lag : (D i).length + E ≤ (cat a i).length := by
    have := lag_bound esc i
    omega
  obtain ⟨d,hlt,look⟩ := seen_digit i (by change (D i).length + 1 ≤ _; omega)
  by_cases z : d = 0
  · exact ⟨i,by omega,by rwa [z] at look⟩
  have dist : dsq (10^E+d) = d := by
    unfold E
    rw [pow_mul]
    exact square_distance _ _ (by
      have := Nat.lt_pow_self (n:=t) (by decide : 1 < (10:ℕ))
      omega)
  have fresh : 10^E+d ∈ terms i := by
    by_contra h
    have le := opportunity h (by rw [dist,small_word hlt]; exact look)
    omega
  obtain ⟨r,ri,eq⟩ := terms_mem.mp fresh
  have rl := late r (by omega)
  have prev (n : ℕ) (hn : n < r) : a n ≤ 10^E+9 :=
    le_of_not_gt (Nat.find_min ex (show n < i by omega))
  obtain ⟨n,hn,h⟩ := cross (B:=B) (r:=r) (E:=E) (d:=d) big (by omega) esc
    (by rw [eq]; exact marked big (by omega) hlt) prev
  exact ⟨n,by omega,h⟩
