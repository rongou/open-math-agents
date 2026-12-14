import OMAStatements.S_oeis_a065075

/-!
# Decimal block covers for the digit-sum self-addition orbit

Credit: @vick33

Write s for the decimal digit sum. The running total follows x ↦ x+s(x).
When it first enters the block with prefix consisting of h nines and k low digits,
the entry offset is at most 9(h+k). Inside the block its offsets follow the
autonomous recurrence t ↦ t+9h+s(t). This gives finite sufficient certificates
for occurrences even when the block starts at an exponentially large integer.

Reflecting the preceding total shows that every possible entry is 9(h+k)-2-(u+s(u))
for some nonnegative u below the block width.

The proof certifies all permitted targets up to 100. In each of the six
permitted residues modulo 9, attained digit sums have logarithmically bounded gaps.
Thus an obstruction above the finite range must include a missing value immediately
below an attained value in the same residue. H2 only asks for local certificates there.
-/

namespace OMA.R_oeis_a065075_R1

open OMA.S_oeis_a065075

/-- The running total before the next digit sum. -/
private def total : ℕ → ℕ
  | 0 => 1
  | n+1 => total n + digitSum (total n)

private theorem fold_total (i : ℕ) :
    ((List.range i).foldl (fun acc _ => a065075Step acc) (1,2)) =
      (digitSum (total i), total (i+1)) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

theorem term_eq_digit (i : ℕ) : a065075 (i+2) = digitSum (total i) := by
  unfold a065075
  simp only [Nat.add_sub_cancel, fold_total]

private theorem total_unit (i : ℕ) : total i % 3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : total i % 3 = digitSum (total i) % 3 := Nat.modEq_three_digits_sum _
    change (total i + digitSum (total i)) % 3 ≠ 0
    omega

private theorem total_large (i : ℕ) : i+1 ≤ total i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : total i % 3 = digitSum (total i) % 3 := Nat.modEq_three_digits_sum _
    have := total_unit i
    change i+1+1 ≤ total i + digitSum (total i)
    omega

private theorem digits_split (x : ℕ) : digitSum x = x%10+digitSum (x/10) := by
  by_cases hx : x=0
  · simp [hx]
  · unfold digitSum
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),List.sum_cons]

theorem digit_block (A t k : ℕ) (ht : t < 10^k) :
    digitSum (A*10^k+t) = digitSum A + digitSum t := by
  induction k generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at ht ⊢
    have hq : t/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr ht
    have e : A*(10^k*10)+t = t + 10*(A*10^k) := by ring
    rw [digits_split (A*(10^k*10)+t), e, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0<10)]
    rw [Nat.add_comm (t/10), ih _ hq]
    conv_rhs => rw [digits_split t]
    omega

private theorem nines (h : ℕ) : digitSum (10^h-1) = 9*h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0 < 10^h := Nat.pow_pos (by decide)
    have e : 10^(h+1)-1 = (10^h-1)*10^1+9 := by rw [pow_succ];omega
    rw [e, digit_block _ _ 1 (by decide), ih]
    have : digitSum 9 = 9 := by decide
    omega

private theorem digit_bound {x k : ℕ} (hx : x < 10^k) : digitSum x ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hx
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hx)
    rw [digits_split]
    omega

/-- At the first crossing of a decimal block consisting of h nines, the unknown
entry offset has a small explicit bound and is prime to 3. -/
theorem block_entry {h k : ℕ} (hstart : 1 < (10^h-1)*10^k) :
    ∃ i t, total i = (10^h-1)*10^k+t ∧ t ≤ 9*(h+k) ∧ t%3 ≠ 0 := by
  let B := (10^h-1)*10^k
  have hex : ∃ i, B ≤ total i := ⟨B,(by omega : B ≤ B+1).trans (total_large B)⟩
  let n := Nat.find hex
  have hn : B ≤ total n := Nat.find_spec hex
  have hn0 : n≠0 := by
    rintro hz
    rw [hz] at hn
    change B≤1 at hn
    exact Nat.not_le_of_lt hstart hn
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hbefore : total i < B := Nat.lt_of_not_ge (Nat.find_min hex (show i<n by omega))
  have hsize : B ≤ 10^(h+k) := by
    dsimp [B];rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hinc := digit_bound (hbefore.trans_le hsize)
  refine ⟨n, total n-B, (Nat.add_sub_of_le hn).symm, ?_, ?_⟩
  · rw [hi,total]; omega
  · have hun := total_unit n
    have hb : B%3=0 := by
      have hh : (10^h-1)%3=0 := by
        have : (10^h-1)%3 = digitSum (10^h-1)%3 := Nat.modEq_three_digits_sum _
        rw [nines] at this;omega
      dsimp [B];rw [Nat.mul_mod,hh];simp
    omega

/-- Offset of the self-addition orbit while the decimal prefix is fixed. -/
private def offset (d t : ℕ) : ℕ → ℕ
  | 0 => t
  | i+1 => offset d t i + (d + digitSum (offset d t i))

private theorem offset_mono (d t : ℕ) : Monotone (offset d t) :=
  monotone_nat_of_le_succ (fun i => by simp [offset])

theorem localize {i h k t j : ℕ} (he : total i = (10^h-1)*10^k+t)
    (hb : offset (9*h) t j < 10^k) :
    total (i+j) = (10^h-1)*10^k + offset (9*h) t j := by
  induction j with
  | zero => simpa [offset] using he
  | succ j ih =>
    have hp := lt_of_le_of_lt (offset_mono (9*h) t (Nat.le_succ j)) hb
    rw [Nat.add_succ,total,ih hp, digit_block _ _ _ hp,nines, offset]
    omega

theorem digit_at_offset {i h k t j : ℕ} (he : total i = (10^h-1)*10^k+t)
    (hb : offset (9*h) t j < 10^k) :
    a065075 (i+j+2) = 9*h + digitSum (offset (9*h) t j) := by
  rw [term_eq_digit,localize he hb,digit_block _ _ _ hb,nines]

/-- A target can be certified without computing the orbit through any large global index:
only the offsets after entry into one translated decimal block are needed. -/
theorem forced_by_block {m h k : ℕ} (hstart : 1 < (10^h-1)*10^k)
    (hcover : ∀ t ≤ 9*(h+k), t%3 ≠ 0 → ∃ j, offset (9*h) t j < 10^k ∧
      9*h+digitSum (offset (9*h) t j) = m) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n = m := by
  obtain ⟨i,t,he,ht,hunit⟩ := block_entry hstart
  obtain ⟨j,hb,hm⟩ := hcover t ht hunit
  exact ⟨i+j+2, by omega,(digit_at_offset he hb).trans hm⟩

private theorem total_mod (i j : ℕ) : total (i+j) ≡ 2^j * total i [MOD 9] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Nat.add_succ,total,pow_succ,show 2^j*2*total i=2^j*total i+2^j*total i by ring]
    exact ih.add ((Nat.modEq_nine_digits_sum _).symm.trans ih)

private theorem unit_cycle {t r : ℕ} (ht : t%3 ≠ 0) (hr : r%3 ≠ 0) :
    ∃ j < 6, (2^j*t)%9 = r%9 := by
  have fin : ∀ t r : Fin 9, t.val%3 ≠ 0 → r.val%3 ≠ 0 →
      ∃ j : Fin 6, (2^j.val*t.val)%9 = r.val := by decide
  have tr : (t%9)%3 = t%3 := Nat.mod_mod_of_dvd _ (by decide)
  have rr : (r%9)%3 = r%3 := Nat.mod_mod_of_dvd _ (by decide)
  obtain ⟨j,hj⟩ := fin ⟨t%9,Nat.mod_lt _ (by decide)⟩ ⟨r%9,Nat.mod_lt _ (by decide)⟩
    (by simpa only [tr] using ht) (by simpa only [rr] using hr)
  refine ⟨j,j.isLt,?_⟩
  simpa only [Nat.mul_mod_mod] using hj

private theorem seven_steps_fit (h : ℕ) : 7*(9*(h+(h+5))) < 10^(h+5) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have e : 10^(h+1+5) = 10^(h+5)*10 := by rw [show h+1+5=h+5+1 by omega,pow_succ]
    rw [e];omega

private theorem small_offset {h t : ℕ} (ht : t ≤ 9*(h+(h+5))) :
    ∀ j ≤ 6, offset (9*h) t j ≤ (j+1)*(9*(h+(h+5))) := by
  intro j hj
  induction j with
  | zero => simpa [offset] using ht
  | succ j ih =>
    have ha := ih (by omega)
    have hsum := digit_bound (lt_of_le_of_lt
      (ha.trans (Nat.mul_le_mul_right _ (show j+1≤7 by omega))) (seven_steps_fit h))
    change offset (9*h) t j + (9*h+digitSum (offset (9*h) t j)) ≤ (j+1+1)*(9*(h+(h+5)))
    rw [Nat.add_mul (j+1) 1 _,one_mul]
    omega

/-- Every permitted residue modulo 9 is represented close to each multiple of 9.
The explicit error is logarithmic in h. -/
theorem logarithmic_cover (h r : ℕ) (hh : 0 < h) (hr : r%3 ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (a065075 n)%9 = r%9 ∧
      9*h ≤ a065075 n ∧
      a065075 n ≤ 9*h + 9*(Nat.log 10 (7*(9*(h+(h+5))))+1) := by
  have hhpow : 10 ≤ 10^h := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h from hh))
  have hstart : 1 < (10^h-1)*10^(h+5) :=
    lt_of_lt_of_le (by omega : 1 < 10^h-1) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  obtain ⟨i,t,he,ht,_⟩ := block_entry hstart
  obtain ⟨j,hj,hres⟩ := unit_cycle (total_unit i) hr
  have hjval := (small_offset ht j (by omega)).trans
    (Nat.mul_le_mul_right _ (show j+1≤7 by omega))
  have hjq := hjval.trans_lt (seven_steps_fit h)
  refine ⟨i+j+2,by omega,?_,?_,?_⟩
  · rw [term_eq_digit]
    exact (Nat.modEq_nine_digits_sum _).symm.trans ((total_mod i j).trans hres)
  · rw [digit_at_offset he hjq];omega
  · rw [digit_at_offset he hjq]
    exact Nat.add_le_add_left (digit_bound (hjval.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))) _

private theorem one_digit_sum {u : ℕ} (hu : u<10) : digitSum u=u := by
  rw [digits_split u,Nat.mod_eq_of_lt hu,Nat.div_eq_of_lt hu]
  simp [digitSum]

private theorem complement_digits {k u : ℕ} (hu : u<10^k) :
    digitSum (10^k-1-u)+digitSum u=9*k := by
  induction k generalizing u with
  | zero =>
    have h : u=0 := by simpa using hu
    simp [h,digitSum]
  | succ k ih =>
    have hp : 0<10^k := Nat.pow_pos (by decide)
    rw [pow_succ] at hu ⊢
    have hd : u/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hu
    have hrem := Nat.mod_lt u (by decide : 0<10)
    have hv := Nat.mod_add_div u 10
    have e : 10^k*10-1-u=(10^k-1-u/10)*10^1+(9-u%10) := by omega
    rw [e,digit_block _ _ 1 (by omega), one_digit_sum (u:=9-u%10) (by omega), digits_split u]
    have := ih hd
    omega

/-- The possible entry offsets obey a second, exact constraint. Reflect the preceding
total around the end of its decimal block. If u is its distance from that endpoint,
the offset is 9(h+k)-2-(u+s(u)). -/
theorem reflected_entry {h k : ℕ} (hh : 0<h) (hs : 1<(10^h-1)*10^k)
    (hroom : 9*(h+k)≤10^k) :
    ∃ i t u, total i=(10^h-1)*10^k+t ∧ t%3≠0 ∧ u<10^k ∧
      t+u+digitSum u+2=9*(h+k) := by
  let B := (10^h-1)*10^k
  have hex : ∃ i, B≤total i := ⟨B,(by omega : B≤B+1).trans (total_large B)⟩
  let n := Nat.find hex
  have hn : B≤total n := Nat.find_spec hex
  have hn0 : n≠0 := by
    intro hz
    rw [hz] at hn
    exact Nat.not_le_of_lt hs hn
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hbefore : total i<B := Nat.lt_of_not_ge (Nat.find_min hex (show i<n by omega))
  have hsize : B≤10^(h+k) := by
    dsimp [B];rw [pow_add];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hincr := digit_bound (hbefore.trans_le hsize)
  let u := B-1-total i
  let t := total n-B
  have hstep : total n=total i+digitSum (total i) := by rw [hi,total]
  have hu : u<10^k := by dsimp [u];omega
  have hP : 10≤10^h := by simpa using Nat.pow_le_pow_right (by decide : 0<10) hh
  have hw : 0<10^k := Nat.pow_pos (by decide)
  have hprev : total i=(10^h-2)*10^k+(10^k-1-u) := by
    have hb : B=(10^h-2)*10^k+10^k := by
      dsimp [B]
      rw [show 10^h-1=(10^h-2)+1 by omega,Nat.add_mul,one_mul]
    dsimp [u];omega
  have hv := complement_digits hu
  have hv1 := complement_digits (show 1<10^h by omega)
  have hs1 : digitSum 1=1 := by decide
  rw [hs1,show 10^h-1-1=10^h-2 by omega] at hv1
  have hds : digitSum (total i)=digitSum (10^h-2)+digitSum (10^k-1-u) := by
    rw [hprev,digit_block _ _ _ (by omega)]
  have hunit := total_unit n
  have hBmod : B%3=0 := by
    have : (10^h-1)%3=digitSum (10^h-1)%3 := Nat.modEq_three_digits_sum _
    rw [nines] at this
    dsimp [B];rw [Nat.mul_mod,show (10^h-1)%3=0 by omega];simp
  refine ⟨n,t,u,(Nat.add_sub_of_le hn).symm,?_,hu,?_⟩
  · dsimp [t];omega
  · have hdist : total i+u+1=B := by dsimp [u];omega
    dsimp [t];omega

theorem forced_by_reflected_block {m h k : ℕ} (hh : 0<h) (hs : 1<(10^h-1)*10^k)
    (hroom : 9*(h+k)≤10^k)
    (hc : ∀ t u : ℕ, t%3≠0 → u<10^k → t+u+digitSum u+2=9*(h+k) →
      ∃ j, offset (9*h) t j<10^k ∧ 9*h+digitSum (offset (9*h) t j)=m) :
    ∃ n : ℕ, 1≤n ∧ a065075 n=m := by
  obtain ⟨i,t,u,hi,ht,hu,he⟩ := reflected_entry hh hs hroom
  obtain ⟨j,hj,hm⟩ := hc t u ht hu he
  exact ⟨i+j+2,by omega,(digit_at_offset hi hj).trans hm⟩


/-- Sum of the lowest k decimal digits, computed without constructing a digit list. -/
private def lowSum : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,t => t%10 + lowSum k (t/10)

private theorem lowSum_eq {k t : ℕ} (ht : t<10^k) : lowSum k t = digitSum t := by
  induction k generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    simp [this,lowSum,digitSum]
  | succ k ih =>
    rw [lowSum,digits_split t,ih]
    rw [pow_succ] at ht
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr ht

private def fastDigit (t : ℕ) : ℕ :=
  t - 9*(t/10+t/100+t/1000+t/10000+t/100000)

private def quotientSum : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,t => t/10+quotientSum k (t/10)

private theorem digit_telescope (k t : ℕ) :
    lowSum k t+9*quotientSum k t+t/10^k = t := by
  induction k generalizing t with
  | zero => simp [lowSum,quotientSum]
  | succ k ih =>
    simp only [lowSum,quotientSum,pow_succ',← Nat.div_div_eq_div_mul]
    calc
      _ = t%10+9*(t/10)+(lowSum k (t/10)+9*quotientSum k (t/10)+t/10/10^k) := by ring
      _ = t%10+9*(t/10)+t/10 := by rw [ih]
      _ = t%10+10*(t/10) := by ring
      _ = t := Nat.mod_add_div t 10

private theorem fastDigit_eq {t : ℕ} (ht : t<1000000) : fastDigit t = digitSum t := by
  rw [← lowSum_eq (k:=6) ht]
  have h := digit_telescope 6 t
  have h0 : t/1000000=0 := Nat.div_eq_of_lt ht
  have hq : quotientSum 6 t = t/10+t/100+t/1000+t/10000+t/100000 := by
    simp only [quotientSum,Nat.div_div_eq_div_mul]
    change t/10+(t/100+(t/1000+(t/10000+(t/100000+(t/1000000+0)))))=_
    simp only [h0,add_zero];ac_rfl
  rw [hq,show (10:ℕ)^6=1000000 by decide,h0] at h
  unfold fastDigit
  apply Nat.sub_eq_of_eq_add
  simpa only [add_zero] using h.symm

private def visit (d b : ℕ) : ℕ → ℕ → Bool
  | 0,t => decide (t<1000000) && (fastDigit t == b)
  | f+1,t => if t<1000000 then
        let v := fastDigit t
        if v=b then true else visit d b f (t+(d+v))
      else false

private theorem offset_first (d t j : ℕ) :
    offset d (t+(d+digitSum t)) j = offset d t (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change offset d (t+(d+digitSum t)) j +
      (d+digitSum (offset d (t+(d+digitSum t)) j)) =
      offset d t (j+1) + (d+digitSum (offset d t (j+1)))
    rw [ih]

private theorem visit_sound {d b f t : ℕ} (h : visit d b f t = true) :
    ∃ j, offset d t j < 10^6 ∧ digitSum (offset d t j) = b := by
  induction f generalizing t with
  | zero =>
    simp only [visit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨0,h.1,(fastDigit_eq h.1).symm.trans h.2⟩
  | succ f ih =>
    by_cases ht : t<1000000
    · have hsum := fastDigit_eq ht
      by_cases hv : fastDigit t=b
      · exact ⟨0,ht,hsum.symm.trans hv⟩
      · have hn : digitSum t ≠ b := hsum ▸ hv
        simp only [visit,if_pos ht,hsum,if_neg hn] at h
        obtain ⟨j,hj,hval⟩ := ih h
        rw [offset_first] at hj hval
        exact ⟨j+1,hj,hval⟩
    · simp [visit,ht] at h

private def coverageCheck (m h fuel : ℕ) : Bool :=
  0 < h && 9*h ≤ m && (List.range (9*(h+6)+1)).all
    (fun t => t%3==0 || visit (9*h) (m-9*h) fuel t)

theorem coverageCheck_sound {m h fuel : ℕ} (hc : coverageCheck m h fuel = true) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n = m := by
  simp only [coverageCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨hh,hm⟩,hcheck⟩ := hc
  have hpow : 10 ≤ 10^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0<10) hh
  apply forced_by_block (h:=h) (k:=6) (by norm_num; omega)
  intro t ht hu
  have good := hcheck t (List.mem_range.mpr (by omega))
  simp [hu] at good
  obtain ⟨j,hj,hb⟩ := visit_sound good
  exact ⟨j,hj, by omega⟩




private def blockWitness : Array (ℕ × ℕ) := #[
  (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
  (0,0),(0,0),(0,0),(1,47),(0,0),(0,0),(1,11),(1,11),(0,0),(1,12),
  (1,24),(0,0),(1,19),(1,16),(0,0),(2,31),(2,35),(0,0),(2,35),(2,9),
  (0,0),(2,14),(2,13),(0,0),(3,53),(3,11),(0,0),(3,8),(3,11),(0,0),
  (3,12),(3,15),(0,0),(3,15),(3,18),(0,0),(4,40),(4,16),(0,0),(4,38),
  (4,38),(0,0),(4,18),(5,23),(0,0),(5,17),(5,17),(0,0),(5,11),(5,11),
  (0,0),(5,11),(6,34),(0,0),(6,13),(6,19),(0,0),(6,27),(6,21),(0,0),
  (6,27),(7,29),(0,0),(7,29),(7,17),(0,0),(7,17),(7,10),(0,0),(7,12),
  (7,27),(0,0),(8,23),(8,17),(0,0),(8,10),(8,20),(0,0),(8,30),(8,29),
  (0,0),(8,30),(9,59),(0,0),(9,31),(9,16),(0,0),(9,17),(9,16),(0,0),
  (10,47)
]

private def targetCheck (m : ℕ) : Bool :=
  decide (m < 15) || decide (100 < m) || (m % 3 == 0) ||
    let w := blockWitness[m]?.getD (0,0)
    coverageCheck m w.1 w.2

private def checkedBlock (k : ℕ) : Bool :=
  (List.range 5).all (fun t => targetCheck (5*k+t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem blocks_checked : (k : ℕ) → k < 21 → checkedBlock k = true
  | 0,_ => by as_aux_lemma => decide +kernel
  | 1,_ => by as_aux_lemma => decide +kernel
  | 2,_ => by as_aux_lemma => decide +kernel
  | 3,_ => by as_aux_lemma => decide +kernel
  | 4,_ => by as_aux_lemma => decide +kernel
  | 5,_ => by as_aux_lemma => decide +kernel
  | 6,_ => by as_aux_lemma => decide +kernel
  | 7,_ => by as_aux_lemma => decide +kernel
  | 8,_ => by as_aux_lemma => decide +kernel
  | 9,_ => by as_aux_lemma => decide +kernel
  | 10,_ => by as_aux_lemma => decide +kernel
  | 11,_ => by as_aux_lemma => decide +kernel
  | 12,_ => by as_aux_lemma => decide +kernel
  | 13,_ => by as_aux_lemma => decide +kernel
  | 14,_ => by as_aux_lemma => decide +kernel
  | 15,_ => by as_aux_lemma => decide +kernel
  | 16,_ => by as_aux_lemma => decide +kernel
  | 17,_ => by as_aux_lemma => decide +kernel
  | 18,_ => by as_aux_lemma => decide +kernel
  | 19,_ => by as_aux_lemma => decide +kernel
  | 20,_ => by as_aux_lemma => decide +kernel
  | k+21,hk => by omega

private theorem tiny_cases {m : ℕ} (hm : m < 15) (hu : m%3≠0) :
    ∃ n : ℕ, 1≤n ∧ a065075 n=m := by
  have cases : m=1 ∨ m=2 ∨ m=4 ∨ m=5 ∨ m=7 ∨ m=8 ∨ m=10 ∨ m=11 ∨ m=13 ∨ m=14 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h
  · exact ⟨2,by decide,by rw [h]; decide⟩
  · exact ⟨3,by decide,by rw [h]; decide⟩
  · exact ⟨4,by decide,by rw [h]; decide⟩
  · exact ⟨7,by decide,by rw [h]; decide⟩
  · exact ⟨6,by decide,by rw [h]; decide⟩
  · exact ⟨5,by decide,by rw [h]; decide⟩
  · exact ⟨8,by decide,by rw [h]; decide⟩
  · exact ⟨9,by decide,by rw [h]; decide⟩
  · exact ⟨10,by decide,by rw [h]; decide⟩
  · exact ⟨13,by decide,by rw [h]; decide⟩

theorem covered_to_100 {m : ℕ} (hm : m≤100) (hu : m%3≠0) :
    ∃ n : ℕ, 1≤n ∧ a065075 n=m := by
  by_cases hsmall : m<15
  · exact tiny_cases hsmall hu
  have hc := blocks_checked (m/5) (by omega)
  simp only [checkedBlock,List.all_eq_true,List.mem_range] at hc
  have hx := hc (m%5) (Nat.mod_lt _ (by decide))
  rw [show 5*(m/5)+m%5=m by omega] at hx
  simp [targetCheck,hsmall,Nat.not_lt_of_ge hm,hu] at hx
  exact coverageCheck_sound hx

/-- The finite intermediate range only needs decimal block witnesses with six low digits. -/
def H1 : Prop :=
  ∀ m : Fin 2001, 100 < m.val → m.val%3≠0 →
    ∃ h : Fin 223, ∃ fuel : Fin 263, coverageCheck m.val h.val fuel.val = true

/-- For a large target it suffices to cover the case immediately below an attained
value of the same residue. Both the entry offsets and the portions of their local
trajectories that lie in the chosen block form finite sets. -/
def H2 : Prop :=
  ∀ m : ℕ, 2000 < m → m%3≠0 → (∃ n : ℕ, 1≤n ∧ a065075 n=m+9) →
    ∃ h k : ℕ, 0<h ∧ 1 < (10^h-1)*10^k ∧ 9*(h+k)≤10^k ∧
      ∀ t u : ℕ, t%3≠0 → u<10^k → t+u+digitSum u+2=9*(h+k) →
      ∃ j, offset (9*h) t j<10^k ∧ 9*h+digitSum (offset (9*h) t j)=m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065075.main := by
  classical
  intro hmid htail m hu
  by_cases hsmall : m≤100
  · exact covered_to_100 hsmall hu
  by_cases hmiddle : m≤2000
  · obtain ⟨h,f,hcert⟩ := hmid ⟨m,by omega⟩ (by simpa using Nat.lt_of_not_ge hsmall) hu
    exact coverageCheck_sound hcert
  let Hit (j : ℕ) : Prop := ∃ n : ℕ, 1≤n ∧ a065075 n=m+9*j
  obtain ⟨n,hn,hr,hlo,_⟩ := logarithmic_cover (m/9+1) m (by omega) hu
  have hex : ∃ j, Hit j := ⟨(a065075 n-m)/9,n,hn,by omega⟩
  let j := Nat.find hex
  have first : Hit j := Nat.find_spec hex
  by_cases hj : j=0
  · simpa [Hit,hj] using first
  obtain ⟨b,hjb⟩ := Nat.exists_eq_succ_of_ne_zero hj
  obtain ⟨n',hn',hterm⟩ := first
  have hnext : ∃ z : ℕ, 1≤z ∧ a065075 z=(m+9*b)+9 := ⟨n',hn',by omega⟩
  obtain ⟨h,k,hh,hs,hroom,hw⟩ := htail (m+9*b) (by omega) (by omega) hnext
  exact (Nat.find_min hex (show b<j by omega) (forced_by_reflected_block hh hs hroom hw)).elim

end OMA.R_oeis_a065075_R1
