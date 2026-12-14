import OMAStatements.S_oeis_a282262
import Mathlib

/-!
The Rule 446 strip q16 and axial q32 periods below are adapted from
Aryan-Poonacha’s upstream A282263 proof (commit 11967781b). Here the origin
carries the highest decimal place. The weighted difference cancels its two
leading places and the eight-site period closes the recurrence.
-/

namespace Rule446
open OMA.S_oeis_a282262

def q0 (a x : ℤ) := if x ≤ a then x else a+1+(x-a-1)%8
def q1 (a b d : ℤ) := if d < a then a-1-(a-1-d)%8 else q0 b d

/-- 0 or 1 fixes the cell, 2 permits either state. The three coordinates are
the horizontal distance, the time minus that distance, and the vertical distance. -/
def q2 : Array Nat := #[2764673736127742537509684407739893149946080623813477552527971896797889994442680881553647996162335150110968131708820160801830617634649376584205621929977435619272025967011188128612352,2765991513774843811718984812929506613884141092472258364086807590880156095141766222944410888215562521694038882651885193971610991078660502324833232844390463946174897843016366076985344,2766319968846143424829266044552010162027842037023217056237200407687670734106192854623284264167924868676726536310196773056298270175434634443729450010421951455547624200470051191521280,2766319968846143424829266044552010162027842037023258862865494645374005356743343325787936247313202180976018785900910674443993229609724183501994243343957503502434388700556402349834240,2766244780332390246595747473396479911867510886196259093763459113436502444703541408051396376323240744055299371234591394262835806709810487435861372755746995521061078267341760066748416,2766244780332390246595747473396479911867510886196267411730729531820316764069020429390338876118077373498673332777731957555301801445403814885896786271208547421838977061960434870910976,2766323926136340960525767021981248596246806834435218953902175555705014691093806839559586425052244586081008220884860341868588654244981017916823204425284426556799737151104837310480384,2766319968846143424829266044552010162027842037023276365441642754683674175126165642397035288831452992851145021551595587911713567916757392155189943984647848000912654839737132318195712,2766319968846143424829266044552010162027842037023276322118678945397195809381611186556926968979086919424714851633682999566209626603733056439659938523487089607094552638863724431540224,2766339755297131103311770931698202333122666024083010774290337614338687578495825664900809774865921364102078036418174687530618745164647067948366999092618597988955029360419738289700864,2766319968846143424829266044552010162027842037023275975534306124838777202517815570500092157656682925351474872026750691965416888277444221230962884633570750691061064498197009306484736,2766319968846143424829266044552010162027842037023275498981495706600425567457930752802938309735799732105817139533803034073148872836505959350976802503462223883567661758406471001833472,2766244780332390246595747473396479911867510886196284741014980607333144078036614270954738503646261759470058977365347201577182187713940009191954825279854773324715108800353208994103296,2766244780332390246595747473396479911867510886196284047846730585481551785075867847647765239313101074053161746481258556938385111057007010607414908039174146865068447084937929384001536,2766323926136340960525767021981248596246806834435223112910683176130919429278327040674440864036195151557356640416991541746709107235426770290231009684508944481817752017812186292289536]

def q3 (x d y : ℤ) : Nat :=
  ((q2[(q0 6 x).toNat]?.getD 0) >>> (2*((q1 (-1) 12 d+9).toNat*10+(min 9 y).toNat))) % 4 % 3

def q4 (v : Nat) (b : Bool) : Prop := v=2 ∨ v=b.toNat
instance (v : Nat) (b : Bool) : Decidable (q4 v b) := inferInstanceAs (Decidable (_ ∨ _))

def q5 (c l r u v : Bool) : Bool :=
  (446:ℕ).testBit (c.toNat + 2*(l.toNat+r.toNat+u.toNat+v.toNat))

def q6 (x : ℤ) := if x=0 then 1 else x-1
def q7 (x : ℤ) := if x=0 then -1 else 1

def q8 (x d y : ℤ) : Prop := ∀ c l r u v : Bool,
  q4 (q3 x d y) c → q4 (q3 (q6 x) (d+q7 x) y) l →
  q4 (q3 (x+1) (d-1) y) r → q4 (q3 x d (q6 y)) u →
  q4 (q3 x d (y+1)) v → q4 (q3 x (d+1) y) (q5 c l r u v)

def q9 (p : Bool → Prop) (hp : DecidablePred p) : Decidable (∀ b, p b) :=
  letI := hp
  decidable_of_iff (p false ∧ p true) ⟨fun h b => by cases b <;> tauto, fun h => ⟨h _, h _⟩⟩

instance (x d y : ℤ) : Decidable (q8 x d y) :=
  by
    unfold q8; repeat (apply @q9; intro)
    infer_instance

def q10 (a b c d e : ℕ) : ℕ :=
  (133191556219099654397996627944086306414008205872563467930688055374891009205958653307000778241369485480542900330988869598333581249946121860057294180 >>> (2*(a+3*(b+3*(c+3*(d+3*e)))))) % 4

def q11 (a b c d e : Fin 3) : Prop := ∀ p q r s t : Bool,
  q4 a p → q4 b q → q4 c r → q4 d s → q4 e t →
    q4 (q10 a b c d e) (q5 p q r s t)
instance (a b c d e : Fin 3) : Decidable (q11 a b c d e) := by
  unfold q11; repeat (apply @q9; intro)
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem q12 : ∀ a b c d e : Fin 3, q11 a b c d e := by decide +kernel

def q13 (x d y : ℤ) : Prop :=
  q3 x (d+1) y = 2 ∨ q3 x (d+1) y =
    q10 (q3 x d y) (q3 (q6 x) (d+q7 x) y) (q3 (x+1) (d-1) y)
      (q3 x d (q6 y)) (q3 x d (y+1))

instance (x d y : ℤ) : Decidable (q13 x d y) := inferInstanceAs (Decidable (_ ∨ _))

def q14 : Prop :=
  ∀ x : Fin 16, ∀ b : Fin 32, ∀ y : Fin 11,
    x.val≠0 ∨ b.val≠9 → q13 (x:ℕ) ((b:ℕ)-10:ℤ) (y:ℕ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem q15 : q14 := by unfold q14; decide +kernel

theorem q16 (x : Fin 16) (b : Fin 32) (y : Fin 11)
    (h : x.val≠0 ∨ b.val≠9) : q8 (x:ℕ) ((b:ℕ)-10:ℤ) (y:ℕ) := by
  have bound (i j k : ℤ) : q3 i j k < 3 := Nat.mod_lt _ (by decide)
  obtain hu | he := q15 x b y h
  · intro p q r s t _ _ _ _ _
    exact Or.inl hu
  · intro p q r s t hp hq hr hs ht
    have hspec := q12 ⟨_,bound _ _ _⟩ ⟨_,bound _ _ _⟩ ⟨_,bound _ _ _⟩
      ⟨_,bound _ _ _⟩ ⟨_,bound _ _ _⟩ p q r s t hp hq hr hs ht
    rw [he]
    exact hspec

theorem q17 (x s : ℤ) (hs : -1 ≤ s ∧ s≤1) :
    q0 6 (q0 7 x+s) = q0 6 (x+s) := by
  unfold q0; split_ifs <;> omega
theorem q18 (d s : ℤ) (hs : -1 ≤ s ∧ s≤1) :
    q1 (-1) 12 (q1 (-2) 13 d+s) = q1 (-1) 12 (d+s) := by
  unfold q1 q0; split_ifs <;> omega
theorem q19 (y s : ℤ) (hs : -1 ≤ s ∧ s≤1) :
    min 9 (min 10 y+s) = min 9 (y+s) := by omega

theorem q20 (x d y a b c : ℤ) (ha : -1≤a ∧ a≤1 := by decide) (hb : -1≤b ∧ b≤1 := by decide)
    (hc : -1≤c ∧ c≤1 := by decide) :
    q3 (q0 7 x+a) (q1 (-2) 13 d+b) (min 10 y+c) =
      q3 (x+a) (d+b) (y+c) := by
  unfold q3; rw [q17 x a ha,q18 d b hb,q19 y c hc]

theorem q21 {x y d : ℤ} (hx : 0≤x) (hy : 0≤y) (ht : 0≤x+d) :
    q8 x d y := by
  let X := q0 7 x
  let D := q1 (-2) 13 d
  let Y := min 10 y
  have hX : 0≤X ∧ X<16 := by dsimp [X,q0]; split <;> omega
  have hD : -10≤D ∧ D<22 := by dsimp [D,q1,q0]; split_ifs <;> omega
  have hY : 0≤Y ∧ Y<11 := by dsimp [Y]; omega
  have xzero : X=0 ↔ x=0 := by dsimp [X,q0]; split <;> omega
  have yzero : Y=0 ↔ y=0 := by dsimp [Y]; omega
  have dz : D=(-1) ↔ d=(-1) := by dsimp [D,q1,q0]; split_ifs <;> omega
  have hcert := q16 ⟨X.toNat,by omega⟩ ⟨(D+10).toNat,by omega⟩ ⟨Y.toNat,by omega⟩ (by change X.toNat≠0 ∨ (D+10).toNat≠9; omega)
  simp only [Int.toNat_of_nonneg hX.1, Int.toNat_of_nonneg hY.1,
    Int.toNat_of_nonneg (show 0≤D+10 by omega),add_sub_cancel_right] at hcert
  have l (a b c : ℤ) (ha : -1≤a ∧ a≤1 := by decide) (hb : -1≤b ∧ b≤1 := by decide) (hc : -1≤c ∧ c≤1 := by decide) :
      q3 (X+a) (D+b) (Y+c) = q3 (x+a) (d+b) (y+c) := q20 x d y a b c ha hb hc
  have h0 := l 0 0 0
  have h1 := l 0 1 0
  have hr := l 1 (-1) 0
  have hv := l 0 0 1
  have hl : q3 (q6 X) (D+q7 X) Y = q3 (q6 x) (d+q7 x) y := by
    by_cases h : x=0
    · simpa [q6,q7,h,xzero.mpr h] using l 1 (-1) 0
    · simpa [q6,q7,h,mt xzero.mp h,sub_eq_add_neg] using l (-1) 1 0
  have hu : q3 X D (q6 Y) = q3 x d (q6 y) := by
    by_cases h : y=0
    · simpa [q6,h,yzero.mpr h] using l 0 0 1
    · simpa [q6,h,mt yzero.mp h,sub_eq_add_neg] using l 0 0 (-1)
  simp only [add_zero,← sub_eq_add_neg] at h0 h1 hr hv
  unfold q8 at *
  simpa only [h0,h1,hr,hv,hl,hu] using hcert

end Rule446
namespace Rule446
open OMA.S_oeis_a282262

def q22 : Prop :=
  ∀ X : Fin 16, ∀ b : Fin 32, ∀ Y : Fin 11,
    ((X:ℕ)=0 ∧ (b:ℕ)=10 ∨ 0<(X:ℕ) ∧ (b:ℕ)<10 ∧ ((X:ℕ)+(b:ℕ))%2=0) →
    q4 (q3 (X:ℕ) ((b:ℕ)-10:ℤ) (Y:ℕ)) (decide ((X:ℕ)=0 ∧ (Y:ℕ)=0))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem q23 : q22 := by unfold q22; decide +kernel

set_option maxRecDepth 10000 in
theorem q24 (x y : ℤ) (hx : 0≤x) (hy : 0≤y) :
    q4 (q3 x (-x) y) (decide (x=0 ∧ y=0)) := by
  let X := q0 7 x
  let D := q1 (-2) 13 (-x)
  let Y := min 10 y
  have hX : 0≤X ∧ X<16 := by dsimp [X,q0]; split <;> omega
  have hD : -10≤D ∧ D<22 := by dsimp [D,q1,q0]; split_ifs <;> omega
  have hY : 0≤Y ∧ Y<11 := by dsimp [Y]; omega
  have xzero : X=0 ↔ x=0 := by dsimp [X,q0]; split <;> omega
  have yzero : Y=0 ↔ y=0 := by dsimp [Y]; omega
  have hcon : X=0 ∧ D=0 ∨ 0<X ∧ D<0 ∧ (X+D+10)%2=0 := by
    dsimp [X,D,q0,q1]; split_ifs <;> omega
  have hc := q23 ⟨X.toNat,by omega⟩ ⟨(D+10).toNat,by omega⟩ ⟨Y.toNat,by omega⟩ (by
    change X.toNat=0 ∧ (D+10).toNat=10 ∨ 0<X.toNat ∧ (D+10).toNat<10 ∧ (X.toNat+(D+10).toNat)%2=0
    omega)
  have he := q20 x (-x) y 0 0 0
  simp only [add_zero] at he
  change q3 X D Y = q3 x (-x) y at he
  have hz : X.toNat=0 ↔ x=0 := by omega
  have hzy : Y.toNat=0 ↔ y=0 := by omega
  simpa only [Int.toNat_of_nonneg hX.1,Int.toNat_of_nonneg hY.1,
    Int.toNat_of_nonneg (show 0≤D+10 by omega),add_sub_cancel_right,he,hz,hzy] using hc

def q25 (z : ℤ) := if z<0 then z+1 else z-1
def q26 (z : ℤ) := if z<0 then z-1 else z+1
theorem q27 (z : ℤ) : |q25 z|=q6 |z| := by
  unfold q25 q6; simp only [abs_eq_max_neg]; split_ifs <;> omega
theorem q28 (z : ℤ) : |q26 z|=|z|+1 := by
  unfold q26; simp only [abs_eq_max_neg]; split_ifs <;> omega
theorem q29 (z : ℤ) : q6 |z|=|z|-q7 |z| := by
  unfold q6 q7; split_ifs <;> omega

theorem q30 (t : ℕ) (i j : ℤ) :
    cell 446 (t+1) i j = q5 (cell 446 t i j) (cell 446 t (q25 i) j)
      (cell 446 t (q26 i) j) (cell 446 t i (q25 j)) (cell 446 t i (q26 j)) := by
  simp only [cell,q5,q25,q26]
  split_ifs <;> congr 3 <;> omega

theorem q31 (t : ℕ) (i j : ℤ) :
    q4 (q3 |i| ((t:ℤ)-|i|) |j|) (cell 446 t i j) := by
  induction t generalizing i j with
  | zero =>
    simpa [cell] using q24 |i| |j| (abs_nonneg _) (abs_nonneg _)
  | succ t ih =>
    have ht := q21 (x:=|i|) (y:=|j|) (d:=(t:ℤ)-|i|) (abs_nonneg _) (abs_nonneg _) (by omega)
    have l := ih (q25 i) j
    have r := ih (q26 i) j
    have u := ih i (q25 j)
    have v := ih i (q26 j)
    rw [q27] at l u
    rw [q28] at r v
    rw [show (t:ℤ)-q6 |i| = t-|i|+q7 |i| by rw [q29]; ring] at l
    rw [show (t:ℤ)-(|i|+1)=t-|i|-1 by ring] at r
    rw [q30]
    push_cast
    rw [show (t:ℤ)+1-|i|=t-|i|+1 by ring]
    exact ht _ _ _ _ _ (ih i j) l r u v

end Rule446
namespace Rule446
open OMA.S_oeis_a282262

def q32 (x d : ℕ) : ℤ := q3 x d 0
def q33 : Prop := ∀ x : Fin 15, ∀ d : Fin 21,
    q32 x d < 2 ∧ (11≤(d:ℕ) → q32 x (d+2:ℕ) = q32 x d) ∧
      (1≤(x:ℕ) → q32 (x+8:ℕ) d = q32 x d)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem q34 : q33 := by unfold q33; decide +kernel

theorem q35 (x d : ℕ) :
    q32 x d < 2 ∧ (11≤d → q32 x (d+2) = q32 x d) ∧
      (1≤x → q32 (x+8) d = q32 x d) := by
  let X := (q0 6 (x:ℤ)).toNat
  let D := (q0 12 (d:ℤ)).toNat
  have hx : X<15 := by dsimp [X,q0]; split <;> omega
  have hd : D<21 := by dsimp [D,q0]; split <;> omega
  have h11 : 11≤D ↔ 11≤d := by dsimp [D,q0]; split <;> omega
  have h1 : 1≤X ↔ 1≤x := by dsimp [X,q0]; split <;> omega
  have h (i j : ℕ) : q32 (X+i) (D+j) = q32 (x+i) (d+j) := by
    unfold q32 q3
    have a : q0 6 ((X+i:ℕ):ℤ) = q0 6 ((x+i:ℕ):ℤ) := by
      dsimp [X,q0]; split_ifs <;> omega
    have b : q1 (-1) 12 ((D+j:ℕ):ℤ) = q1 (-1) 12 ((d+j:ℕ):ℤ) := by
      dsimp [D,q1,q0]; split_ifs <;> omega
    rw [a,b]
  have h00 := h 0 0
  have h02 := h 0 2
  have h80 := h 8 0
  simp only [Nat.add_zero] at h00 h02 h80
  have hc := q34 ⟨X,hx⟩ ⟨D,hd⟩
  change q32 X D < 2 ∧ (11≤D → q32 X (D+2) = q32 X D) ∧
    (1≤X → q32 (X+8) D = q32 X D) at hc
  simpa only [h00,h02,h80,h11,h1] using hc


theorem q36 (x d : ℕ) : (cell 446 (x+d) (x:ℤ) 0).toNat = q32 x d := by
  have hv := q31 (x+d) (x:ℤ) 0
  simp [abs_of_nonneg,q4] at hv
  have hh := (q35 x d).1
  unfold q32 at *
  omega

def q37 (x : ℕ) : ℕ → ℤ
  | 0 => q32 x 0
  | d+1 => q32 x (d+1) * 10^(d+1) + q37 (x+1) d

theorem q38 (x d : ℕ) :
    (∑ i ∈ Finset.range (d+1), q32 (x+i) (d-i)*(10:ℤ)^(d-i)) = q37 x d := by
  induction d generalizing x with
  | zero => simp [q37]
  | succ d ih =>
    rw [Finset.sum_range_succ', q37, add_comm, ← ih]
    simp only [Nat.add_zero, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show x+(i+1)=x+1+i by omega, Nat.succ_sub_succ_eq_sub]

theorem q39 (n : ℕ) : a n = q37 0 n := by
  unfold a
  rw [← q38]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa using hi
  have h := q36 i (n-i)
  rw [show i+(n-i)=n by omega] at h
  rw [← h]
  cases cell 446 n (i:ℤ) 0 <;> simp

theorem q40 (x d : ℕ) (hx : 1≤x) : q37 (x+8) d = q37 x d := by
  induction d generalizing x with
  | zero => exact (q35 x 0).2.2 hx
  | succ d ih =>
    rw [q37,q37,(q35 x (d+1)).2.2 hx,show x+8+1=x+1+8 by omega,ih (x+1) (by omega)]

def q41 (x d : ℕ) : ℤ := q37 x (d+2) - 100 * q37 x d

theorem q42 (x d : ℕ) (h : 10≤d) : q41 x (d+1) = q41 (x+1) d := by
  unfold q41
  change q32 x ((d+1)+2)*10^((d+1)+2) + q37 (x+1) (d+2) -
    100*(q32 x (d+1)*10^(d+1) + q37 (x+1) d) = _
  rw [(q35 x (d+1)).2.1 (by omega), pow_add]
  ring

theorem q43 (j x m : ℕ) :
    q41 x (j+11+m) = q41 (x+m) (j+11) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show j+11+(m+1)=j+11+m+1 by omega,q42 _ _ (by omega),ih,
      show x+1+m=x+(m+1) by omega]

set_option maxRecDepth 10000 in
theorem q44 (n : ℕ) (hn : 18≤n) :
    a n = 100*a (n-2)+a (n-8)-100*a (n-10) := by
  by_cases hlt : n<22
  · simp only [q39]
    interval_cases n <;> decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 22≤n by omega)
  have he : q41 9 (j+11) = q41 1 (j+11) := by
    unfold q41
    rw [q40 1 _ (by omega), q40 1 _ (by omega)]
  have hh : q41 0 (j+20) = q41 0 (j+12) :=
    (q43 j 0 9).trans (he.trans (q43 j 0 1).symm)
  unfold q41 at hh
  simp only [q39]
  rw [show 22+j=j+20+2 by omega,show j+20+2-2=j+20 by omega,
      show j+20+2-8=j+12+2 by omega,show j+20+2-10=j+12 by omega]
  linarith

end Rule446
namespace Rule446
open OMA.S_oeis_a282262 PowerSeries
noncomputable def q45 : PowerSeries ℚ := mk fun n => (a n : ℚ)
theorem q46 (n k : ℕ) :
    coeff n (q45 * X^k) = if k≤n then (a (n-k):ℚ) else 0 := by
  simp only [coeff_mul_X_pow',q45,coeff_mk]

theorem q47 (n : ℕ) (hn : 18≤n) :
    (a n:ℚ) = 100*a (n-2)+a (n-8)-100*a (n-10) := mod_cast q44 n hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem q48 :
    q45 * (100*X^10-X^8-100*X^2+1) =
    C (1000000000000:ℚ)*X^17 - C (10000000:ℚ)*X^15 + C (1100000000:ℚ)*X^14 - C (110101000000:ℚ)*X^13 - C (910100000:ℚ)*X^12 + C (1111100000:ℚ)*X^11 + C (10100000:ℚ)*X^10 - C (11111000:ℚ)*X^9 - C (101090:ℚ)*X^8 + C (11100011:ℚ)*X^7 + C (99911:ℚ)*X^6 - C (110989:ℚ)*X^5 - C (1089:ℚ)*X^4 + C (11:ℚ)*X^3 - C (89:ℚ)*X^2 + C (11:ℚ)*X^1 + 1 := by
  have expand : q45 * (100*X^10-X^8-100*X^2+1) =
      C (100:ℚ)*(q45*X^10) - (q45*X^8) - C (100:ℚ)*(q45*X^2) + q45 := by
    simp only [map_ofNat]; ring
  rw [expand]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,coeff_C_mul,q46,coeff_X_pow,coeff_one]
  simp only [q45,coeff_mk]
  by_cases h : n<18
  · simp only [q39]
    interval_cases n <;> decide +kernel
  · have hh := q47 n (by omega)
    simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero]
    linarith

end Rule446

theorem OMA.solution : type_of% @OMA.S_oeis_a282262.main := by
  refine ⟨Rule446.q47,?_⟩
  simpa only [map_ofNat,pow_one,Rule446.q45] using Rule446.q48
