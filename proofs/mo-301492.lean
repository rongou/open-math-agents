import OMAStatements.S_mo_301492

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_301492

private theorem cap {α : Type} (xs : List Nat) (g : Nat → List α) (m : Nat)
    (h : ∀ x, (g x).length ≤ m) :
    (xs.flatMap g).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

private theorem trim_size (k n : Nat) (xs : List Nat) :
    (trim k n xs).length ≤ (n.log2 + 1) * (2*k*2) := by
  unfold trim
  apply Nat.le_trans (cap _ _ (2*k*2) ?_) (by rw [List.length_range])
  intro i
  apply Nat.le_trans (cap _ _ 2 ?_) (by rw [List.length_range])
  intro j
  unfold ends
  split <;> simp

private theorem in_bin {k i j x : Nat} {xs : List Nat} :
    x ∈ bin k i j xs ↔ x ∈ xs ∧ x.log2 = i ∧ k * x / 2^i = j := by
  simp [bin]

private theorem trimmed {k n x : Nat} {xs : List Nat} (h : x ∈ trim k n xs) :
    x ∈ xs := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  unfold ends at hj
  split at hj
  · simp at hj
  · rename_i hn
    have hm := List.min?_eq_some_iff.mp (List.min?_eq_some_min hn)
    have hM := List.max?_eq_some_iff.mp (List.max?_eq_some_max hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact (in_bin.mp hm.1).1
    · exact (in_bin.mp hM.1).1

private theorem cover {k n x : Nat} {xs : List Nat} (hk : 0 < k)
    (hx : x ∈ xs) (hp : 0 < x) (hn : x ≤ n) :
    ∃ l ∈ trim k n xs, ∃ u ∈ trim k n xs,
      l ≤ x ∧ x ≤ u ∧ k * u ≤ (k+1) * l := by
  let i := x.log2
  let j := k * x / 2^i
  have hi : i ∈ List.range (n.log2 + 1) :=
    List.mem_range.mpr ((Nat.log2_lt (by omega : x ≠ 0)).mpr
      (Nat.lt_of_le_of_lt hn Nat.lt_log2_self))
  have hj : j ∈ List.range (2*k) := by
    apply List.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := x)) hk
    rw [Nat.pow_succ] at h
    exact Nat.lt_of_lt_of_eq h (by unfold i; ac_rfl)
  have hx' : x ∈ bin k i j xs := in_bin.mpr ⟨hx,rfl,rfl⟩
  have ne : bin k i j xs ≠ [] := List.ne_nil_of_mem hx'
  let l := (bin k i j xs).min ne
  let u := (bin k i j xs).max ne
  have hl := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne)
  have hu := List.max?_eq_some_iff.mp (List.max?_eq_some_max ne)
  have both : ∀ z ∈ [l,u], z ∈ trim k n xs := by
    intro z hz
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr
      ⟨j,hj,by rw [ends,dif_neg ne]; exact hz⟩⟩
  refine ⟨l,both _ (by simp),u,both _ (by simp),hl.2 x hx',hu.2 x hx',?_⟩
  obtain ⟨_, hli, hlj⟩ := in_bin.mp hl.1
  have huj := (in_bin.mp hu.1).2.2
  change l.log2 = i at hli
  change k * l / 2^i = j at hlj
  change k * u / 2^i = j at huj
  have lo := Nat.div_mul_le_self (k*l) (2^i)
  rw [hlj] at lo
  have up := Nat.lt_mul_div_succ (k*u) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  rw [huj,Nat.mul_comm (2^i),Nat.succ_mul] at up
  by_cases h : l = 0
  · rw [h,Nat.mul_zero,Nat.zero_div] at hlj
    have hij : i = 0 := by rw [← hli,h]; rfl
    rw [hij,← hlj] at up
    simp only [Nat.pow_zero,Nat.zero_mul,Nat.zero_add,Nat.lt_one_iff] at up
    omega
  · have low := Nat.log2_self_le h
    rw [hli] at low
    rw [Nat.succ_mul]
    omega

private theorem positive {ps : List Nat} (hp : ∀ p ∈ ps, Nat.Prime p) :
    0 < ps.prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    rw [List.prod_cons]
    have := (hp p (by simp)).pos
    exact Nat.mul_pos (by omega) (ih fun q h => hp q (by simp [h]))

private theorem valid {k x : Nat} {ps : List Nat} (h : x ∈ table k ps) : x ∣ ps.prod := by
  induction ps generalizing x with
  | nil => simp [table] at h; simp [h]
  | cons p ps ih =>
    rw [table] at h
    rw [List.prod_cons]
    rcases List.mem_append.mp (trimmed h) with h1 | h2
    · exact Nat.dvd_mul_left_of_dvd (ih h1) _
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h2
      exact Nat.mul_dvd_mul_left p (ih hy)

private def good (g z : ℝ) := 1 < z ∧ z < g^2*(z-1)^2
private noncomputable def ratio (n x : ℕ) : ℝ := (n:ℝ) / (x:ℝ)^2
private def ok (g d : ℝ) (n x : ℕ) :=
  ratio n x < d ∧ good g (ratio n x)

private theorem rise {g z w : ℝ} (h : good g z) (le : z ≤ w) : good g w := by
  obtain ⟨hz,e⟩ := h
  have e1 : 1 < g^2*(z-1) := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hz.le)
    linarith
  refine ⟨hz.trans_le le,?_⟩
  have e2 : 1 ≤ g^2*(w+z-2) := by
    have := mul_le_mul_of_nonneg_left (show z-1 ≤ w+z-2 by linarith) (sq_nonneg g)
    linarith
  linarith only [e,mul_le_mul_of_nonneg_right e2 (sub_nonneg.mpr le)]

private theorem test {g d : ℝ} {n x y : ℕ} (hn : 0 < n) (h : x*y = n) :
    hit g d x y ↔ ok g d n x := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr
    (Nat.pos_of_dvd_of_pos (show x ∣ n from ⟨y,h.symm⟩) hn)
  have ex : ratio n x = (y:ℝ)/x := by
    unfold ratio
    rw [← h,Nat.cast_mul]
    field_simp
  unfold hit ok good
  rw [ex,div_lt_iff₀ xp,lt_div_iff₀ xp,one_mul,Nat.cast_lt]
  have eg : (y:ℝ)/x < g^2*((y:ℝ)/x-1)^2 ↔ (x:ℝ)*y < g^2*((y:ℝ)-x)^2 := by
    field_simp

  rw [eg]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

private theorem anti {n x y : ℕ} (xp : 0 < x) (le : x ≤ y) : ratio n y ≤ ratio n x :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (pow_pos (Nat.cast_pos.mpr xp) _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) _)

private theorem keep {n l x u k : ℕ} {g d z : ℝ} (lp : 0 < l) (kp : 0 < k)
    (gz : good g z) (prec : z*((k:ℝ)+1)^2 < d*(k:ℝ)^2)
    (lx : l ≤ x) (xu : x ≤ u) (width : k*u ≤ (k+1)*l) (h : ok g d n x) :
    ok g d n l ∨ ok g d n u := by
  by_cases low : ratio n l < d
  · exact Or.inl ⟨low,rise h.2 (anti lp lx)⟩
  right
  refine ⟨(anti (lp.trans_le lx) xu).trans_lt h.1,rise gz ?_⟩
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr lp
  have upos : (0:ℝ) < u := Nat.cast_pos.mpr (lp.trans_le (lx.trans xu))
  have kpos : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have e : (k:ℝ)*u ≤ ((k:ℝ)+1)*l := by exact_mod_cast width
  have e' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg kpos.le upos.le) e 2)
    (show 0 ≤ z from le_trans zero_le_one gz.1.le)
  have dn := (le_div_iff₀ (pow_pos lpos 2)).mp (le_of_not_gt low)
  apply (le_div_iff₀ (pow_pos upos 2)).mpr
  apply le_of_mul_le_mul_left _ (pow_pos kpos 2)
  linarith only [e',mul_le_mul_of_nonneg_right dn (sq_nonneg (k:ℝ)),
    mul_lt_mul_of_pos_right prec (pow_pos lpos 2)]

private theorem capture {g d z : ℝ} {k n : Nat} (_hn : 0 < n) (hk : 0 < k)
    (gz : good g z) (prec : z*((k:ℝ)+1)^2 < d*(k:ℝ)^2)
    (ps : List Nat) (hp : ∀ p ∈ ps, Nat.Prime p)
    (x t : Nat) (hd : x ∣ ps.prod) (hx : ok g d n (x*t)) :
    ∃ c ∈ table k ps, ok g d n (c*t) := by
  induction ps generalizing x t with
  | nil =>
    rw [List.prod_nil,Nat.dvd_one] at hd
    exact ⟨1,by simp [table],by simpa [hd] using hx⟩
  | cons p ps ih =>
    have hp' := hp p (by simp)
    have hs : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp'.two_le
    rw [List.prod_cons] at hd
    let xs : List ℕ := table k ps ++ (table k ps).map (p * ·)
    have step : ∃ c ∈ xs, c ∣ p*ps.prod ∧ ok g d n (c*t) := by
      obtain ⟨y,hy⟩ := hd
      rcases hp'.dvd_mul.mp (show p ∣ x*y from ⟨ps.prod,hy.symm⟩) with h | h
      · obtain ⟨z,rfl⟩ := h
        rw [Nat.mul_assoc] at hy hx
        have hz : z ∣ ps.prod := ⟨y,Nat.eq_of_mul_eq_mul_left hp0 hy⟩
        rw [Nat.mul_left_comm] at hx
        obtain ⟨d,hd',ho⟩ := ih hs z (p*t) hz hx
        exact ⟨p*d,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,hd',rfl⟩)),
          Nat.mul_dvd_mul_left p (valid hd'),by rw [Nat.mul_assoc,Nat.mul_left_comm]; exact ho⟩
      · obtain ⟨z,rfl⟩ := h
        rw [Nat.mul_left_comm x] at hy
        have hz : x ∣ ps.prod := ⟨z,Nat.eq_of_mul_eq_mul_left hp0 hy⟩
        obtain ⟨d,hd',ho⟩ := ih hs x t hz hx
        exact ⟨d,List.mem_append.mpr (.inl hd'),Nat.dvd_mul_left_of_dvd (valid hd') _,ho⟩
    obtain ⟨d,hd',hdv,ho⟩ := step
    have hn' := Nat.mul_pos hp0 (positive hs)
    obtain ⟨l,hl,u,hu,hld,hdu,hw⟩ :=
      cover hk hd' (Nat.pos_of_dvd_of_pos hdv hn') (Nat.le_of_dvd hn' hdv)
    have hw' := Nat.mul_le_mul_right t hw
    rw [Nat.mul_assoc,Nat.mul_assoc] at hw'
    rw [table]
    have lp : 0 < l*t := by
      by_contra hn'
      have hzero : l*t = 0 := by omega
      have hh := Nat.mul_le_mul_right t hw
      rw [Nat.mul_assoc,Nat.mul_assoc,hzero,Nat.mul_zero] at hh
      have hut : u*t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left hh hk)
      have hdut := Nat.mul_le_mul_right t hdu
      have hdt : d*t = 0 := by omega
      have bad := ho.2.1
      simp [ratio,hdt] at bad
      linarith
    rcases keep lp hk gz prec (Nat.mul_le_mul_right t hld) (Nat.mul_le_mul_right t hdu) hw' ho with h | h
    · exact ⟨l,hl,h⟩
    · exact ⟨u,hu,h⟩


private theorem precision (g d : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ((∃ z, good g z ∧ z < d) →
      ∃ z, good g z ∧ z*((k:ℝ)+1)^2 < d*(k:ℝ)^2) := by
  by_cases h : ∃ z, good g z ∧ z < d
  · obtain ⟨z,hz,zd⟩ := h
    obtain ⟨k,hk⟩ := exists_nat_gt (3*z/(d-z))
    have zp := hz.1
    have e := (div_lt_iff₀ (sub_pos.mpr zd)).mp hk
    have kp : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
    refine ⟨k,kp,fun _ => ⟨z,hz,?_⟩⟩
    linarith only [mul_lt_mul_of_pos_right e (Nat.cast_pos.mpr kp : (0:ℝ) < k),
      mul_le_mul_of_nonneg_left k1 (show 0 ≤ z by linarith)]
  · exact ⟨1,by decide,fun e => False.elim (h e)⟩

private theorem separate {u v : ℝ} (hu : 2 < u) (uv : u < v) :
    ∃ n : ℕ, ¬ pi3 2 u n ∧ pi3 2 v n := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (u*v/(v-u))
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes k
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr prime.pos
  have big := (div_lt_iff₀ (sub_pos.mpr uv)).mp (hk.trans_le (Nat.cast_le.mpr hp))
  let m := ⌊(p:ℝ)/v⌋₊+1
  have mp : 0 < m := Nat.succ_pos _
  have mr : (0:ℝ) < m := Nat.cast_pos.mpr mp
  have upper : (p:ℝ) < v*m := by
    rw [mul_comm]
    apply (div_lt_iff₀ vp).mp
    simpa [m] using Nat.lt_floor_add_one ((p:ℝ)/v)
  have lower : u*m < (p:ℝ) := by
    have e := (le_div_iff₀ vp).mp (Nat.floor_le (div_nonneg pp.le vp.le))
    apply lt_of_mul_lt_mul_right _ vp.le
    dsimp [m]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [big,mul_le_mul_of_nonneg_left e up.le]
  have twice : 2*(m:ℝ) < p := (mul_lt_mul_of_pos_right hu mr).trans lower
  have pm : m < p := Nat.cast_lt.mp (show (m:ℝ) < p by linarith)
  refine ⟨m*p,?_,m,p,rfl,pm,upper,?_⟩
  · rintro ⟨x,y,eq,xy,hh,_⟩
    have pd : p ∣ x*y := eq.symm ▸ Nat.dvd_mul_left _ _
    have py : p ≤ y := by
      rcases prime.dvd_mul.mp pd with h|h
      · have xp : x ≠ 0 := by
          intro he
          rw [he,zero_mul] at eq
          exact (Nat.mul_pos mp prime.pos).ne eq
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero xp) h).trans xy.le
      · exact Nat.le_of_dvd (by omega) h
    have xm : x ≤ m := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left x py).trans eq.le) prime.pos
    exact (not_lt_of_ge ((Nat.cast_le.mpr py : (p:ℝ) ≤ y))) (hh.trans_le
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr xm) up.le).trans lower.le))
  · nlinarith only [mul_pos (sub_pos.mpr twice) mr, sq_nonneg ((p:ℝ)-2*m),sq_nonneg (m:ℝ),
      sq_pos_of_pos mr]

private theorem avoid (f : ℕ → ℕ → Prop) :
    ∃ d : ℝ, 2 < d ∧ d < 3 ∧ ∀ i, pi3 2 d ≠ f i := by
  classical
  let step (i : ℕ) (ab : ℝ × ℝ) :=
    let a := ab.1
    let b := ab.2
    if ∃ t : ℝ, a ≤ t ∧ t ≤ (2*a+b)/3 ∧ pi3 2 t = f i
    then ((a+2*b)/3,b)
    else (a,(2*a+b)/3)
  let s := Nat.rec (motive:=fun _ => ℝ × ℝ) (9/4,11/4) step
  have rule (i : ℕ) : s (i+1) = step i (s i) := rfl
  have bounds (i : ℕ) : 2 < (s i).1 ∧ (s i).1 < (s i).2 ∧ (s i).2 < 3 := by
    induction i with
    | zero => change (2:ℝ) < 9/4 ∧ (9:ℝ)/4 < 11/4 ∧ (11:ℝ)/4 < 3; norm_num
    | succ i ih =>
      rw [rule]
      unfold step
      dsimp only
      split <;> dsimp only <;> refine ⟨?_,?_,?_⟩ <;> linarith
  have nest (i : ℕ) : (s i).1 ≤ (s (i+1)).1 ∧ (s (i+1)).2 ≤ (s i).2 := by
    have := bounds i
    rw [rule]
    unfold step
    dsimp only
    split <;> dsimp only <;> constructor <;> linarith
  have l := monotone_nat_of_le_succ (f:=fun i => (s i).1) (fun i => (nest i).1)
  have r := antitone_nat_of_succ_le (f:=fun i => (s i).2) (fun i => (nest i).2)
  have all (i j : ℕ) : (s i).1 ≤ (s j).2 := by
    rcases le_total i j with h|h
    · exact (l h).trans (bounds j).2.1.le
    · exact (bounds i).2.1.le.trans (r h)
  let S := Set.range fun i => (s i).1
  have hi (i : ℕ) : sSup S ≤ (s i).2 := csSup_le ⟨_,0,rfl⟩ (by
    rintro _ ⟨j,rfl⟩
    exact all j i)
  have lo (i : ℕ) : (s i).1 ≤ sSup S := le_csSup (s:=S) ⟨(s i).2,by
    rintro _ ⟨j,rfl⟩
    exact all j i⟩ ⟨i,rfl⟩
  refine ⟨sSup S,(bounds 0).1.trans_le (lo 0),(hi 0).trans_lt (bounds 0).2.2,?_⟩
  intro i e
  have h := lo (i+1)
  have g := hi (i+1)
  have a := bounds i
  rw [rule] at h g
  unfold step at h g
  dsimp only at h g
  split at h
  next b =>
    obtain ⟨t,t1,t2,eq⟩ := b
    change ((s i).1+2*(s i).2)/3 ≤ sSup S at h
    obtain ⟨n,hn,hp⟩ := separate (a.1.trans_le t1) (show t < sSup S by linarith)
    rw [eq] at hn
    rw [e] at hp
    exact hn hp
  next b =>
    rw [if_neg b] at g
    exact b ⟨_,lo i,g,e⟩

end OMA.S_mo_301492
open OMA.S_mo_301492

theorem OMA.solution : type_of% @OMA.S_mo_301492.main := by
  refine ⟨?_,fun _ _ h e _ => separate h e,avoid⟩
  intro g d _ _
  obtain ⟨k,hk,margin⟩ := precision g d
  refine ⟨k,hk,?_⟩
  intro ps hp
  have hn := positive hp
  refine ⟨?_,fun _ h => valid h,?_⟩
  · cases ps with
    | nil =>
      simp only [table,List.length_cons,List.length_nil,List.prod_nil]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.mul_pos (by decide) hk) (by decide))
    | cons p ps =>
      rw [table,List.prod_cons]
      exact trim_size _ _ _
  constructor
  · rintro ⟨x,y,he,hw⟩
    have hv := (test hn he).mp hw
    obtain ⟨z,gz,prec⟩ := margin ⟨_,hv.2,hv.1⟩
    obtain ⟨c,hc,ho⟩ := capture hn hk gz prec ps hp x 1 ⟨y,he.symm⟩ (by simpa using hv)
    exact ⟨c,hc,(test hn (Nat.mul_div_cancel' (valid hc))).mpr (by simpa using ho)⟩
  · rintro ⟨x,hx,hh⟩
    exact ⟨x,_,Nat.mul_div_cancel' (valid hx),hh⟩
