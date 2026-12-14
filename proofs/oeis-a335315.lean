import OMAStatements.S_oeis_a335315

namespace OMA.A335315Proof
open OMA.S_oeis_a335315

abbrev ds := digitSum
abbrev dl (x : ℕ) := (Nat.digits 10 x).length

def edge (x y : ℕ) := (ds x + ds y) ∣ cat x y

lemma concat_eq (x y : ℕ) : cat x y = y + 10 ^ dl y * x := by
  unfold cat
  ac_rfl

lemma list_bound (l : List ℕ) (hl : ∀ x ∈ l, x < 10) : l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (by grind)
    have ha : a < 10 := hl a (by simp)
    simp only [List.sum_cons, List.length_cons]
    omega

lemma ds_bound (x : ℕ) : ds x ≤ 9 * dl x := list_bound _ (fun a ha => Nat.digits_lt_base (by decide) ha)

lemma ds_mod (x : ℕ) : x ≡ ds x [MOD 9] := Nat.modEq_digits_sum 9 10 (by decide) x

lemma ds_pos {x : ℕ} (hx : 0 < x) : 0 < ds x := by
  by_contra! h
  have hs : (Nat.digits 10 x).sum = 0 := Nat.eq_zero_of_le_zero h
  have hz : ∀ a ∈ Nat.digits 10 x, a = 0 := List.sum_eq_zero_iff.mp hs
  have hv := Nat.getLast_digit_ne_zero 10 hx.ne'
  exact hv (hz _ (List.getLast_mem _))

lemma pad_value (n j : ℕ) : Nat.ofDigits 10 (Nat.digitsAppend 10 j n) = n := by
  simp [Nat.digitsAppend, Nat.ofDigits_append, Nat.ofDigits_digits]

lemma pad_length {n j : ℕ} (h : n < 10 ^ j) : (Nat.digitsAppend 10 j n).length = j := by
  have hh := (Nat.digits_length_le_iff (by decide) n).mpr h
  simp [Nat.digitsAppend, Nat.add_sub_of_le hh]

lemma pad_bound {n j a : ℕ} (ha : a ∈ Nat.digitsAppend 10 j n) : a < 10 := by
  simp only [Nat.digitsAppend, List.mem_append, List.mem_replicate] at ha
  rcases ha with h | ⟨_, rfl⟩
  · exact Nat.digits_lt_base (by decide) h
  · decide

lemma sum_value {l : List ℕ} (hl : ∀ a ∈ l, a < 10) : ds (Nat.ofDigits 10 l) = l.sum :=
  Nat.sum_digits_ofDigits_eq_sum (by decide) ⟨rfl, hl⟩

lemma pad_sum (n j : ℕ) : (Nat.digitsAppend 10 j n).sum = ds n := by
  rw [← sum_value (fun _ h => pad_bound h), pad_value]

lemma complement (l : List ℕ) (hl : ∀ a ∈ l, a < 10) :
    Nat.ofDigits 10 l + Nat.ofDigits 10 (l.map (fun a => 9-a)) + 1 = 10 ^ l.length ∧
    l.sum + (l.map (fun a => 9-a)).sum = 9*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 10 := hl a (by simp)
    have ht : ∀ b ∈ l, b < 10 := fun b hb => hl b (by simp [hb])
    obtain ⟨hv, hs⟩ := ih ht
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ, List.sum_cons]
    constructor <;> omega

lemma nine_block {M i : ℕ} (hM : 0 < M) (hl : M < 10^i) :
    let W := M*(10^i-1)
    W < 10^(2*i) ∧ ds W = 9*i := by
  let P : ℕ := 10^i
  have hP : 0 < P := by dsimp [P]; positivity
  let l := Nat.digitsAppend 10 i (M-1)
  have hr : M-1 < 10^i := by omega
  have hl' : l.length = i := pad_length hr
  have hv' : Nat.ofDigits 10 l = M-1 := pad_value _ _
  let c := l.map (fun a => 9-a)
  have hc : ∀ a ∈ c, a < 10 := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    omega
  have lc : c.length = i := by simp [c, hl']
  obtain ⟨hv, hs⟩ := complement l (fun _ ha => pad_bound ha)
  change Nat.ofDigits 10 l + Nat.ofDigits 10 c + 1 = 10^l.length at hv
  change l.sum + c.sum = 9*l.length at hs
  rw [hv', hl'] at hv
  rw [hl'] at hs
  have he : Nat.ofDigits 10 (c ++ l) = M*(P-1) := by
    rw [Nat.ofDigits_append, lc, hv']
    change Nat.ofDigits 10 c + P * (M-1) = M*(P-1)
    change M - 1 + Nat.ofDigits 10 c + 1 = P at hv
    have hm : M-1+1 = M := by omega
    have hp : P-1+1 = P := by omega
    nlinarith
  change M*(P-1) < 10^(2*i) ∧ ds (M*(P-1)) = 9*i
  have hc' : ∀ a ∈ c ++ l, a < 10 := fun a ha =>
    (List.mem_append.mp ha).elim (hc a) (fun h => pad_bound h)
  rw [← he, sum_value hc', List.sum_append, add_comm c.sum, hs]
  refine ⟨?_, rfl⟩
  have hh := Nat.ofDigits_lt_base_pow_length (b := 10) (l := c ++ l) (by decide) hc'
  simpa [List.length_append, lc, hl', two_mul] using hh

lemma outgoing (x B : ℕ) : ∃ y > B, edge x y := by
  let j := ds x + 1
  let t := 10^j - ds x
  have ht0 : 0 < t := by
    have h := Nat.lt_pow_self (a := 10) (n := j) (by decide)
    dsimp [t, j] at *
    omega
  let l := List.replicate (j+B+1) 0 ++ List.replicate t 1
  let y : ℕ := Nat.ofDigits 10 l
  have hsum : ds y = t := by
    rw [sum_value (by simp [l])]
    simp [l]
  have hy : y = 10^(j+B+1) * Nat.ofDigits 10 (List.replicate t 1) := by
    simp [y, l, Nat.ofDigits_append]
  have htail : 0 < Nat.ofDigits 10 (List.replicate t 1) := by
    cases ht : t with
    | zero => omega
    | succ k => simp [List.replicate_succ, Nat.ofDigits_cons]
  have hpow : B < 10^(j+B+1) := by
    have h := Nat.lt_pow_self (a := 10) (n := j+B+1) (by decide)
    omega
  have hyB : B < y := by
    rw [hy]
    exact hpow.trans_le (Nat.le_mul_of_pos_right _ htail)
  have hD : 10^j ∣ y := by
    rw [hy]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 (by omega)) _
  have hdl : j ≤ dl y := by
    by_contra! h
    have hlt : y < 10^dl y := Nat.lt_base_pow_length_digits (by decide)
    have hle : 10^j ≤ y := Nat.le_of_dvd (by omega) hD
    have hp : 10^dl y ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨y, hyB, ?_⟩
  unfold edge
  rw [concat_eq, hsum, show ds x + t = 10^j by dsimp [t]; omega]
  exact dvd_add hD (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 hdl) _)

lemma pack {M j t r : ℕ} (B : ℕ) (hM : 0 < M) (hMj : M < 10^j)
    (ht : 18*j+1 ≤ t) (hr : r < M) (hs : ds r + 1 ≡ t [MOD 9]) :
    ∃ y > B, dl y = j+2*t+B+1 ∧ ds y = t ∧ y ≡ r + 10^(j+2*t+B) [MOD M] := by
  have hrj := hr.trans hMj
  have hds := (ds_bound r).trans (Nat.mul_le_mul_left 9 ((Nat.digits_length_le_iff (by decide) r).mpr hrj))
  let i := (t - (ds r+1))/9
  have hi : 9*i + (ds r+1) = t := by
    unfold Nat.ModEq at hs
    dsimp [i]
    omega
  have hij : j ≤ i := by omega
  have hi' : i ≤ t := by omega
  let W := M*(10^i-1)
  obtain ⟨hW, hdsW⟩ := nine_block hM (hMj.trans_le (Nat.pow_le_pow_right (by decide) hij))
  have hWt : W < 10^(2*t) := hW.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let l := (Nat.digitsAppend 10 j r ++ Nat.digitsAppend 10 (2*t) W ++ List.replicate B 0) ++ [1]
  let y := Nat.ofDigits 10 l
  have hbound : ∀ a ∈ l, a < 10 := by
    intro a ha
    simp only [l, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with ((h | h) | ⟨_, rfl⟩) | rfl
    · exact pad_bound h
    · exact pad_bound h
    · decide
    · decide
  have hd : Nat.digits 10 y = l := by
    apply Nat.digits_ofDigits 10 (by decide) l hbound
    intro h
    simp [l]
  have he : y = r + 10^j*W + 10^(j+2*t+B) := by
    simp [y, l, Nat.ofDigits_append, pad_length hrj, pad_length hWt, pad_value, add_assoc]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · have h := Nat.lt_pow_self (a := 10) (n := j+2*t+B) (by decide)
    omega
  · simp [dl, hd, l, pad_length hrj, pad_length hWt, add_assoc]
  · have hw : ds W = 9*i := hdsW
    simp only [digitSum] at hw
    simpa [digitSum, hd, l, pad_sum, hw, add_assoc, add_left_comm, add_comm] using hi
  · have hh : 10^j*W ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    simpa [he] using (hh.add_left r).add_right (10^(j+2*t+B))

lemma bridge {x k q t j B : ℕ} (hq : q.Prime) (h10 : 10 < q) (hqt : ds k + t = q)
    (hcop : q.Coprime (ds x+t)) (hj : 9*(ds x+t)*q < 10^j) (ht : 18*j+1 ≤ t) :
    ∃ y > B, dl y = j+2*t+B+1 ∧ ds y = t ∧ edge x y ∧ edge y k := by
  let p := ds x+t
  let M := 9*p*q
  let L := j+2*t+B+1
  let C : ℕ := 10^(j+2*t+B)
  let D : ℕ := 10^L*x
  let V : ℕ := 10^dl k
  have hp : 0 < p := by dsimp [p]; omega
  have h9p : 0 < 9*p := by positivity
  have hM : 0 < M := by dsimp [M]; exact Nat.mul_pos h9p hq.pos
  have hc : (9*p).Coprime q := (show q.Coprime (9*p) from (hq.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)).mul_right hcop).symm
  letI : NeZero (9*p) := ⟨h9p.ne'⟩
  letI : Fact q.Prime := ⟨hq⟩
  let u : ZMod (9*p) := (p : ZMod (9*p)) - (D : ZMod (9*p)) - (C : ZMod (9*p))
  let v : ZMod q := -(k : ZMod q) / (V : ZMod q) - (C : ZMod q)
  let z := Nat.chineseRemainder hc u.val v.val
  let r : ℕ := z.val
  have hr : r < M := Nat.chineseRemainder_lt_mul hc _ _ h9p.ne' hq.ne_zero
  have hu : (r : ZMod (9*p)) = u := by
    rw [(ZMod.natCast_eq_natCast_iff r u.val (9*p)).mpr z.property.1, ZMod.natCast_zmod_val]
  have hv : (r : ZMod q) = v := by
    rw [(ZMod.natCast_eq_natCast_iff r v.val q).mpr z.property.2, ZMod.natCast_zmod_val]
  have hleft : r+C+D ≡ p [MOD 9*p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [hu]
    dsimp [u]
    ring
  have hV : (V : ZMod q) ≠ 0 := by
    dsimp [V]
    push_cast
    refine pow_ne_zero _ ?_
    intro he
    have e : ((10 : ℕ) : ZMod q) = 0 := he
    have hh := Nat.le_of_dvd (by decide : 0 < 10) ((ZMod.natCast_eq_zero_iff 10 q).mp e)
    omega
  have hright : k+V*(r+C) ≡ 0 [MOD q] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hv]
    dsimp only [v]
    field_simp
    ring
  have h10mod : 10 ≡ 1 [MOD 9] := by decide
  have hC : C ≡ 1 [MOD 9] := by simpa [C] using h10mod.pow (j+2*t+B)
  have hD : D ≡ ds x [MOD 9] := by simpa [D] using (h10mod.pow L).mul (ds_mod x)
  have hs : ds r+1 ≡ t [MOD 9] := by
    have hcon := (hleft.of_dvd (dvd_mul_right 9 p)).symm.trans (((ds_mod r).add hC).add hD)
    apply Nat.ModEq.add_right_cancel' (ds x)
    simpa [p, add_comm (ds x) t] using hcon.symm
  obtain ⟨y, hy, hyL, hyt, hym⟩ := pack B hM hj ht hr hs
  refine ⟨y, hy, hyL, hyt, ?_, ?_⟩
  · unfold edge
    rw [concat_eq, hyL, hyt, ← show p = ds x+t from rfl]
    change p ∣ y+D
    apply Nat.modEq_zero_iff_dvd.mp
    have hh := (hym.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left p 9) q)).add_right D
    exact hh.trans ((hleft.of_dvd (dvd_mul_left p 9)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
  · unfold edge
    rw [concat_eq, hyt, add_comm t, hqt]
    change q ∣ k+V*y
    exact Nat.modEq_zero_iff_dvd.mp (((hym.of_dvd (dvd_mul_left q (9*p))).mul_left V).add_left k |>.trans hright)

lemma scale (n : ℕ) (hn : 5 ≤ n) : 10000*(n+1) ≤ 10^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 5 ≤ n
    · rw [pow_succ]
      have := ih h
      omega
    · have : n = 4 := by omega
      subst n
      decide

lemma good_prime (d r : ℕ) (hr : 0 < r) (hd : 0 < d) (hds : d < r*r) :
    ∃ q, q.Prime ∧ r < q ∧ q ≤ 4*r ∧ ¬q ∣ d := by
  obtain ⟨p, hp, hpr, hp2⟩ := Nat.bertrand r hr.ne'
  obtain ⟨q, hq, hqr, hq4⟩ := Nat.bertrand (2*r) (by omega)
  by_cases h : p ∣ d
  · refine ⟨q, hq, by omega, by omega, ?_⟩
    intro h'
    have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun hh => by
      rcases (Nat.dvd_prime hq).mp hh with h1 | h2
      · exact hp.ne_one h1
      · omega)
    have hprod := Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd h h')
    have hr' : r*r ≤ p*q := Nat.mul_le_mul (by omega) (by omega)
    omega
  · exact ⟨p, hp, hpr, by omega, h⟩

lemma at_scale (x k B n : ℕ) (hn : 5 ≤ n) (hh : ds k ≤ n) (hx : ds x < (10^n)*(10^n))
    (hne : ds x ≠ ds k) :
    ∃ y > B, dl y ≤ 3*n+4+8*10^n+B+1 ∧ n < ds y ∧ edge x y ∧ edge y k := by
  let s := ds x
  let h := ds k
  let r : ℕ := 10^n
  let j := 3*n+4
  let d := max s h - min s h
  have hr := scale n hn
  change 10000*(n+1) ≤ r at hr
  have hsq : r ≤ r*r := Nat.le_mul_of_pos_right _ (by omega)
  have hh' : h < r*r := by omega
  have hd : 0 < d ∧ d < r*r := by
    dsimp only [d]
    rcases le_total s h with hsh | hhs
    · rw [max_eq_right hsh, min_eq_left hsh]
      omega
    · rw [max_eq_left hhs, min_eq_right hhs]
      change s < r*r at hx
      omega
  obtain ⟨q, hq, hqr, hq4, hqd⟩ := good_prime d r (by omega) hd.1 hd.2
  let t := q-h
  have hqt : h+t = q := by dsimp only [t]; omega
  have hcop : q.Coprime (s+t) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hdvd
    apply hqd
    rcases le_total s h with hsh | hhs
    · have hv : d = q-(s+t) := by simp only [d, max_eq_right hsh, min_eq_left hsh]; omega
      rw [hv]
      exact Nat.dvd_sub (dvd_refl q) hdvd
    · have hv : d = s+t-q := by simp only [d, max_eq_left hhs, min_eq_right hhs]; omega
      rw [hv]
      exact Nat.dvd_sub hdvd (dvd_refl q)
  have ht : 18*j+1 ≤ t := by dsimp only [j, t]; omega
  have hp : s+t ≤ 2*(r*r) := by
    change s < r*r at hx
    have hmul : 4*r ≤ r*r := Nat.mul_le_mul_right _ (by omega)
    omega
  have hj : 9*(s+t)*q < 10^j := by
    have hb : 9*(s+t)*q ≤ (9*(2*(r*r)))*(4*r) := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hp) hq4
    have hv : (9*(2*(r*r)))*(4*r) = 72*r^3 := by ring
    have he : (10:ℕ)^j = 10000*r^3 := by
      dsimp only [j,r]
      rw [pow_add, mul_comm 3 n, pow_mul]
      ring
    have hpos : 0 < r^3 := by dsimp [r]; positivity
    omega
  obtain ⟨y, hy, hL, hs, hxy, hyk⟩ := bridge (x := x) (k := k) (B := B) hq (by omega) hqt hcop hj ht
  refine ⟨y, hy, ?_, ?_, hxy, hyk⟩
  · change dl y ≤ 3*n+4+8*r+B+1
    dsimp only [j] at hL
    omega
  · omega

lemma scale_drop (s n B : ℕ) (hn : 5 ≤ n) (hB : B ≤ n)
    (hs : (10:ℕ)^(n-1) * 10^(n-1) ≤ s) :
    9*(3*n+4+8*10^n+B+1) < s := by
  let r : ℕ := 10^n
  have hr : 10000*(n+1) ≤ r := scale n hn
  have he : r = 10^(n-1)*10 := by
    dsimp only [r]
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hsq : r*r ≤ 100*s := calc
    r*r = 100*(10^(n-1)*10^(n-1)) := by rw [he]; ring
    _ ≤ 100*s := Nat.mul_le_mul_left _ hs
  have hmul : 10000*r ≤ r*r := Nat.mul_le_mul_right r (by omega)
  change 9*(3*n+4+8*r+B+1) < s
  omega

noncomputable abbrev f (n : ℕ) := (terms n).getLastD 0

def options (n : ℕ) : Set ℕ := {y | 0 < y ∧ y ∉ terms n ∧ edge (f n) y}

lemma last_append (l : List ℕ) (y : ℕ) : (l ++ [y]).getLastD 0 = y :=
  List.getLastD_concat

lemma rec_f (n : ℕ) : f (n+1) = sInf (options n) := by
  change (terms n ++ [next (terms n)]).getLastD 0 = _
  rw [last_append]
  rfl

lemma terms_len (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma getD_f (n : ℕ) : (terms n).getD n 0 = f n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (terms n ++ [next (terms n)]).getD (n+1) 0 = (terms n ++ [next (terms n)]).getLastD 0
    rw [last_append, List.getD_append_right _ _ _ _ (by rw [terms_len]), terms_len]
    simp

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = f (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    change (terms n ++ [next (terms n)]).getD (n+1-1) 0 = _
    rw [Nat.add_sub_cancel, List.getD_append _ _ _ _ (by rw [terms_len]; omega), getD_f]

lemma mem_used (n y : ℕ) : y ∈ terms n ↔ ∃ j ≤ n, f j = y := by
  induction n with
  | zero => simp [f, terms, eq_comm]
  | succ n ih =>
    rw [terms, List.mem_append, ih]
    have hf : f (n+1) = next (terms n) := last_append _ _
    simp only [List.mem_singleton, ← hf]
    constructor
    · rintro (⟨j, hj, he⟩ | h)
      · exact ⟨j, by omega, he⟩
      · exact ⟨n+1, le_rfl, h.symm⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j = n+1
      · exact Or.inr (h ▸ he.symm)
      · exact Or.inl ⟨j, by omega, he⟩

lemma option_nonempty (n : ℕ) : (options n).Nonempty := by
  classical
  let B := (terms n).toFinset.sup id
  obtain ⟨y, hy, he⟩ := outgoing (f n) B
  refine ⟨y, Nat.zero_lt_of_lt hy, ?_, he⟩
  intro h
  have hh : y ≤ B := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
  omega

lemma step (n : ℕ) : f (n+1) ∈ options n := by
  rw [rec_f]
  exact Nat.sInf_mem (option_nonempty n)

lemma f_pos (n : ℕ) : 0 < f n := by
  cases n with
  | zero => change 0 < 1; decide
  | succ n => exact (step n).1

lemma f_inj : Function.Injective f := by
  have aux : ∀ {i j : ℕ}, i < j → f i ≠ f j := by
    intro i j hij eq
    cases j with
    | zero => omega
    | succ j =>
      exact (step j).2.1 ((mem_used j _).mpr ⟨i, by omega, eq⟩)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (aux h he).elim
  · exact h
  · exact (aux h he.symm).elim

lemma eventually_large (B : ℕ) : ∃ N, ∀ n ≥ N, B < f n := by
  classical
  induction B with
  | zero => exact ⟨0, fun n _ => f_pos n⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, f j = B+1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max N (j+1), fun n hn => ?_⟩
      have h1 := hN n ((le_max_left _ _).trans hn)
      have h2 := (le_max_right N (j+1)).trans hn
      have h3 : f n ≠ B+1 := fun h => by have := f_inj (h.trans hj.symm); omega
      omega
    · exact ⟨N, fun n hn => by have := hN n hn; have h' : f n ≠ B+1 := fun e => h ⟨n,e⟩; omega⟩

def missed (k : ℕ) := ∀ n, f n ≠ k

lemma le_option {n y : ℕ} (hy : 0 < y) (hm : missed y) (he : edge (f n) y) : f (n+1) ≤ y := by
  rw [rec_f]
  apply Nat.sInf_le (s := options n)
  exact ⟨hy, fun h => by obtain ⟨j, _, hj⟩ := (mem_used n y).mp h; exact hm j hj, he⟩

lemma miss_preds {k : ℕ} (hk : 0 < k) (hm : missed k) :
    ∃ B, ∀ y > B, edge y k → missed y := by
  obtain ⟨N, hN⟩ := eventually_large k
  refine ⟨(Finset.range N).sup f, fun y hy he n eq => ?_⟩
  have hn : N ≤ n := by
    by_contra! contra
    have hb := Finset.le_sup (f := f) (Finset.mem_range.mpr contra)
    omega
  have hsmall := le_option (n := n) hk hm (by simpa only [eq] using he)
  have hlarge := hN (n+1) (by omega)
  omega

lemma omitted_sum (s k : ℕ) (hk : 0 < k) (hm : missed k) (hs : s ≠ ds k) :
    ∃ N, ∀ n ≥ N, ds (f n) ≠ s := by
  obtain ⟨B, hB⟩ := miss_preds hk hm
  let d := s + ds k + 5
  let L := 3*d+4+8*10^d+B+1
  obtain ⟨N, hN⟩ := eventually_large (10^L)
  refine ⟨N, fun n hn he => ?_⟩
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hle := scale d hd
  have hr : 10^d ≤ (10:ℕ)^d * 10^d := Nat.le_mul_of_pos_right _ (by positivity)
  have hsmall : ds (f n) < (10^d)*(10^d) := by dsimp [d] at *; omega
  obtain ⟨y, hy, hL, _, hxy, hyk⟩ := at_scale (f n) k B d hd (by dsimp [d]; omega) hsmall (by simpa only [he] using hs)
  have hf := le_option (Nat.zero_lt_of_lt hy) (hB y hy hyk) hxy
  have hylt : y < 10^dl y := Nat.lt_base_pow_length_digits (by decide)
  have hpow : (10:ℕ)^dl y ≤ 10^L := Nat.pow_le_pow_right (by decide) hL
  have hlarge := hN (n+1) (by omega)
  omega

lemma second_missed (k : ℕ) (hk : 0 < k) (hm : missed k) :
    ∃ k' > 0, ds k < ds k' ∧ missed k' := by
  obtain ⟨B, hB⟩ := miss_preds hk hm
  let d := ds k + 5
  have h0 : ds 0 = 0 := rfl
  obtain ⟨y, hy, _, hs, _, hxy⟩ := at_scale 0 k B d (by dsimp [d]; omega) (by dsimp [d]; omega)
    (by rw [h0]; positivity) (by rw [h0]; exact (ds_pos hk).ne)
  exact ⟨y, Nat.zero_lt_of_lt hy, by dsimp [d] at hs; omega, hB y hy hxy⟩

lemma eventually_sum (h : ∀ s, ∃ N, ∀ n ≥ N, ds (f n) ≠ s) (C : ℕ) :
    ∃ N, ∀ n ≥ N, C < ds (f n) := by
  induction C with
  | zero => obtain ⟨N, hN⟩ := h 0; exact ⟨N, fun n hn => Nat.pos_of_ne_zero (hN n hn)⟩
  | succ c ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (c+1)
    refine ⟨max N M, fun n hn => ?_⟩
    have h1 := hN n ((le_max_left _ _).trans hn)
    have h2 := hM n ((le_max_right _ _).trans hn)
    omega

lemma f_hits {k : ℕ} (hk : 0 < k) : ∃ n, f n = k := by
  classical
  by_contra hm
  have hk0 : missed k := fun n h => hm ⟨n,h⟩
  obtain ⟨k', hk', hkk', hm'⟩ := second_missed k hk hk0
  have hall : ∀ s, ∃ N, ∀ n ≥ N, ds (f n) ≠ s := by
    intro s
    by_cases hs : s = ds k
    · exact omitted_sum s k' hk' hm' (by omega)
    · exact omitted_sum s k hk hk0 hs
  obtain ⟨B, hB⟩ := miss_preds hk hk0
  let A := 5+ds k+B
  let R (d : ℕ) : ℕ := 10^d * 10^d
  obtain ⟨N, hN⟩ := eventually_sum hall (R A)
  have hdrop : ∀ n ≥ N, ds (f (n+1)) < ds (f n) := by
    intro n hn
    let s := ds (f n)
    have hAs : R A < s := hN n hn
    have hex : ∃ d, s < R d := by
      refine ⟨s+5, ?_⟩
      have h := scale (s+5) (by omega)
      have hp : 0 < (10:ℕ)^(s+5) := by positivity
      have hb := Nat.le_mul_of_pos_right (10^(s+5)) hp
      dsimp only [R]
      omega
    let d := Nat.find hex
    have hd : s < R d := Nat.find_spec hex
    have hAd : A ≤ d := by
      by_contra! h
      have hpow : (10:ℕ)^d ≤ 10^A := Nat.pow_le_pow_right (by decide) h.le
      have hle : R d ≤ R A := Nat.mul_le_mul hpow hpow
      omega
    have hd5 : 5 ≤ d := by dsimp [A] at hAd; omega
    have hprev : R (d-1) ≤ s := by
      by_contra! hv
      exact Nat.find_min hex (show d-1 < Nat.find hex by change d-1 < d; omega) hv
    have hne : s ≠ ds k := by
      have h1 : ds k ≤ A := by dsimp [A]; omega
      have h2 : A < 10^A := Nat.lt_pow_self (by decide)
      have h3 : (10:ℕ)^A ≤ R A := Nat.le_mul_of_pos_right _ (by positivity)
      exact (h1.trans_lt ((h2.trans_le h3).trans hAs)).ne'
    obtain ⟨y, hy, hl, _, hxy, hyk⟩ := at_scale (f n) k B d hd5 (by dsimp [A] at hAd; omega) hd hne
    have hle := le_option (Nat.zero_lt_of_lt hy) (hB y hy hyk) hxy
    have hlen := (Nat.le_length_digits_le 10 _ _ hle).trans hl
    have hsum := (ds_bound (f (n+1))).trans (Nat.mul_le_mul_left 9 hlen)
    have hstrict := scale_drop s d B hd5 (by dsimp [A] at hAd; omega) hprev
    exact hsum.trans_lt hstrict
  have hex : ∃ s, ∃ n ≥ N, ds (f n) = s := ⟨ds (f N), N, le_rfl, rfl⟩
  obtain ⟨n, hn, he⟩ := Nat.find_spec hex
  have hmin := Nat.find_min' hex (show ∃ m ≥ N, ds (f m) = ds (f (n+1)) from ⟨n+1, by omega, rfl⟩)
  have ht := hdrop n hn
  omega

lemma composite {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (he : edge x y) :
    ¬Nat.Prime (cat x y) := by
  have hx' : ds x ≤ x := Nat.digit_sum_le 10 x
  have hy' : ds y ≤ y := Nat.digit_sum_le 10 y
  have hx0 := ds_pos hx
  have hy0 := ds_pos hy
  have hb : y < 10^dl y := Nat.lt_base_pow_length_digits (by decide)
  have hh : x < 10^dl y*x := by
    simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < 10^dl y by omega) hx)
  have hlt : ds x + ds y < cat x y := by rw [concat_eq]; omega
  exact Nat.not_prime_of_dvd_of_lt he (by omega) hlt

end OMA.A335315Proof

open OMA.S_oeis_a335315 OMA.A335315Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a335315.main := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn
      change 1 ≤ n at hn
      change 1 ≤ a n
      rw [a_eq n hn]
      exact f_pos (n-1)
    · intro n hn m hm h
      change 1 ≤ n at hn
      change 1 ≤ m at hm
      rw [a_eq n hn, a_eq m hm] at h
      have he := f_inj h
      omega
    · intro k hk
      change 1 ≤ k at hk
      obtain ⟨n, hn⟩ := f_hits hk
      refine ⟨n+1, by change 1 ≤ n+1; omega, ?_⟩
      simpa only [a_eq (n+1) (by omega), Nat.add_sub_cancel] using hn
  · intro n hn
    rw [a_eq n hn, a_eq (n+1) (by omega)]
    rw [show n+1-1 = n-1+1 by omega]
    exact composite (f_pos (n-1)) (f_pos (n-1+1)) (step (n-1)).2.2
