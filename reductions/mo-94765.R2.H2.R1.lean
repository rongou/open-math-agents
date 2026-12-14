import OMAReductions.R_mo_94765_R2

-- Credit: @ordinarybob

namespace OMA.R_mo_94765_R2_H2_R1

open OMA.S_mo_94765

private theorem decimal_step (value : ℕ) : digitSum value = digitSum (value/10)+value%10 := by
  by_cases zero : value=0
  · simp [zero,digitSum]
  · unfold digitSum; rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) zero, List.sum_cons, Nat.add_comm]

private theorem decimal_block (position upper lower : ℕ) (room : lower < 10^position) :
    digitSum (10^position*upper+lower)=digitSum upper+digitSum lower := by
  induction position generalizing lower with
  | zero =>
    have eq : lower=0 := by simpa using room
    simp [eq,digitSum]
  | succ pos recurse =>
    let highBlock := 10^pos*upper
    have bound : lower/10 < 10^pos := by rw [pow_succ] at room; omega
    have split : 10^(pos+1)*upper+lower = 10*highBlock+lower := by dsimp [highBlock]; ring
    rw [split, decimal_step (10*highBlock+lower), show (10*highBlock+lower)/10=highBlock+lower/10 by omega,
      show (10*highBlock+lower)%10=lower%10 by omega, recurse (lower/10) bound, decimal_step lower]; omega

private theorem short_sum {value : ℕ} (bound : value<1000) : digitSum value = value%10+(value/10)%10+value/100 := by
  have small (n : ℕ) (h : n<10) : digitSum n=n := by
    by_cases hz : n=0
    · simp [hz,digitSum]
    · simp [digitSum,Nat.digits_of_lt 10 n hz h]
  have first := decimal_step value
  have second := decimal_step (value/10)
  rw [show value/10/10=value/100 by omega, small (value/100) (by omega)] at second
  omega

private theorem six_digit_sum {value : ℕ} (bound : value<1000000) :
    digitSum value = (value/1000%10+(value/1000/10)%10+value/1000/100) + (value%1000%10+(value%1000/10)%10+value%1000/100) := by
  have low := Nat.mod_lt value (by decide : 0<1000)
  have split := decimal_block 3 (value/1000) (value%1000) low
  rw [show 10^3*(value/1000)+value%1000=value from Nat.div_add_mod value 1000] at split
  rw [split,short_sum (by omega : value/1000<1000),short_sum low]

set_option maxRecDepth 8192 in
private theorem tall_certificate : ∀ gap ∈ Finset.range 3, ∀ u ∈ Finset.Icc 1 9, ∀ v ∈ Finset.Icc 1 9,
    ∀ w ∈ Finset.Icc 1 9, ∀ z ∈ Finset.Icc 1 9, gap ≠ 0 ∨ 100*u+v < 100*w+z →
    ∃ c ∈ Finset.range 6, ∃ t ∈ Finset.Icc 1 9,
      (gap ≠ 0 ∨ 100*c+t < 100*w+z) ∧ t*u+c*v<100 ∧ (gap=0 → t*w+c*z<100) ∧
      digitSum (c*u)+digitSum (t*u+c*v)+digitSum (t*v) ≠
      digitSum (c*w)+(if gap=0 then digitSum (t*w+c*z) else if gap=1 then digitSum (10*(t*w)+c*z) else digitSum (t*w)+digitSum (c*z))+digitSum (t*z) := by
  let score := fun m : ℕ => m%10+(m/10)%10+m/100
  have table : ∀ gap ∈ Finset.range 3, ∀ u ∈ Finset.Icc 1 9, ∀ v ∈ Finset.Icc 1 9,
    ∀ w ∈ Finset.Icc 1 9, ∀ z ∈ Finset.Icc 1 9, gap ≠ 0 ∨ 100*u+v < 100*w+z →
    ∃ c ∈ Finset.range 6, ∃ t ∈ Finset.Icc 1 9,
      (gap ≠ 0 ∨ 100*c+t < 100*w+z) ∧ t*u+c*v<100 ∧ (gap=0 → t*w+c*z<100) ∧
      score (c*u)+score (t*u+c*v)+score (t*v) ≠ score (c*w)+(if gap=0 then score (t*w+c*z) else if gap=1 then score (10*(t*w)+c*z) else score (t*w)+score (c*z))+score (t*z) := by
    unfold score; decide +kernel
  intro gap group u hu v hv w hw z hz order
  obtain ⟨c,hc,t,ht,ok,room,otherRoom,mark⟩ := table gap group u hu v hv w hw z hz order
  refine ⟨c,hc,t,ht,ok,room,otherRoom,?_⟩
  simp only [Finset.mem_Icc, Finset.mem_range] at hu hv hw hz hc ht
  have top {x y : ℕ} (hx : x≤9) (hy : y≤9) : x*y≤81 := Nat.mul_le_mul hx hy
  have list := And.intro (top ht.2 hu.2) (top ht.2 hw.2)
  have cu := top (by omega : c≤9) hu.2
  have cv := top (by omega : c≤9) hv.2
  have cw := top (by omega : c≤9) hw.2
  have cz := top (by omega : c≤9) hz.2
  have tv := top ht.2 hv.2
  have tz := top ht.2 hz.2
  simp only [short_sum (by omega : c*u<1000),short_sum (by omega : t*u+c*v<1000),short_sum (by omega : t*v<1000),
    short_sum (by omega : c*w<1000),short_sum (by omega : t*w+c*z<1000),short_sum (by omega : 10*(t*w)+c*z<1000),
    short_sum (by omega : t*w<1000),short_sum (by omega : c*z<1000),short_sum (by omega : t*z<1000)]
  exact mark

set_option maxRecDepth 8192 in
private theorem short_certificate : ∀ a ∈ Finset.range 100, ∀ w ∈ Finset.Icc 1 9, ∀ z ∈ Finset.Icc 1 9,
    ∀ base ∈ ({10,100,1000}:Finset ℕ), a%10 ≠ 0 → a<base*w+z →
    ∃ n ∈ Finset.Icc 1 51, n<base*w+z ∧ digitSum (n*a) ≠ digitSum (n*(base*w+z)) := by
  let triple := fun m : ℕ => m%10+(m/10)%10+m/100
  let score := fun m : ℕ => triple (m/1000)+triple (m%1000)
  have table : ∀ a ∈ Finset.range 100, ∀ w ∈ Finset.Icc 1 9, ∀ z ∈ Finset.Icc 1 9,
    ∀ base ∈ ({10,100,1000}:Finset ℕ), a%10 ≠ 0 → a<base*w+z →
    ∃ n ∈ Finset.Icc 1 51, n<base*w+z ∧ score (n*a) ≠ score (n*(base*w+z)) := by
    unfold score triple; decide +kernel
  intro a ha w hw z hz base member last order
  obtain ⟨n, hn, small, ne⟩ := table a ha w hw z hz base member last order
  refine ⟨n,hn,small,?_⟩
  simp only [Finset.mem_Icc, Finset.mem_range] at ha hw hz hn
  have baseLargest : base ≤ 1000 := by simp only [Finset.mem_insert,Finset.mem_singleton] at member; omega
  have bound := Nat.mul_le_mul hn.2 (show a≤99 by omega)
  have prod := Nat.mul_le_mul baseLargest hw.2
  have high := Nat.mul_le_mul hn.2 (show base*w+z ≤ 9009 by omega)
  rw [six_digit_sum (by omega : n*a<1000000), six_digit_sum (by omega : n*(base*w+z)<1000000)]; exact ne

private theorem multiply_blocks (pos n high low : ℕ) (room : n*low < 10^pos) :
    digitSum (n*(10^pos*high+low)) = digitSum (n*high)+digitSum (n*low) := by
  rw [show n*(10^pos*high+low) = 10^pos*(n*high)+n*low by ring, decimal_block _ _ _ room]

private theorem small_inputs {a pos w z : ℕ} (small : a<100) (last : a%10≠0) (positive : 0<pos)
    (hw : w ∈ Finset.Icc 1 9) (hz : z ∈ Finset.Icc 1 9) (order : a<10^pos*w+z) :
    ∃ n : ℕ, 0<n ∧ n<10^pos*w+z ∧ digitSum (n*a) ≠ digitSum (n*(10^pos*w+z)) := by
  have zw := Finset.mem_Icc.mp hz
  have ww := Finset.mem_Icc.mp hw
  by_cases short : pos≤2
  · have member : 10^pos ∈ ({10,100,1000}:Finset ℕ) := by
      have alternatives : pos=1 ∨ pos=2 := by omega
      rcases alternatives with rfl|rfl <;> decide
    obtain ⟨n,hn,less,ne⟩ := short_certificate a (Finset.mem_range.mpr small) w hw z hz _ member last order
    exact ⟨n,(Finset.mem_Icc.mp hn).1,less,ne⟩
  · have big : 1000 ≤ 10^pos := Nat.pow_le_pow_right (by decide : 0<10) (show 3≤pos by omega)
    have minRef := Nat.mul_le_mul_left 1000 ww.1
    have minActual := Nat.mul_le_mul_left (10^pos) ww.1
    obtain ⟨n,hn,_,ne⟩ := short_certificate a (Finset.mem_range.mpr small) w hw z hz 1000 (by decide) last (by omega)
    have bounds := Finset.mem_Icc.mp hn
    have low := Nat.mul_le_mul bounds.2 zw.2
    have model := multiply_blocks 3 n w z (by omega)
    have real := multiply_blocks pos n w z (by omega)
    change digitSum (n*(1000*w+z)) = _ at model
    rw [model] at ne
    exact ⟨n,bounds.1,by omega,by rwa [real]⟩

private theorem lex_blocks {base upper other tail last : ℕ} (tiny : tail<base) (small : last<base) :
    base*upper+tail < base*other+last ↔ upper<other ∨ upper=other ∧ tail<last := by
  constructor
  · intro h
    by_cases lower : upper<other
    · exact Or.inl lower
    by_cases equal : upper=other
    · exact Or.inr ⟨equal,by subst other; omega⟩
    have mul := Nat.mul_le_mul_left base (show other+1 ≤ upper by omega)
    rw [Nat.mul_succ] at mul; omega
  · rintro (lower | ⟨rfl,less⟩)
    · have mul := Nat.mul_le_mul_left base (show upper+1≤other by omega)
      rw [Nat.mul_succ] at mul; omega
    · omega

private theorem gapped_product (pos gap c t w z : ℕ) (room : t*z < 10^pos)
    (middle : 10^gap*(t*w)+c*z < 10^(pos+gap)) :
    digitSum ((10^pos*c+t)*(10^(pos+gap)*w+z)) =
      digitSum (c*w)+digitSum (10^gap*(t*w)+c*z)+digitSum (t*z) := by
  have eq : (10^pos*c+t)*(10^(pos+gap)*w+z)=10^pos*(10^(pos+gap)*(c*w)+(10^gap*(t*w)+c*z))+t*z := by
    rw [pow_add]; ring
  rw [eq,decimal_block _ _ _ room,decimal_block _ _ _ middle]

theorem two_place_separation {leftPos rightPos u v w z : ℕ} (pLeft : 2≤leftPos) (pRight : 2≤rightPos)
    (hu : u ∈ Finset.Icc 1 9) (hv : v ∈ Finset.Icc 1 9) (hw : w ∈ Finset.Icc 1 9) (hz : z ∈ Finset.Icc 1 9)
    (order : 10^leftPos*u+v < 10^rightPos*w+z) :
    ∃ n : ℕ, 0<n ∧ n<10^rightPos*w+z ∧ digitSum (n*(10^leftPos*u+v)) ≠ digitSum (n*(10^rightPos*w+z)) := by
  have ud := Finset.mem_Icc.mp hu
  have vd := Finset.mem_Icc.mp hv
  have wd := Finset.mem_Icc.mp hw
  have zd := Finset.mem_Icc.mp hz
  have baseBig : 100≤10^leftPos := Nat.pow_le_pow_right (by decide : 0<10) pLeft
  have rightBig : 100≤10^rightPos := Nat.pow_le_pow_right (by decide : 0<10) pRight
  have sorted : leftPos≤rightPos := by
    by_contra earlier
    have lower := Nat.pow_le_pow_right (by decide : 0<10) (show rightPos+1≤leftPos by omega)
    rw [pow_succ] at lower
    have scale := Nat.mul_le_mul_left (10^rightPos) wd.2
    have big := Nat.mul_le_mul_left (10^leftPos) ud.1
    omega
  obtain ⟨gap,rfl⟩ := Nat.exists_eq_add_of_le sorted
  let code := min gap 2
  have zero : code=0 ↔ gap=0 := by dsimp [code]; omega
  have one : code=1 ↔ gap=1 := by dsimp [code]; omega
  have group : code ∈ Finset.range 3 := Finset.mem_range.mpr (by dsimp [code]; omega)
  have eligible : code≠0 ∨ 100*u+v<100*w+z := by
    by_cases same : gap=0
    · right; subst gap; simp only [Nat.add_zero] at order
      exact (lex_blocks (by omega) (by omega)).mpr ((lex_blocks (by omega) (by omega)).mp order)
    · exact Or.inl (fun h => same (zero.mp h))
  obtain ⟨c,hc,t,ht,ok,room,otherRoom,mark⟩ := tall_certificate code group u hu v hv w hw z hz eligible
  have cd := Finset.mem_range.mp hc
  have td := Finset.mem_Icc.mp ht
  have tv := Nat.mul_le_mul td.2 vd.2
  have tz := Nat.mul_le_mul td.2 zd.2
  have tw := Nat.mul_le_mul td.2 wd.2
  have cz := Nat.mul_le_mul (show c≤5 by omega) zd.2
  have leftSum := gapped_product leftPos 0 c t u v (by omega) (by simpa only [pow_zero,one_mul,Nat.add_zero] using room.trans_le baseBig)
  simp only [Nat.add_zero,pow_zero,one_mul] at leftSum
  have grow : gap≠0 → 10≤10^gap := fun h => Nat.pow_le_pow_right (by decide : 0<10) (show 1≤gap by omega)
  have middle : 10^gap*(t*w)+c*z < 10^(leftPos+gap) := by
    by_cases same : gap=0
    · have low := otherRoom (zero.mpr same); subst gap; simp only [pow_zero,one_mul,Nat.add_zero]; omega
    · have big := grow same
      have product := Nat.mul_le_mul_left (10^gap) tw
      have lower := Nat.mul_le_mul_right (10^gap) baseBig
      rw [pow_add]; omega
  have rightSum := gapped_product leftPos gap c t w z (by omega) middle
  have simplified : digitSum (10^gap*(t*w)+c*z) =
      if code=0 then digitSum (t*w+c*z) else if code=1 then digitSum (10*(t*w)+c*z) else digitSum (t*w)+digitSum (c*z) := by
    by_cases same : gap=0
    · simp [same,code]
    by_cases adjacent : gap=1
    · simp [adjacent,code]
    have big : 100≤10^gap := Nat.pow_le_pow_right (by decide : 0<10) (show 2≤gap by omega)
    rw [if_neg (fun h => same (zero.mp h)),if_neg (fun h => adjacent (one.mp h))]
    exact decimal_block gap _ _ (by omega)
  rw [simplified] at rightSum
  refine ⟨10^leftPos*c+t,by omega,?_,by rwa [leftSum,rightSum]⟩
  by_cases same : gap=0
  · have reference := ok.resolve_left (not_not.mpr (zero.mpr same))
    subst gap; simp only [Nat.add_zero]
    exact (lex_blocks (by omega) (by omega)).mpr ((lex_blocks (by omega) (by omega)).mp reference)
  · have space := grow same
    have cutoff := Nat.mul_le_mul_left (10^leftPos) (show c≤5 by omega)
    have jump := Nat.mul_le_mul_left (10^leftPos) space
    have big := Nat.mul_le_mul_left (10^(leftPos+gap)) wd.1
    rw [pow_add] at big ⊢; omega

def H1 : Prop :=
  let sparse := fun x : ℕ => x < 100 ∨ ∃ i u v : ℕ, 2 ≤ i ∧ u ∈ Finset.Icc 1 9 ∧ v ∈ Finset.Icc 1 9 ∧ x = 10^i*u+v
  ∀ a b : ℕ, a<b → 60<b → a%10≠0 → b%10≠0 → digitSum a=digitSum b →
    ((sparse a ∧ ¬sparse b) ∨ (¬sparse a ∧ sparse b)) →
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a) ≠ digitSum (n*b)

def H2 : Prop :=
  let sparse := fun x : ℕ => x < 100 ∨ ∃ i u v : ℕ, 2 ≤ i ∧ u ∈ Finset.Icc 1 9 ∧ v ∈ Finset.Icc 1 9 ∧ x = 10^i*u+v
  ∀ a b : ℕ, a<b → 60<b → a%10≠0 → b%10≠0 → digitSum a=digitSum b → ¬sparse a → ¬sparse b →
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a) ≠ digitSum (n*b)

theorem main : H1 → H2 → OMA.R_mo_94765_R2.H2 := by
  intro mixed dense a b order large lastA lastB
  by_cases equal : digitSum a=digitSum b
  · let sparse := fun x : ℕ => x < 100 ∨ ∃ i u v : ℕ, 2 ≤ i ∧ u ∈ Finset.Icc 1 9 ∧ v ∈ Finset.Icc 1 9 ∧ x = 10^i*u+v
    by_cases left : sparse a
    · by_cases right : sparse b
      · rcases right with small | ⟨j,w,z,hj,hw,hz,rfl⟩
        · obtain ⟨n,hn,less,mark⟩ := short_certificate a (Finset.mem_range.mpr (by omega)) (b/10) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
              (b%10) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) 10 (by decide) lastA (by omega)
          rw [Nat.div_add_mod b 10] at less mark
          exact ⟨n,(Finset.mem_Icc.mp hn).1,less,mark⟩
        · rcases left with small | ⟨i,u,v,hi,hu,hv,rfl⟩
          · exact small_inputs small lastA (by omega) hw hz order
          · exact two_place_separation hi hj hu hv hw hz order
      · exact mixed a b order large lastA lastB equal (Or.inl ⟨left,right⟩)
    · by_cases right : sparse b
      · exact mixed a b order large lastA lastB equal (Or.inr ⟨left,right⟩)
      · exact dense a b order large lastA lastB equal left right
  · exact ⟨1,by decide,by omega,by simpa only [one_mul] using equal⟩

end OMA.R_mo_94765_R2_H2_R1
