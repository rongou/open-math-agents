import OMAReductions.R_oeis_a275678_R1

/-! A bit in the first mask records 4^k(1+4x²+y²), with y=x+d.
Shifting this mask by z² records all sums with that last square. Both
mask calculations are checked in the kernel. @goldjoshua81-dev previously
searched the range numerically; @joaonevess filed a separate finite proof
in closed PR #145999 before the parent reduction merged. -/

namespace A275678Finite
open OMA.S_oeis_a275678

private def collect (values : List ℕ) (f : ℕ → ℕ) : ℕ :=
  values.foldr (fun i acc => f i ||| acc) 0

private lemma collect_sound (values : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (collect values f).testBit n = true) : ∃ i ∈ values, (f i).testBit n = true := by
  induction values with
  | nil => simp [collect] at h
  | cons i values ih =>
    change ((f i) ||| collect values f).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hi | hs
    · exact ⟨i,by simp,hi⟩
    · obtain ⟨j,hj,hb⟩ := ih hs
      exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩

private def base (k x d : ℕ) := 4^k * (1 + 4*x^2 + (x+d)^2)

private def mark (i : ℕ) := if i ≤ 10000 then 2^i else 0

private def baseMask :=
  collect (List.range 7) fun k =>
    collect (List.range 25) fun x =>
      collect (List.range 101) fun d => mark (base k x d)

-- A cached intermediate integer keeps the kernel from rebuilding the first
-- mask for each of the 101 shifts.
private def cached : ℕ := 0x4204010000000400024000204061041407240000400104154612000001120120024040000361015205240000020001320365000005000105433105040265001300170000004045040164012000110073005341604320040100170000023201330577000004204124060001204161001001240140044104160364004043324120400040240201001005200120021605204321056000010531021340004001005304160120456145324420000001124044020000200305041205200124061341720101000007200040012040000177041341764000060045000001056004300021021105240324001602004160032100120225004041000161045201040124016001240444040141720200040402360005001305204121005301324020025740124161044001210016060001400204004444214124060001210313040005720141021241200361413244000004001140120121040000044021065045204332001200000060044501320120006041334532024004040300000143360104052100364640040044604120000001204205005305324160024101300361040404000021037304040324000041600004025601120004410005250173021300200060041346320124020104160364040000144121025501244045017301324560061200040321000042044120076005240721001244000040044000324320444045334016000005200121001240044060021305330413000001644161001205200361457245004524020040160204000405320064062101204324000101364040045300164361016000040456040001240220040503374040032101130037000045200161025304240201445204040164021304560224000041244020032041200773041241604124020005204324404004324525061200204045005342130120005345374332000041204000064404004364053244040160024101320161044043324125433300040645001205640024064141360245012044210053025345644020041705330020036005244324000000560124044544000321007341320400061305320360040442244160440001204133045345324164020144120244006005374136060140400241041207204164453244004325044001240121021705200360004140320524044141764204004402360041077300244724041305324044025301364160056005240464020044044325045246010124432141370252040004524160060444244325041201204560005300364365004046040161443305244652004101370124024145324360400001240132064005640065045741330044433344130277004045244124064001244245417301324560060005244365040407360041421344204521045244440160021345360325052040014057065245600325001246200164076004164520004041364165001704040260457300324124025341764205004445200024072045200373045245644020060144160325402040170573045301204320040447244044025201334376040004604165065701240161413340370444024105360364004047364120076101244605045344124160021704360364440005214572024005244325005342174164046041370733044041764045061305204365413245204424065300724361040447240125037344040276005345730164064541324324056045334077061345640325045702374164473345334776

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem base_checked : baseMask = cached := by decide +kernel

private def sums := collect (List.range 101) fun z => cached <<< (z^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem complete_mask :
    ((sums ||| 1) &&& (2^10001-1)) = 2^10001-1 := by decide +kernel

private theorem represents (n : ℕ) (hn : 0 < n) (hmax : n ≤ 10000) :
    ∃ k x y z : ℕ, P n k x y z := by
  have ht := congrArg (fun w : ℕ => w.testBit n) complete_mask
  have h0 : (1:ℕ).testBit n = false := by
    simpa only [Nat.pow_zero] using
      (show (2^0 : ℕ).testBit n = false by rw [Nat.testBit_two_pow]; simp [Nat.ne_of_lt hn])
  have hs : sums.testBit n = true := by
    change (((sums ||| 1) &&& (2^10001-1)).testBit n) = (2^10001-1 : ℕ).testBit n at ht
    simpa only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,h0,
      decide_eq_true (show n<10001 by omega), Bool.or_false,Bool.and_true] using ht
  obtain ⟨z,_,hz⟩ := collect_sound _ _ _ hs
  change (cached <<< z^2).testBit n=true at hz
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hz
  have hb : baseMask.testBit (n-z^2) = true := base_checked ▸ hz.2
  obtain ⟨k,_,hk⟩ := collect_sound _ _ _ hb
  obtain ⟨x,_,hx⟩ := collect_sound _ _ _ hk
  obtain ⟨d,_,hd⟩ := collect_sound _ _ _ hx
  change (mark (base k x d)).testBit (n-z^2) = true at hd
  unfold mark at hd
  split at hd
  · rw [Nat.testBit_two_pow,decide_eq_true_eq] at hd
    exact ⟨k,x,x+d,z,by omega,by change base k x d+z^2=n; omega⟩
  · simp at hd

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Iic n)))).subset
  rintro ⟨k,x,y,z⟩ ⟨_,he⟩
  change 4^k*(1+4*x^2+y^2)+z^2=n at he
  change k≤n ∧ x≤n ∧ y≤n ∧ z≤n
  have hk : k<4^k := Nat.lt_pow_self (by decide)
  have hc : 0<1+4*x^2+y^2 := by omega
  have hpow : 0<4^k := Nat.pow_pos (by decide)
  have ha := Nat.le_mul_of_pos_right (4^k) hc
  have hb := Nat.le_mul_of_pos_left (1+4*x^2+y^2) hpow
  have sqle (a : ℕ) : a ≤ a^2 := by simpa [pow_two] using Nat.le_mul_self a
  exact ⟨by omega,by have := sqle x; omega,by have := sqle y; omega,by have := sqle z; omega⟩

end A275678Finite

theorem OMA.solution : OMA.R_oeis_a275678_R1.H1 := by
  intro n hn hmax
  obtain ⟨k,x,y,z,h⟩ := A275678Finite.represents n hn hmax
  exact (Set.ncard_pos (A275678Finite.finite_representations n)).mpr ⟨(k,x,y,z),h⟩
